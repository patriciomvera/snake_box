import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s38852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506539) (lf 792726999885283370) (lf 57349)) (node (lf 12416508041) (lf 8412679162496524402732) (lf 12416508041) (lf 12416508041)) (node (lf 126458200121538) (lf 9371954905720602493000) (lf 126458200121538) (lf 126458200121538)) (node (lf 1621353597059760200) (lf 1130507971215212582) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11543879812) (lf 1026922976333217803) (lf 11543879812) (lf 11543879812)) (node (lf 1369129474381430800) (lf 8043744285419708792884) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510062301381) (lf 8486529217773582450784) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147495) (lf 1130534361105285182) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 6862999526919656341528) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719513) (lf 9150548930943806783542) (lf 106115288719513) (lf 106115288719513)) (node (lf 712729) (lf 1130500272888872972) (lf 712729) (lf 712729)) (node (lf 3187075) (lf 936823496263729160) (lf 3187075) (lf 3187075))) (node (node (lf 6509830169) (lf 8412724187497681911832) (lf 6509830169) (lf 6509830169)) (node (lf 35738356162593) (lf 9150620990736868098106) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 1130534358420930582) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 855785094202769428) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3473785) (lf 7305793463174249873470) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 1035922479409578028) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 4899512329) (lf 8265123241897275113548) (lf 4899512329) (lf 4899512329)) (node (lf 1957999) (lf 1130511270018580522) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 918844280247222283) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 9371954894725486215220) (lf 12148170899) (lf 12148170899)) (node (lf 6375989319) (lf 1144040757645885542) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 1130534361642156102) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954929301) (lf 7896026202248525037592) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814629418) (lf 1035927976967716918) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120770585) (lf 1130485979774369812) (lf 8120770585) (lf 8120770585)) (node (lf 3178765) (lf 666609717644263436) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 8412526040109193527340) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 9371864829330008408128) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214430625952) (lf 1130517866014703642) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3440961) (lf 8191291198819703324692) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 1026904284635267083) (lf 11074084997) (lf 11074084997)) (node (lf 3288702989) (lf 7527109350565335220276) (lf 3288702989) (lf 3288702989)) (node (lf 1663051) (lf 8486484176279750525014) (lf 1663051) (lf 1663051)) (node (lf 17181819056) (lf 1130514568956166192) (lf 17181819056) (lf 17181819056))) (node (node (lf 14161191059) (lf 1026940568519524363) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 8412553067204515938358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 1103475376321282056) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 5682227753418909384712) (lf 2056413) (lf 2056413))) (node (node (lf 1269787) (lf 8043645190834743672856) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 7896107285733515526202) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 1103489670777962516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 792710507210866700) (lf 3244315) (lf 3244315))) (node (node (lf 15369281699) (lf 7527109346167288709164) (lf 15369281699) (lf 15369281699)) (node (lf 5167980613) (lf 9150593972437638709312) (lf 5167980613) (lf 5167980613)) (node (lf 6778560549) (lf 1130511269347491872) (lf 6778560549) (lf 6778560549)) (node (lf 3244369) (lf 101165405372442) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205143286557491204) (lf 963869282075574283) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288719399) (lf 9150449850652492824628) (lf 3288719399) (lf 3288719399)) (node (lf 14631395522) (lf 1117010363385987158) (lf 14631395522) (lf 14631395522)) (node (lf 2056439) (lf 134705074077790) (lf 2056439) (lf 2056439))) (node (node (lf 98966046916740) (lf 136347495776267) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107957927) (lf 8265042165009354391606) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376054807) (lf 1103503963624030216) (lf 6376054807) (lf 6376054807)) (node (lf 140203773386943) (lf 5903651732698609958920) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 156132798840844) (lf 8486421091800106762264) (lf 156132798840844) (lf 156132798840844)) (node (lf 69823216672815) (lf 963872581952913466) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418639) (lf 1130494776001740822) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309863) (lf 7305604288900155785236) (lf 3309863) (lf 3309863))) (node (node (lf 56628540203047) (lf 7527172396562072010796) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649892996) (lf 9150503904843137646664) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143526567) (lf 1130507971080994852) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162463) (lf 792723701350400036) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548869) (lf 3309935) (lf 7305766430581369323562) (lf 548869)) (node (lf 12416589961) (lf 8412697176895033917484) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 9371972920119112007752) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960523) (lf 1130512369261789222) (lf 7449960523) (lf 7449960523))) (node (node (lf 112161729912964) (lf 1116994970222805003) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953460909) (lf 963869283418030132) (lf 12953460909) (lf 12953460909)) (node (lf 990906280989769924) (lf 1035951066711900256) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523800663) (lf 1130517868833275972) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870386017198226) (lf 7896017195049270280216) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953526453) (lf 8486484158687564480566) (lf 12953526453) (lf 12953526453)) (node (lf 8120885321) (lf 1103489670241091596) (lf 8120885321) (lf 8120885321)) (node (lf 3260675) (lf 5903624713299868942348) (lf 3260675) (lf 3260675))) (node (node (lf 10625756967207516176400) (lf 9371954879332323426328) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 175926222913568) (lf 9372062984415078187066) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510223393) (lf 1130494776270176282) (lf 6510223393) (lf 6510223393)) (node (lf 3473719) (lf 999900282278887444) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1089541) (lf 3416479) (lf 891820485338775620) (lf 1089541)) (node (lf 11544125602) (lf 9372062976718496792620) (lf 11544125602) (lf 11544125602)) (node (lf 57729796874249) (lf 8412724216084984234060) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324271) (lf 1130517867088445482) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3288604689) (lf 1035937872303685643) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 9371972909123995729972) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412361) (lf 1130480481410842632) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 1130534361910591562) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349911) (lf 819738702179123224) (lf 101715631349911) (lf 101715631349911)) (node (lf 105016045559979) (lf 1144014369366818870) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558297154224275530) (lf 1103472078591655956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 7231817308207136849932) (lf 3244303) (lf 3244303))) (node (node (lf 15235080355) (lf 7084369473998944649260) (lf 15235080355) (lf 15235080355)) (node (lf 6644392003) (lf 8486466149786613104704) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 1103472079396962336) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 828753600967917590) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 810742494416699403) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 8412553066105004310580) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979623499) (lf 8412724221582542372950) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 1130525564072607792) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 1144034160575987723) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 9371783759039157452854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151171) (lf 134702523547656) (lf 5839151171) (lf 5839151171)) (node (lf 2105533) (lf 5903624711100845686792) (lf 2105533) (lf 2105533))) (node (node (lf 10404369013426299748362) (lf 9150449835259330035736) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12685058221) (lf 900822187169611834) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 1103496267847827476) (lf 14832853197) (lf 14832853197)) (node (lf 3473693) (lf 1071957875780075532) (lf 3473693) (lf 3473693))) (node (node (lf 12148121765) (lf 837764095804915756) (lf 12148121765) (lf 12148121765)) (node (lf 112713432342723) (lf 9371972915721065496640) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099004218327990436) (lf 1103496268653133856) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391829) (lf 855785095008075808) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13490004101) (lf 98963160465419) (lf 13490004101) (lf 13490004101)) (node (lf 4228243499) (lf 8043681235024925491252) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 8486511200076538052698) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 134706147819630) (lf 2056419) (lf 2056419))) (node (node (lf 47832446984211) (lf 6862963498122637312024) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642742935) (lf 9150485880549023481910) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 1103512759717183496) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099197104318) (lf 7453232278088559411208) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319063) (lf 8043744270026546003992) (lf 1319063) (lf 1319063)) (node (lf 106115691405495) (lf 8486484160886587736122) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913288357382577635406) (lf 134702523662358) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3244331) (lf 7010483405318030360596) (lf 3244331) (lf 3244331))) (node (node (lf 10847144912193109417990) (lf 8486403088396713525292) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 8486466154184659615816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 1130512369127571492) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 8191291207615796346916) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 936853188446388286) (lf 548875)) (node (lf 101166882275464) (lf 8412724198492798189612) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120453641) (lf 1117002666804592712) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 137999850209318) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 1008911876090232843) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 8412697181293080428596) (lf 3959857203) (lf 3959857203)) (node (lf 990906280989720716) (lf 1144037459111002208) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7986667575) (lf 1130534361507938372) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 8486313005409049673752) (lf 1677910037) (lf 1677910037)) (node (lf 136901614280857) (lf 8412724203990356328502) (lf 136901614280857) (lf 136901614280857)) (node (lf 991329) (lf 1130514566540247052) (lf 991329) (lf 991329)) (node (lf 3449251) (lf 6493920523659648335884) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454617) (lf 1035911484293300248) (lf 123708011454617) (lf 123708011454617)) (node (lf 7121298999747529801888) (lf 8265042170506912530496) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025113761) (lf 134702523695130) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473723) (lf 7674728321559367811092) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 936857581124190278) (lf 4630585349)) (node (lf 1417261) (lf 8043600170231632674868) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 9371954907919625748556) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538181550126) (lf 1130534359763107882) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1543675923) (lf 1035940071326973963) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 1144013269855191092) (lf 169328347856932) (lf 169328347856932)) (node (lf 12396644407632502292496) (lf 1130485978969063432) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153058410315284664) (lf 138002668781648) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094446217) (lf 7379535382582227583000) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911211163) (lf 7896071256936496496698) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287405265141786) (lf 1103475377126588436) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162391) (lf 828750301761896460) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 8043600165833586163756) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 8265123235300205346880) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1130496975696117792) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 891795196571336726) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 1026915279751708679) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 7379562419573154644020) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 9371954913417183887446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 134702926594110) (lf 811059) (lf 811059))) (node (node (lf 3556974613) (lf 1144037459110920203) (lf 3556974613) (lf 3556974613)) (node (lf 34638307581975) (lf 8265006136212335362102) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 1103489669972656136) (lf 14430134419) (lf 14430134419)) (node (lf 1153058959936684220) (lf 7305577260705321746440) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 120409073868947) (lf 8043681219631762702360) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244527) (lf 8265060181606887161914) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034775) (lf 134700107366420) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 6124994653782087483412) (lf 3211553) (lf 3211553))) (node (node (lf 15369412773) (lf 7896071249239915102252) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342661) (lf 1144019866924957760) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029942616103) (lf 134700912672800) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277145) (lf 8191210140623480274976) (lf 3277145) (lf 3277145)))) (node (node (node (lf 221195) (lf 837769590141796363) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 9150485879449511854132) (lf 7449600047) (lf 7449600047)) (node (lf 44535388872717) (lf 1026940568922259546) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 1130512370872401982) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044238889312262) (lf 7895981166252251250712) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076626847213796245654) (lf 8412634131997808754742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 1130485979237498892) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249067201) (lf 101164197412872) (lf 17249067201) (lf 17249067201))) (node (node (lf 1564827) (lf 963853890255241240) (lf 1564827) (lf 1564827)) (node (lf 140200686117047) (lf 8412724206189379584058) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202833862871) (lf 1103489670912180246) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244337) (lf 7674566191972782178324) (lf 3244337) (lf 3244337))) (node (node (lf 15503646887) (lf 8043699245025388494892) (lf 15503646887) (lf 15503646887)) (node (lf 118210990497987) (lf 8265123239698251857992) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108012517094375590) (lf 134701181108260) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424615) (lf 855785095410728998) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 108864000032838) (lf 77978150488493595035746308)) (node (lf 58827026571307) (lf 8486529189186280128556) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436416069) (lf 8412679180088710447180) (lf 5436416069) (lf 5436416069)) (node (lf 876589) (lf 138001058709546) (lf 876589) (lf 876589))) (node (node (lf 9961593105863934033926) (lf 105560230330379) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3959840787) (lf 8412724202890844700724) (lf 3959840787) (lf 3959840787)) (node (lf 7449747535) (lf 1117018059967381604) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 1130525565549002822) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 6863008534118911098904) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622809) (lf 9371954895824997842998) (lf 16711622809) (lf 16711622809)) (node (lf 991257) (lf 134699570495500) (lf 991257) (lf 991257)) (node (lf 3227913) (lf 7305577262904345001996) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 7379508371979579588652) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933327044768) (lf 9371846814931498893376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1013431976714698912) (lf 1103489671180615706) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277119) (lf 8191246162823429537812) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 810731499300257799) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 9150404814656219037748) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 1035940071595622476) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17248936113) (lf 1130507971886301232) (lf 17248936113) (lf 17248936113))) (node (node (lf 5570224147) (lf 1035945568885194763) (lf 5570224147) (lf 5570224147)) (node (lf 99517816152213) (lf 7527109351664846848054) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432137) (lf 1103472077786349576) (lf 14027432137) (lf 14027432137)) (node (lf 2089211) (lf 138003608305758) (lf 2089211) (lf 2089211))) (node (node (lf 828750302635278484) (lf 9150422813661565763608) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9224227824150619963546) (lf 864793390150582330) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245001371) (lf 134702523645972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 7231862344203410636812) (lf 3293463) (lf 3293463))) (node (node (lf 55528894275589) (lf 9150404810258172526636) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161633475) (lf 9371927879724791709760) (lf 14161633475) (lf 14161633475)) (node (lf 7047258211) (lf 138001058627616) (lf 7047258211) (lf 7047258211)) (node (lf 3342663) (lf 7010483408616565243930) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 837768490630152203) (lf 1122313) (lf 1122313)) (node (lf 846773498580123788) (lf 8265006135112823734324) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119860459299010) (lf 9371972927815693402198) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056437) (lf 138001998348358) (lf 2056437) (lf 2056437))) (node (node (lf 810731505810817156) (lf 1144039658134208523) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503578662) (lf 9150449851752004452406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 565269) (lf 1103492968507588616) (lf 565269) (lf 565269)) (node (lf 1720444884563640382) (lf 5903633718300100444168) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1812111373) (lf 9150485864056349065240) (lf 1812111373) (lf 1812111373)) (node (lf 69823350956079) (lf 9371864826031473524794) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701903) (lf 1103469879702585366) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 675621314945531924) (lf 3162407) (lf 3162407))) (node (node (lf 125906229436549) (lf 8486367059599694495788) (lf 125906229436549) (lf 125906229436549)) (node (lf 918844288368394372) (lf 8265060189303468556360) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798918) (lf 1130496975964553252) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 8781650066171335786528) (lf 3440987) (lf 3440987)))) (node (node (node (lf 3020038157) (lf 1035927976698888203) (lf 3020038157) (lf 3020038157)) (node (lf 11215908654132681342992) (lf 8412634130898297126964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082829) (lf 9371981937213971415130) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 1103503967247908926) (lf 2007269) (lf 2007269))) (node (node (lf 118207768879251) (lf 8486276976612030644248) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639157) (lf 8265105215404137693238) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1130491476795719692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105569) (lf 7674728314962298044424) (lf 2105569) (lf 2105569))) (node (node (lf 1827007) (lf 8412697165899917639704) (lf 1827007) (lf 1827007)) (node (lf 17114325179) (lf 1026922976736215098) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 1130517865746268182) (lf 14967070935) (lf 14967070935)) (node (lf 3391797) (lf 828752501322055700) (lf 3391797) (lf 3391797))) (node (node (lf 12416508069) (lf 918828889097732140) (lf 12416508069) (lf 12416508069)) (node (lf 117661167575234) (lf 8412724213885960978504) (lf 117661167575234) (lf 117661167575234)) (node (lf 57731273498697) (lf 1130500274633703462) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 936849888703545382) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90117) (lf 3539307) (lf 101166479114282) (lf 90117)) (node (lf 12416589989) (lf 963864885371519020) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 8486529204579442917448) (lf 1646665) (lf 1646665)) (node (lf 1621361843598311496) (lf 1103489671985922086) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 13691363460) (lf 1035930175722176523) (lf 13691363460) (lf 13691363460)) (node (lf 1369129474381414416) (lf 8265105214304626065460) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 114912724033677) (lf 1026943867457142880) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147479) (lf 1103490773510832196) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 7084360455804573614104) (lf 14429642899) (lf 14429642899)) (node (lf 12416639129) (lf 9371909859828724056118) (lf 12416639129) (lf 12416639129)) (node (lf 6510272585) (lf 134702523580428) (lf 6510272585) (lf 6510272585)) (node (lf 3195139) (lf 999873891047030792) (lf 3195139) (lf 3195139))) (node (node (lf 4362346513) (lf 8486511163792654336024) (lf 4362346513) (lf 4362346513)) (node (lf 1441187619047604256) (lf 9371981919621785370682) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338129) (lf 1103469879971020826) (lf 6510338129) (lf 6510338129)) (node (lf 3359031) (lf 891813891221798932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3539321) (lf 882809987549134910) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 9150620983040286703660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259970569) (lf 8412697194487219961932) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 1103490771766001706) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731785) (lf 1008916274136809479) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 8486529193584326639668) (lf 12550856883) (lf 12550856883)) (node (lf 7449731143) (lf 9372063008604333998182) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 1130517869235929162) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 8043600154838469885976) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814629402) (lf 9150620988537844842550) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691900407449786056728) (lf 1130488178797658132) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3244301) (lf 8781316788803793485836) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 810742498040643628) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 8043744292016778559552) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1130525562596212762) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 936830093333495828) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 1035911484024225803) (lf 13221568645) (lf 13221568645)) (node (lf 3020201997) (lf 7896044232040197341236) (lf 3020201997) (lf 3020201997)) (node (lf 50033081294923) (lf 981902373625217110) (lf 50033081294923) (lf 50033081294923)) (node (lf 15973613744) (lf 1103496269726875696) (lf 15973613744) (lf 15973613744))) (node (node (lf 10403111059) (lf 1035947767908483083) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 8486340043499488362550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 712787) (lf 1130496974085505032) (lf 712787) (lf 712787)) (node (lf 2056381) (lf 5903588682303826657288) (lf 2056381) (lf 2056381))) (node (node (lf 3959644179) (lf 8265006119719660945432) (lf 3959644179) (lf 3959644179)) (node (lf 12685107373) (lf 8043681238323460374586) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 1103490770289606676) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375389) (lf 855785093665898508) (lf 3375389) (lf 3375389))) (node (node (lf 99517413499043) (lf 8043618180232095678508) (lf 99517413499043) (lf 99517413499043)) (node (lf 6778593349) (lf 9371954901322555981888) (lf 6778593349) (lf 6778593349)) (node (lf 125909316706469) (lf 1130512368859136032) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260753) (lf 7674584212968361459744) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9740205143287027277830) (lf 981883680853491723) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228259887) (lf 9371810779537410097204) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 1144031961552863318) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 138003608961118) (lf 2023651) (lf 2023651))) (node (node (lf 98966248267908) (lf 139646433312779) (lf 98966248267908) (lf 98966248267908)) (node (lf 101717107957911) (lf 8412616117599299239990) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839052823) (lf 1130525561388253192) (lf 5839052823) (lf 5839052823)) (node (lf 9445881521099734106334) (lf 828750301493461000) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 156132396138508) (lf 918817893981454360) (lf 156132396138508) (lf 156132396138508)) (node (lf 11732417495893935570990) (lf 9371909862027747311674) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 12913153249393756520526) (lf 1130496975025029142) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326247) (lf 6125039689778361270292) (lf 3326247) (lf 3326247))) (node (node (lf 10846928735012479320070) (lf 7896107278036934131756) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 8043744296414825070664) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 1103489671851704356) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244383) (lf 101166076461092) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286727) (lf 3342703) (lf 909820590197129258) (lf 286727)) (node (lf 101166882275492) (lf 981879283881033772) (lf 101166882275492) (lf 101166882275492)) (node (lf 40136939708425) (lf 1035937872572366920) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 1130514568285077542) (lf 7449960491) (lf 7449960491))) (node (node (lf 139275) (lf 1144016568389681163) (lf 139275) (lf 139275)) (node (lf 1581233) (lf 9150548929844295155764) (lf 1581233) (lf 1581233)) (node (lf 936861435992506508) (lf 9150621011627589025888) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800631) (lf 1103503967650562116) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 8043591147639215128600) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 981884781439172662) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839069209) (lf 1130511268005314572) (lf 5839069209) (lf 5839069209)) (node (lf 3293443) (lf 6051198665889813790732) (lf 3293443) (lf 3293443))) (node (node (lf 12953329817) (lf 1026904285038542872) (lf 12953329817) (lf 12953329817)) (node (lf 106115691389105) (lf 7527172407557188288576) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457250336) (lf 1130496975293464602) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359035) (lf 101165002719252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3359103) (lf 8191291225207982391364) (lf 872488965)) (node (lf 12483657899) (lf 6863008549512073887796) (lf 12483657899) (lf 12483657899)) (node (lf 7047028745) (lf 8486511192379956658252) (lf 7047028745) (lf 7047028745)) (node (lf 69826438291535) (lf 1130525563669954602) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436088337) (lf 109958276907015) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 9150620987438333214772) (lf 12550824083) (lf 12550824083)) (node (lf 12396644407632502292552) (lf 1103463281693196296) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121147497) (lf 1103503968455868496) (lf 8121147497) (lf 8121147497))) (node (node (lf 101715094462601) (lf 9150404799263056248856) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399648939) (lf 9372062982216054931510) (lf 103916399648939) (lf 103916399648939)) (node (lf 1558297154224275482) (lf 1130493676355878932) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 7305604284502109274124) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 7379517379178834346028) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 963875880487796800) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 1130493677161185312) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 855785094336987158) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 819749693805658123) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 837768493851426868) (lf 103915460059301) (lf 103915460059301)) (node (lf 58829979639883) (lf 8486511197877514797142) (lf 58829979639883) (lf 58829979639883)) (node (lf 974931) (lf 134701986414640) (lf 974931) (lf 974931))) (node (node (lf 3556941843) (lf 1035951066443415563) (lf 3556941843) (lf 3556941843)) (node (lf 1499191) (lf 7379562420672666271798) (lf 1499191) (lf 1499191)) (node (lf 6107586627) (lf 138001058430984) (lf 6107586627) (lf 6107586627)) (node (lf 2007261) (lf 6124985639985762959368) (lf 2007261) (lf 2007261))) (node (node (lf 12550627475) (lf 9371810764144247308312) (lf 12550627475) (lf 12550627475)) (node (lf 864795044787683500) (lf 9150485882748046737466) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15101305037) (lf 1130517865612050452) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 7231979437793722482700) (lf 3490077) (lf 3490077))) (node (node (lf 11611185285) (lf 9371783753541599313964) (lf 11611185285) (lf 11611185285)) (node (lf 125907571876035) (lf 1035933474525855808) (lf 125907571876035) (lf 125907571876035)) (node (lf 134155788124324) (lf 1130517866417356832) (lf 134155788124324) (lf 134155788124324)) (node (lf 3424597) (lf 891813892027105312) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13490135177) (lf 1116991671687872523) (lf 13490135177) (lf 13490135177)) (node (lf 7449468971) (lf 8265042163909842763828) (lf 7449468971) (lf 7449468971)) (node (lf 5167996997) (lf 1008926170412744794) (lf 5167996997) (lf 5167996997)) (node (lf 2056403) (lf 138004682702958) (lf 2056403) (lf 2056403))) (node (node (lf 10256632912558071889926) (lf 7084324427007554584600) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7010591510958326464662) (lf 9371846809433940754486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1130534357481406472) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067257) (lf 855785093397463048) (lf 17249067257) (lf 17249067257))) (node (node (lf 1564833) (lf 8265105198911463276568) (lf 1564833) (lf 1564833)) (node (lf 12953575611) (lf 981886980462428218) (lf 12953575611) (lf 12953575611)) (node (lf 123710025195735) (lf 138001058545686) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 7231844334202947633172) (lf 3309867) (lf 3309867))) (node (node (lf 88859811120685952352403462) (lf 900814490588217388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 963880278534307912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720846534) (lf 1130514568150859812) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408225) (lf 8781587017975575740452) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 999903583229689918) (lf 286739)) (node (lf 101166882259080) (lf 1008900881645305900) (lf 101166882259080) (lf 101166882259080)) (node (lf 7047028807) (lf 1144024264971468872) (lf 7047028807) (lf 7047028807)) (node (lf 13355938164155175485482) (lf 1103512761730449446) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385035) (lf 1026926274868150283) (lf 385035) (lf 385035)) (node (lf 3557187619) (lf 981883681927544884) (lf 3557187619) (lf 3557187619)) (node (lf 5436465227) (lf 9372063005305799114848) (lf 5436465227) (lf 5436465227)) (node (lf 17114800375) (lf 1130514570432561222) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619768329) (lf 810731502924365848) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526425) (lf 8486511180285328752694) (lf 12953526425) (lf 12953526425)) (node (lf 794649) (lf 1103496267310956556) (lf 794649) (lf 794649)) (node (lf 3383707) (lf 828743704692031500) (lf 3383707) (lf 3383707))) (node (node (lf 123158188531864) (lf 1116976278525526040) (lf 123158188531864) (lf 123158188531864)) (node (lf 9445602264933595545776) (lf 8412616123096857378880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709890896033) (lf 138001058578458) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506491) (lf 8191237155624174780436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 999907975907491910) (lf 1409392645)) (node (lf 26941055131685) (lf 8264961099116549947444) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 1026932872340865100) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718439) (lf 134702523875376) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 112157300195339) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 9372062981116543303732) (lf 169328347856916) (lf 169328347856916)) (node (lf 12396644407632502259728) (lf 1130488177992351752) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153058410315284664) (lf 1103512764549021776) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715631349897) (lf 8264979098121896673304) (lf 101715631349897) (lf 101715631349897)) (node (lf 102816351084699) (lf 8043645209526441345082) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 1130496974890811412) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211543) (lf 7010483400919983849484) (lf 3211543) (lf 3211543))) (node (node (lf 55528894275619) (lf 8264961094718503436332) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 8412697187890150195264) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 1103478676466827296) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 8191264178321450680342) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 1035922479140667403) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 7527136372163099492404) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291233317385855918090) (lf 8486529212276024311894) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 138001461477438) (lf 679987) (lf 679987))) (node (node (lf 434197) (lf 1035953265466703883) (lf 434197) (lf 434197)) (node (lf 65425170161687) (lf 8412580088802280210486) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698569923) (lf 1130511267736879112) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 7453151213295266594824) (lf 2089087) (lf 2089087))) (node (node (lf 119859250946194) (lf 8265042148516679974936) (lf 119859250946194) (lf 119859250946194)) (node (lf 69823350956091) (lf 8412634134196832010298) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034767) (lf 137998642249748) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 828744804740546580) (lf 3244321) (lf 3244321))) (node (node (lf 15369281669) (lf 8043645201829859950636) (lf 15369281669) (lf 15369281669)) (node (lf 125907571875973) (lf 9372062987713613070400) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 137999447556128) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342681) (lf 7674728328156437577760) (lf 3342681) (lf 3342681)))) (node (node (node (lf 352267) (lf 864791188308672523) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 7896125296833490157620) (lf 1450033) (lf 1450033)) (node (lf 5167947789) (lf 9150612001129799385178) (lf 5167947789) (lf 5167947789)) (node (lf 1728691) (lf 1130514569895690302) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238822162438) (lf 8043555118842196099096) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 918834386655871030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 1103466580496564236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105593) (lf 7231979435594699227144) (lf 2105593) (lf 2105593))) (node (node (lf 1826971) (lf 9150548914451132366872) (lf 1826971) (lf 1826971)) (node (lf 17114341567) (lf 1008908578226700346) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 1130511268676403222) (lf 15101321431) (lf 15101321431)) (node (lf 3260721) (lf 8191075026037589147668) (lf 3260721) (lf 3260721))) (node (node (lf 127005875298467) (lf 8265060173910305767468) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007083520195) (lf 8412697192288196706376) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720617126) (lf 1130534359360454692) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457383) (lf 882806693175001126) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1071965575314260038) (lf 1204357)) (node (lf 58827831877675) (lf 1026915280154820652) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874309) (lf 8486466156383682871372) (lf 57729796874309) (lf 57729796874309)) (node (lf 827469) (lf 1103486373719425066) (lf 827469) (lf 827469))) (node (node (lf 1140957193) (lf 1116998268757737483) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 8486511179185817124916) (lf 12282405043) (lf 12282405043)) (node (lf 5302214727) (lf 1144039658134257764) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 134703462809670) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 7084369463003828371480) (lf 2214797333) (lf 2214797333)) (node (lf 9150449853405433594008) (lf 1026920777712959542) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 8120967241) (lf 137998105378828) (lf 8120967241) (lf 8120967241)) (node (lf 3260681) (lf 7453151215494289850380) (lf 3260681) (lf 3260681))) (node (node (lf 2886000675) (lf 7527082324569524437036) (lf 2886000675) (lf 2886000675)) (node (lf 9445602263833815416992) (lf 8265060184905422045248) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214564941984) (lf 1130511268944838682) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3350935) (lf 891794097059708948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 810731499300257803) (lf 4630814725) (lf 4630814725)) (node (lf 3020251173) (lf 9371765743541136310324) (lf 3020251173) (lf 3020251173)) (node (lf 110514207752328) (lf 9150621000632472748108) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040730801) (lf 1103489672657010736) (lf 16040730801) (lf 16040730801))) (node (node (lf 10134659219) (lf 117654858416139) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 7896044233139708969014) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 1130493675550572552) (lf 15101206733) (lf 15101206733)) (node (lf 2056411) (lf 1130534363252768862) (lf 2056411) (lf 2056411))) (node (node (lf 828746454143238280) (lf 9371783742546483036184) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224218816401005428890) (lf 9150449853951027707962) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 120410684874907) (lf 138001058529300) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 738667311682322444) (lf 3326231) (lf 3326231))) (node (node (lf 10773348923200854310916) (lf 9371765739143089799212) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 8412724209487914467392) (lf 15235375299) (lf 15235375299)) (node (lf 6778806341) (lf 1103486373048336416) (lf 6778806341) (lf 6778806341)) (node (lf 3195211) (lf 7305631313796454940698) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 864790088797028359) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 846771849111306380) (lf 8412580087702768582708) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13691871426) (lf 1035945569153761366) (lf 13691871426) (lf 13691871426)) (node (lf 2007267) (lf 138002266783818) (lf 2007267) (lf 2007267))) (node (node (lf 83572884127876) (lf 126450951569419) (lf 83572884127876) (lf 83572884127876)) (node (lf 11437512784544503578646) (lf 7527172402059630149686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 186922480205844) (lf 1130514566271811592) (lf 186922480205844) (lf 186922480205844)) (node (lf 1720444884563509310) (lf 828744803935240200) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214764557) (lf 9371846792941266337816) (lf 2214764557) (lf 2214764557)) (node (lf 34638576148527) (lf 8043744288718243676218) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938767) (lf 1130491477466808342) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 5903651739295679725588) (lf 3211559) (lf 3211559))) (node (node (lf 8412526040113556504708) (lf 864785693569187884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 8412634141893413404744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 1130500274499485732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473755) (lf 828753601907441700) (lf 3473755) (lf 3473755)))) (node (node (node (lf 5167751181) (lf 1144014369366392843) (lf 5167751181) (lf 5167751181)) (node (lf 1369129474381430828) (lf 918833287144243252) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121509793849541) (lf 1117012562409242714) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007221) (lf 1130525565012131902) (lf 2007221) (lf 2007221))) (node (node (lf 12282175639) (lf 774702705905336344) (lf 12282175639) (lf 12282175639)) (node (lf 101717107974297) (lf 8412679167994082541622) (lf 101717107974297) (lf 101717107974297)) (node (lf 794711) (lf 1130493675819008012) (lf 794711) (lf 794711)) (node (lf 2105537) (lf 882780300735184904) (lf 2105537) (lf 2105537))) (node (node (lf 999903581619568790) (lf 981868288764755992) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 17114325175) (lf 9150611983537613340730) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 1130525562327777302) (lf 17114587355) (lf 17114587355)) (node (lf 3424565) (lf 8191093040436098662420) (lf 3424565) (lf 3424565))) (node (node (lf 11208532105) (lf 9150503889449974857772) (lf 11208532105) (lf 11208532105)) (node (lf 126457260597442) (lf 8486511190180933402696) (lf 126457260597442) (lf 126457260597442)) (node (lf 66527500755017) (lf 134702523793446) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342697) (lf 999900283486847014) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155653) (lf 3211631) (lf 1071957877793341482) (lf 155653)) (node (lf 11879620745) (lf 9150548925446248644652) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 1026930673317609544) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598295112) (lf 1130511269750145062) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 112161729912964) (lf 102261695397895) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953460909) (lf 8412679166894570913844) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301325) (lf 9150612004428334268512) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147447) (lf 1130512371275055172) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 7379508360984463310872) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 8265123229802647207990) (lf 16711622839) (lf 16711622839)) (node (lf 8120967255) (lf 138001058463756) (lf 8120967255) (lf 8120967255)) (node (lf 3227907) (lf 5534689831825006821388) (lf 3227907) (lf 3227907))) (node (node (lf 6510092321) (lf 1008889886529028120) (lf 6510092321) (lf 6510092321)) (node (lf 175926223028272) (lf 1116994970223198266) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338081) (lf 1130491477735243802) (lf 6510338081) (lf 6510338081)) (node (lf 3408183) (lf 909828289731313684) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3187075) (lf 7453376422963449479230) (lf 1597603)) (node (lf 102815948431523) (lf 1116987273641803820) (lf 102815948431523) (lf 102815948431523)) (node (lf 7047094345) (lf 9150566957436944203852) (lf 7047094345) (lf 7047094345)) (node (lf 61030076833871) (lf 1130512369530224682) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473609) (lf 1026930672914726919) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1026919678201331764) (lf 12282388643) (lf 12282388643)) (node (lf 7449862223) (lf 1144050653250650218) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 1130525565817438282) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462613) (lf 8264961083723387158552) (lf 101715094462613) (lf 101715094462613)) (node (lf 1414164371814563866) (lf 9371981917422762115126) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1794139) (lf 1103469879568367636) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 828747003226963980) (lf 3162383) (lf 3162383))) (node (node (lf 11476983971) (lf 9371756731943835041836) (lf 11476983971) (lf 11476983971)) (node (lf 5570617411) (lf 8265105220901695832128) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 137999044902938) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 828750302432985110) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 83569997447179) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 8043618184630142189620) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829174317131) (lf 9150566962934502342742) (lf 58829174317131) (lf 58829174317131)) (node (lf 140753461969072) (lf 1130517867491098672) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 12013723795) (lf 119853881704459) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 837769593363054646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 745555) (lf 1103478674856214536) (lf 745555) (lf 745555)) (node (lf 2105589) (lf 5534689829625983565832) (lf 2105589) (lf 2105589))) (node (node (lf 6107127827) (lf 8412580072309605793816) (lf 6107127827) (lf 6107127827)) (node (lf 12953559221) (lf 8265042167208377647162) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956382669815962) (lf 1130512368053829652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 891813890684928012) (lf 3391773) (lf 3391773))) (node (node (lf 125905692565667) (lf 8264979109117012951084) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778626117) (lf 1026926275271098432) (lf 6778626117) (lf 6778626117)) (node (lf 134155788370116) (lf 1103492970118201376) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342673) (lf 8191093047033168429088) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10268778629) (lf 1026919677798285323) (lf 10268778629) (lf 10268778629)) (node (lf 7449485359) (lf 7527172400960118521908) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921925) (lf 9372062999808240975958) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 16443179112) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 6641602569237720039448) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 8486403093894271664182) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470487) (lf 134699302060040) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445881521099734106302) (lf 720650714149552136) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 156132798791692) (lf 9150503878454858579992) (lf 156132798791692) (lf 156132798791692)) (node (lf 11732696719620923932718) (lf 8265123232001670463546) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 12913288357932669026382) (lf 1103478675795738646) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3162411) (lf 6493974571253223391252) (lf 3162411) (lf 3162411))) (node (node (lf 10847144907794593103878) (lf 8265042159511796252716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 8265105225299742343240) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 1130511269615927332) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277151) (lf 7231979450987862016036) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 1071957878195994672) (lf 155659)) (node (lf 96768164659336) (lf 9150566939844758159404) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436416071) (lf 9150620998433449492552) (lf 5436416071) (lf 5436416071)) (node (lf 7181459499) (lf 1130517866820010022) (lf 7181459499) (lf 7181459499))) (node (node (lf 139271) (lf 981890277923356683) (lf 139271) (lf 139271)) (node (lf 1466419) (lf 9371909858729212428340) (lf 1466419) (lf 1466419)) (node (lf 990906280989769868) (lf 9371981940512506298464) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986798679) (lf 1130525565414785092) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768341) (lf 8264952076524132401176) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416622745) (lf 9150566945342316298294) (lf 12416622745) (lf 12416622745)) (node (lf 8120885273) (lf 1103490769752735756) (lf 8120885273) (lf 8120885273)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163))) (node (node (lf 15100813465) (lf 9150611964845915668504) (lf 15100813465) (lf 15100813465)) (node (lf 106115557171361) (lf 7896107289032050409536) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025212113) (lf 1103478676064174106) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391803) (lf 7231979442191768993812) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 936856481612562500) (lf 1409359877)) (node (lf 102266125508770) (lf 7379517383576880857140) (lf 102266125508770) (lf 102266125508770)) (node (lf 114912455614661) (lf 1008918473831350348) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291503) (lf 134701583761450) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436219409) (lf 1144024264971190283) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 9371981916323250487348) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553310987325458780586000) (lf 1130484879457419272) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161192) (lf 1130525566220091472) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88520954912905) (lf 9371765728147973521432) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399583387) (lf 7379562422871689527354) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558297154224209946) (lf 1103473178103300116) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 7674539165976971395084) (lf 3293455) (lf 3293455))) (node (node (lf 15235113123) (lf 7527091331768779194412) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 9150548936441364922432) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1103473178908606496) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 7453376400973216923670) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 837764092583575559) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 9150422829054728552500) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979607107) (lf 1008923971389489238) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 138000521297968) (lf 974899) (lf 974899))) (node (node (lf 3556974613) (lf 123152416636939) (lf 3556974613) (lf 3556974613)) (node (lf 34638307680279) (lf 7527136373262611120182) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698602707) (lf 1103486371437723656) (lf 14698602707) (lf 14698602707)) (node (lf 2007229) (lf 828743704423596040) (lf 2007229) (lf 2007229))) (node (node (lf 14698111123) (lf 7527172385566955733016) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 9371846811632964010042) (lf 1564735) (lf 1564735)) (node (lf 123160135155916) (lf 1103503964429336596) (lf 123160135155916) (lf 123160135155916)) (node (lf 3522845) (lf 909804097522712588) (lf 3522845) (lf 3522845))) (node (node (lf 15369347237) (lf 7379562415175108132908) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311491) (lf 9150620994035402981440) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1103503965234642976) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 101165808025632) (lf 3490133) (lf 3490133)))) (node (node (node (lf 109961364447364) (lf 1144013269854748683) (lf 109961364447364) (lf 109961364447364)) (node (lf 4228243495) (lf 8412616116499787612212) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 9150593986731289870426) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 1103489673596534846) (lf 2056371) (lf 2056371))) (node (node (lf 10256777027746147745798) (lf 7379472332187444281368) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651925158) (lf 8043699250522946633782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 1103463281961631756) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105599) (lf 891813890416492552) (lf 2105599) (lf 2105599))) (node (node (lf 1826977) (lf 8412679151501408124952) (lf 1826977) (lf 1826977)) (node (lf 140200686117051) (lf 9150566947541339553850) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862875) (lf 1103486372377247766) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178801) (lf 7305631310497920057364) (lf 3178801) (lf 3178801))) (node (node (lf 12282290339) (lf 9150485875051465343020) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 9150548940839411433544) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 1130517866685792292) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 828755801064947750) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3539315) (lf 104465953521726) (lf 548883)) (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 9372062992111659581512) (lf 4899528713) (lf 4899528713)) (node (lf 876645) (lf 1130534359494672422) (lf 876645) (lf 876645))) (node (node (lf 647179) (lf 1035933474257109003) (lf 647179) (lf 647179)) (node (lf 3557187603) (lf 9150566944242804670516) (lf 3557187603) (lf 3557187603)) (node (lf 5436465223) (lf 9150621013826612281444) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 1103496271203270726) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797335) (lf 9150395792063801491480) (lf 2214797335) (lf 2214797335)) (node (lf 16711688377) (lf 1008906379203444790) (lf 16711688377) (lf 16711688377)) (node (lf 991305) (lf 1130517865075179532) (lf 991305) (lf 991305)) (node (lf 3178761) (lf 7010429357724455305228) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1143997876692402200) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545760) (lf 900825485704495168) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345375905) (lf 1103486372645683226) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522875) (lf 882786897804951572) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 999910174930747466) (lf 2483134469)) (node (lf 26941055131661) (lf 8412535051706494795828) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362699792580) (lf 9150611993433217990732) (lf 114362699792580) (lf 114362699792580)) (node (lf 17047609574) (lf 138001058758704) (lf 17047609574) (lf 17047609574))) (node (node (lf 5570207763) (lf 1117004865827602443) (lf 5570207763) (lf 5570207763)) (node (lf 1387137825643986964) (lf 7084387493895012302902) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396644407632368042000) (lf 1103469878763061256) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136905708437688) (lf 1130534362313244752) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6789122479188201341064) (lf 8412553050711841521688) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227824150620029098) (lf 8265006138411358617658) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 1103478675661520916) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227927) (lf 7305631306099873546252) (lf 3227927) (lf 3227927))) (node (node (lf 29140078338053) (lf 8412535047308448284716) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161600707) (lf 981890278997311552) (lf 14161600707) (lf 14161600707)) (node (lf 1035953273856082082) (lf 1130500274231050272) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 909809595080851478) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 1144008871808172043) (lf 319495) (lf 319495)) (node (lf 846773498580123812) (lf 7896071253637961613364) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99740291233317385788735498) (lf 1026938369899003990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 134703329247300) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516071190675) (lf 125351439925259) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 8486367065097252634678) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569875) (lf 1103490769484300296) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 8191020976244990836744) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214813717) (lf 8412616101106624823320) (lf 2214813717) (lf 2214813717)) (node (lf 35738356211759) (lf 918836585679126586) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701915) (lf 1130534358286712852) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 7010438369321756573716) (lf 3277089) (lf 3277089))) (node (node (lf 125906229502117) (lf 8265006130714777223212) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 7896125307828606435400) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808365607) (lf 1130534359092019232) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359067) (lf 8191237162221244547104) (lf 3359067) (lf 3359067)))) (node (node (node (lf 614411) (lf 1008906378532012043) (lf 614411) (lf 614411)) (node (lf 35737416622125) (lf 8043699249423435006004) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 9371972930014716657754) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056518695862450) (lf 1103496270666399806) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893331) (lf 8264916047727113371672) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 9371864823832450269238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 1130488178260787212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249018081) (lf 7305766411889671651336) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564823) (lf 9371909843336049639448) (lf 1564823) (lf 1564823)) (node (lf 12819325111) (lf 9150593969139103825978) (lf 12819325111) (lf 12819325111)) (node (lf 17114603743) (lf 1130512368188047382) (lf 17114603743) (lf 17114603743)) (node (lf 3309873) (lf 720657311219318804) (lf 3309873) (lf 3309873))) (node (node (lf 126456052375714) (lf 8412634126500250615852) (lf 126456052375714) (lf 126456052375714)) (node (lf 127008023060679) (lf 9150566955237920948296) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 1130496976098770982) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178857) (lf 891813892429758502) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 111063023288394) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 9150611975841031946284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 963882477557563468) (lf 44535120437257) (lf 44535120437257)) (node (lf 827437) (lf 1130507971483648042) (lf 827437) (lf 827437))) (node (node (lf 2214731789) (lf 1144019866924613643) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 1008905279691817012) (lf 12550840499) (lf 12550840499)) (node (lf 6375989323) (lf 9372063007504822370404) (lf 6375989323) (lf 6375989323)) (node (lf 17114783959) (lf 138001997692998) (lf 17114783959) (lf 17114783959))) (node (node (lf 1677893641) (lf 7379517368183718068248) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 9150611981338590085174) (lf 1531963) (lf 1531963)) (node (lf 6510157849) (lf 1130534357749841932) (lf 6510157849) (lf 6510157849)) (node (lf 3293449) (lf 7674512144379207122956) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 8043591158634331406380) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 8412634137495366893632) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005126304) (lf 1130512368456482842) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375425) (lf 7674755343157132083220) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 864774695634010123) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 7084387492795500675124) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362699792520) (lf 1117004865827848268) (lf 114362699792520) (lf 114362699792520)) (node (lf 17248690353) (lf 1130511270421233712) (lf 17248690353) (lf 17248690353))) (node (node (lf 10403094675) (lf 1144031961552699403) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 8043618185729653817398) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 1103473177297993736) (lf 15101206729) (lf 15101206729)) (node (lf 2056379) (lf 138004682096744) (lf 2056379) (lf 2056379))) (node (node (lf 828750302635278472) (lf 7379562404179991855128) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227823600260169882) (lf 9371810782835944980538) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1103486372243030036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 828753600296828940) (lf 3162395) (lf 3162395))) (node (node (lf 11611185315) (lf 7084387488397454164012) (lf 11611185315) (lf 11611185315)) (node (lf 8338874188302428700867) (lf 8486511185782886891584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258149) (lf 1130507970812559392) (lf 7047258149) (lf 7047258149)) (node (lf 3244363) (lf 828753601236353050) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760533807327459983364) (lf 864790088797028363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 846773498580074636) (lf 8486367063997741006900) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14631403723) (lf 9150621006130030886998) (lf 14631403723) (lf 14631403723)) (node (lf 2007251) (lf 134704134553680) (lf 2007251) (lf 2007251))) (node (node (lf 98966248267922) (lf 1117019159478976523) (lf 98966248267922) (lf 98966248267922)) (node (lf 11437512780695877238806) (lf 7896107283534492270646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761367) (lf 1103496267042521096) (lf 1761367) (lf 1761367)) (node (lf 141304358953199) (lf 7010438362724686807048) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1279039888104259596) (lf 7896125281440327368728) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 69823216705591) (lf 8265105217603160948794) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 1103472078725873686) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 828747003763834900) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 9150449846254446313516) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 8486421118188385828936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214755541699262988326) (lf 134702523777060) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490139) (lf 765702103586127908) (lf 3490139) (lf 3490139)))) (node (node (node (lf 81000834017446539126980612) (lf 864793387331960843) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369121227842879504) (lf 9150503893848021368884) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 112713566560397) (lf 1144034160576118874) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 134702925938750) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 9150359763266782461976) (lf 14429659287) (lf 14429659287)) (node (lf 136901614297269) (lf 8486466144289054965814) (lf 136901614297269) (lf 136901614297269)) (node (lf 712777) (lf 1130494775330652172) (lf 712777) (lf 712777)) (node (lf 17248821441) (lf 7674737322161552801800) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 9150566928849641881624) (lf 1318945) (lf 1318945)) (node (lf 1144019871287689398) (lf 9371972912422530613306) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 17114587351) (lf 134700241584150) (lf 17114587351) (lf 17114587351)) (node (lf 3473717) (lf 828753600833699860) (lf 3473717) (lf 3473717))) (node (node (lf 12416589991) (lf 9371864818334892130348) (lf 12416589991) (lf 12416589991)) (node (lf 1035945575462789314) (lf 1008916274808094792) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66527500738633) (lf 138001058676774) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441003) (lf 101166210678822) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 7231979454286396899370) (lf 286725)) (node (lf 12416491657) (lf 9371909854331165917228) (lf 12416491657) (lf 12416491657)) (node (lf 4899528773) (lf 9150611991234194735176) (lf 4899528773) (lf 4899528773)) (node (lf 7449960547) (lf 1103490771497566246) (lf 7449960547) (lf 7449960547))) (node (node (lf 13691617421) (lf 102261695397899) (lf 13691617421) (lf 13691617421)) (node (lf 1450157) (lf 8486466143189543338036) (lf 1450157) (lf 1450157)) (node (lf 121509793800333) (lf 9371972933313251541088) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800679) (lf 1103496271069052996) (lf 8523800679) (lf 8523800679))) (node (node (lf 14429905047) (lf 7527082313574408159256) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297241) (lf 8412697182392592056374) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510272537) (lf 1130507969470382092) (lf 6510272537) (lf 6510272537)) (node (lf 3252619) (lf 5682263784414951669772) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293657) (lf 9150593950447406153752) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028256) (lf 1144016568390074426) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 1130493676758532122) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424567) (lf 936849887495585812) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106663500726404) (lf 3219847) (lf 7674737355146901635140) (lf 106663500726404)) (node (lf 102266125508770) (lf 1144008871808679980) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436416009) (lf 9371927886321861476428) (lf 5436416009) (lf 5436416009)) (node (lf 69826438324303) (lf 1130514568553513002) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435957257) (lf 1026930672914726923) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 9150611980239078457396) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 1103458883646619656) (lf 1712209) (lf 1712209)) (node (lf 9372063017957162926262) (lf 138002266128458) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88520954929289) (lf 8412535036313332006936) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414162721943142426) (lf 1116992771199942710) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 1130491477332590612) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 7010456379322219577356) (lf 3211535) (lf 3211535))) (node (node (lf 12013854883) (lf 6863008545114027376684) (lf 12013854883) (lf 12013854883)) (node (lf 5570650179) (lf 8412679173491640680512) (lf 5570650179) (lf 5570650179)) (node (lf 7181475939) (lf 1130534358689366042) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 720658410730946582) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 1143997876691730443) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 8264979113515059462196) (lf 103915728511147) (lf 103915728511147)) (node (lf 50032947060803) (lf 9371927891819419615318) (lf 50032947060803) (lf 50032947060803)) (node (lf 17181573296) (lf 1103503966308384816) (lf 17181573296) (lf 17181573296))) (node (node (lf 7748434236364146507923) (lf 1117012562409111563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 9150422830154240180278) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107619411) (lf 1130500272620437512) (lf 6107619411) (lf 6107619411)) (node (lf 2105565) (lf 5682263782215928414216) (lf 2105565) (lf 2105565))) (node (node (lf 6107389979) (lf 864774698452910104) (lf 6107389979) (lf 6107389979)) (node (lf 12953559213) (lf 8412616119798322495546) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 1130514567077117972) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 101164465848332) (lf 3440925) (lf 3440925))) (node (node (lf 125906229436579) (lf 8412553061706957799468) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 9150611986836148224064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134155788370084) (lf 1130514567882424352) (lf 134155788370084) (lf 134155788370084)) (node (lf 3375445) (lf 828753601639006240) (lf 3375445) (lf 3375445)))) (node (node (node (lf 110511187370117) (lf 1035926877187244043) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154468903) (lf 7896107282434980642868) (lf 3154468903) (lf 3154468903)) (node (lf 5436448843) (lf 8412724223781565628506) (lf 5436448843) (lf 5436448843)) (node (lf 2023603) (lf 16845832296) (lf 2023603) (lf 2023603))) (node (node (lf 47832447000599) (lf 6715389545532692463640) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 900819988146356278) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 137997836943368) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445881521099733975230) (lf 828753600028393480) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319067) (lf 9371864807339775852568) (lf 1319067) (lf 1319067)) (node (lf 11732696719620923899950) (lf 8412697184591615311930) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 12913288357932668993614) (lf 1130500273559961622) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3195179) (lf 828750302298767380) (lf 3195179) (lf 3195179))) (node (node (lf 10847144912192639614982) (lf 8412616112101741101100) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 8412679177889687191624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 1103490771363348516) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 7674701308757696561188) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 891817192172601406) (lf 286731)) (node (lf 101166211170440) (lf 9371927868729675431980) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874311) (lf 9371981927318366765128) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181262891) (lf 1130525563401519142) (lf 7181262891) (lf 7181262891))) (node (node (lf 385041) (lf 1008911876090232839) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 8265123228703135580212) (lf 3691421747) (lf 3691421747)) (node (lf 990904631520952460) (lf 1117015860944126048) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798647) (lf 134703328591940) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 8412526029114077249560) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 9371927874227233570870) (lf 16711622837) (lf 16711622837)) (node (lf 794697) (lf 1130512367516958732) (lf 794697) (lf 794697)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935))) (node (node (lf 15101075617) (lf 9371972893730832941080) (lf 15101075617) (lf 15101075617)) (node (lf 106115288670369) (lf 8043681241621995257920) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212065) (lf 1130500273828397082) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440955) (lf 7453367392674450538516) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 909835983359918150) (lf 2483101701)) (node (lf 12483649698) (lf 7527091336166825705524) (lf 12483649698) (lf 12483649698)) (node (lf 110514274869385) (lf 9150593979034708475980) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 138000118644778) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 1026932871938015243) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1116991671688314932) (lf 1482805) (lf 1482805)) (node (lf 12396576851988690042896) (lf 1103464381204840456) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140754200477940) (lf 134704133898320) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 101715631349909) (lf 7084387477402337886232) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911276715) (lf 7527136375461634375738) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558295504352788506) (lf 1130494775867523092) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 8191048000041778364428) (lf 3326223) (lf 3326223))) (node (node (lf 8338730055520019054755) (lf 7896026213243641315372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 9371909865326282195008) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1130494776672829472) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 8191246163922941165590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 1008900880973791243) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059277) (lf 9371783757939645825076) (lf 103915460059277) (lf 103915460059277)) (node (lf 99739700883462732043010058) (lf 9150593984532266614870) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 1130534360165761072) (lf 811091) (lf 811091))) (node (node (lf 204821) (lf 1117015860944044043) (lf 204821) (lf 204821)) (node (lf 30239992635415) (lf 8043645207327418089526) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134467) (lf 1130507969201946632) (lf 14430134467) (lf 14430134467)) (node (lf 1810621) (lf 7010429355525432049672) (lf 1810621) (lf 1810621))) (node (node (lf 14698373275) (lf 7896107267041817853976) (lf 14698373275) (lf 14698373275)) (node (lf 35738356244535) (lf 8043699252721969889338) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1130525562193559572) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 5903633724897170210836) (lf 3178785) (lf 3178785))) (node (node (lf 12148056197) (lf 7527136367765052981292) (lf 12148056197) (lf 12148056197)) (node (lf 125907840344261) (lf 1116998268758081600) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616135) (lf 1130525562998865952) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 7674701306558673305632) (lf 3539285) (lf 3539285)))) (node (node (node (lf 106507) (lf 837769590141796359) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 900818888634728500) (lf 7449468967) (lf 7449468967)) (node (lf 5167996941) (lf 9371954915616207143002) (lf 5167996941) (lf 5167996941)) (node (lf 1859795) (lf 1130511271360757822) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044238889312274) (lf 7527046284777389129752) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 9076653869361651925142) (lf 8265060179407863906358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 1130484879725854732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249067233) (lf 936849886690279432) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269911) (lf 8486466127796380549144) (lf 1269911) (lf 1269911)) (node (lf 12953575607) (lf 9371927876426256826426) (lf 12953575607) (lf 12953575607)) (node (lf 15101321435) (lf 1130507970141470742) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 7453205263087864905748) (lf 3211569) (lf 3211569))) (node (node (lf 15503515811) (lf 7896125292435443646508) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 9371909869724328706120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 1130525563267301412) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539297) (lf 828759099599880230) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 936857586492899398) (lf 548899)) (node (lf 32438747504683) (lf 9371954890327439704108) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259986953) (lf 8265105227498765598796) (lf 57729259986953) (lf 57729259986953)) (node (lf 876621) (lf 1130500274902138922) (lf 876621) (lf 876621))) (node (node (lf 647215) (lf 105560230330375) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 9371927873127721943092) (lf 3959873587) (lf 3959873587)) (node (lf 6376005711) (lf 9371981942711529554020) (lf 6376005711) (lf 6376005711)) (node (lf 16712130775) (lf 1130517868967493702) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910025) (lf 9371756720948718764056) (lf 1677910025) (lf 1677910025)) (node (lf 136902151184537) (lf 9150593966940080570422) (lf 136902151184537) (lf 136902151184537)) (node (lf 598041) (lf 1130525561656688652) (lf 598041) (lf 598041)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 9372062965723380514840) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595480224) (lf 9150485886046581620800) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564942032) (lf 1130507970409906202) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244351) (lf 7453376399873705295892) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 774702701744422923) (lf 4630618117) (lf 4630618117)) (node (lf 3288703019) (lf 819754095341912116) (lf 3288703019) (lf 3288703019)) (node (lf 936859236700815496) (lf 9371972922318135263308) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17248936145) (lf 1103486374122078256) (lf 17248936145) (lf 17248936145))) (node (node (lf 1812127763) (lf 1008923970718318603) (lf 1812127763) (lf 1812127763)) (node (lf 169328347742228) (lf 7379535399074901999670) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085556937) (lf 1130491476527284232) (lf 123709085556937) (lf 123709085556937)) (node (lf 140754200461496) (lf 134705073422430) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 720660063086346376) (lf 837753100688637976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224227824150620029082) (lf 8412580091001303466042) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 1130500273425743892) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 828752500785184780) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 819749697295401004) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 9150566950839874437184) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 134702523744288) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 828750302701420570) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 819754091852234763) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 8043645206227906461748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410282221763) (lf 9150611998930776129622) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023669) (lf 134703463465030) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190661) (lf 1117018059967332363) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437260579116744491030) (lf 864791191127326774) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 679957) (lf 1130512367248523272) (lf 679957) (lf 679957)) (node (lf 1720444884563640414) (lf 666607518621007880) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214813709) (lf 900803495471939608) (lf 2214813709) (lf 2214813709)) (node (lf 69823350956087) (lf 9150503897146556252218) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 1130488178931875862) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 7305586274501646270484) (lf 3227941) (lf 3227941))) (node (node (lf 125905692565637) (lf 8412580083304722071596) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878649893058) (lf 8043699260418551283784) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 61029808136231) (lf 1130494776941264932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 891800694129475616) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155085) (lf 1026920777309929483) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 8265060178308352278580) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510062301387) (lf 9150621008329054142554) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040053) (lf 1130517868430622782) (lf 2040053) (lf 2040053))) (node (node (lf 100615582834835) (lf 8412490000317058220056) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 8043744286519220420662) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 1103469879031496716) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249018049) (lf 7305793433487435923464) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826967) (lf 8265123213309972791320) (lf 1826967) (lf 1826967)) (node (lf 140200551866551) (lf 9371954898024021098554) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612375) (lf 1130514567211335702) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375413) (lf 6493992585651732906004) (lf 3375413) (lf 3375413))) (node (node (lf 11879637157) (lf 8486421102795223040044) (lf 11879637157) (lf 11879637157)) (node (lf 127008023044291) (lf 9371927884122838220872) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 1103478676869480486) (lf 66527500755045) (lf 66527500755045)) (node (lf 3228009) (lf 909828290939273254) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 130854232637544) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 9371972904725949218860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028805) (lf 9150548943038434689100) (lf 7047028805) (lf 7047028805)) (node (lf 630829) (lf 1103489672254357546) (lf 630829) (lf 630829))) (node (node (lf 3288473613) (lf 918844280247222279) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 9150593965840568942644) (lf 12148170915) (lf 12148170915)) (node (lf 7449731147) (lf 1117019159479009382) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 1103512763877933126) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214797321) (lf 7527091320773662916632) (lf 2214797321) (lf 2214797321)) (node (lf 34638576050203) (lf 9371972910223507357750) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967193) (lf 1103464382010146836) (lf 8120967193) (lf 8120967193)) (node (lf 3326217) (lf 8191020978444014092300) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 8264952087519248678956) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 918839884214009920) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564843680) (lf 1130514567479771162) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408193) (lf 909808495569223700) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 1008889885857349643) (lf 10000343173) (lf 10000343173)) (node (lf 3288703013) (lf 7379535397975390371892) (lf 3288703013) (lf 3288703013)) (node (lf 114362699776136) (lf 1144026463994724428) (lf 114362699776136) (lf 114362699776136)) (node (lf 17181819088) (lf 1130512369932877872) (lf 17181819088) (lf 17181819088))) (node (node (lf 12013707411) (lf 1008926169741606923) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 8264979114614571089974) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 1130494775062216712) (lf 123159329734856) (lf 123159329734856)) (node (lf 2105595) (lf 5460866824533992112136) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635262088) (lf 7896071238244798824472) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953559227) (lf 7527172404258653405242) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029675162) (lf 1130507970007253012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 765688909446594572) (lf 3195163) (lf 3195163))) (node (node (lf 12148056227) (lf 7379535393577343860780) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 1008911876761583680) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1103489671583268896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 891813891624452122) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205138888510980100) (lf 900818886352863243) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 864790091615698996) (lf 3288719403) (lf 3288719403)) (node (lf 119860459299010) (lf 9371981935014948159574) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007219) (lf 138002669437008) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 1144040757645852683) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503480342) (lf 8043681236124437119030) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6376054855) (lf 1130517864806744072) (lf 6376054855) (lf 6376054855)) (node (lf 140204310388959) (lf 675614717875765256) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 156132798840852) (lf 8412634115505134338072) (lf 156132798840852) (lf 156132798840852)) (node (lf 69823216705583) (lf 8412679170193105797178) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 1130493676490096662) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260711) (lf 7010456383720266088468) (lf 3260711) (lf 3260711))) (node (node (lf 56628540137507) (lf 9371810775139363586092) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026932878448541828) (lf 918844282260521032) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526599) (lf 138001058660388) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539291) (lf 7674638258362913259556) (lf 3539291) (lf 3539291)))) (node (node (node (lf 112711552835717) (lf 918836583665713163) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 9371864822732938641460) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121509793849485) (lf 9372063002007264231514) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523817079) (lf 138001460822078) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782161559) (lf 9371720692151699734552) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526455) (lf 963870382929657910) (lf 12953526455) (lf 12953526455)) (node (lf 991319) (lf 1130496974353940492) (lf 991319) (lf 991319)) (node (lf 3162371) (lf 891787499989942280) (lf 3162371) (lf 3162371))) (node (node (lf 4362346521) (lf 9371927857734559154200) (lf 4362346521) (lf 4362346521)) (node (lf 1581121) (lf 1035930175990972474) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479638) (lf 137998776467478) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3506485) (lf 828759098391920660) (lf 3506485) (lf 3506485))) (node (node (lf 11879637129) (lf 8265105209906579554348) (lf 11879637129) (lf 11879637129)) (node (lf 126458200129735) (lf 9150593976835685220424) (lf 126458200129735) (lf 126458200129735)) (node (lf 1621361843598311524) (lf 1103486373450989606) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3457387) (lf 1071957877524906022) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p38852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c043b68280a3630ac485f8322a35f20b43c551ad8ba2175c74e51ab82e236228d4c6bb211e117468784791d2d469e05480a5196d469635e86b906260c0c1be51a3a1d61ab28d0c4e11885467e1198cfaa0ff00fc83f50eda1da1ab28cec0a922d5466e70585d71d25466635d8d891b3e175c8478d9ca32f38242e78e10a32b02a40b68daea3271c9404c47138e2620ac36d475b80e601540cd9179043e1d6c8c8c8270ecd463e01e843100d9455e8ab875ca31b01548bc47218e4a2094390518b807a02028c4c49f09463a4a387c7b901321c3c39751878e520262383c0990e4a1ca438087070e2a1ecc8a9d15300bd461604c83e90e52460e40b87b2a3031d843f387b6a2ff1c3413e517d80aa015c704517b832a08ba8bcc19b03c945de35d911aa2eb1b0c35f86bd0d7219b433082f107360df28b9c3a309d20fba8b8c5d707d145be35d849f094639048478e3ea2db18441d1852708a945ae04c87250e021db413e476580e608d404f8764a2d3423c74c51678e6a03aa8b2c0b702e2362a8b1cd9d211e367a8b0c05b000a03aa8afc6111cb545768ac8098a2ab455404c515b902e1cd28acc73522af205c39451558e5641ec075470d8e1a1dd28a9c00907d11d9613286bb04f244343b6800b00a6015c3808d631aea1d94847821f0c2235da8a8c07100e6362a8a7cddf046638628a6c8250e6134ae0aa8081008a34aa8a5c053005e028c089914580b6442e04c910b0e29447e35f86409bcb379465d840b1bd1442635e9146a2031b0c35e91092202447c8a2914984aa451e0d2822ea28b447c89e8e6aa2870664039848308f23a44754803b074200628a0c5cd07dd44f635e86b907160b96172837ca23f38548a08e4f2286442489e82491c62099c03980550d7a1ae40bc8ebb220a026439487070eba443c165911ea2874504727816b1baa1af435c80a319d605d48a1911fa23e0df28a1c66d0cc208241785141a20237cc70a8197221208c40b88da700e2450c8a080a902d637528a1d10502f23aea8a0c26100aa1af435c8099221a1ca41bf870706fa1d7416581e2a20344f488482310d7a1ae412682511c62393c039825f02f205d40b58ebb1b02375488280530152026439487070eba440470a910d221e0dfc165837ca20344f4884824d1c6201cc1288e4f04be05e475d910502ea3604029816b1baa02a404c87250e021db411882790d7a1ae41bf910106f944968928758a22344348829110a27f20943ac513d9a3a05ac6ea817102ae369a89dc6c30d7a44e612c913784ba44d60cf822ea26720943d751318e021c5402d512f808e0202896c1e322571cdc403875ea25303ac02d91278e6244964128714a24710c4277512185160e6a88fc38b1cd5447635e822aa23711e422e51198e1a1d82884c17102d6442288bd08f09f144563b0911381321c34396511182da3aea887c19b03c5443613c80990eda442e4128724a213369c6ea8d5582aa055c6aa8d1d220f011404051058d76128424e91039d42423c754503f8cfe40fa880c2e51cd543fe35c8634a1fb18d432050fb8dda18cc37250bfa17e1e2a87cc693216d43de14590cb8df6191a3ead0cb0e261e2c3ea90f58646194c29550f381fe0bc2878c14702bd43be33f86daa1db0acc875c81b0ef320a43bc50e58cf64392874c2730709439e38087bf095d439614d82c2a1c71bcc870c69921591ac633b86f30d61437e41587130eee0aca86ec6770de61aba86dc653056543660d18026a1af1c4c3ce50d58cee0c4435950d3898a14aa868c68b0db5433e0c38386a19b1c4c865c79d070d43261c382db218f1e743c1c82d0f05431633b83190d65430e33b829d06220b0a3bdc185070d1c463bd83870e221e82860c82b217f20b43bb50bd851e0aca85dc06b087942e607382daa16f1bdc33b83150d65204e40986548f97207c3e550b58faa20b43a150b38d721a4c37250b18fba1fb43c950af905a1f52856c6770d5d42ae388878705b542a635e833706720aa411450a78e8e429640f877aa147008401185b4a14306b4114509f8cc6196c37a86aea13b19e42e2509b8d160d5c16c50998036008c1ec5097a11242560cf8228a1270db419b42b9857202fc06c509187661162847c3b308c1423633d8309068a0b0235bc6f50d6d420e8418f0108263bf2845c27d0eb220943b6433b8d7a0d0c19d50898d7a0cea843c6b90de242161a386d0a10710942068efea1030fec35083f8a0ff04b4036507d8f6a41ee4038736a0f30d0414e82c0834706840d1867489e31a841fd84f0a0ef1abc34a8697080141d62a5848ca0e7198c33784f2a0e31bdc35b46b58d2a1ad2837c493096141b62aa858aa0d705b482c47e1892e12c42b387bf104a1f82834c12120cf02ec06d50658a961242831c9dd06862cea830c6770d6d417e33b86930d65417635c86bd170d416e41287be838703540e18026a0ab1984279905489ef13dc33284f08b2716542c986d0a0b3336c2938ce2a0af19ec0e885caa0ab1af45b0505389e613c43509050a0930eb48245051885a413e1d583faa09b10c41fd504b886601b2824c47508b1076621883f8838f07640e38026844f069411350478cd61974822c54b0da1410e224852ea08317a481c503f8d5a1b6440c903d905a20aa81dc297069e0c8281cc1a503e940de282850915c1) (ReplayFast.packedGroup 6 0x198435e816f23c60bbc562828b23de2ce28f1c16f20ba19b433086bd03fa0bd456291e305162ce28f1c231223a0d5c70e8e0104ce47b213ac21720ba196433686690cc21af48f191e502de47cc13a8e3923fe2ce41ab8ac505ea0be40fc8a4b1bb6171c0db8b78a3ff1b0c35f91f684eb1af436186bf04ea47dc59c4275a3e605bc82e866d0cc21ae435f86bd04ea0d5c56282f503e243f213ac27704ea08c488e816f0d7a221c4428d6f1c3a47fc1198e011bc2066c10391eb0446333c69f876923d2043c40b871900b547ce0b7905d0d8619b433086bf0d7a0e4c1778b39158a47be1ab8e52a3cb364c6c7821723c6365c13186bd042e221c442905d046208ac6c5823323e6361c65981f9014a36240cd82230ed21d9c40b88270eba1dbc88783570501478e11886bd223a05c46c58d93234a05ac0ba91f3126e36144bdcd57022632ca10bd1e302e2085c6c942998d12155c36d4217a3c608c488e91ef05321e2c41687770d761ae48d2816b02ea05c40bc8d851aae362c8a88da3042e47cc6598113132a24a44bd82f90abe244c8a59200a3c747bc8f18d9702de35bc118911d1c3a085c8f58d3f01624792900c291056147be8f1823123de05c488e8e1d042e47b28ffc1f903fa37841198e38a3db05c4118911d1c3a01cc0b78d6f1ca647b411982391c720824667817302ce39ec6de914b093a128424b91a91ce547e6739849f1d0147b672982310d7a37841018e3923da341c11a8e1d23eb067c11651ef852e0b2c8f182990f1620b43bb82310d721af46cb911d06fa362c0ba816b1aae36146c991a506120e2c8f98d8f196608cc08982b11225478e11886b90d7a47d48f1835d069e2f4490386b9069a08c433686bd24024234558822b0cb219a435c92051bb1478e8fa82990f1620b43bb82310d7a47fc8f7835323c608ac70c51efa3ea0d348f7816f2411478e32c866923c60bfc17c8a5f056206c42e3920ca3c719643348ad723c60ac40d891f8a3ff47d41a6866d0cc247fa14cc66d0cc20a641a691f5064e0a5c8ffc291241205bc8f78353241e47fc0fc91e305ea2b5a907c66d0cc2483c8f1908d05de28da907c6c30cb219b452f8ad705f20b02904c2310d7a481e1158d8aa3eb085c8fa9209240e0d4c9078d9323e607e41018cb31b12363c02880a5221e1c063808758a41f361c6c986590cd2171c9068ad7163606dc8f1520d85fe0be452f81b71789481e1a686590cd21ae459491ef241a361c90782f9240d483e36186590cda19a435c82c1240d48366c986b904060bfc6c78bd10702482e0b48d84a41347d41a686c30d721afc1ae834f17a248246c981f9040636241cb82d102d2355a904c6590cda19a435c8d87211a481e5589205836e171c64d51f5869a1b0c35c86bf23ea0d741a78bd102ce480e1458396a4031b0c35f91fd0d861afc10191f6a3eb05bc1a686c30cda198435f91ef06a647d48ff81f904060bd48fb8ad6a3ff05bc361866d0cc21afc8ff51f582de1b0c33686610d7e47d48ffc2ef15ae47f61458392a3eb47d456b831506262c9c8fdc519125147e60db85c7163547de0b38396a3eb196433482ff0b8e18745e251ef8cb219b433486610d722ca417782f503f2171c30e8c9a85330c8c1928299052e085c8f2d1e523de05c46598d9323e708241038d8f0466361a8f8c0ab013147be1188ccf23de462c68351ef847208d46f082051c7147968f28d9723de059c6de51ef82de35bc051811323d20144118805b0e2a20943ac910f1c0247b46838239046a37840fb8e38a3db1aec35e8153003602028f5c6bb0d7a479a8f4c6bb0d7a00b469f91e7817a054a8f2c05100e605c40ba817902d6355c6d18d850146044c07587310e6e209440387150e560264250849d092e47246cf51e385fe0c2451b51e1852e0d7419151df89060212415c82d105643ba8eec29106461e2c41688190d5947366c586111b3d416682c8cb2a31f463c13986c30d721afc35e91dd239a0df28eed18f23a619b4330817505e1476e33486610d7247662f88634a3af097c1308df4a3ab45f46fa8e2503d2174c71751d384e6447c36186bf239647360b5839aa3971ae435e837d03e243fa8c7d11d04e61ae435f86bd231e447c0b5817502e205e431a91510c8e129c8e5820103e217a48d3837d06fe0a0c3b888170e32474c6b18cb11ab635ec12f8051239a45aa8e9d1a700a6473c6d88dcf1b86097c250916aa39f014c8e8825f22d6473474c8ce3239e3ae28e8c053198638bc71291cf8226105c03151cd8942127466b91c91d25472e35d86690cc235846fa8daf1c1e17c4029825f0152423c8b5849d1c1546ee250849d2375348e8e58d2319de055467a4d2382b6055c69151cb9a4e36140ac8cf8a31f46948c751c1815233e28c7d1cd238205ac0ee911d0cd2198435c91cb013e02b4054863519f2372c8c785f0a39b47040b5911d234e472e13081dd00aa19a433086b902f218d40b885f122a20f8c8e5916b238a127471551cb84c2015435c86350b9a422c8bc51c184e6447a8d8c2912361467e8e0919f19fd472635d908f235235d401591c78226016a8e2c6bb1c4e423c71251c3902e1d728e0c23d046a37628dfc8170e3146ae03891aaa37b1aec24f84a32377382c8478e08a373014c04c915901e546de05b91aaa36b02648d9c7250e03)) (q (ReplayFast.packedGroup 6 0x14435c86350bd217346ba8d7f082e454a8f3c58709652be60b3817302e205bc028922d15f2356c6b78d7b014609b491791e72466026439488170eba45ee35e910f03c645ec6b151e782de05c457c8d6f04da059c6ad80a3245a19b433081dd05ea014436186bf072e359c1c0887324712be60b3805915f2479c05191a71b69479e916816702de1aec35e924704da44a4904811323ce349a926c6bd221e078c924d17b1b6144a602891610fce1d840f18013000e44a257cd22d02ce05cc02886bd248e09b49248af91b9e044c8b087e70ec2443c0f1924ba2f638aa8b0c0510e3a1ce48b05249a48e09b4916816700a2028c04d8cf923d6486c6938db1021e02c4887912b01d52be6923826d245a014435c8af9100e1cac3af81e303d2003c2e680990c6a4906252910495f3491c916816f02e219b433081dd05ea050410b81672492490457c82872495455e8ab81e8a4971ae435e8ac9223a26ec10d8db095f348b40b781710cda19840ee82f502ce05cc36086690d721afc36a855d0aaa375431a863b1ba617c46e5859d08522be41fa8ae0a493491c916816f02e219b433081dd05ea1aec922828b159d491e916817102ce014435d86bd23d236f40518113246b016c38a88250e6248d2922c6bb0d721af458783531579490e6e3908f1b85490639b923aa47f02641b3872b100e1e6291ecdb1242636aa91dc0510d761af4089923581d602bc0a9522da45a059c0b8816f00a21b0c35c86bf0d7a356c6b780a304da48d41cb9227070248e443e835d113948e60b781671ab605c46b7838102e635ec91791b4a46f35e431d8d80a26344c4392523582de05cc6bd922f02e235bc13681671ab6028c028923301321c94412871523d63484016811900b548ce039806f1ac648c690d8cf0a45f1aec24e84a11aee423c6ba522d82ce05c402886bb0d7a0b448f48dbd0146044c02d8715104a1c94398922904ce3874915c22f0042054a914c17102ce36f408980a302e639ec02886bb23d634fc05880ed09d239c48478e7300ea127404c52279c720b446b3476b8e5a08743f3876aa44b05d417652238d7a376c89a8e16a44348846d35213833e484a910c31f1c61487e2308e408f5b205c3d6521d8e5e0fb43dcc79b0f71486e35e824904551c863908098a0b70264259905b0e49486605181671b5d485e70b831f1c710b9635c86bd05c948560ab92051a09484e35e82450459482608792088e4746fc3915211816e03aa907c353070948362418eac8f1b20a43c6520ba2b61d4a904c1191ab54816128912ea3ff20743d051f38ed600643f3870aa3df006c0a9519da33a356c08f8cb0a33b045c08a8cb682431b0c35f812502420e52866c6b90d7a0e2c1be4a4b8cfe1ab23ebc8290fad1e2e866878a903b207c40e497b8e5a026247dcd9702de35ba3e4c8290f911d6e08682b284eb0a4415942178d761af410b827512f6292c0b788fb1c7235bc02981671b7a02a40b98e7b0eb638741179109004a380423082611ce601d424e916a8eb702a435c807304be467474086350b9a45ac3ad84a11c0217a4738519d894a46728f6c4611ce5467612f8073233947960fc8e52a1af08bc70e48fb82de1b0c35f88fb21ae47dc8f150d78d8619b433082f505de44240fc82ff04aa435a47dc6c30cda19841bf90d7211a0bd4177910911f542361bf86bd211a479482e51e38d7a47b286bc6b90d7a2724513835313b5292e4bd8d9704ea085c36186bf21ae36245258393072e0bfc8f150d79b2e1b0c35c86bf0d7a442486b91ef1392289c1a989db05fe0e4a8f7c6c323dd435e6cb86c321ae47be12a81f91b2547b68468b38a1af1ae435e90d71391478e35d86b902d205b40c78d571b460b445948b0b0aaa2c52845c0550d7a443c0f1917b1b15292e4bd908b1496482a845cd891b2e19b433086bd1aae0bd4168908d1589292e6c4805504ea363c4bd8d9704c6085c35d866d0cc21ae435e838101522ce444c8bb517a2423488682f50abe05dc6d1497b84ea085c35c86bd223e05c46c7897b1b1201541308a4b06fa43fc165816b0b9a36140f480a92115292e13a821702e2363c4bd911f06fe292a8e9c75d03c5292e6c4826100aa1aec0b581791b0a476c6d180a9211e367c03a849d221925ee8c786c32212474c47dc1f904a909d610b827502e2085c13a86b90d7a23ec1be838b1b2523ee145821704ea05ac6c2866d0cc205d46ab897b05e246941048cb302260a1c47d497b82f2368c0ba8d5702d636140fb81ff239644246c38cb32202362c8a884a504d6452a13ac28712f6365c13a86b9144e0d4c14589da92f709d433686610d7205bc4bd81fd05ea292c846828521af289c1ae89b6a11b1ae4846834f06ba2f42846c6b916520d4c56b4a4b8cd219644bd82030b8e05bc336866103fa0bd46f08e7f211a292c2de8b1a949709d4139829714960c8a846c28b050e276a525c38521ae1e2a4bdc16f04ea19b433086b905de25ec1428a27149626da4bdc66d0cc20bbc13a86b912f62b5c5e88a4b86ba394a4bdc66d0cc20bbc13a86b91ca60d4c1a78b2884eb1af414389c8842f292c0b88a4b04ea085c6c9816b1b0a1af48d2820902ea25ec49b4a4b84ea085c82e86590cda19a435e91e31b2e364c1018d870b8e2de40db8a4b211a0be459c91e586ae2b128f1d05d0cda) (q (ReplayFast.packedGroup 6 0x11f49138e7304c2124c8858062a46b03a46cb80b702fa03940bd81130146014436086bb0d721afc02e8715104a1cc407684dd0b4215fa904d21901d2365c05b80710226028c02886bb245a017438a88250dfe00641ce8461241239ca916c029005600c468391e91cdd48260748d9700e2028c028805d0e2a209437f80190742482473750d78d7a06540cd90d6a433109c73b9219084239ba90cc0e91b2e48260aa81571a7e341c02291e98906020a8ebc3ab07f1473e051916780a2018a702c4dd0b0215fa4e6c37f0d7a1ae445b82cb06fa38041a7835701d236240be86c10d721afc35e815502ae06146978cfd16ee011404185a1090612dc7028421169922de08980a301ca03a402882191b1201c490887310e6e209440387150e5622dc04c89cd1bae4586017805a939b028c028805b005200ac67e9205010237e412691d6916f1aec33686690cc21ae48de91bb1c2a383c31a817905ea3804922908d0896382c84785f08433044c05180e915f208646c789cd1b0e484c45b8d8a939b044c05180e900a21ae40cb912922c209bc3f38da70ec2459a10ccaf90432044c051805124221cc44128715139a3404015805a95f3044c051826122512736028811324221cdc403875f0e62209438a80a30d722734894805b04de001c0178af922cf079c898c5cd0c692be671892131be5273608980a3116f099c894435f8c6a393a10cc051022608649088731104a1c5439b88070ebe044c05180510d7244a402d826104ce09bc003802f2446079c90d85cd0c6a38c210cc113014603a4894826104ce363c90d8d8a81d31aec35e817315f203a490c8e0e81d348b40b3817302e205bc36186bb0d721afc884821906be03a424e84a5092e128488291c50c6a17a474e8dc31ce23a5c749863b08ba46a48bb8475072e096471f84b91d0a0e0411a842313990d7e36086bb0cc21afc335807300de01d46d88cff1c4e4714847917709d213e42ce8e290b0e22da074c219221203a4916816702e605c40b78051239e38746d880a302260d7c04c87292262205c002916686bf44246d886c10cc21ae435f86bd0cd609c41318e311c2e18d431d85e90b3a38a427c8e250b0e13a4628835f16b944c69168167221236c408980a32261473e916816702de473c90481132475473e8e780e9245a05c40289235000a47a4075826922b948d68e780e9245a014435d86bd2469473e0b380590146469c04d91cf1b6949860289144a4ab09a412f8e38a2630144898523ba3d6349a8e7c141042e059c05180a71b9633e48bb91cf1b8d086688480e9245a059c0b9817100a239ec6e78e2b014601cc134821901321ca440b8735247508660b986bb0d7a497c92a8ea481d348b457c816702e605c402886bb059608647078e7b1b9e442405181131c56398c039826903f237bc01781992296016c38a88250f5e1bfc92f8ea5211e118474c8025073a0eb40fa80191d1a1734074840b07d5497e35c849b093e3a6475d92598bd218d2923cebb24571844752421995f21aec35e8219243348649158df4a453098c886521995f248a48dd922d02ce36bc08981711c024864028807304d24512914c02d23d634ba8e3c0510062108c02e51bb8d7646ea10cc6bb0d721af410c849d094a128488286350bd249547494219a45a059c0b88051248e1ebc4128715043200bc91491c71b7948a610c802f248e1ebc4128715221248b40b38051245236c48e3c0a3238d495e1388e30a453491c3d988170e52059c028805900e609a493080990146469c0fe8db4a39f184431d8dd48433491c3d988170e52059c0b88051043207e492b8de11b5601cc134925e8433491c3d988170e5244240b381711c32086403992611bc108660b8922d2212386492387b5100e1cdc3d988170e521ebc41287150596050410b816702e605bc02c86bf033a07d40fb92591cb601d430892510bd2191c25392611b7a48a471c80a30432473a930c05104d236e492fc0a30131497688486bf0c8217a47128e3f1b8639c413480a524b70e0414052598d761af492ac4610046054a923c2cb245a014435d924724aa37940ce81f903ea396c2e6908f08c2399c72c839d082e0fa26f2c05100b21aec6f5908f08c237a41ce83ad09d237941f35257a21238640fc8dd8a4ab48b402881710596491c8a091090d76495c71391c508c213a4717839d24a9450635d8e73211e11847388025073a13a48a081f4a4af01cc923922d02ce014435d82692296371c84784611ba6370c1ce84e924ab105c1f3525389d22d8a923d109245a050410b816702e201d492386111c3a36c41388e1903f2493e8a58dd8a48f0b2c9168051248e493c2e6917324a217a46f481f91cb149466f981f91cd5493e35c81f50c6a06746f9524780ea4424916816702e21ae4927863500ea442402885cd22e617a47388dc3248e3892927ce811baa38c4923c269229548b657c8141042e059c0b9817102de01446b08d5b1ade35ec88480a3245e358c039826901321c943948825102e1c543d9922d0596491c6bb861122a63602923c0510d76423c2308d75004a0e741d681f51ae61734919c40b07d148b60b781731af648bc0b88d6f15f235848848d6304d2059c6ad80a300a201cc04c872b100e1e6439488170f661c94412871522a6360436a8367070235ac0fe8d66a2a7) (ReplayFast.packedGroup 6 0x39402886bb04de129443d9227074e07943b087e70e5a1edc04c91a5013639cc683852724362ed43088e1c90f709bc02880a523691d960748d9700e2435c02886bd071e489c052826107523a04252910d046208ac70e87650466341c8978de08753098435c86350b9a1c040f2438b84320b3c15e80e902d6361488b838b04c2099c6da8db1051244721c5c0510d721af46dc838b1b6a02941d48dd50c6a17341408771102e1d740f291792491113e1178db08753188488f42cf843203a443d82d5059e365c0b58d8485ab05b40bc8dbc859f039410c887b1bae0dfc15e86bd222e2cf4167826104ce45d491342cfa1ae02dc03880510d761ae41678e77014e125c04c87250e4e1ca44128827102e1c5438187bb0eba07942e686351d02175c738908f1ce6149c16a839d00120e0e1fd840300bd0b560288019089e00a401584630106341a167cb3d05aa0b3c86b80b700a20ea40f287610fce1edc8d28e73093a0e0a8d2c6bb211e1184738839d09d212841f743a98d72173431a8e81074f174473f438380e20144396870b01320294916838300321e7c1d383a9102320a44088654967b435c02891a503c61d843f38b3ca34b1af48cec26104ce38e48bace1d22c30a1c1155117857a086435c86bd02d60df41658acf04c2099c6da8db122170a1c88e4acf80a2039402c8ace9baf39ec0b58dce90f70af410c80e501d219b4330834d05a20bd4922908d10f622dc5988dd6a19b1aec86681e90ec21f9c39680990896189c7528ebb211e476a866c6b92199375e168826d00a21ae435e81471592375c3f3876103d243362e686230c6a3aea6ebc051167b1ce408b921096630b4413680e500a201640b68acfa33a2b3c9084af984620872567c737100e1d7c92648b79b4605b46c2487ba11a0b44922826d01ca198435e866b0a9e2b3c43d8353116d21ee07480510d7221ec59884e90ab6367457c80990e52205c3ae908a96631ae443d854f01ca03a402886bb0cc219ac58184f9211e367c24e8af9013246e43948013102e474a57cc6bb211e03a4052809b014e363c67a8da12436473431d8da6959f49140a389cd8a9e039433086b90d7a19ac56488b78aba13cc55d42bd8432039407486bb0cda198435c86bd0cd636246d7816b02da0bd47008e0f057a1dcc2938e0b211e118470484f9004a13a41178df5063e2aec1ab8b628ee71aec35c86bd248a0d3c1ab8b6e857b08646d7816d1c1e46ec072816b1c0219b433082f501d2362403880510d761af415e8df5045e08ac012823108c2382c2938753051237e405292288ea71aec35c86bd159e2ee41ae8b32857b08646d7816d1c1e03940b58e0101d2362435d86610d721af4335831f057a2cf459985270aba382c88b8b30857b08646d7816b1c0209a40b68e0f23760af46fc8731871e37f215ec0e91b1201c402880a5221a08c411a823319fa44bc6eb4219916e0af410c87530e620b2c8668dfc8e631d4c45b82bd043205e470791bb235603a46c481130146014490887310e6e055c412880719fa1d3c395921b031202646fa858704d6383431d8e148ea70af40bc88b70432383c8db8113014605f4072805122ea38443a8842b00c51d4638a8719104a205c398875301da27340c4421982f2044c05180510ea2442c10c87530eaa205c40387190e6a1d743b9805b0226014400280ed09ba044c051805100c6100c57c92231c92099c8bc84e90b9a0ffc71f4af98146458210cc75102f2044c05180510312086439888250e2a1db402d8029005600c48b08e490b0e2be28b0c26105012be66808e3d23d2391210cc0a30226062488586bf0d7a1ae410c82cb06fa1b0c0be8751073605e4074805122c201c405b815715f203b43b88775139a205c3f38e491a2e37bc38c872d04c2011c041805b00c6026401884a9241a3a328b0c5851b45442e35f86bd0d720864165837d0d8605f43a8839b0226028c074805105a61c5438c8825102e1cc43a9877103122be46c7826104f208c4119920695f305e405b815502ae03b44e68e491a2e353c13082790462441a4e6c6bb0d7215442ab91a512fd1d4610c82cb02f2044c05180e900a243346c98e63016e1d446ef82d30e2a209439884e101d91d4607492151b250b4e0289160857b044c05180e900a20af41698af90ea2365c71c92110e62055c41292191a0e1c5402e9205005e37823a8c2bd05a6044c051826d22510b4e15e80e9116e044c05180511b123804908910b0e6a33f40aa88171a5e1e5c88392631bea09a4166c31f06c50af60be80e501d205ec2a788b70226028c02889cd1b12380403880b705a60b348858cfd02aa34bc883823124c637d4134831f057a48146eb802f033208743b48767102e209c38c87350ea20174076850303110af60748d891c0237d418f8269046234bc6fe807100a21b0c35f86bd1bf20e5c12a82bd147a0acc3c087a7106a1af435c8b3d221a46f436b52638462014490d824d1bf2375c131802f04f2016c904d1bf0ee1442e07481571b11273607482d11b2e01c486b80a301ca014490c92091cee48d4014802b005e00c46838de11cde02040419205046211f49138e7304c2124c88648b78226028c07280e900a21ae435e837f116e0b2c1be89cd05a2365c038921921ae482473b9235005200ac01780311a0e37847378083240a)))) (q (q (ReplayFast.packedGroup 6 0xb2c88b86d5222a21ec6e385270ee5445e35e8e1d1c7208ac118827ca22b1b5443d838122221dca43dc071094a1aec35c8bb910f644462938e40a19b1afc36180b302ea05a41cb84a501d21ae46c48d971b0a363c36a8381113a21ea1b1c0b302ea05a459e84a501d201cc1b18d891b2e36146c7838110f52cf6252862501d2014435d8b3d042e362486691511b16473404c8611211e118439491991b3a0e741d688171b361ecc91950cd81d2014435e822f243600940ca8cf500de00ac04c85610e4a17342eb88251b3a0e0e38a8382967b129431280b302d205d402886bd00e2026439287290e56209440b88070e2a1ecc3ae87e506c6273459e8daf1b7a371c6d8923d0daa149c11782d30ad20084926810b09ba0b2c0844b3d894a1894028807101321ca440b87b306c6273439588070fca02cc0ba90cd0daa2cf42938e272436055c68850cd9c3a486c0ab8d06967b16142b24b318bda0ffa567c6bb0d72387471386d50a4e31e24e6c0510d761af42208461004a0e741d6822f1c4237d456791c486c71294312805100e2026439488170eba1ecc39388270f761d9c059816902ea1aec1b1908f08c20e744e683ad22ee2cc48458b3d02ae343a845c15719f92cf602885d722f12cc60288daf1b863704567c5d72465273635d80b302ea05a4252805100e2026439388270ece1eec1b18461073a423c39488170f6627346d78dcb1b8610448b849cd857a02cc0b486bf0d82167435d8175094a014403880990e4e209c3b387bb0e56201c3cc836308ba118c8478725104a1efc35c86bd139a1b5418f8365030a2dda4e6ce771ce2161c20884ac86c701c425289cd1c02435c73985270c220d8a4e6c6b90d7a1b5418f860b170d0e2e35d86bd071636f23b2c61116d51896059816902ea0af407486bb0d7a028c052809b014e36146de8dcf1baa36d467c8dcb243645dc6d8838b9b8e0c7c308852716d502ce15e821901d2014435e8d571ac235ec038838b245e02cc6b1822f004a18946c0826f0eca1584052809b2462359a3b2c6610cd617342eb8d7509e61002312c21901d2355c15e8d7b0d7a02cc6b18d61045648bc1c5807100a21ae431a85cd074e158413082871acd158688a81e48167086415e8d7b245e35841c580e91aae01c402886b904ce02cc6c086350b9a07943b087e70e5a02641d3c0a5014e359c31d8d78816708646b08267057a35ec917838b01d2355c03880510d761ae40598d770a4e184463e86d51ade05ac6ad80a301321c9c41387670f760d8e10f861f08a502ce1c580e91aae01c402886bb211e11846ba8023003e0e741d685d71ae600c420583e90f621ecc41388170e061ca400c80990166028c6908d5b1ad604bc06d42bd843205dc6b0838b01d2355c03881791ade09b40b68d5b014619b433082f500a21aec33486b9057a0e0484687731ace0d8c6c086350b9a18ec0f285f11af21d8484787e71aee1cb4249809886c70e2c0748d5700e209b4051805106c61d843f3872d0e3a02642258499094647246bb436384da07942e88d7e857b08640bb8d61071603a46ab807102f235bc136816d1ab6028c336866105ea014435d86b9057a07942e683a70c6a359c6c085d71aea423c6bb849f01321c9c413876706c6358c18f861104450e9e1c580e91aae01c46ad80a31ade014436186bf04e60e5c8f183a91b02189443d438b8d7a06540cd822f1ac50af6028821902ee05e46b780e91aae35840b68d5b01460af41368759104a1db41c58281244d0e2e0bb821902da356c05180e91aae01c46b081791ade09b402887610fce1cb404c875d102e1e5c3b486bb0cd2198435c83631ac6066c18f83650446189c6c086350c7617c46bc908f092635da1b1c0e902ee355c0b68d5b24360b3e0ab8cf0857b01c413686bb0d7a45ec3b087590eba1f9c41288170e5a1db43cb809906c60c7c6b1822f04560094118846104f235dc6b3849f092648da10cc66d0cc2039410c82bd059e0e2c1a682d105ea2734567856101362cc4168834d01ca03a40bd8b3d016e0b4413680510d7a0e9c18f836703c606540cb822f244637649028cfe86cf1aec3b0875d0fce205c39c879701e60d9c2ab855d0ea6063c582456185a2273405b807104da0d3407280e900a22cc40bd8b3d0eca065c0f187610eba1f9c40b872d0e721e5c04c80f30ac20d9a6d2c6bb093e128c9214b3d869a03a435e817b1cc639241c78753028e2ad2567c219057a0b3c1c582d101ca19b4330834d05ea27341368051014a1c045678b31167a3aea598c2d11662273259ec07104da1aec35c86bd167a38ac18f8abd159243345624b3d8d761af4117822b004a08c4230910d093e3a92567c05104da0b440528701139a01c40748acf074e2cf436a84a5247d2cf635e9111244208c411547018d7218d42e6870103d1273613680e9116e422c3b087590eba1f9c41288170e5a1c743b6879706ce1b546d389cd1b1e029414049cd81d2014431d8da11b4a029c24b84290132000c02f4765874e0c7c9118765071e051c3a947659c32484c6ef43a78d761af44e68abc871703a41c58d97043236f415e90d701ca0b546eb82cf00a22cf47298765074e3a0488b9227014a0ea288bc6b90c6a1aec33486610d7a17c48478e730a4e2ccc5da82870456274c10d8e1c874f03a46cb807121ae) (ReplayFast.packedGroup 6 0x3a9418f841708ba45dc25c8d1704b244128a0c70f04c61afc35c911f0166191c31a85e90b9a0864074910922a21b0c35d86bd1b0a36c46e98dc3063e105c383849b1b8e11748bb84b904b233e4882c235137d1c1e02887068e1f447c05986b90c6a17a42e6821901d244248a8805105aa1c3c6d88dbd1ba6370c6e7825f02ea105c2508d5b013213a490e470f84320b5488f80b30d7218d42f485cd01d244248a8805102d205ac6b783631cfe39c473d841709d2128438783ec9b4b127c6d2487b80a21aec752908f08c23a641ce83ad10f5369635d8da5094a128c0b68b3c9c1b423c7524d1b939a026439488170f661aec7399141211e0b2c73884e923711dbe05991091c3a03a48a880510d7600bc0cc8019043e0e7430891ec84331afc10c86408ea34624750849b1d510af673d81771add086615e80e9016644248a880510d721afc31a85e90c8e1d44118876f04be08cc11a8d1b043205e475c8d171c1a45dc38a8ea5104a497c8c94d1b816644140bb8def03f2398a10cc7510ede08d411886bf0166191c35c86350bd203a4884915100a2458c7068e9d0432346c24d91771d4d458e3a8876f046a097c35f80b30c8e1ae431a817d01d244248a880510e2a1c6441288170e4a1dc404c925d24b6126c6839153a2ee39ca882c1131abe07e46b54e0d80a2018c8e3805b082e3a1401491df1a1d1dbe05986b90c6a17a415e910900b238ac0bc817706c638746b1925b241247423a8c6bf0166191c35c86350bd20af4074910922a201443618e0d04b245dc3a88e2b1c4a389c0bc849b06c645aa3a8c6bf0166191c36191091c1a09648bb86b90c6a17a415e80e922a2014412f910502f21d443b783811b3a367c24d910ca20b02cc35c86350bd203a4884915100a23a64752849b22d51dbe12f86bf0166191c36191091c1a09648bb86b90c6a17a415e817d01d2454402886bb0d7a0e5c3a88381063e443413f8b3316721dc43b7844b102e209c7538e930e321d9c20b821d000e017a706c0b30d7218d415e817d22121b0c35f86bd231e0e5c1b18751070226f44ef835d03e226a23a8c0b30d7218d42f480511cf639fc7388177082e35bc13e81130eea018c3f3871c8c4b0e0418f89bc857b02cc07486b9057a125c252849d0942445488286350bd23a4c172c15723510af635f864101d202cc884915100a20af41b1809905ca1c94412876d24b647921b1d25504c63872172c09922d61c94412876d24b638741198de0857b02cc35c86350bd203a4884915100a20af4172837f06c6097c8da436381660b941bf81752212014402c8d6322ca044c3a891d0857b02cc35c817502fa442436186bf0d7a0e6c1be82cb057a097c70c42bd81d202cc884915100a202643928729104a205c38a87b30e6a454c08992111b2508668848e2f04be026439288250eda496c1408e7f06fe0b9473340b381d2014415e80b302ea05a431282191b1236bc7008e0f237601c405180990e4a20943b6836324b637e21b1c0b302d208646d780a301d23624038862500a20af470791bb01321c9441287bf06c618ec7088e0d219b161c21484b28433189435c83630c6a17340598169057a03a402886bd043243346d18dcf00e2028c8b491711c920e041d481950336458a8b8c6b90c6a1aec33486610c7617c4756908f09263a928b4c0990e52205c3ae86bd0ac245e49255163845e38aa866c6250d720d8c31a85cd016605a407480510d761af48668d850146445488b822f004a0654230856100ea367a88bd1511b16066c2b051158d7612742509162a19b189435c83630c6a1734059816900a21aec03890cd089e435c2b0849d0942490a86bc0a5014e36d431d8dca889f1af40ca819b089d433603882190c4a1ae41b186350b9a014435d86690cc21af405185f107c6423c86681950026001c0cd822f238a127429380990e4a1c9c394872b104a209c40b88070e2a1cfc3ae87e500b605240f4835d03021592866c56103ca125c24e87591d46209431d876d24b6390247dc099070246ca10cc6250d720d8c31a85cd016605a40ba82bd0432014447d8dbd21ae39ec03880a30ac2273635d849d094239cc8478e708c4b02cc0ba86bd0c4a09b48ce4625816605d435e8e0104d2098c6fa91611bf10d8e059817506c60e0e1c1826f04e238021c1ce1504da3a021b1c625016605a40ba82bd01d2014436186bb0d7e1af41b18e151b4e37547408ebb220a01c404c8729102e1d741c18e31045e00940ca84611d52149c0f182cb0ee6480c3a9438381d2369c0388051220a026439388270ece0c7c0cd821d046235521b1c625016605d415e80e90d760d8c7078e7b1b460e0c715831f139a127c2518b3da2d23a924e6c3831c56066c0748da300e2014435d80990e4e1ca441388170ece1ecc11186111d4a423c2308e99073a0eb42eb887ba4663a321c1c0e91b4601c402886bb0d7a08bc0128195033e11846f78ea5005e127c2b080990b9a175c3928e99104a0e0a1b1c625016605a40ba80510d861aec35c86bf094a2cf41cb8363219a01c404c8729102e1ecc4e6887b1b5e38047058df90daa445243dc87b0d7e1b0c0ba8169072e1aec35c86bd032a065c86b822f24461b546d88e27222b0e042938bb890f71294028807101321ca440b875d0e4a20943b686bf0d8605d40b4839703c6)) (q (ReplayFast.packedGroup 6 0x5a41af8d0522820c7c07480b32212454425180511a16026439388270f761d9c43d81950446491c18f8e8922c60e8c824487b82da05a41af8d0522820c7c43d80e9016644248a884a300a2342c04c8727104e1cfc01380af029238bc8b1852720931b547544e2f86be34148a0831f01d202cc88491510946014468580990e4e209c8f487bb0ece45947528d17074645a243dc35f1a0a450407480b32212454425180511a16026439388270f761d9c1f186690cd6007c1ce83bd1c5e0c7c744916510f605b48248ea490f70c7c07480b32212454402880990e4e209c3dd876723d221ec67c8dc722d31844110807b08a121ee10c887b0165459610c80b31d7605b46ea91e910f53a2618f83e30d76198435e866b0a9e3a240b484f922c61b546c08ea909d2149c5ad51638cd6153c33083e309f21aec35c86bd16de2d8c29384e91aed4506059910901d23ae610b91cd1b4d3a261a691e91d12055c1c58dd49d13344468e852708ab184422a4e2f8cd20f8c682866b077a007c07480b322124544251805106be342c04c872b100e1f947188d8b1c4e15a48f48ded816644246d880e91b1635ce0ab8cfe8ad305a40b68d631c5613a436a85270ad1342e13492569a0b128c1af80e9016644248a880510d761174230847522ee34147188e2104e235fc04c4d05803e008c251835f01d202cc884915100a209a404c8d051afe3a446cd8d0b0daa0c7c6b9815702d237026b9c54f07c6198435c86bd0cd613e49298d729aff1c94412871500a235fa682c0e9016644248a884a300a209a404c8725104a1c54682816d1d1a35fe0188d238816017a682c0e9016644248a884a300a209a404c8725104a1c546828dc10062102c02e8d230216036a682c0e91a0a05dc6d18d5782ae345a682c0e91a0a33c40ab8d569a0b03a4059910922a2128c028826901321c9441287150432044c43d8d9b0062102c02e487b82ae07f468244a386be0f8c07484a3094212543a88da71d763ad48bb816d0e0f34740ab8dd486bf0f8c10c80b3221203a402c86c10cb21aec33486bd0c760d7c250849b092a3ab47148da11d623a8c0bc841708ba118473b83ad063e10e42e28e8909222d1c2df92051bd90d7e10c86b90c7618d42e680b301d244248a880510d760d7c3838e2f1d6209a420880991afe1ca4257881708c61ecc22e83e907463a9a383c35f04321ae431d86350b9a03a4059910922a2014435d84171afe1c1c43d8eb907da0fa4274839d074611846bb81691b8d3ae68a886bb0d721af43d987b5102e201c3948737013209a46d88d8b1c5205a42578d6308c602dc274845d01e6389c1b0835b0a4e2dba43dc0510166442407491510d7218d42e6835f082e35fc10c863b1d7205b4715887b1d593ae638380510166442407491510d7218d42e6835f082e35fc10c863b1b62372c43dc269096602642c0872f0f7221ea383c0510166442407491510d7218d42e6835f082e35fc35d8eb90e0e12cc2c0887b0f661ed440b88070e521cdc04c82691b1638ac0bb857f1ac61374089905b816e03b243dc0510d761ae41f683e909ba0e8c2bf887a8e0f105c1af82190d7218ec31a85cd01d202cc88491510e0d3ae602880b3221203a48a886b90c6a17341af84171afe086431d91e70e0f38a413487069aff1aec3e087c5102e1e6c3d9872f07d202641ce83a304d2118471347af8b0e416a1afc219016603a41af8d97227a364a1afc2190d7218ec31a85cd0f5e39fc758816b02ea05e42088dd31afe0d7c75c47af84321ae431d86350b9a014420b91411bae458c6de8e7702d235bc05b84e907da1ebc3da8825100e1efc39b84b301da16040858e53071e064a8b1c219016644f40b58db89baf0b546eb5141882e086435c863b0c6a173402886bb2282153c0bc82bd1cee044c05b916307d21ebc3da8825100e1efc39b84b31c0a03b28b1c0092469450610c80b3228239ec89e8e62a283105c10c86b90c7618d42e6805122c605d48a0835f816e0d7a8b1c6bb1cee161c25987c1102e1ecc1f4839d074647b28a0c17d043202cc074817b227a35aa727d1bf0f810d7e02881131c9d086605980e900a21ae410c8d8f06be38e40b5817502f2447c6da8d671c9218d445b8113016e17347268e3f082e1284727c4e901da41f41f6435f816608640748d8f0d7e0d7c8b78e4f116e191c71f84a109363924720816d22ee44166da81571a010d7e05991090432385c13480e91b1e0c7c8a880510d76026439388270e7e1d9c3dd835f1c7e423c720870f116e393c824c6111d0b088430f8450916f1ae492c470f84d20c7c00a801702921134111435f81d202cc88491510432385c134805101321ca440b87b30d76393420b835f07d20e741d1921e86bf1ae42e685cf06bd0fbe27486d516c5086607480b32212454402886bb0d721afc10c911f0c6a17342f48647094e1c3c131914102d205b445b80990e52205c3d98e8520923ae46bf917309d23a9c1f7839d08c1412620b87069d0b03a4059910922a2098c02880990e4e209c39f8d9d1d3238946ba831f016e05248b58527046a46a474948b78d7e191c25380b3221203a436186bb0d7a22dc6ce8e991c4a3a7424e831f1d2611748d49177209212e411a82591d0a108c4df48b78d7e191c059910901d21b0c35d86bd0942126c45b8e2b1d72) (q (ReplayFast.packedGroup 6 0x209c39f87670f760d94221908f0e320c7c6878ea50daa182c82e4d0f863e342e308870f1d0934166bd85271aed1c6675d85270c51110e0fe8e5886cb03a4059910922a200a40a2816b0442014410c816d0ede026439288250f7e1aec45b863b1d3a3a6474b84290a4e12bc6828e9285ab360424f8d7684430884134826b1ce222dc7404221a212387471288b71a1505161b28177028e0b5404b8063028a36946ea4145816644240148703012e05140a3821901d24544028815502ae088424c849f235235dc6a38d111d26044c90291071bd608c40178199043a1da440b87050e321cd400c805d0ad20e74201825189ba0fe2110c157012e05140a386bd0c52355468e84930896110c11882511d6a2d541108df322861da440b87048e07471424f8e3080c700a410c80e9016644248a88051116e18ec74e8dc31aea389474b8429022621ec3b4881700c50b561b2817702f202cc884870305aa2be66858d7e85ab0d940bc81770e06051c014821901d202cc884915100a21aec04c87250e4e1ca44128827102e1c543a7873f0ece1eec39a8b7710f6423c57c8dd505aa371c387861108a20884231807b0462021c67c4af9828a051c0bb81790052086407480b32212454402886bb0d7205540ab8af9022615a490884dd059615fc2c081891a1e182c08980e9016644248a8805104464234003921900b9343e1658e810c52183c8464af99a4233c49028af890f7370c0aa81571a8a343c902910710f637a25bbc0e9016644248a882191b62358c6f69205249d1c0e014821901d202cc8849151116e370c6ba8e251ce2055c1348d0f240a452c6f4436581d202cc8849151043200a43b78051057a0d940bd8799220209ac04c8727104e1d9c35d814716ee1c0c74c4b77828e03a4059910922a20864014876f00a20af41b2817b0f32440413580990e52205c39a87b30e4e209c3b386bb0a4e2ddc8478dc71aee05540ab8d471a22481488382311bb12dde2938145028e1b0435c86bf0d7a370c6ba8e930ad2055c8d485510aba129c2ce8b768f33086405980e902f644f401488b71cb1018e38c806286cb02cc10c802906ca1dbe35d876f24823a6492f8e0c8edf22dc31d8e99092e3a5a1b2c0b3221200a415e817506be09a418f80e922a2014435d80990e4a1c9c3958825104e201c3df87670f32128c1b28e991d761c0e6e7908f02aa055c7528d4f1a2e1844883823104410d961af8269063e1aec29386290daa0d943818dc3211e0e2a381c6c10d721afc35e81850b362dda314c6bb2205128e0148219016622dc31d8e991b863a748668e9686bf1aec7388e7b211e149c73942bda38a149c715402981d202cc884915100a20d7c25180291b4e362c691826b013100a6014835f0166442435d86bd0c521c0c5b582bd02f238747408d1b0e6f184473942bd8d76375c31486bd0e062dac35c8b6f057a0d7c1f180e90cd219840bd91010c4617ac5b447039bae0af4251835f028a1c0c0bc87370edd375e15e802906be0f8c05991090d761984335817d02d605b46eb8e1d1d02346c6b784f909d239cc3088527188535fe70e826b1d011cde059910901d2014435d817b220209ac6d88d631c5613a429385691c4e1cdc2308807073a0eb43da83e70816388215ec02909460d7c07480b32212454402880e502ea0af470e8e8104d6026439388270f76346c8b68e729a3703a4059910922a2128c028802906be3a0470e826b01321aec2308d7f075a39ba314c02906be0f8c07480b32212454402886bb0cc219ac0a381430c5205f40b4816b02da375c6b784f91c3a3a04274826b1886184468d46298e0605e41af8703220205d41f180b322121aec33086b90cd613e43b7826b1ac638ac2748c430c52311a3b7c70302ea0864059913d094603a4884915100a2026439488170e6a36e46b5856909d2398a381c02909460d7c10c80e9016644248a880511c3a3a046de826b02aa055c04c8d3f1a0e1c9c9029107104e378411887030ece1dba6f2c6c10d760204043801f009211842444dd981d202cc8849151043a08840cc8df31bde18446f2402986be00a46cdc6bf0c7d34ae04c8725104a1c5402f4d2386be03a435d914108c235fc1d68d9a9a0b118c22e4cfb9b6205546994af99ac633c46af910710f7066457c456980a2044c076402981d202cc8849151094601441af8d0b01321cac40387e51a0a45040148e311c4e15a46d88ded0e4a209438a8219016644240288155240a34cc6ec8045005e47a46918e2080530d7c682914101d202cc88491510946014468580990e4e209c3b3831f10f60874118802890f70d7c07480b32212454425180511a16026439288250e2a08640038cfb082e017a014c02906be34148a080b3043221ec20b8cfb83fa399a43dc0e9016644248a884a300a20d7c68580990e4a209438a821903ee017c015802f1b5634ac67d402986be34148a0831f01d202cc88491510946014468580990e52205c3d98727104e1eec3b3816902da00a443d8e8d1d763a941d0861104421144118846300f6021c68b487b80a2458c36a8e911d52360420583a109d20f9a014c16d02d20d7c6829141063e03a4059910922a2128c0288d0b01321c9c413870310f600a4026804f009238bc8b186d51d5236046f983a3016e066400c4e2f9a9e056468b487b82da) (ReplayFast.packedGroup 6 0x26243dc28904551eee35d849709262cf23ccc05101321c94412871500be001c2b0476f9bea486c67e473781324564076472f85a21c3e3088ac48acb1cfc3b387bb0ac91c0e20e84ac8c530d3436186bf0d7a38fc0b68dc3072e189e1c08b388c4b12ec323444780e2111a2b2c31f04d201c468544a385a244a222ac45500c6389222ac3e30936018c713445384c609b46fc4447816e0b448dc44458b9e2dfa221ce0f1d7619a433086bd1d3217d41d3c5d716fd0e2e2e98ebc86bf440474042e5805601f216acea90cd2198435c86bd0bea466c5c142218d7e191a0a2cd1104b2048611a862481d31af4117802501671aec23040638cd2198435c910923b100a60748029014a026c05380631b1e33d46d091770c764502031c029014e026c05280b30d761af4031816b02da04848d4814504420b9416a8e7b1d4a3aec18f876485ab0b940a280290136029c09091a900c605ac35d86b90d7a0d7c5b58b6f05aa1b5439b42d5828a1af435d835f016600a405280a70242088403181691b020b542708b5a86bf0b940598029014a029c0908221028a026c8d4806302da05ac0b486bb0cc219ac18f8d6f1d0239cc30884f323410b960598029014a029c0908221028a018c0b6816b02d2442435d86b91c3a358c7158e310daa0b542708c4685ab018c0b681690cc219ac2794221916e38fc31d8e96828b00a404d80a7024246a4031816d02d605a405280b32212198435c86bd0cd60d7c15e8221063e051438c82d51d4a1b5427984e116c50b56090806302da02cc01480a50136029c0a2871922120af40b5835f063e05a4110866d0cc21af4335861120aa045c49b818b031a2ce45b9908d0a0a0bbc1838b84828b22dc10c8e968243018c0b6816b02d200a4053809b0166442435d86610d721af433583e309f2051409082d5074e0c7c5b58b5b16de0fbc30886d505ca0e2c6bd43ef9d7613a46c043a78cd619841f184f90d7639ec6b78e811cee341c27491770e6e310a16ac66b0cc20f8c27c86bb0d7238746b18e2b1c6213a436a8c4682430514335806302da19840b483e309f205ac01480a70136029405991090332088416a831f07160b9429381211c910e2e1c583a71a2e45dc75643a78d721af41f7438b9a3a45dc75a42e59d523a9436a9162824302cc88480290136029c031816d033205ac16a831f02d2088405b8145011e03a48a883a30a4e3aec308812103ee37ba16ace7b1cee341c29391528443341467891771af106667158cff1c52149c8bb8e26828b19ac031816d0cc205a41f184f902d600a405380a50166442435d86bd074e05140cc82d50c76485c1108e4885ab1aec35e8e771d5a0c7c110c4e916b50666059910900520294053814500c605b40b5809b043239dc18f8198843318ec6808e4922ee44420ccc06302d200a41d3866b02da19841f184f9014e026c02c86bb0d7a3ab468a8eb10a4e13a420b8ea31682117423e8438828b385c31d8e2880c700a405280a3016636d4031913d1b71018e01480a3013633e40538dcb22ee371c05991091b62018c6ea86110d761af46de8145063e0e845b58dc1088e120c5aa41458052028c04d8cf9014e372c8bb8dc7016644246d880631baa18440528db5011e03a48a88dbd07160c7c6e781771ab602dc09081f71b550486028802f033247cc11140638052028c86b4029816603a435d802900c6367484788b72281018e014821901d202cc884915100a20514031816902d605b4110876f01321c9c413873f0ece1eec16a88b70d760b5484782e502421c0c05b8149063e39cc308845508a6005c30f821e824336040908e8085cb1aec35c8e1d238a38ac71886d50c1231f216acd751c4a39c4090c0b7063e0522031c063024205dc0bc8145005203a4059910922a2014435d86b90d7a110c25182e5211e0b548fc80b7063e2dbc5b581490c4e1d046ea8629102e055c24984450e0a347475a8b4f22864942172cea11b861d4424c82e48947110c03180b3005204840bc822102ee051410c80e92212454402886bb01321c943938825104e1c5439f87670f76128c2b2908f0e0602dc0a4831f1b7a39cc90c811308aa002402e47039ade35dc38784548acb39c418f887a8887018c0598029024205e4110817722121c0c5bb4063816600a40908179044205dc88488b71c4a39c418f8062824302cc8848121088600a4110910104d6086489e8e188243110c059821900521dbc0a280e9221245440288099024244f40ba910101d202cc884915100a2026439388270f76051435d85650e5e423c3cc8015016e11546bb47998e5e15946dc86bb211e03a4059910922a2014404c8729102e1cd439388270f761c944128715028a35ac2b4811309ba1e6422a8e5a8f3301441ce800907f2100c02e472f805239622b2c0b322123862090c72b100e1f9439388270f761d9c39f915102f61aec09084a30aca39c46de908f02aa055c7398d3f1a0e1844022845308c6020a2b2c6bb0d721af418f887b16de2dac84786d52455128e6ea8e811aaa0c7c118814900260872090c6bb0d7238746d88cfb1c5638c436a8565030a06045dc812112fd110e059821900521dbc074910922a2014425187990f8a05d43cd822106cb1cbc04c41458052086407480b32212454402886bb028a05ac0b6835f04420af43b780990e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb216ac21d059f08c48c542cd8d7e1b042ce86bb1c2e36c47158e290702149c2c38bb0857b1af415e8d97059a458475c42cd9b1209b402a8d9f00ea1ae435e863b0c6a36842e68493059e486c1178cf5032a0b32167cd9f0c76368424986b90c6a17346c482d501420b3c67a42d584da015488b42bd857a0e2a167c63b0ea10b360508560857b0af40148cdb0412396a15ec2bd05aa19a433086bd074e05b4166921b045e0094221870f00520b3c65b4443857a366a166c3a702da19b433082cd05ea0af416a86c30cb219a43978d9b0862110c01e820500da17b4104904d0582008c0708138888719b433082f50e5e1b0c35f86bd0e420c7c3838611211a1dbc59c43a78cda198416682f5057a0b541f186690d7a05ec1d3822f004a366c221870f8bda4132221c0290d761ae465f8cb119d6416467182d11afd0e9e221831f1b860e9a221ce311bea358c1688d9c859b0af416a83e30d7a05a40bb82cd070610c4387801d007a08bc221470f8cd2198403680fd1661110e39084430eca2dac38344438a4e355c6e743a78d761af45628abd0c221c621c1c02919d641646718cb716d6330c90d82cf82ae32a2166c17702d20af41c182d507c61b0c36086bf059a0e9c221921b091a08241ca8d47059d110e03886bd0e1e0c7c2218ebb1b9e3ab424f86110aca02ac4138727110a0262221c52716d6110a1d3c66d0cc235ea166c6bf0d82167401486bb0d7233ac82c8ce319be32dc36a858718dd0af616a80710cda198435c863b0c6a173415e8e0b1d4e015413683a705ea35dc05b82d110f6066c3dd81eb1d4a1d843ae816d0fce205c6e387390f2e03ac0bf82cc90f71af48b08e268f770b4405b826d00aa1aec35c86bd063e066c55e8ac903d615746e58760874f3a8c1f1816902ee371c6aa8ea50f76026439288250f7e10948f342bd8d7a458415e42cf8ea6051c1f742bd8cda19841d382f50c760af40b682cf0ea30a1c6f2473180aa0b4459e42cf8d821234390831f07de0b3c168908b1b5d0b3e1678d5a8e4335cc6d842bd8cda19841d382f50c760b541f180290d8219ac0bd87210e621d4c82c82bd1b4a0c7c1f78489085e0eac27983f88e6318ec1448de48e431b04390848d0ea20c7c1f78da505a21cc23a8c6bb1c5237d467f82bd08d20b4457643a78d7a45840bb863b02d20b541f180711a220e9c387831f088a21ec707819b0ea121ee0b486c30d7e149c3a9876f84120e523a8c05502ee05a435c86350b9a18ec8b88dcf1ade3ab2387c6bf0d82167435d86b90d7a38a46d882bd1c56161c5828c6f06ba2d92222c6bf0d82167401486bb0d7a41646718cdf196e161c5b243ef8d761af45628abd08922ae21d3c1770c761afc36081690b3a19b4330810705da0824014905919c6330c18f8b5485ab0b541c5c02917050b5633091db0cd217d433686b90d7a0e2c7058ea9233621ec8ed8ea92336198433485f50d761ae40bb8ea50daa0b540a38c788717476c1c186610cd217d43a8917d00e219b435e8ad505ea0e2c0b68acf074e085490d822f032a0fbc2228daf02ae1dba222c2d11aea356c67885d7013a15821f7c3ef232e46b41f7c6bb0d7a0fba1d3c6610cd217d435e870f074e38246fa8e11063e18442224acf8cc219a42fa86bb0d7a38546c08ea105a23af42e983ef9586051c584438b8cda198456a82f523b61af41c58acf07de08aa56ac66123b61b0c33686bf02d205dc5bb820905da0e546a2875290f70bd46bb82d115862c9418f83531c4e21ec56a43a785a20e9c18f8d628e1f1af468e831f0e1d1cbe0148cc3063e1cba398c7310ea52b3e5678e2a87df0fbc6d28d0487df198433485f50d760fbc70a8e091c1e384429385cf16110fbe335866109f21aec5908b0915ee46b41f78ea09643149c75d91ad16412dde33086690bea00a435d86b9197e33ac66b905916ee338a682c2850ea51c86360848d0d761ae435e8d051af233c42348b4f184e0d74576407d8e4201f26e5c7e70e7203ca6e1cda50eca1d4c5b5838f1cd536962938d0505a2383a5c1cb83199d0e9e35e82d11aea360469083a68e5f00a435e8cbf19621cbc6754d9d8d761ae471582bd1aff1b545874d1d9c6219a43308e250bea3474590c60916412e0e1048e5296d319b433082f500521aec35e8cbf1962333c82c8b8288873aec36086bf16d10e2e18f86b90d7a0e2c3088b870daa110a1c5c6610cd217d47508ebb0a4e0e2a5b4c59d1d6a1aec35e831f16d62d942c38dd487171aec35e831f16d60e2c5b44d7b84120bb26b7c0ab0ac1355675180ab1b8d353e0148cb70156337a567ce310cd2198471285f51a3a2b3a688cd1104d2099c7004d119a2238726a3c2cb00521d4c82c82091cb635162938e629a7f0874009819b0292382c2938e0e9a4334846c04d23897a191a1b1d25506c6385a68dc6610cd20f8c2fa8e2b1a3a346a690c6111ac5347671885d71be9346e35c8e311bea358c36a82d116493456336866103ea07f41774d1184da37d2687d1330e29342e04c90e70e490e2e1c58e149a0f0e045994cfb846a270a3a9c7730ea52ee61c0875297070c7c1688abc96ff08ac70e4b778daa175c63c4b6b8d761ae435e831f0daa2dba3b2c6bb0d7a3a647158ebb211e0c7c3b28ea496b7482c0c44b558d761ae435e8b6f16ca155c5ad4b3da2ae) (ReplayFast.packedGroup 6 0x339c25c8483165a102466940ef80c600a415e80630052079413480ef00c644248a881ff06cd0e0e1fa84f486cf442457c80290cb219a435e8ceb1986127c308831f110a15944138727100a02646a7817706ce335c3178ce70b9a3454828819d19a6171465d85bf16f10d9e24f80290c5e173c673426980c600a415e80630d7203bc31a85cd116e18ec88491510d760d9c7138ea31aaa3a4c753826900ae125420780990e4a1ca441288170f7e1ecc2598e0507d90d9e03186b90c6a173445b863b221245440ff80291986353c66f8cd719ce09a424980570746103c8c240ef80c600a407782bd83fe333a0f2c1ff19b503be03180ef03fe0e0a077c063221218ec0ff802919860c7c222406381de05b407780631b3e01d415e911f1b2e08846c98d891b1e368c88a80291966114c09982071b0e079404f8cf5007a01b421891da83cb065c1b340ef80c6362402a8d9f00ea0af46cb84531b1e1b0c35f83971b0a02a40778da7093e23ea077c0a91b2e0e046c48055042e03bc2258bb905961c02077c0750152015447d4063857a03bc73981e5223e05b4031436780aa0d9a031ce7b0a4e394c0148ccf0cb219a435e8133040e08841c58e6f0b920e9c031822f0862007403643a79bc238e436186bb1c3a09541198a090b7e39fa1c5c0432095079607782bd223e394c71c8dbd0152380413080550052333c35c86bd040e37840cb86350b9a07943ac88250eda09f4118823316fd0d9e35c91310ac10b5635c83ef06a62bd213dc233138508ae056916a81df0af4077911e844701540f241998d861af489b822a824300a435e8ceb198632dc308831f0c4d03be15e81210d7a08bc0778195004a114c33686690cc21ae435f866b02d205b431a82f50b9a066432385f109e607620ccc16d02d200a465f905919c632c402a877303ca02dc168836681df048435e822f032a0af407781991c1503be35f82bd02421af4115822f033e0654012801d0462114c33486610d7218d42e6822302ee03bc16a86470be210c40ec806d09ba042c105813104f636bc0aa8d2e84f701540f287610eb21f9c41287390eda09ec1c0905b1ab50b560148cbf196e469c02a8381075103be2e68195004a007422980290cd2198435f8cc71bf2359c9138055016e07ac32385f10ec210c40ec87e700da137439c810b01dd088e35f86c3072e009400e845300e219a4330817b05aa088c32385f10862076407e806c844700a4671849d04450b5601280290cd2198435f8cc71c92149c32385f10ea6041c0ec4223805232fc65b91a700aa08761c0910c82430af433686610d7218d42e681211c16389c10e816902da0bd46bb87bb1d490876713819b033301547208dc7070202a41d441218d7218d415e866d0cd2198435f86bd0cd604840b4816d05ea066410e831f16d200f432385f108624374279806d031606343a98da5158e40dc55d421d82da05a42e684531bea38ac6b180550a4e02dc168877306ce07a20ccc2bd03321c1c5b4873f0715066636182590cda198417a80290d76330c70b8df51c56358c29382d1088626c4103919e82431ae431a85cd057a114c03886c30cda19a433086bf0d7a0e5c0cc817705ea1d4c090821d063e088c01e86470be210c4036810b074e0b546d791951ac20e0492d805316721dd4225911285ab0c7c0388055033645e43ae88170ed20b521d3c4531bf2359c913805522f244ac908422380521af465f8cc7196e32c41c082d1156908760bb83a682431afc36182bd072e19b433086b90c6a06640bb82f50ea6173422980710d7a09641d3831f220a08746d7812119f9087602a9179033601543b0875d0fce205c3968769044608742258235238202621d3c4531c2e37d46d88d6300aa0e0405482d10e010b3636182590052330c3978cc683331afc36182bd072e0e9c38782cd063e191c0cc87211c1e149c38c42cd8d7e1b0c15e83971bea066416641459c4e390436186bd02891c1e18f82bd08a601c436186bb0d7a09643a88707046a027c4e1884d1392149c2258e0f0132066c3b5475180521aec35e905919f632a239fc31f0d7605b401486c30d7a331c7248527088604cc10382551bb6270c11c8d01007a441c8258d3709b238f2397c0290d7a32dc0908ca88e571cac04c419980aa1afc36182bd072e114c03886bd074e1c3c0cc831f0e421c642938dcf070202a459c844b01321c9c413873f0ece34fc1198def040e398a38cc03d0d7e1b0c1cb86590d7619b433486610d7a110c3a98b3305ea0e04095904b040e17246e08dab0e32374a390c03d0cb21aec33686690cc21af4724852708861d4c17a812b2096081c71e85c91bb6393438cc5bf16cd066601e80770d7e1b0c1cb84a708a601c433686611c2e36c4715819901522ee424e844301320b2c17a87290256205c036875d08624752387c6c30d7a0964390831f220a1c3c2938dcf0242345a387c6bb0d7a2ccc4e18381046a33e21d3c0290d761af46618cc7196e416418f8d0687171b0c36086bb0d7a0964246838b063e1c1c1d38e451d5a08d429389c28e0f1b0c12c86bb0d7a340468b85271386467c10384438d8619b433086bf05da0e4c3a943a78d761af423489c1169e08d42938e4887171b0c12c86bb0cda198435c86bd1c2e33fc7158e290a4e11a44f88b4f184e467c1ae820705da)) (q (ReplayFast.packedGroup 6 0x1cc10f414980e205221f5c05707d50fa602b83e888a301d422843e780ae0f9a1f6c05707d9079e02a81e683d701540f541e980aa07a2079c05301e503b602980ec81e3014c07841998cee066239ac81f10251cbe40f87f08e5b207c3c3472990521d122e3c8170b8d1c9e40b87f68e4b205c3ab4721904a464a2e2c8250b891c663d387a48e1f1e9c3ca470b8f4e1e02384c7a70e991c1e3f687dc8e0b1fb43e647018fda1d2a37fc80d0ffd1ba640687f28b9320b42e446e78f36202a372c79b0ff51b8e3cd87e88d6f1e6c3e946b58f361f12359c7e710111abe3f387f88cb3201c3f24655900e1f42314c8070ea9189e41387aa8b97205432a45c9901e195200cc7090031171e38280188b8b1bfc00c4565816e03ae02980ea8a8b01248f445438d2a42b22a0c341218514fe35c90fa8a7b19dc35b44558cee1ad215cc04b0571114e33b9070889f19e42e342c58cf60b12163c67b058d113635c86e8888b1ae437243378d7a0cda221c6b90dc50fbe35c86e687531aec29f43a78d7615021ccc6bb0a850e4635d853c86cf19e42e543638cf21722161c67b05850b2633d82c8858319ec160435f8cee1aca19ec6bd06790ce635e8338866b1af419a431f8d76151216ac69521b90b3e33d9078859b0ecc1fc40298052334a15ec029198d09fe0148cc284f700a465442698052333a110c02919cd085e37c8646835f1be42cb41998d2e1aba090c263015204820a2c05505a24842090c38104fd03be3df84b081330e64364839080c7209439e40398332396c01c816700c500e60cc8e5300c603bc0cc814500ea0504336866102de0bbc10b86bf0d860e4c3a9844b007244240fd836301320d8c71a8db900a602a41c0914f2219026603a816f1ab6359c1668381057900e603181410cda19840b7819905de085c35f80ef0d860e4c3a9844b00ea1af409081af08a600e41108e3504f636e489a86bd01520e048868099156a1ca410d88171a661cd4134427ba3d6018a110c16f1ab6359c05492388333018c0b3806301de06640148cdb0402382c1038deb032e39cc229816f1aee014c16881e30eb220943b6866d0cc20bd47208141042e1b0c35f86bd072e371c0548381156a09e410d8231223a389a0ccc27b0402081c0b3816f024201d435c80391c0236f471c8e7f1bc20984054819702e639ec4e685610b9a174431a835e80731afc361839702de0484336866105ea09ec03a8141042e114c3a9844b089a112416681991b5e36ac168844f249a1d843f3870b247602c401c419988a605bc090819923d60b3c0548381044106661b3819905aa0e048cf910c85ab34046ed8e17047200d403e42cf824237e469b8ddb244e065c8968268859b05bc6ad8d671abe02a41c0910d046208cc88e8d6284f700a436186bf199e331c0b38263072e09ea15ed10900ae225c6ba88b71a4109ee03a816f0052331c8d38cb1196e014c1c091eb195a02c4086817319c6127404c87250e52209440b874f0e6a062407580ed059615443a942698162043407540ef805203bc0fe81ff1995086601183de807300e400c40ef80c6059c07741af843235aa0a2c029199503be0148b832216196435f806302de19b433082f501de082413486c3040a0b041ca81af04f604e40a2427b8cc219a42f682bd0282085c0b7866b017a05cc06f806b09e60ffc13d915f1cd5051615e8141042e05bc330866b00da10c427a8e5b0d761ae40a284b70afe09ec3088e6a857b1aec35e91ee84f7346c71241458ea63484224814505a237d43088e1484d3018c0b7866d0cc20bd4077863b04120814143911d035f1b0c35f839500c605bc336866105ea344472d86690cda06bc3a9816f0242050410b86c100ea112c22684491c3235ac10c8145091a12248f5803d1bfa066c88787610fce1cb43858269021601b41e48027015e006413d8d27007236aa13dd1f11cbd09a63968739013203ac0588d270156352a10cc2d11bf9051616a8acc8243014c02a8d6081df050410b816f00521aec35c8cbf19b632dc658805504da01d416880ef19d6127c3088cc3223a484c90d8231197632a404e803500fa11240b98b0f0daa338a077c07500aa00a435e863b19be353c24980990e52205c3ae80ef03d606540cd822f198503be35c913080c700a403180ef196608046c940ef80c600a409080ef00c644243618145043209a410081fb04aa396c0b6831f0d761af471a8e630a4e270c1198dde84d3086418f814501de018c884802904d209ec0fc8cca84f700a466386c30d761af465d825504f509a6014906a8433018c88480291986080470c414580c607fc0a241e5804a0f7a0a2c02903fa332a077c0ef00c600a4090cccf0402394a077c6bf0d8603bc1cb8063221200a40908cdb1b8e051488486c3231607ec12a412181de447c03180ef0d7e1b0c1cb812122120d8c8a886b9116e079431a821904d20c7c0f8820103f61d4c12a82cd059e462c15e83671b6a027c67c43678152027468042cf8936112c31442cd80ae396215ed105233e45aa134ce171b62115471280a900ae23ea10cc6b90c6a22dc35f86c3072e44241b191510e1e01dc0f887530a4e08646e78e9924be0e04054805704430b3c88641e581de0882090d10900521aec35e8cc3198e32dc166831f02420e0445b8b391666088466b8449165e) (q (ReplayFast.packedGroup 6 0xc7a67cccfb19f23da40ac8f329a2342ac4184cfb99f63ee25c1c67b1705341e2b8859a9a0b15542954723899a0e62172c02b00ba1c8c1724d018d0a0a5c159875305b533fe3428297069e432267ec69706bd1bde34b86f706bd33ee7af815b1e4d33e60aa81571e2933d6024808499e31de412182b699d706ac0d6867499cf02dc39b4ce388b6118466fc54901c5336e136918699af160c2c48fd499a71a1c36c4ccf848a47d2665c04100d9331e35085b10bd920ae415881899630fc40134b7788d2119478b46b7822e3c1216fc5230d6e1c7a16bc2d70c9a0b7a5b4c04b01bd237e2f481f491bb1bd436848cb816202dc78348c38f3e0e1a39bc0530e6d22e60278026912b45740784883a14a1e82433c3110585210e142839a88a70c54229482d83920b02414c6f70da1205e34c86b081c713341d440dd81c6006c06e45318a621c04037807102c205f43838817105a232c4148ca8905b1c044214531905a237429888cb0de6219a43cc3cf2139219e41688dd033213ec45c4843905a2374038806f103e058c0b088950192034c06788c310ce210c333831116ed14c63c9882d11ba14c446f807100de1bd45b487df0e12058c06480d3019e219c42183110a820d7c441869923c221e25b4c8171052234e6588ca8916319dc45848c3905a237440f8181112a210c37b831706bd22a61d983fa87c3166c0bc839487af0f5c00f83e0902f22a440b850f119522c637986d0912f0eb41ec4885a15a214e331844e902f22a4665882d11ba19dc03880750dea214c40988c30d761b4444b807100de205c1a4888490a720b446e86f51996234c46186bb0fbe1c3c384882d11ba1bd433b807100de1b4440b88530c3e0584458817d16d1234e41688dd11a613143ec87cb105a331c46e4ccb905a2374363850f119620a42a585470fb222c446187cb07821314663c4fd09b622e406980cf0d2e219c86a884291a70efc1e188d31987427433190ac997f0d4c1924cbb8d4a13e265bc6a505dd2ee637d828b0c8120b64168511119520b65dc882d19522ee44168cb099671bf42cb4cb18df212f4656c16d0b2d32a637c84bd0b4120b65dc86c710521f7c3838709106620b429888df0cfe12f431f85990c42153c36b4c27851e0d5c16d482d80e201bc4164bb98a2a22a21d7c66f089e427402783af07b12e0e1a286d096ff0a6c1624b77868a0b0a5b5c78f214a09d25b4c4bb0b412d9635280ff05dd2d561a68336969f1a9407f84f2967b16bc0134b318d9218fa590c5550a592be6035843e95db1bec89048fb8df61b42298c6ed0a61236e2d785ad004d209e33c86d0902f01c403983430692209a298c81711962bb447d88db1162152c2984aed902e232c47d88b10fb712ec31f45318a621f6c37f87df0e1e1ae4038807500e6188430986190c2a194442988d3064e19e44418ad586861b42567d1ff070d14c640b88cb105214c447d88b1139b12ec2cb48fb8c2e236a298c07100ea153c2b68571118622e42638530910b1e4c433870110f7034c0b1482d82fa0582414c07100ea151c414481790f6205c3c9806f0e0201c40b08181108605f440f88950d9e2214429828906260e6a414c8131185205e4168895103e1c043d18743215e061440b834d070d205e43d881700e201d41f7854f0a5a236c4618617105120b643d881700e201d441683ef0a9e23ec3a190af0a5a15ec46148fb8d9e01c4037816302c205f40c0839510860c2c069886690f723ec43d88d291f723ec44186b900e201cc33c86d1110a214c1a4908710ce2254148881f13870c9c4e0d1af0e8523ee35c887b11a619e43688343112f214c442c61911b521ee30a88da909b42bc409482d80e201cc1a6832506da220a414c5491161209e4418867104b0a441934393850a0e4a40fc07100de205240bc69d11721a4c28288dc902b06140b04813898a14ba407c0550f6e460c88c9187001e088a406c5490731202e02480829013117423083ad20c901f601880a50846017a01bc46d006e01f22cfc03d010516662cf86c70b31068e33a81a3004e16b40ed480785a203aa402c4cd0a8e15ac1c847ff875613b41fc47fba2fe1ce23fcc4e101e51fde01180bf018210042ef85e50ce91fce2b885968fe30edc1da86748fdb152c24447e9a24a088a0a2c2d1028a44ac0f147e78f020c823f2c75907b11f76262852887db198c1af41e787da079a3e9c29b05811f4634e86ef0ae20fba3e6c71f0d6a12ca3e2d0c7070918f631e86d08f7714940a447b381b6038c05f82c08f57162425647a7873e0f9a3d2c04f07b10fb68c083ec8f37459c72784ac8f2f0a44190479585621de43cf8384803303b483d801884a7094c368478787560f621edc02507b51e0638785ca8eeb0eac20047738cf619dc18d476f8b921dda077c72101dd1dae25c86468ecf011c1298080818b008406282c303b51d961d583dc8ec345fc38e475d8e320e1a3acc3b1075e19d23abc05b224e15923aac6eb20bd1d4e3c187768ea31bcc83042f382261592175c2eb0cce0bca03ec06f00f9158602a85608e9f1a148ee44f189e213ca0e1c0d703851c0e05387028e9b125c8f3474b84c6496a223c26d088d1d1624e91728e7f19dc83b42e580de0b9239ec6bd2125017e028805e80b7014402d406180a2018202ec05100b9078e02a81e2843f) (ReplayFast.packedGroup 6 0x191c25c8fbb0c2a1d3c6428bf90bf632023a7c61516e23214588874f177514ee0b88f270d76152429d86770da2091c7dc869521f93eee5fe84fd189922560298894999f08746678fbaa0bb07341b1505b8f1a40ea82cc29116d60c9a82ac1cd06cd412e2878511180d412628785110c2a301a7e7c50f0a223042667c14f1f9d18e631c8643199e113a31cc6c90c7244da81bc1cd089d40ae0c089449f9f1b247e750179f0e3d9c2c38f889fd706140af4fcf850e44da7ddc14f0dba11d40b7853b0a92115c35d84b91f9e195c33186d104960d8c7dd86970a1e13ec7f4cbe71fcf18545f54fdf8a1e13ec5c64fd38a1e13ec5334fcf82de14ec35d8fb91f753f0e31d85ec9f7713c46a44fb98cee39da7bcc2891ef13e9603581369f43034c0c28d249ef30d1c8fb4f5f803a08ba79ac2470c8d3c9e34983ee9a9b02f40704d498a1e144427d8bec9a5b143c27d894e8e9f0d3c3a746dd850e191a10ec53b0282152422b86bb042a01dc126824908fa11e4127807f0dba0874362814f13860d8c3318e769a37346c30949c39dc2270c43d87430c2a46bc4128b70843b1aec11886d10cf2053c77080d302e208bc01081a502ce03846968d251a9a352469e8d3500aa09b405584970439270e4e18b729dc32a6430a8a9c99af089401346dd849a0d9c12480770dba335c070864702e2050410a82310df6053c0b781671dc2185411589c3166d3b8673a822b81a606147b88f731e9e3d947b4849700a6098c1154e759672270e06982911386058a36ec53b0d761b7466bc02102a208ba42dc85b0b06162466b84d91ee5216e73a8ee120551b76124885b0dba190a759caa70c2a2aba755ca5f1b93185452d4a638a2213ec54546dd8492059c32386dd19ad2926287851114e1216e1278249049a3c9c42d816702e237243768027044a292437d8fdf1fd23f9c7e18a631fd539d626c8fa10b0a3dc2524c6fb0b8229245548a5b06a606147e74e438a22144c48a4dc98da20e5c2268dc91cea390c7558eb314c70e0436a8a6290b73c9c127824902ce05c4118885b0dbb1b140138ceb0dba18d42f286a1086a3ccc1e1861514dd3cce27d8a8490b71b441cb86571b9239d47218eab07de0e04054826314c6216c2ac910c9e4f40ac0b38ee18b0a3f4a062c0bb0189002605380089d8713345a74cdb80aa336a0a2c26d02893aa63388ea89c7b015471e4e21882a3882683c6ef1a0d348e37c8d229b3f02ac3a6474b81521d2a3a2c0570e89362e1ab90d08e7b0cfc39e40e980e201d46cf807301d2362a760c6bb0d7a054c011846102e200e26d1c6f11b4535fe37a8cfc8def1bb46bf4317862e1bda75ec6eb21653aee1d4867321113ae6038807310493ad685382b29d63199c19a4ead8d2a42da6d1c3711b453aa619b833d06864282753c6710be13a960898df89d47449c02e4ea1853a0d0419b4e998466048274bc69d099a15dc2774e938aee038a748c6ef07dd3a3602580e09d13034c48285151229383e70790829d0b034c5364e0f882a383a740c03f0176048c06d4e7f8b66009a73dc6fb0c8939de675822e9ce700ec20d85bf078d39c60ce81f49cdf3dfc76682051ef139ae1248e6780920202731c41908e2028424a85011b4e460c3e085130959382670486ac9cbf02a439b4e5b8cca19cc17a4e59a2b603b2729c4e901d93936101844e9c93108c7414e458a921232720c287010138fe35282f49c7b01bc130809f06c938e637c859c9c6b158c371873a9c63065c0f14e2f8f9e38ae38582b69c53199c27c4e278826107c77b4e25884e405a710c421085640a270ec267231920ae4158a4a9c3308f48b54e179dfe101c77d4e158d2642b2708c7792179383e213842b2061383634b8e0b8dea42b2704c5c9103138162d5844e9c0319bc33184f49bf309b425145f38df636022f7c5f30cc617ba6facdf51f76056479a4df582b605547954df38dda1b426f7c6ed104d37b633f86d69bd70b4413688949bd30d4c8774de59bca3b2475f81571d8d37966f28ec302b23b826f2c15b02aa3b026f0c71104e9377e37082f49bb700c402e8717878e189c38b4dd986321d423cac28f0f29375e3498dd58dd642b26e9c1151db5373e0868eda9b97372c08981191ea5372e7b3810f1f4903ce0f5912b01e5371e1ab90d11b870e146e0c719106936f61a086d09b730db46dac33f072d36c62d585f080131c6c3da841107ce002402e4daf854636ae1a183369b4f0e7c20383e69b4b00f403647bd8f5a1ef222cc3ad08b1368e34f844492f7014c4bd4da1899e36761dd86749b3709246cbc1a50451364e1dd845a9b1336243c94d8f81a6033c4874d898e0e14aa6c3c52b1b0b42d40b04d818d7a0cfc3684d7f8c6635ee34d84429af31a9433a4d778dfa42126bac401087535ce35284f29a431a7c1b88d209adf16ac84e4897889e427402788969ad71a942774d678aaa14a26b1c3cb07a6009a10cc01b043135861ab83869abf072416447e98fd2017a6adc06b0425355e1a6853f8d3614fa1cdc1910735355625b85a09a9f01ac09e4d4b80d60fd421d4d4783a2113a6a2cf671eba055c7894d3f851e033415943838d420e0a69bc35d207d34ce40d8779240134be34890b89a4f1c2c3e74d218de20fba68ec6f319f9346e37f87909a2f0a1c12c4d158b5619d267dc4cd0aee)))) (q (q (ReplayFast.packedGroup 6 0x118435e83431ef20eb485c84910972372430a904920e137267e78c8f1a1714545fe4c898aaa31ea621c6bd06f2424a3bec511155d08ae35e8343043a11847bc822b0772423c12e807708f211fc74b877d02fa05ac0b48dab051a199c27c8bb59d6a4334531477d88820874847882908c20ee41dd83ad0046007c070822b0d7a0d0c7bc825d08f211fc74b821508c605ec197837906ea05d45518bb51ee218546218c871622034c85e908d0efa13e435086ff0c723202621cfa11a1640e42f38642976b2ed46218c8318d6323c6488b151f76034c262867f051e42f483c87770d4217242d28c889887118c7dd906b01a6061468584fb1ee640e42aa86a118852a8e7b58dc921aa19d447d90cd030a18543508a91155218d455185550c463f627b5ca9314be2a745528ab10aaa06147e285c11fa905ee0bd8f6b0c2a216c6428519211a03f44c04f7190b641b27b5c85b191e146483c80fd13092ed65e88bbf178a2ed406985551ef617047c94f659526297c54e8a371fa22ac274bc3430d7a1be471c86d102d63a5a75ac0d31d6a0592685c0d3030a3dcc7b68f6b1eca3d8c7b8849700ae101413080ad815a342a7d0cfa10ce93eee33a8fbb0d8a1daa115c2870455439e1c491ff0d5908ae10e83430d7a08ac12e8333039a43268618461075a3de430a90c90972435e8259070a0db18545dd4f798de63de4458433386660d0c12e81410d7a430c0d88461075a11048648477097222c47e78c6b01a6204c15b90a50fb13eee836867509f23e847dd506d977e2f145e88bb5172a034c2aa83c31f250cce861846102ce05bc198833302820eb41dd83b910520d0c35e908f20da432423b90931162427475590d50cea433430a86a515222aa454c8a351fa315540c283571fa1435632b84f9219b185454c8aa70a0a2a12864c4910d8e191a836d0c308c20eb42208a9314be2a7440987d70fd641b2861c4bb101141b60c2906d21731b1c7bc506d8922424c253906d156108ae10e84610046059c0b783310282007c07083ad077620a41a186bd088208c403b824d08f211fc1b18d871c7208ac426c61510f61d0c857881310b6319a115d093216e21ec1158743109a31aa85bcbbf17a22ed485acb21216a21ea849c6ed07de3f7e32b86d09b0f191c37686f91fbe18545488a5b1552361c54c4fdf9526297c54e8ab11b0f13140c285551b0d23ee30a8a9890530d0c37d8289105223ec7bcc4770c8d23ee35e88fb06d63a5e32f8daa90530cc48fb478187ea3a5a226c6771051092e376844c848f067c227421d843a42ac2a483a909aa19bc332865d0982038c7bc9083048e092a31cc5a90c46184a123c5490d76093c117819f06c611d423e86390da2091c866424f849e1be437986150f02424c37986f909f61e0268dc35316f51e0662b85f58a223122127c6bb0a9223ec8a38457042a11043688247049e430c31284b907f247642fa86151fbe346c27d8b710f020d4c6434d1b96be316462983530c46346a7efcfdf17753cce0cf83628497115c12586f91e663e34013819f06c611d423e86388497152435d86d1048e092c31290cd1e65420e8558549075219bc332865d0982038c35d84412106085437686f70da20fbc221824b069a18844e6844f0c2a346c27d878196e21e046404d1b96be314c3cb85a91a351e0614887970b521a343c050838d76152407183a90cba19bc37686d1049627342278f339dc218547994f79843a42ac2a483a901c608547bc90b90ef71dec3f34b61850a09723bdc6fb0df21bcc86490b721062d8462690d506a61e343cf877aa107435c1a987970e1e20d414c9082a1af13fc5c247e7a1723de433786650cba13042a486bb0da20d1c123824b049e18943f350d596c2318c1a987968fcf43242a484570fce4336323847506c51f9e8a387e7218612e4823c3f90be11f9e10a90470fce13ec5b983531921411e5b08c6306a6411a864d0b3177d42e67bc866f0cca1974260854921721bb42a486bb042a1b441f7844304960d34319844f208e1f9e27d8b7319121f9c641504798aa2d84069829106421e3c85287cb056a170426d47e785221a342d287e69ef33de454e86f9208e091c31250c389221dac7af83dc91f70d1c47d50b98dde2732855c54907521354337865d01c61aec1a186d10df242aa85bcc6309fe3292855c225215542ce27d8baaa1571bcc22b80271f1a41e4850c615211b4234624909389fe3212846c511211713ec62b50878a22321a83cd079210b3134841c4ff191d41e6288907789f63182835cca520b314446484a6394c62a727c6c3d503ae0d8a7bcc4fb15110876667821c9cf720745254ccf8df215244e6453b851239ea10ec141042a0874667853b029e05bc7bc8f8d0de6034c82c8b7509fe14545ae8b4520e621e27c6c2151ef21bec52c8a9d148e085437686f315422a7c1a9867f064a1c3c41a86d90c462a6c2d5909d08ea18e27bccee11f1a18547bc8b709f1b2dcc7bcc0d320b11d3e0d882b68a77333c10e85490d76053c29d86790da2091c125864708ea0d9a29dc1710a92115c29d874f20d611d47708f5f1a9a3de425c8f8d0c2a41c6642851517f13e366488c8316e62ff45df80d307860d4c7c6506b9ebe12441ee8fb9850e1daa3a7c14102e23b8429d85490d760fbc32b869f0d361a747bc86d1048e) (q (ReplayFast.packedGroup 6 0x26848a5861522a6034c2a491510c32287c4da90a11e5a05f40c28a1122af12ec2ce51538c2a454430c90e114394546379914f8c3228728a5c24f1ed2452c30a8549139b27348a1514b8df2451e30a91438a22268e30c8a10934326844d1861d15494506339833ca27b1a841fa84eea26f06140bf890ca25312e431f49a18c2a18644d051058d26110a5dac681176943260238088a17306dc85bc28f05613da66c3824f1ed227e26cec3b91b393da66c38f68a157185c30c89fa9ed3093c7b450a18d7a275c50e844d867e11322fac4ff0be9424e30c8617133542160fe8640a10705f471c505d9ed227e2619c33f05460da419b49f99866187430d89f89867286c30f8c329f77289430f8c3c9ed3185c30a861913e93d9630e8a129ebf268c30f8a7a9a2f011c041424f8686022c127845b003e020c68b4e97851e3a5a79ac4a522d53cbe139825488ff0a1c23f4f2d86ae3eea795cf291906186c6164f298c2e185461448299052326275dc6170c2a30d275ac25504b309640e5808287770eec2da4eb1850e43f274bc1b1056139d61098e298b3e0972127c24f0116361a704c14101c537261d6845a9b0f091c22d4ccf89aa05441d4473d8cce1cf25dac5f70d5914d61bb869f07dd0cc653c86171549093e12784cd01162134198861509de13dc33386570d2e05d46d5853515aa1be430d8bb49887436c26d4bb5987a2a8e2888c2c8663093c266808b109a13bc27b86670cae1a5c0ba8dab0a6a2b5437c83310c2e298e64c89c38a22320a198cc350a2230a2127c08b06861af412788b10a8e0cc430a861b183a13ec61643318662185c62a84fb19050cc661484fb1831093e04583310c2a20a412784ff0a2a1be42a38597097a2faa414c61b18790cc68468547029e0cc441448698c2e30d242dc6a10bd521361d9845a90530ea43398daa8663022c19883a90772116a127c51109fe313430a8c48843b10d4021843c8117022c1278461077608723f3c75d106911fe0e68254843b0eb482e408b81160d0c10e847f1a2d094e75883ee843b022c1a1821d0976213471c421d81160d0c426824f08c20eb44148023003e03841dc908f08821f9c129821c909b059c0b5833890530d0c23c8d1684a71af41a188b1092201dc129817102ea422433384f92141094e1a183390282213210ec08b049e11841dc83430d7a22c4847821d02e205d4844866709f241e210ec6bd068622c4621825308c20eb41dc908f08820cd419c828d0cbe199c0a0816f043a13e4248908500ee42dc0c28eb48fcf093c2308023003e03841d683b906861af4458808b211e20a40b5817102ea422432f8667043a13e43f38a6290530d0c6218461075a094c19a83390cbe0a8c0b3821d1eca1f9e42d88fa8ef71314704447b8c2a321219dc4ff1899094e1a186bd0df60a2412a825908fe094c32f8333867605c419a424f8686022c2a4814f1d7508761a186bd08f218f412c41ad80ee2052045c1ad011642e20d6c21d011606b210ec24f0976085410e8071011601bc4e1824f043a022c19984b90c2a143c453433380e201bc4348887065f21ec4e08eb8849f333c10e808b0a92092419783330752038c260865d0cca19bc23d824f0fcd11ee10e82150ef621a2199c21500e201bc4e18f5f1a9a059c0b8847b0fce185446c8893066622023f3c61510c911ee038806f11c621a473a88870667061406983531ed10cbe2a4808b0dda0cbc1d48e9321061f9a197c6bb0a921bb40b88f352125092637d82890c8d022e04584bb0492022c2a58e968493022c2a5809582ce38e2045d0ab0116025423a846102f70eec84e4095812a11ec85591050115025604590ab08c20eec1d69128811742ac045847906860a1c6e4825c81170924855908f043a05ec0458011012a01c4037846308fe11ec7958f2d1e5e3ca420284af0f82460c26f83e682f7092441490ab211e0d0c35e821d00e201bc22088b108c2008c00f83b907760eb462180e1092209340bd832f02d605d489b8aa282f71184011801f01c20d0c1d686bd116205ec6d5828d08c20ee4847806f02fa38a45da4249849211fc855828706861af48648332849342ac8928d4d1052059c1a186bd043a01c40378441116211841d684910492361c89bc84d119a144447050ab829e42aa56ac6bd15a944c60c2817f13012d861a38b608c97192c36d512d875a1182894c363049a1242892c01f08c1448617f82eaa23f02f406c511782ce166a793c6eb1e4d44560648feaa2271a5c84784ef099e118246ec67711b944462678026a21f185463a510b8c2a31ca884c28704b9441623083bb20b9440e34583570db1440634286ac9c1316a43408e08a1f7152c875c6f9139942c68588812a1ab09d4115d0eb14950876115821d21714336230824787760eb484e41ad845e06b412350b9845e00942304e7b9cf620c2838c4d1004d41ae07f84f69a171444685476f851e1dbc85e50498cde198c2774fd986ae3f5685e90c10db13f461e78d6e9f8b0efc84e4fbb8e2242f27d0c18502c93e4e27d8c629a5b144c6964d67898a359a7b5c0d31ed53dee2ae8dc69ef3009c1558f7189a219d2717ce2f09b532ee2688105197508ae143822a991332246474f6b830a42f444183888457087423083ad0776427410e8dc9045538a60b581691c5236aa6e4c24d2186) (ReplayFast.packedGroup 6 0x467273dce7b1bd924fe27f8519127d495e27f851912e1491e92385170a022fb283ac80920e949565d685011291494e2a784b70b31494628a851911d9493e28a851912ad493627f851911e1492e28a84ff17d5492635085eca48f256427e8972940b281428088fca48b13d40bb84eea4871bd487043bd877a4602920c30915d92e0e37e8b82a47f153c6c5523d897a486291dd221058148e61ab8384a45f0f1491752378ae21bda91ac83122051fce37787f2a467370436c523186ae1f9c8814e0b8d2a382a841c54f210548be1e18be08e27153c38949f18c3627c2916c61b13f939fe35086750b6239fa8b9c34d22e507be2d981eea45715745aa5229898a2d5640d88190fae40f45aa852aa44f0bfc8fe5223897243da8fec6fb23f948860df81cf004d487e35181f10b620fcc2f8521d851e1a2c39a521b86262bb290cc3f508691ea635287a8a42f18645e25215943a186464c521380d610ea908c1790ded483685790d2a417187430a8a24a413185462652078a3213fc4b54d279a4e136a8e8d1d10eed268e4d18c82a3f31cac32c8562a3e70a3c3488734a3e30aac8af51ef861e1ac28f6c3190d6147ae6c590c1216d47a62aa855712d1479e183835ea3cb478c1c350cfa19e478e44182b2a3bb0c3c3aa51db8fe210028ecc04501bd47368e68be50a02254a8eac4cf07e20ef28e9c4cf0ce9410e0a09042a3a342bc29551cd89fa145c4b551c99ac642728e3c68717d147161e98362a383133482351bd87ea10f20f7c1ef0be11ea618190f28b8b17143d483c6a37714ac8dbc54f07dd46d635183f50be146ce0c38388a35b1a748bc50938c3226b27afd0931ebd410e2629042a2e3007401283d89a0b13146824c2da2e230b28d5c1d306cd469e1e68362a32b469c8ca51a98a22145428c8952a34f144c28b8bfea34b2c5c2878ae8a343022c63d519f851e1a1416c519d8d022ab28cdc4c518d929265248a710a1e2a7a524ca490a2a29aa8ccc51515c146564c3850f12b135266a4919509fe14545f2519787f217ba8cacbff09fa313a592c67f0d0a1a045925193a3262a5c2a88a8ca327155c2aa8a80a31b460419b51898a3e141428d894ea30b4614286852117c946164a9850912d5460615482ab004d1cf639e9178a2ff0db41ca517d92e211244ae517b88c2123a8bcc6f106da0fba8bbc6790d7a0aa42d78674a1b7436c30b861913f9436e513861f187d42ae86d852a9f7742ac7dd51758d4607c42d585eca2e714ac0a083369b87370c36c51718c32185c4f9516f8f3e0e228b6c23f216d44163759104a2d32c6c30d8af2a2cb06040af4c2d985a187c50951638c3a276a8b0c0cd02fe3cb24d2c6191349457e1149088a1cf0614873515d884a107c20990269893157462451538b5e070422751518b5e0714227514f8d4219d28a1c61715e1444e0c28d6096ab43bc0a08b549e673ccc11450cd8c4209cc3224fd385460cf23cac3570f2931162618c449e6716bc7994a038c2e29f24fcc2871a45273602783dc889b188c34386d6811718645064047808e433404589cd008e11344fc8fd32286187450984fb2226280a8a1d1431905452e0128228a28713ec8898c54889b11347e989f8889b298c7b2844ca1d7061479650c38c3a3262045c047011611724e6c047219a2734861808b008e3f4c8758615229e186450884fb03322802875c6f321d318548a749cd808e430c0458615219a43a48758477139943ae8a1854b0b2d43a637c9142a187011c22e50b38df218fa7ecc0cf122d3f4e230801f0102430a7c9c6570cb617aa7b4c4e91e3d345625e8642967b12f42cc47b78d5e1eda023cf690a92011c3768a17829e0de41d4866507dd2776147868f0b9127561b3844f07aa2cf24e8c2730c8d093e85b823f0709011e7b4854921d6011a0d7c1b1089d011e1278f690a9206bc33c85f3008e27448a989d493a33da42a481af0cf217cc8a5804713a227742a486f30cf217cc0cc86192165277630c8bce93a3093c7b485490cf217cc4ee86f3033213ec4e840479fa6034c35e824f1ed215248a58ccf035e011c50b8d151f2645443798fd90de618648708b149fb31a2c1ab90bd1fb21de4310879f21d219028a8c619191d3e4e50a89e50de613f4856869713fd345606986bd049e3da42a48ccf008e06147968f931a2a1bcc28790ad0d3218645734d158d7a143c6a48ae9054634527c9c50f09f6144c4d589e31d8623b250bca171f2645428acc69721b93e4e30c8ca50de606647c9515194521bcc27d8199140d3f4e35e824f1ed2152466781af008e45648a88fd314920b542668697115213ba8acc99f0a1e26628a9c619177d454630c8a9c9a2b19e468a4047879e12e484e8671008d452e0d78f690a92093c28885152296342c30c89e4a2970f3c25c8491231610fa50bcc910c32285a850c4cd1ad534562668d6b0d4a345445441a38a22267a023c679079e124484e83670cde198c02381a2889b187451241af9ed2093c4d090a10a9206bc8a5844d01a615248a8861d144e28944db86f31e5a05f40c291571425454664d8c9916361bcc796817d030a455c641444da2a2187435e8a25089a276a8a8c6bd193211345e2514ba29618748718a24a297438c64c41af8a9206bc8758f658a223d920d7c5490a2a14446028c83097206ba850c24f1ed2))) (q (ReplayFast.packedGroup 6 0x4d5e05b80eca6ab05f4654535388ea37227d8c42b082a3ec29a8c1730b354d3e21691d6a69b00ac02e534b80f623f29a1c29706454cfe386874a96b7009401182ad0eb103ae5ad80ea901f00fc06f45619902144464a401787661002008c80f07d2004400b85608f5710343d542dd80a6015416e533b868e0a1412a45c78716191a264d15b0b8e132495053378a8e15b41d449fd81fe04f23b0c0a50ec2017a4d6c30305164cda0f2c04f03ca076a4cdc9ad13de266c27f89fa93ef063465449ad933627ec4d686630d4227dc2fb85fb13ea278497a844f0a2214644f988ef1a4601ac07c8203031a04f24d6c99b13f626b428a89e0935b266c4fd89ad13ee17dc4fa89fd267614444f9533b80d6454c99d8d6309a203e4867c57309e512be24984ae93fb23bc4cd851913f5273e0bb84f4935b266c9a189fa93374d2c4f78e0d13e61d4499f899b06320c1418a88ef135a273c1478dd713fa0d5c06690cea6971d4418c850111dd4cfe99f89fb0de64cfc4fd830f20c10fb618781d126920b0436483ed089d4d26338844ea67f4cfc4fb85f713ea074422786710a3223bc99cc30d26714d1e946802701aa0b0a859c4bd21654d161a082c6a687144427f851913e627bc47784bd268301ac8de42fd8d320bf299fcd4720b90bf617e86b0a67b16c41fb85f0a67712f421f533983a2454c82b844f058a0ec402680d5004d4936339866709e523d628c851111e9285650a851311f928169268a04a66f062c1b78098a65b0d14996533583624cba999c4d109e94cc619f91f706714cbe22785ab0c6a2ee217bc2f721c94cb617b87d2a6570d1c14486fb072d4ca614b8815069e1d0c8d783228187463406180268ea71a2c3a94ebb8bae174480c4d118d16344486848299d7620a2695c0511a5539ce2328e72a64f13849504da78942369a992c49509c6369a991c49b07460f9a990c01f08b546de1a691b6a63f1bb41f74e119c2220ba98ed0c104e94c6e6e0929ca6330d3c98a531781a642f298ac29106453b960a091e0821f043c0868ee4a62719c433182f0a6230a442e4530f852e0d3c16c530d8df60a24320530b81060972984c34905360bec1614009892a0022983c10d254145fe378917ea4830d149204def8d7237ba982c6f30ed5373e2a38dcea5570d0495553038d321bd48f34deb80aa37aa8aac05322a93a260678e88883b1074018805c99cf01c467353018976116a8b7c24119e245ba97fc2870392084a97ec6ef0b41167637785470b394bee026909901b54be62d883f8a5cb00fc036505fa0be4b9428c8b26a5cb1bbc70a482d869220b282fd05f25c94bde0bc859aa0bf417c18c8928a0bf417c972cb2725ca12f428a8ae6a423484429f52f5a13a454c6b152f381a609d282fc6ef20bd4bc61a486d0a5d701341ec52e5a5ca1bbc31f52e5a5ca375c59352e5a5d61f4497252eba5d61b842cc52efa1e24bb68538274a5d74bac2ba816b1d214bae3498b270d3a4b92567cacf0d594ba637786b90da116762b6859ca2ff0cfc8bf51e3a3c64a72973c6350c7d4b9627f8afe9a8f16ac6a352e380d603fc09d52e18aaa434296fc10507f613d296ec2ef03f20bd296dd28725254b6607b82f0a5af03fc5a78673196d4b563328667018d4b4e1ea91aa8f2f086c3cb52d186ce113c2d683d8a59f05ac01c52cd83fa0bd2965c2eb03ee113c964c6710cc60bba963c61924a14b1628a84ff17dd4b0e26284daa583153c2cd491986a6246295fc6a501fe13d295ece050b5607c495d81d30f0d4aee35185f0a53f03f409e5199a33246928e9d29f17a5400e2d7844e9fc71a948e9425b845e096a771c4ff0a2a2e326e7c56b01c5372e7f18f470472400a15ecdcb1dc6373c766427f8c2e273a13dc2bd04fe09ea95cc56b0b354ade32686daa56b187c30c8b9e9ee31a847b852b382f20cda958c6c90c814ab635d92ac934f0d5c1a989a6a55f0d4c19152ada50e35e28e0c34f1475465e33291c09af313346bc518fa492465a88ec04f213909fe88e918f046a09fa955c29d05854aa61d68026a54f144428a8b44a54b153c41552a381da003439052a1816203b2059c0b30071489691282f0a333466428d8ae08e231c4415843bd8ce619c41de5295820e0bc2514d2951451309e3458c26a53f2e241a78b2aa53b0d4c1c34c45898a311294dc0b71cbd1d4e85b8753184d2b86570851115d14a66608861717c14a5e35192870ce92b669358ad8a3130d4c55b5185a312461294acca504362e22949c6a51ee14a46227867105814a3e28889e4a51b0a7c1508026a50f0a9494351df8092477a945c9ed0a1e2852944c17702794a1e1538026a50b3b7c2748efe96771464288895295b32cec1ae8ad8a4ab40442c48fc8927f24fc92a52819ac649d635284d1054e19d2939c6d925021b5a71fd27324e915fe0bc857f02ee38fa941c0fb026d4a068818353157e155455e527f8d4a43ca93ec0ff05d52aee1a98357157549ee93c8b970a1e2f0293cc51524ef14445c85275982a143c64952738a2a49c62888c00a4d3440c93486d8a4df0d4c190493b869e24ea8f4d1e912ee15744b5526d92fe15444ba526b86ae49a61a98ac6a4cf05e40bb82eaa4cb2edc2aa8bc0a4c71cb4418525f817e030433a525d85220a3c55f4d339a66292a92dc573020e13e28cec6ad1496) (q (ReplayFast.packedGroup 6 0x24b67388212923324644964b359ba63f2256ccad923a52afe59a8511157d2cd62888ad106ba2cd27a7c117023a047c7a7433386860cca7bbccc507023332720c51101a6296250ac0d314c127ee30d89fa91eb23d450a4cf3820e35ca170c6ed256503662f486350dda4e842f48401004a07d41ff86350d3e0fbc0bb816d01b201ac181813c81b34e842f48401003e0ffc06c8e410ed6020a06cd3a10bd218d4200802503ea1a7c1f7816d02e605dc871801f00460b840fc81f725ba026414d80d9127e33e46798d319e4a3d9a679c3811e4a3dfa170d3a10bd218d4200802503ea1a7c1f7816d02e60b82502cb771f2122de45b8f9d08da3c7245bc47108ca3c6a170c5e9080200940fa83ff0eea22dc170863b03fe10fa170d0e3003e008c32382570862084c17082f90fe203645028cf31a623ddc67653a38a26323a9d0c5e927421bb431a53a18bd24acc31a539f89c603c29cec4950b121034259539b809e0f7a172c09b05c94e6602280e0a72f01340704e9f84de1e62709c0f909f1381e05384270966393c02e45cf8b9e17442e98e9e8b9f384c2e78e06a6ff01249bf4e4b9c96103c2148cd4a3130eb41ee491b831a166248cc91912353f660698fd8957f0d4c1ab8abe975f0d5c8c44b6396c62c0c1a78baea38f1a248e353958c3a186c4f051e78d32479a44bc89707ad4e4e0f88210a72301ec069816499ef33dc6c5538f850e076a7bbc239046a3dda9c6c2870c814e2e1458d22a3c7199c33885ea8f2f46bc3cb4f618522478a6facdf51ec14e261068e0503e93a9e3338ea6a70f3c2c2df8f168dbb1b2436e536789721b3c36483cf09220d9c902876aa6a3009401182aca4db134c9b352338692072412a429586a648cc94e40cb852a032c1594e4b99ca392c757521b8d8a191a725c4111d35343e0b58cb6995b1a148d190b698cb343c9914abb8d964dc46834065819e019433d867701a6390c4868cad1d112a2e30d8a7693ef10ec2a2843c883b029c20e40658d961b347258a4313ee0192521c19124350196725937d24da392c365865f0d9a1b140328337031a4d42032c6770cf62a2c9368e4b0cae019463285751d210196771926d00ca0c0c7288353148501967718065157639f2632c677258a319297bc3031cc949b672586cb0d8a063497b4e4b80ca49b472553738d0a2b3a725c6771a92032436693712436374493d86570cba4dcc07e8e4b09e60e040bc8e7ca4db0194085840300d6339401680610e2a45349368169254235f2936c06b00ca3744064813701fa05dc75b858524d94e1633d8677149219e494581b72097412c642536f8cf619dc0698a489677412c5fc41a58c2a342a032d36f034a2cec03285150cf219ec68586151d094dce07e937326e2082409c4b3b96764dbc9bec6cb0d8a4de60c68e878ae6166a59dd36f034a019428a8b3b26f2136474353798d961b149bac597240705b42d04e87a6de069433c84bb07ae3a1c08d93711b7d3a1e9b781a500ca145433d80d31209019633c86772406104c212842b083e3a1c032919509760f5c6688da526e24dd46844065a6f20192743c6791d0e337474a91a580861d92032c0c90cae19dc32e937300ca4df49bf9387270a13cc09c8d71060608048d28e0305a205e47365387826639529c2c12b1ca94dfe33c8764a6fb195c32e84f50256395a9bcc6cb0d8a4de42b98596a6f319e432b865d09760f5c668859f1a124dd4093859109e54dd60ad8dbea40719dc33d80d314e106969b79375034a4dc432b865d248a4de432f86cd0d8a4df427681790afa0bd4901537da6e2195c32e924526f21b3436284f3020e05d4959920389b24df4216920326fd4df636292e6a6e3195c32e816d02d213ca0d2d37927064dc40d2937ca70719e465693818a3214449bd85f71301069626c8cad033a06940f686790d8a19dc33d9381085a10bc323828703fa28546648ddd023a24540db898ca7031b3433b8e1f1bc64dfc14582551c7608cc50a537f8cee19ec18d8e54a6fb4de432b865f0d8a19740fa810709e605e42be8cb703fa43f29bdc5110a32260a9bcc6570cba0fd492253778c3629f2971c30325c54dce32b865d01fa4dcc2795375a6de195c32e937501fa13ca9bad37100d60324276937382da04da9b8c65d0cae49129b7c6770cf64dbc545c0d315154dbe33d851526de034c533536f8a3214449b79371195a25aa9b8c18d24d94dbe28886cb195249b2656c6cb0d8a12f46568ca8a6db14644b6526d8cf6034c5414a438cf6034c52151e9a3d249b44c4536b8d460bd282dc30923f91cf60b681670e793cbe82d879e8a6f0d3c81d8385042a3cba1dcc3b90a6e11829b4c6f1068e0dc41c95367901a4d960b9839087b700741ed5363828e46c22a1c6eb0a854b6e96d8026a5671a742be83eea20b082c106806b06353af60b992b285270a4c15947bda20a05e475e4451874211443de83c6a6c300f4042535d81660eb401c535986ba0a5c1904f25a6ba4d64792535f8ee209f23e9c2f90fa54d760ad8f24a01f403c2e98ff0a6b709b40f44b438d4207bc99e80268e2f00c41d0846d0e2e4d6a10dc21b167e11245a1535b8136017a6c1c2ff03e2082a67bcdc11ac133ce67b8d8302b633ca67bc15902aa33da7b0cf191eda055c7b04f259e620554792535982b23eda6e9c11f1ba5) (ReplayFast.packedGroup 6 0x18c0cb8091071601b49c38367003e229c4aa81450ee21db48e187210446025c2e6904d1e31051678480a9005e3c34130817f050102460178f0d000e3afc79092331e16065c139820b1c623c24054826100aa042c0958f0501221dc43a58f1502e205e47838f1f00e213848c3875f012e12741118f191e3617344544091805e3c34130915b2386078c11182d10b9a174c78a8f1902e20ffc46584dd01d9018e79080071d7e018c0488e0520a2104c78c40918086104c3b28f1880c73c8420f8f16800f3c840178f0d00c6028c784816902ce05ac7828f071e2a0b4413882e7028a1ce483d800722321c6c3ab85cd26b5018e031802f1e1a024478c85d3082e00441368f1504de465413cd12722cd0246138809084df05ac0ba8f0902263c12048c0911e3601d403181e9805e3c340ca8f1f0856459c38a91bf229a336c78a817502e23c1427088cb01d902460178f0d00c60244201842d1e2e00c40f48f230242098431d8f10824309c40178f0d00aa45140388f0702de05c409041e984de1fa2048c3b3005e3c340ca8cef19da22a416690810b9a024478b80310846017c38a913f1c3a3c3c8478ce3099a053c73b409188ea2132031c091032a3c7c250849d1e323c6c1d980630806108c78b8475260212fa031c091032a3c7c2508f1900c61c541389166832b00bc786817702f205b478282791e2904862518f14812f025c0178f0d0ba612840f48f1f02ee05e4782808f85a23c52031d13f00c6453404b802f1e1a023c2e68e1d044607a478781950026048478282d11e2a05ac0bc8f0927523c7a090c16f02ee3c1c78f849d1e360ecc1178461063a1eea047d14d012200bc78681211e2a023c78f817702da3c1413ccea51e1104860b5817502e205e47848f0511963c7c2b4849d09ba005c78d408f8122025c0178f0d0a9e127478d83b3002e128c0b78ce2805f18c41389261005e02a405280519e1238c475f402f9e2608040fc8ebf1e161fe438e870d0ab63c540178f0502d23c2474c81211e1e08c46cb402f9e2608042ad8f1504c63afc3fc871d0e1a1b5478f91bf00a200bc0fc8f0b1d3e018c8a6808f05a63c8c784816706aa232c13c8e5304663c648208f0e8ab73a7c8a6802f02ea05c48ca8f0511963c6404780ed1e463da446f435582d2059c0b582e71e0a3c1c4658f1506aa0d3c07680710292156c8c3519582ea05c40bc8f051196394c78f4e9f8e2a18c43fccf2124c202942159166805f4654017475780b601840538423082e3c7478b90511e3100be785802f24c10b9e0b481671e0a1594783402f8ff23afc01782cb014a016c38a914d221a3c4c1738f050eae0b4c74f8f06a21b05ac0ba81711e124eb478246d582f205b41698f088d6f09c475f8e311e1204547828f1302de080410482071e0e3c347888f0b00e201541368381015208fc88642718d6e047c0b48f08811f09c40b58f09011e044c318c7f91d7d09c63fc8ebf04e201c478381671e12044c16942719d7e3c5413891b902263c4c78481fd03f205b47888f211e163c7c052802f094a1b544bd8d2b0d66105c21184290c623c6478b8f1d0b9a41428dccebf1e2a09c41698f0902ce05b47838f1f094a4ebc0178f0b03ee46e40528f10a75f05b478f84a504e2014c8a280a524c34984788408f8ff205e478f84a502e23c1c75f80a3011e339a9d6c2f31e0d0b4e75f80a31e2a4984788874b0ee246548df82d31e1549860fe8f12a37301c48dc9260811f3afc047827104ca3c54788816b02ea05c40bc8f091e0a232c78f811303ee3c2c017805b0e2a45349d4c4e10ad1339e2708ce69ed34ea42f48f691e314ea626e80250802138c78c53a78bd210028dcc02f275138c607987f984023c4a079c0f31e1907ae3f883fa81e705ac78a816904da05b40b38f051e3e0b4446587f90e72446471893a6801f014c168800f230e46e48e1801303d5003e006800f01e54eae608850f191d1ebe24b87aea7533c4c0fc8f0a8ebf1d7c83d80f101da0b4446581711e294e9e9198f0aa5471f043df915b254522e63ac88b89ed305e47b453a58026078a3dbc0a700bd0fa63db83e8a7433c4492cc2091e251ede3db86009d3f059c78447e98ba21fa474f5233840e3c4a3f4c003001e1fa2916c53908c1128e78286b709451b863708634a32b07e47894b6b96d64c520d3d1a9232903662f480d9034e48b420041a7a46645640d3523381b217a41fd922d804a48b40fa41a781b217a40d3922d86f618d28e9c4b9202f0f447cec069087d3e1e16090e51eff012c06d47e18fc23c9647b861f12bd34c630e922c8fc318740d4c61b11dd069e06c92590dda17a446f81a700420074738817502d61f840d481fd03fe04f406d82c4835317a449688df035239c43b5844f20b924b614392328fc3036492c86ed0bd2237c0d4801d1ce205d40b587e100d604f40fe876b089e020c12b905c8fc30fc492c86ed0bd21f840ff904d0c8d1f8646f8021003a037c06c925906e60c6c0b881790da617a40b5892d0c760a1c8a9831b07e21374040843f07be118c7928d311f0e3e2480b80ab0fc135167928d449ba70b8431a4d1b9a362f1a4ddc94b137618744e5cb1f17920d3c5be49bb8c3a26a64d38ad306ba2cda4d3c35706a62b024a5c94b135226f41ae89de9297269c4dd834f139524ee48c893b1295)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8d48064ced8d4213d2673c61522c5176e2d486230bb5336e12e8257068608ba658c34723fa05ac5764c7d8a3225d263cc5150a32253e27f894e98d334b48e64b998d2e47b215ac291056927060a3817f069e43c44e0934296ef18544f54b65a18e0b621cac36905462d921b6c36d072a45e2584c2971021283e2bb8ec293ab20bc41a87790f1a1c6413a929d02aa4aba49dc30719f90a661a98298923319c415382a52391232e379938c91530dcc1704895879e0d9a421cd731ad6041465843958de205b41ca47f9a1de1fc6417878d0fae43d23f4d36502a51f363f883f88f77007401080da8f6f0084012917113aa0f72245c4910a92118424547ad869e0d745cc4799818244423afc3030ebd0c2e37c8349061606444214797a13a16b48bd4723a6ca1c8a3b6c8db03aa0d8a3b1c0450105071e26a84d3038d02ce33d928d016619d23afc6a103e243cc93e80ff0ce61d5e0bc84f28e9b187c30d8a088e731be4822473183964422395d2f522a6236c6b191aa8e4342dc86091028dab0d2494682c68d6f16ac8e2464d85360bec06b82c48ab70a6c17d8b64880b156c202868118d214fc3428405160a0dec2ad44058ab6101433e86ef0aea110a2adc4050ab518c61fa81f10bdd156e33f855b18ea16c630a8c7c8ad31b2436793788acf16c41fb85ea8ab719fc3428b0f0d0245d463c44a985360bec93f44058d061a04342867f0c9a19f42028c47161e31e42548a9718fa156c33c85ab1c0a35bc0d8804f03e206540e0933d141e009c943810525260ac496e86bd0eee0d343cb8b6e8ab719fc88744c787ea36c2254c6850cfe2c3c17c867f0d0231e43428b0f0cfa0a6c0f8922489470d240e487d2880b18cc2024447892244b424644058d0231a4340868516121a0c620837b0fa108ce28c840481e703cc7a08f3b04663cfa202c5010a26313a1cfc39f130e13ec4b943b5876a3d4c08e8eda876b045c0888ecc873f144490343558cca19cc17742f78d761524173c67b25e10b4e18692fe84f3131c9154271a1824342137c2db09c24342111c61516e507a636381e38102123a0cac1cd1c09051608580dd0579048648c893b06ae0d7449740f381e6400411c8fe081e708f411a8fdc810b11e4990808481d70d1417b4097853a4d12049c5870acd024621385830f9a1eda047c27901d9014616881e2805f118422d8549075100461178dab0451003e6d58d97067900362c184971c0d001e051811f00b9000e0178f0d000e3c740288003011e3afc7188f09001e3c7c0bb817902e63c1478a8f07119609b4168807100224554254800c8023003c78f81771e0a023c75f8e31022a3c22007c08f1d7e000c20180071e3a003c085806d00863c5c20d8f20801f001c78e808f1d7e38c47848587092e01440178f0d00aa003c782817502de3c54783826d00e21cac31480930311003e0038f1d092e000c201805100223c640178f0d012205c478a826d05a2003c2e683ff1152137478d8075112902460478ebf005e3c3404882612741024678380071e3a125c0288ce6811f000c00384271e39000e0038f1d00a2000c24b8f1f011e065475f408f805e3c340038f1d0006125c78f81791e2a05dc78282d102da3c240b988cb00a2162408a800d812603aa001c0071e3a01440488f0900063c540ba817102f23c144658f1f022a1384076873b0d6a1d32001c0071e3a014404780031d7e00340488f09005e3c3402a826d0e5618a40078f0502ee3c7c2c380930d6e0622049c3812741003e0178f0d000e3c74028800d04da1cc2006c0071e3a01440178f0d00e2024c783816f02e205cc7828f151e3e1384007400381223c240038f1d00a200bc786809700e2000c0068f0702de05c47828f1502263a8c403409781223c240038f1d00a2023c0178f0d032a1e6478f826d1e2a09bc8b3871f0d6a367a048c0071e3a0144047802f1e1a03cc0b3816b1d7e3c1c78a807104da1e62028c0a701560142047c5cd00223c640038f1d005e3c340488ebf1c623c2404b842f1e423c5c2e885891e46023c0088f19000e3c740178f0d00aa048400b84dd028a1cac39086590f7e12b423190910a4a15e42b18f1e828b004478c83b3005e3c341368f1502e205e46714121800e3c740178f0d00aa3c6c45b83a1095a1f043df87ad0e4239cc13382611e163c3c788819f048a08a204bc0111e32001c78e802f1e1a0fec1ff88a9003e0eac1da84dd1e36122c036807516ee042c07e8f051bd63c540b881791e0e0c7c78f852717ad0246048802f1e1a09b40f08f1504de09e4886409184e23c840f480030241023e03a80711e363c1c00b81711ba50046047801080c710143d34011800e3c740088f0502d23c240bb8f1f0b0e1664031840d09be254c07e8be4811f001c78e80111e0a05bc7838071005e3c3402a81691e1202ac0ba8f1504da05dc78f84030f5d018e0088f0502ea3c540038f1d092a1ada008c0071e3a12540178f0d09c6004478480f302ce05ac75f8f071e2a029c2234011800e3c7405580110e761ad49ce4011822a00bc786939f232a023a003c0111e22001c92c8ebe80233c840038ebf1c623c240178f0d04c202a40318403086210cc78c8f170ba60e7c008809709421d8c78f87b902ee0fac2718f0480c7001c75f8e311e1202a40178f0d04c23c8402a92331e16) (ReplayFast.packedGroup 6 0x4adc9574ba1869e4d0a5c3c18525392df67ba810f1f4d2d662888b50967319c415391c8965f412c30a93aa835f15e40d74af5930218544c24aef8a2230c20d7c4cd0d9e06bc071816f1ae52b3654c818514b529fe3648fb894c7129471a4a41a5da33f2517c6211195272e8368bbe84e314445c441af94c60d241a183470d9e1b247048b39139606bc1388a2f14fe290406990eb1e5a3d245a84a2f8d9e38243648b5922b24d9c524828f17a23f7471f49d581a61df2138c6cf0d922cbc5ac915926ce49ea0d7c9cb16720d1c3678a63069227545178acd06ba294c0d780d30a9e09c413a4acd93960d1c5318b3913aa28bc1ae82970d9e13347618195159a198c71883fb1c022ae42774acda06e2ce255cc54f01ca3442517c6cf1c121b245d08b59157127564e58b3906861b3c7048a6306920d3c51781af0a9e15ac4ea8a7f15734d9c8ac8e3e93ab0a5c4ea8d8a835f038c0a0816f236241cc0d74a2f94c60d2455c8a2f14ee15ac6cf4a2f86921b3c59c91590d922d645174ab9a2b21b3c7048349157214445594ab993962ce453183491572367c2a78ee4957316048ac8349145f4d9c52449cb868e0d0c1a48a630d9e382459c8aef139616045be49cb95ea2b3451789cb15712bbe3678e090d922e1c57a8acd145e2ae457780d30ad6166c0be8f60970f1b3c3648b5916fb1b240cc936723312d66761856b0b2e12dc2784b3986920d0c5ac8b7d16722e1c74f8eab0c2a2c541a1834916fa2ce45c38b591d3e3aac30a877d0d9214444e58199158d3aae51a8ac113962c4274fc56b21f5272e06989ca970f2ce45be8b59069208c426e8eab0c2a2e1c2a7856b1b1620bc41888350ef21cb438c8f3b1d3e2a625c3c6cf0686038c87d8b8722b23c42755c3490efa0a3c7ee8bd181a60aca59ccb39068e0d247554b3996fa1b3c1a18e09099a0d1c5e883a90a9e3c541478f410c2a2ce4069835d1e2d3d0614789a901a63c5e86f90d097a32df45ac834717a23c56569861515ad2f461a18347170e2cdc30a8b38970f1a2c0a086cf1d861b241ae91e10e1e20d486886d90a9e188489484f096fb1b3c1a38e0916fa2f2430a8bd096fb1b3c1a18e0906920d1c5c3861513522df45548b1f01a642f43bb8779235e1e7c98c8387028206146e78c86970f2d6436783430692382478a856b0efa32445c38b29051e0614069834f23c93c5670490fb192245642888ca49c1313342bb8f151d252d6636486cf068e0d0c1a48a631c123d0430a8b9f1e2e29fe53f8b5915ea034c147834f05661ddc3bc91af0f3e4c641c38141030a373c6184e09868e0d2453183430d9e3da45668a53165e0a3c069835d05661ddc81e91af21a247842a78e089ed31b241a48a630d9e0d0c7b48fe1145e2ae40698f6102fa061495c8aee9fc318541a48fe10ef93b966c58e9f105e29dc3c68ee51b9d3f8626e82311fba367c2a78d8b106220d439687191e753f761ab868b0d921ddc3bc903d0f3e1b641c28fd58c423dee13986409ed32bc453c80d321d63cb46148f4982fa4ae27a0cf17186d3cee1478357184e371c1c3909b05663c8e98380a904c21fea790c6150ef91c8e266872289e31334071816f09e13c6e33384f49b934c746f44a6394c6415478d8463099a0d0c36790991b921fa278fc15525393c768288e009e37298c2319151039a0d9c1e982870106336a78bc5771d261a740b883ee939706147b049a99352272a531cf170ad6186c30b8a631e331b240cc4f1788c6367e26686cf01c6367c1c84f0b81a63c2a78ac69d02de13ca789c35326293c465b8851116f53c3e9a1832126ae44ac70e4f0d8cce19b43398e769e170d747ea47e98fd20e62784d10b18f52c0e342867f16053c1e30a8bfc8bb71a1c2ed405184da0142782c115273d3b0e22b926c902f19bc7614307860e205a031c49500c5159e350856684f744ec13d4efd85fe4da277bc09b26993b6e350933c9d9b04449934da789be369a761c4d3232d031600d80c49af31aec6bc4d558d4a496a63ccc79248d2fde2a58d54942f15ec50b4be38de644a22abcbe317ee155c5f84e359c6a4a82751c33f2319386602590d89aff0c646bf4ab183160262557c13125c92a768ad91c3274a201a04fc09f1c312a265448415081a101c77c4a899512108420c8efc9513409c2138ef694bf152c25b83cf09111df63be8ea3155d28de0a6831e8efb1bcc0cc8a8921ba1df452f8913153a1a4c34c8ab1146e3afe2ab8e9e9d47244c2888a9c8efb244c54e8ea3151245643be4da38c66368a6f9c6b91be53a9621f877508793a8e4898a9d0a0a114c5574e9f830a33da74cc3cf15f139ce46d909c9ca7152c9744e31879e41526f5c1f122412a4e33c904494f7152c56a4a6f863214f2489c91315262aba489ca6f1bb2244a537ca7b14de37ac5578e0d0a162a226f5ca7b0a4229ba6e9d2bd1add367e0b7884d09ed2a4e53d851514dd29ee54984bd14f62abc28c891b12252a4e25e8a7b0df2456486e853d1bae348c54486990b2e16645588273146e151c1c78a931ef6297a552c6f90a96455a53dca7b155e15cc27f8a8894f729ec6eb8ab094f71be43698a7b154a22143a88d9f040619026cfc2d50c6934b637c84bd25cd29ee37c861b14f6152c25d920287270d1c37d839299fb034c0af4cef828e31fa11ad0051e92)) (q (ReplayFast.packedGroup 6 0x1f3c8578709102614ac0b1844108de153c03b8a77091a0d4423381531492145417284331d8d119e26880f920a50d469cb84d10176414a056c09f035e0d241a3815f06861b244b08901107220ec485890d1206051c0c28feb0e861c2438090af0fde1e8c5c383870712245c1a683510d3a0fbc2a7852d0b16146c2338493015925861a4809f0686258428f8a4692c3027c0d78349068e057c364851f14b22a3c0bf89c1028e43c451987430e021a9485791af0f460e1c94e834d15420fbc2a7852b0a5a194c193892f8c1e1df2489c16b2565057e04f834901a61aa45248349013e034c0af89130d52390a489c0cf1219057e688809f0692034c0af8511146521be1a9904a8ff71b3436191511ade16ac940475d92c2185c4c847338d4a0fba26bc94d0c2e255a0afc09f06920d0c0af851101a6291a0afc09f068e057c1a48e4082bf0d3c14b868509ba08c42b4878d20764d0c0af838719fe1e843ce811126ae1cb439982d92322099c0cd821f0c1a135c2e4415f869e057c2b4c34f052e1a143c2879f05b20b6c1c38f230709057e3c681552685027e26e83490b0224bc706809f02be0d3c3ae87fb10de1b243678d070ad23f62437c9130f1a4d0c342814702aa033c14a8cf714c633fa3fdc5691d551d7604f892f02be0d3c14b86c90d9e0d0c6878d071c1a06bc26e83490eba1fec15987770ef240f43c191af0f3e40ec9a18eb919de1a2c7b092691b16309c90784a504d6045494d47fb95662a540a391e10f261c3c380883520023c546c5475d813e24bc0af81af0d921b3c6838e0d09ba0d2411883590ff61d744378e8702fa40342a7900492271b3c364879f105e0e1c78a8de890df0d3c54b814726861e4c3808ee48ff71a141a793730d5a05f440d88190b361e3481e854f268637a40a38a968ebb08c426e892f013e057c1ac875d0d0a0d3c14b86c90d9e341c1a487fb0a4217f443789131bd2153c2cd817d253a33fc3cf87a10f1a1cb478782d892272aa40ca8aac90df0a5c41788310f1a1cb416c8f0f05b51fee11884dd125e027c0af8359035e0d2453489c10ad224123aec3490d9217dc2fd8a6d0c9707342afc2870a530d9c8a886470a8a336a1acc34f052e340415987770ef21e0c8d7879f233e4d0c1c3838504c202dc08a80a90ff603b20afc3490d921b3c1a1892f1c1a0d1c6878d07013e057c2af81af06b214a42b480dc8abf2e245268f2d217a05f43bb859b207a48fa294ce0d06920d0c0af86c90d9e0d1c6878d0706fa3e042b4831a86b31a141ab8d9f16de0a3c26290bd21da1ddc3bf85c90e0a168c2dc84db1f8a26a20afc343125e1b243678d071c1a027c26e83490462293c1ab868b06b2057c36c882f106220d43bc872d0e320e1c0be859b1952153c79d8a3e82bf1b24310815f0a9e3dec6e3435981a629320afc3430d9e1b242cb8349097a034c51f409f9c1a343c49781af06920d0c0af8fdd125e0d246878343035e38340af8a2b158e1b243678d07159219fc2b9859b02fa192c04f86d90c424e3204fc1af0686343c1a4892f1c1a057c55e86c90d9e341c5648a2b158e15cc294855f0b3605f42cb809f07121e7c3d08779103a0adc52581b10b7a269c1b38e05089e4144824409f86862b1c564809f1046292c25e8baf0bf617f45618195134d027e1a18ac9069228ac384870b02ca0adc1a1886f06b221c404f45298b3605f432585291bd9192e41a864b0eb914a62cd817d0c4214a43cf8f7b071114a63bc87d70566194c29486091589192e41788310ef21f2440e82b3056e292c32981b10b7a269c1b383bf09b5057e36486cf1a0e057c1a989130a9e28b451d8dc9161a051c3258f1294770d4c0698a2d94621fe451c49138d921b3c2cd817d1226034c36786c90b2e28e428a84bd1459244e1a98f61146228e40a390f10cfe1d0c81e91af0db232fc305891282bf2c3c51d8fa7028e09d43bb877f215e46bc380882502be05f42cd854f0a5a183c59448338fbe1c1c387883317a1192e3c9870f0e0e20d4325852a9eab15cc6794ecf9d9e045c7aa506d822a3b12825c38723fe292a0ebc1d7213940361a98f61070e1e7c3ce8729207a43bc800d0f1152928fe28a8a3e9ebb008c00f80e09e832dec30a8b84818f04140634d0f9a1e1a9436786c90ae6041c2cb859b1ae6493427b816b099e0bd47a090849a1f1b3c3648573020e166c9268d0e9dcb4d548784e89880a43b2528c3fb1c0124be2b986cf0d92166c2cb81af06920d0c1a386cd0d8608c48008a5101ba3b940b4816b09ee4934839892f1c1a12f40a38e891afe1a947f182f503e20fea6bfc31b1eb924be49785191c1a418a528cd7f068e0d0c1a481af0ae6400436786c90b3605f4118900d14a2418c5308a1525dd411685292f294a314545968a51204f051c520c0d3148140362b9900c83af236c0eb8366a01b1b243679005897a165a800c6cf0d92165c7069001176d3f860a38fe0a003145425e8b8e9fc3474413a4d89828e13146c44e118db6034c7084d899b124d0a55acab5147b4c5c51e47f9828e1fe27eec0d31455293e0698a4e9f4f034c51d4f69837a072c0134f49a1324e5a7a0c5e9097a0fea78bc15f0e8e1d0c85290af2155341e34e857107de05ac6834f1582fa4b02772c6cf0d92445a755c0cf01a624526cfd1c1149d344606492e297a3) (q (ReplayFast.packedGroup 6 0x12ec376937495872b0c5ed861517bd2b1e30a8c10958b0a5c34287349587186c55ec61718092ace0bc8442955b0c341674a8fa45e301a294c0d524750c8e294832294cb034c5324a8d8ada1bbc2cd4a7f8ce63c6a53ec54d0da129a624a83e694c70a3c3458357220620bc41892310ef21cb43ad82da94c31be41734a4f86821ce21b6c33f06d92936602861913cd28fe33c86bd22ee3de251dc6f3110906762d7819d089d28ce1bd82e093ff144427f89fe945b05e46bd837c94571b143204a158fda167a3f7d1930fde2a3a4fdc6c50d96165a4e0cc730aaa32124d3c07b00052646021806c92c300ec12e492f9c0a0f72490c6a509ea38043358673073d1a0e3418b02873f3f8c96d423384660e7a24dc49b1f5a12747d7449b8942126c7d9490b85360bec17749038d7619d4461c4d5118524061c184cf20e1230e269802686c71bbc748816b0b35099e746939706c5087e243880a8337066c133821e911f4a14781408f822e023a41dc3491abd209683992488ff713849ab47ef9542157454147eb9892321a2a8c5550aa22fba3ecc515251d038e0a6857901c51f5602183de85d30ba40fa47cb89fe2a323cbc797125613fc49047978a02146458047338a26324a36ec2050c8d194e0b683ee8c1f0fbc090458ba0fa4d5a294c4dd230a2ffc283895886b7152c25d82b483af075c8a88d62864746144b98bed0a3a313a15ac48d1cce12220d7c1af186a187c50e41af8c3a27ea0afd20b2429027e30e861b133500ee04f8037035e3c642948323068600ec5ba8c6d028e1b2406992f306b61ddc3bf8b17215e46bc38086a502bd09c663d8617184900ee01d80371e3206bc63d861508ce31ca01dc03b006e3c641a1814704e2143c5a542719e3200dc1a18a7f16ae185c5c2403b8646034c2948185006e06bc78c83430d9233f43a387430e0242943e590af235e1e8c85e8387069a162c8698d050a9e00ec563873304e100ee15a803b1049162e9798b6c8aa71a1c2aa86da8a572d941c345298a52119e14384668a5300dc78c834709b72f1c30a8bce88d7051c81392f30b0a48343bb4359828e2e82191cf19035e0d2401b8343152a29340a3832306b21f5c8694359806e0d241a38343035e027c191835915561b245308a4d153e061454a81470efa20bc2268ab30fd6162c253861714fa4acc223807726520dec51c44478d9e111a191c349068e027c2a786c9006e06bc54a8a9f0aaa2acc34e83ef069a29840c283231185119e36481cd0a510c8e1a48343149a051c3c687d706460c94329892f0a5d0d6601b809f035e0d2478c8359153e2a54233854f0aaa1bdc5594467869200dc78c834306b229340d78a95028e0d1c530809f153e06143ea8a4d14c20d341a9853f15650d6604f8037035e3c643508349068e1b24118835920c62edc5e08291028e2854262846706460d3423590d30fb242943e582b509b606c470285c1178d11ae2a7926507de2f4a233c7930e021c1c67e858521a50d6e85e90bf17410d66069809f006e06bc78c834306b20d6a01dc4c521a6204c26d850f0aa6183c23585c1007611421adc35b16ea144c49c435b8d420d6a1acc0d3013e00dc0d78f190d420d0c1ad8b7516da0614233879f070e0d64138875f24d5119e26287790f920adc26d83bf0b8235bc5bd4359830a0d621adc6c904ea1ddc3bf8779215e46bc380879f02be051c6368185170e31fc13a87790f3e0d666ab838682bf4c547898feb069a324c636919b237502b61a7878b174100de28a8036813b01ac4fe40378a2202b4233829102be027c0d7834704621fbc1ac8b911762223c0a384c50dba2b4413a90270eee1dfc85791af0e021c14409852b0646058c26d849d06b6027401b46dd868e06bc04f8bb1098a119c056815f0ff62ef4340829104ea1ddc2e485a3206d0d663f7809f015a119c0af81af09ba08c43cb814717e214641ac8977160a03fc3fd903720aa3c7436e47978f2e02b40af846704ea1ddc8d7829106460d345d087ef013e06bc5f88b050a3245444bb8b39107303fc1818cb68f2f02b40af846704ea1ddc8d7829106460d3478988250efe1c0485787ef013e1b240b1807710721e5c23788129073300434e83ef0a9e14b43078bfc8f2f02b40af846704ea1ddc8d7829106460d3478990af013e06bc364879715de131434e91ba8f2f1b3c1e787968fdf02b4233829102be027c0d783470d921fbc5dd8c67028e09d43bb90af235e0c8c5d08f13069a2c4464386a507de153c86947ef813e0d1c364861b0fde2e447dc8b9a8fdf186c056846702be027c36482750e16208c5da87ef18563ee45fd47ef815a057c23382750eee46bc30a809f035e1fbc0a38c6a8fdf0a447898323069a14fc648422384462dc2233c09f0686144495387ef16e24d9c2338b588fdf0d0c364861b1f722d42233c61716e50d465d78b4c815b027c1a48343015a144452340ad815a027c0d783490d52057c1a186cf046214445478147098a0d4423387430f8e058c26d8077149211cc53b84b90921119e11886cf06860d240d7809f02be0d1c056851114b20d4454784c5028e42bc8d788130a562e84220854f1466119c40d872902c601dc237848f14ed119e3f78b4f20d6134423347ef8d522922233c3f515362ed43958a9886a32a3c262814702161aa41df84db0f8e) (ReplayFast.packedGroup 6 0x17ee4a785fb1a0d22e633c88db117242726b5c5ef013e454c9698d6b020a372601388db1b0b0f3484e4d838c6a190a6bdcd7b0d5235226bdc09f0bde03fc6b5c67914a242741e683d522a60fec4904a518b5a29422f7c6a90bde35225eed0a324bd2e3e34f837b0aea0fba5abcb5717b52ade1ff80871e8903ae50f861f186d027e04f8b8f17ba03ac55b8cff1abf13fc9b64ab78a322e3c5ee89f9013e2adc3188f249aaf257c03d88f69a231af45274d0f8a32341e27f896e99ff12f4601d0bb0eea2be204fcb8f17ba27e4318809e97bb2f7467f8c029a03187c5ed4cff8bf62e3c3188abc980703ac5ee851518051f6e31a87da97bb17f407585f7171e18c430d8bdc99cf130c9884cc78c2e257a63ec51f131530e630d861518712fee14d8f8717e3428c93a4a218c3a18545104baf9852185c6414b919d424aac0a09114971f2e3c2fa8baf0bf62e3c354851916762e445e9c51113012ebe5c780eb0d5215825c7cb8f0bee03ac9bd4bab8bee2eaa5c7cb8f172217dc0758bab8a2213fc6254b9b82ce04f25c8c06b060627f40b5816d25ad2e3e07585fd0bee2e2e2888bfa9707151c3684b4d8ec6097259fc33f06d2489a596c6fb0c7647da56dc22504a9163637c858d0c7d2b16066817f1ecd274627f8be68bc719bc2f184f88fb71be43ed48258df227441c2475f8a3214544824631a1f605b457042a58cde3d52075c0eb0c6215cc075875f054a18c435490fb249e185c28a8b908c6303ac15285ef8ebe46a22bfc6c70c810a9607581f107ea18c47538633054a15cc2bc857e854b209433783f51ad503ae35482a501d617bc5758b2d0a122f4a2f7c0eb054a2b1427f8b2c81d70a940758ee3055e0a943548c79167e0a9435581f10d460c0c4988adb069a4b142f788350e320e1c1c2817d04e6082c74680fb027117be36c86210bda4be42f745218a422fba152c2a5114313fc28c88a0935b13fc63e42a586062b6c035816b02ea04f2075c2ff051632c46c1939301d626b466540eb80820bfc0f886a3243e03ac15281da967f0dec29f4b2d94ce17f45424aeb85f2227a56fcba70c2a2eaa450c9710c2a25b2176cce711410a96152836f05d92b1618181f10d462b1256dc30303e203ec1754acb85fe01ac0c589fc958b0a6c07d82f0956f0c0c035818d13f90d8e2b883628ad715ac85049e585460bd40b78daa92630a9c96c4883a402220c90741f383e64aea450d21713ad227e0f886a305f70a6c91240eb853603ac17d80bb05e120960f891b48c9b073c32642fba4424cb20e1c34905364c2417d81c305811fe688190cd24711fc63cc914e8fc7133c73f47ad839e1b9684b92ab0b7302f406d439b86260e6a2b4c35d07674b842aa81470fe10c2e1858c10815b02b4563430b8c3227b214ac29502d649020c1c34d02fa4caa056cab7175e02b437d818306162cec6a4829706ba1a1428883b317e215a43c2881b105e0b6c16c8bb521a21b6407281dd17f6153c3109073198e463a2b4c7790c3a27945cd43b3898a051c8f0878f103a2b142dc8a4a8617060c18585190ad21de41d993170c2a1aec2a38b830ef915a61ae8685103620bc52590d10db2153c31090fb261a027a1d9c78d23c2186c0a38bd712a20644570430b8a3213fc4aa8be703222b2c57091e117b61e3c85293170c3e29b418589e683072d1c5978519126206440c14295868a416a0c1cae1169902b6568835107662adc05692a7034e352493d8b3b0216137456f81851e0d02b6568835115b615a40568ee30c362e2c87d8e9f0a9e1fe45c740ad8b0202b40be8ae103061a1427f861b0c3a228444f8bd5052a47843c7870f0f1a1cb441a879f261e440c6f4838504c23cd214ac141028e373c5eb40ad852e1a141c3904b19ee0a5467f80ad0a561e7c2fb84a509c2051c3c6856326b21f8c8e18e1c8ad31a145688b9309fe2f9c412817d15c22f6c30f8acb23c21e3c3c9870f0f1a20743968701106a1e7c2b487ad261e440c6f4838502c6174430084a50dca38f2565c1411b9e2b2a412c2970d0a412c67b829519fe14ac2e8854f0c4203940ee882518052b8637c8d0695bf0a5c3428387209633fc295879f0bee1e347874adb8df22d1c5968adb02fa186c6838b3e95b733dc2a7861b21f62cfa55bcad11a010ece568835115d62b8c55b8ae109fe0ecc56f87f90a9e43ec30d8ada9a0f12ec2a585a09a0334046044baf975e2b8a2aec5570aaa15745f24d018c2a304a5d7c61515cd13c606990ec87371bf41cd43b3a3322b742a38dcf0ad62014278816f076613da173c54b05cd2b2e0a38bf28f5b1ab4525868515d50d461a88acb06a21eb4596435186a20d3c5d78aea99df0a8c0bb8173001e0bd2648c16f05e931261898cb0958f2b1c6034c2b9b0a14ba602c69d0aee0fba5eccb4b172e0d3c5744bd394e224142868a6697a31a4c1b148ed8c3223b23e6d3510f992eee3dd82c69737186c5ec4b9197c214644a64a4f8cf6293a5bbc17d02c92dbe06980cf12092d9614e830d10592d668718adc96af187c4f34abd957a2f6a5a8c17f019a37824f2d2f313ca0bdc5354b4d8c362cfa568cdd715a12ce68718ae2965f4a9c5a54b0f8c323042568cad1167618546858b2e95df14445fc4a4d95de2932586c54b09762c0e83a8081224a0ad2577c61d16ed2b465618ac98a96)))) (q (q (ReplayFast.packedGroup 6 0x17a485d42198c6a4ac207ac0f5043204ac263814d93f2313207ac219025601ac25c8ea5098e0a1c095806b1f721b2459681bd036212e432186210d8a1afc04f82190d060b4c4fc824914fa01fc1f98f6901ea390485d8af90fee11f409b814d02fa1f9c3e589130a22497438847e7a4e62afc3f343f389720fca596d149041929f614391388433131c143803704322d8c2fbc22f1d690c262fb8c388433131c095803703f20a1c25c8d8283f301ac169828726820fd425c921313ee08649cb873104ba390c0fc8b42849327e41438347261a092465886fb24460c2412c8b63045e1af41b5932b165a05b46d580470ce6197c18f8a7c96c700740de930a84b30d1c12c933a82970de40a54245848a0cca0a5c3430046006c0a5918c8ac3075c1a48560922713fc5b1456183aa0a8406a82c6898f325c37684c70256244c2b084bd1c3a348c3958cff003615d42cb8ea50b321b3c102820902d605a40b387b325aa0fba714c205087d32861148a3785560de40a5833c89ab13542bd8a36891712e444a83cf10f21dac90285ad0915244e0958c97122638742638ca11abe17dc6874e1d897a356e2b887d102d61662650c4bd19fe15c448d4913992e131c0958ca127020c344898bab975617d2489c06b0dda244c94f4ca1898e32849c042e186f20b82650d05d025601ac2638c970dda12e4752869d122615f407e8af909e63e942689396924b146449242a18ce20a7c15091c8992f04ac2638d2d0ac1323664b8615194115862b08c2c962714446464561898e1582510c5111625268e0a891f08ac304ac68586a90a2215842fb89a28ac328842b04d0b89721cac1e780231c392f4e28c8bd2979701ac189828b042639c41084bbb8ce649122fdc17902ea13da1f9c3c907e610e2263c5fb1a8e131a527c6bd149d26d65dd89b50c2a26da5ddc6190c3a2c6a5adc29d06820b3c5ad8171212d2d6e14e8341059e425419a4aff853e2eea2fdc12b098e3f447af8b5b0256131c70281b124223f4457f90b70ef21e7c3bb903d025630b486d85fb171712f437c87f895ff04ac04f8c2d097a348c10291bd09fe2bfc30c89ae96b7131c0958fd10516348c6164af58a9e33da263c4c720b9209625e882495df0c4c6ad44c7825612e428884ff0a3218c457a806b237a48242fa41a58d42131a095c1a502562d6c04f820b869224b40e4828720720974106820b061a369223fc0f914a104ae28a8b5b02561be432586f9034a2b44758412b96b614540d2809f0d522e2c2fb828715de40dc2339055039a11fc12e90390a8a082c10690cb063604ac5288d4896b72d6c28a863113c127ae5738619135527665e5861913b1278668589e10c2e27aa685c6190c3e2f7a676cfd52471225e28d8a108fd30374001421b81a6000a0d2c1a5032a086a312c7770f06426a1f5c4ef02ee33b210dc1a51a8e069410d851509fe2d6c1f5924b0c32278a1f5d1530d7a38146b7804f0b5619e43508f79099e0eac2b984ee8437069470291f5013e4844312837d1ade013c2d586790b6e173428a83510c021fd489984ff16b618c41ec9099112e0ebc1ce9351075600e473f87e907d6402492589e304364092355c6190ef9189631281950349189637d81a51c0a0a2c84a862506d64cc2312c1a51ade484437d828b0c8e15145dc86211c0a074428a809f0d5613fc5ad862514ce2d0456e8f0b17dd2d6e3ec86191a151fa62a387e8829b230c0a6880c8c4b1a847028d6f009e19e431283d91db62d6c0fd827b26b9374e1a48dd29bc31be43124a4f949e41726e9c67b03922d94186892d1e1a0b020d2c1a50d52145459dcdd3167506962fe81a51ba718c4561462f8c2a18ba6d8d2c7249d276e1be818b2481157e0e686ed0abd17be06d80bb13b5027e04f89e90bdd35ee17f837186e23484145816d01313556714820c971f119c23f49e98dde2e3a4edc37b05dd266e92f80da900b16ac6d883ab208d1e960bb82f48bf74ad44cd861713b515ae0e887d285e32014426856a828b0f3c25b8a5f211e10d204fc09f0bde051469184bd12320bc437c92e685e31cac3518e0503e2080c17843f7981618644f44145813e17bc37c864b013e17bc37c8e3d013e17bc1fb87db1aaa1be40a290fc85c70b8c3f24145813e074c6f081f7040a080c3d28e67213a3d246e98d7b05d617ec0b581449ccf19c433188db05e3040417847a5820e1e926aacd550bde1be404f8e3d87ee4b9a6aac09f06ce17bc35483f70fb64b44021844f1bc23d241d790511aaa38f41818c789c7b374c9648d7b02d60af42fd4dd38d5203ec63c43f78d4635bc2d581f11ba60f341fb90469af7063409a47a58d4a12ec6bd43f79c0a1be41fb8647240a35bc02785ab0cf21e94956880906b50fde2d584bb075e1e941fb8d548bdf027c2f78e3d1cce39ce82a828708ce0734405825c9ccf17bc04f8e3d1859305e28884ff182d253e4a78bbc9ac7358c7394e43886604fc0b4813a989b144427f8c170c2e3132720c51109fe2e92616c511185938f61e78879097216b482a8e1da5a6020424545ef8bde46a26f0c2f90536074482b844f058a16b49754d7b875e294427a909d07561e926b5c6a525bd253e0bf8185130517be04f86a90bde253c1d78d4901fe4afc52883fb07564272683c6170ef91e9684e87a5089d253e6bd8d6b2309) (q (ReplayFast.packedGroup 6 0x38e36a81450c1a038a36ac2ed098f05141ad827f01c600ec26382c701ae03543b683cd0ec10b1e0ea82c70daa19c48d346d583aa0b1c36a86711f1913c62a48e08898f05141ad827f01c61a1401b86ad10361e34263861517922d9459b8d370c164d62263c685006e1ab440d878d0dda0bdc30a8bb3098a0b8459b8297028e131c19340e384fe0d6c0a284f1123e1e5c07192788c1300dc30c89d90ef6274a2b3c54b09763a7c58144f1923e251c354891f028a0d6c13f8685006e13c42af87d10d5a206c40c87790fae40f42b38ded0a9e18247e8927a8c1338c49699055206e0f341fd866f0cc6384c46d45678c124c5c52c8d6714ad13c648f835b007609fc2a48def006e1a14356881b10321de43c6903d0fa213c42b38d371569159e3059359147913c62a484cd0ace13c46f645678c42188c98b8a5d0d4235bc2d5856707aa28fa3e8c511178513c62a78047072109fe4ee835b028a13c40f5827f0d0a00dc35688230e32206481e86f921b61bde676910284ff09fc278c4f1128e2772278c68509e200dc35688230e32206481e835b028a277437c81eb0c2e185461b87f9097a15c628a8ac283d715c448d84bd0d3a48dc3e886b915761bdc0f585fa89e327740a2866d006e1a1430b84f114a527766168e730a223ca24c2c4c513b90d6e0a2835b130a2d0c3548a5b0c2a17d24c2c9850c32185c27f89ee930b05141ad88ef1309296e1508d48930b0d6c0a2866d130920ee47781448cdb0c3441d866d105918360e88aac898f1834584435b828a296c56d8a7306b6131a539cadb0c2e13fc5394b43831a2b8256dc03719c52a1628a89e086b7251c1ad4a5b806e338c30a84ff1509274625b854b0df24dd24cac51513a1261630a8617185214162828c1886b7272c1ad8461031a15bc55249478df2192a41dc67b069220ec0e482870e72035c985491f806e1a14356881b0ef2185498b8a5a91df4ce40e893488f2f12e474c475f804a0a1c7b4834315b505160a291fb028a00dc3428519128e1ab440c8823207a1c643af924f0a2226143cb8b8b13291e5e01b85710fa20d349b9817d16791d7e92b81458ebe146430a89270a2a24742f486a90f2e185c48f8e9f0289239630a91428ebf1d7c28c8b430c321a1401b86ad10361de49288617262e23bc5b188e49687186430a88f68ebf1d7c5a181d51c0a30725a1c5190ebe0d2433d8685006e31345a186ad1032208c81e87190c2a331c25d8e530df21fe44c74b438a322d0a3afc0370a32338c30b86150ebe241c718890e99c71a14278c28f09e1331e30a8cc6992f18546af4c4d8c2a2f4a61cc615121d298635d854714c119963328e9081c7454c2a592d306b6272c01380e308c12f765ee80da8fe712ec2a587f284ff186413f4c1d83f2082a604c17d15490fc63338bbb07e24a325fbcd8f21792eae3768ad496c7074444a4b4d8c3223925a1c61512892bae30d8c1c957f185c84949b78c3e26da294c29d0a5129462d58a5095070dd467745e38cc6178a1b1c69d06c5024e24b80928f5702ac3d54a7d8a923b0a4edcad11811272e2d68d8484df1a2413744c9817213224d6c6bd1ef124fe02992a28123029c04847b7803a1eda3d5c4950f5524963ec928a922744c481589ca8fe301148bd47e78df22b521a2c04d0f6507be1a28dd303dd1bde3e8857102ea49320f7c3450dee07240f78097053a1af41a4867b0d522bfc143873904ba01fc11986bd01b61fc405d8ebd20e51bde1a2828703de0d140e4809706922d32267c82d053e1f9a0f7c345099e1bdc35083f503de1f9e117892c87bf1d6402683de8def0d1426786a913f208ca267c345069207241438b2d1b4a09721a2cd4715d6133c18687e7068a47f41b59241061a0d148fe86f713b51f9e267830d16b6133c186921106fa00dc4dd9014899f0a5426746f782da1bda267c7e70df200dc267921120ba12ec2a586a9127e26b43cb859706ae4a92267c6a120ba15cc552816902ce0d6c6e78ce3211e133c27c47e78d522f4c30e88f48f5b168411942cf8f5a0b3a3b0c30d251a1d823e5c059041d1d869a380212475095636482548d6f12dc74c42a183a20a8418682c501aa1caa294c30d068214a4955468383a61ada2fbc6fd03222fda2f4c5111249131e28884ff15050a161a38285073503e607c890087d713fc57d42598a222c4212bc13f017604f20dec98f124e0d5c4a2412b9f56045c77540f584c21d8201bc4c702560a1c0fc80f50dda3ee401b834706e609645b1932b0e7a08ba01bc09f098e04ac0fc80f524221bb47dc8249050e19044fc86a9270201ac12b81bd175600dc17085f684af0a1c882903901b227dc12b4249850e0d24124892c8613167c10641f99c6239ca07ac12b098e27e435480f503f212e49c0823324321a841fa83c907a207bc0138103266507e609584c713f207e49c04249a07207246aa41f98256131c4fc82870d5208cc01b86a107ea2d8c75a81f90cba19ac33784cf045e3de403489f70e6107e61fa86a107d503d609584c713f2092407a8309029b14445d740f58256131c07a834303f209240a64399829e0b4c1d386731d790b4e0a783988493131c143812b0972190c31a84c702563ee436384b901ea0d0c03582d307e609240e5918106663af412680470919092609584b900d6131c1438643041a) (ReplayFast.packedGroup 6 0x185463d429783ee1902062d15d052e40b420690288113031414f808885834e545ab429f96ca2d6a14bc419080e40c2044c4cf011107ae0718ad88113022429e81eb01120a541be867b20ba1ce425d86bb0072038c4048ad9231609a2044c29501120fb414b86b10cc222c42a4829f135226d416086191412287c50883b3138d0b065bc8c9b190615a4638429f936a185430e89c91426282c2b48a26852f02241f6905c81af07d41074089852a02240e882128113031416482c101ae0a7c044806b041e07d414b83f3268d0a5e14a82c101c619c422781ae81130b0414f8671018a0b2406b80d5052a0df422780ad02562b6411680890f2e1502044c3d701120b3c7f28f4b052e401a167c3c1078630d214bc2391249084e071815e818b031414e882d059d031636a82130a7a27e406281eb83a24a42062c0c5123e04ae14a80e2818b084c36a81eb03a21b5410981eb039e0a541be80c501c62b6409582051a4507ae25e81eb1f3a140a017c02f063d084e3a88213039e072414b829d0dc90a5e14b821303920a541be81d11376405447a93810c32430a14bc2130392073c0e886d5018a0a5c11943f1830205fc5e040c5858e03141f8810884271b541608aff03d6140c03486710cce084c10781f510b647bc119485b87ea216c31d8438923f263430e88fc91cb0a1c73a48b7930e06144a446d58daa22dc14e882d16b522de97f88b686bf1bd41af48b7916e07440f58366916f1d4414a80ad0a2e1f8a41dc54b11b91fe635d8b828fc7038c27845fb87f617ea3e8c16f02ea0cda278c4f113251ece4c9861712c91e5e53e80268f0f14644c4477b8c3630c23b6c619193d1cce39989968bc7178c30447698c2a26323b0cb250d591b56665806d007e0b2223dc47b191d18f68278e0e8a8343a46528b27191215022d0c63d0b411ade6f284151be919b62d683fa8c1b2df408c81131eb1182e70787870acf159c215841f084a3be21f5ce211c4e0faa304cf710fc6009a2cec8b7140a3e3a2b3c5670842106478045679df6109c8164561a4a2145c47e435b80460f72087c10f1dbd0c8e191918506b515760ff8ea68aaf01341ee4551a496318427e8c108a832e146c48c7a8a6f008c00f80da8a071ecc16444f18c3223f2263c55d0aae15446004189814606221f5ce211c2d0d6e1ad851d0a0625ca1adc9870a16313a1acc3591dde10347764359882a38921a2c61516390bb6064854085b7055c7df42c785820b0c0259066852f0fd43508bbb09ea0b0416184d11efd08de80d8fff0ba6407a0f5c3450591066e34a830f06bd051625d92fc82871a7c98f40e381c6050c0f58237028a066c28a86b715cd09fe7898f1f04e908de0718143163607ac56b861b15e6417c59480371496208c38c86f909762b8487d817d0a9e0e248668e7a83d7038c0a181a38a222c520cdc14301c62bcc4db8e730286038c8b441438286068c071819b0ace2afa048c02b092e02420d1c0e30c32068c0cdc19b128e050a0eac4bd15f1066e0cd814301c6051433689b4833700dc071814311ca066c0ea8615136a28d458f803b1d3e43ec069867f21aa292c583854f21da2b04146922883ab1fcc0a1419b81c618541f541438336050c071851103aa18644d941d58d5238c48cc41a389fe26ba0cdc0e30c2a09620a1c0e3157e39cc47280e381c620ec0d140e38286038c342803703361ab440d88230f1a1c640d181eb046e286c52781d516f108de0a180e303d6068c0cd8a4f0d0a00dc35688230e32206481e881b0f1a187482e89c90df212ec1a78ba10ff20e1c0a38a2702fa167450541eb83461a140cd80370d5a208c38c881b0e52050c07181451eca320c0c28387069a0d3c5bc830d172107561a7903b046e0e120cdc2ed028705140d1866d0462038c0a2810b03d6075434280370d5a20643c1881b0f1a14445b98297069e2e8481d930f05b6050c0cd876909fe39620f5c0e30a222efa0eac14516ca068a0e2c5471519068e0718685006e1ab440d8779262e1df2071c14503d623bc34280370d5a0d6c13f80e30ace186440d87790345038e0e2814506b609fc0f5868501c600dc35688230e32206c3c6803b06b2158416381d501ae035429b876d079a4a34160812f15c24a9a1acc0e30d0a00dc356881b03d607142af8819207a1e343bc8359262e251c52384c715410d6634286ad10461c6440d8779262e06141c38d611b3d07160f5827f06b605140e2835883474c5c0d143598ace1e5c30c87d8838b05141ad827f03d61af433c868501c600dc3568819207a00ec5b287390a22157c6718aa12206188c54d86a11ade38142d583cd07aa07144d641eb84fe0d6c0f58567228d07ae13f868501c600dc35688230e320d6c0a284f106b207ac570817d070e18544d4435989e200dc1ad827f01c61a143568819207a206c3c6860906b218544d49373030a2dc464384c7898e40ea1acc6850d5a206c3c686ed05ee18542888b7106b2319a304c03b0d0a1ab4411871910361e3435486151e220d3c29b9373036232b456644f1828a0d6c13f84f10a964df43f344f1828a2d9401b835b01c61a1435688230e32206c3bc861505c24c5c5668d611551131e305910281c700dc342835b04fe131c07186ad103618643c689bd052e183490884f10c11183630c89bd1296277c81f860b0641))) (q (ReplayFast.packedGroup 6 0x39da0dfc5191265025e04b8c2e825704ac580868d164504ae347869118b9036e6428185178d025e27d8c1e811302241a0829d012e128c16287d281ab0f14617409781aa07aa044c0970112035444f81ea81ab4844044409781120be40f582950a7e1bb43198a2c81130224871808923ba07aa044c0970112128c1a087d3037e0a741e94097839207ac376820b01120d0414e809707a6096c0128528812f0a741a082c5012d02260e4867b025607ac25182f905360c3406d80d5037e073c0e882c30112441c13d408983d60a6c17c82c3039e1a9414a867b17ba0b1c04486bf196e472c14b41d18d862fc40f140d583d61a9414d82f9039219ec5bf87d305f61b0c36781ed0afe03545ee85370491036e0f5829b05f207240e8856b089e4b4c15f86c30b5a16bc15084db01b50c3609581c90fb6178a124c04d0fe1035606a81ea82570924267812b02be0c3447783c920ad0c3609583b1049204ac186815e876323bc0af430d839207445b192d30dc9078e367839f004e0eec1d881e28493072417c82490dda082e7dc820a84930c340e482490406179c37687f30ed6069a2f3c24904060c340e48de104650926124812b02bd0ede4c8820c849309240e48b630d3a113c82b866f209e4912124c1c9061a2d8c3188c6881130bec04441c98492179c04490e30391035606a83b68c1b0b3c54745fb9a3632722f7cc5709f632122f3d1dd039309240958fbb03920d24472425b8f760f4a124c25b05f209222a0c61713250c3e6fa84171bc9096e187825a8953144c642425b82563eea0f7c17307dd04ae09582950946038a095c1ef04b623bc09542a181aa12a40f683b68257096c150812b16c61aa43ed81a68257096c82b812b04b623bc1e4c1d105f22dfc026829b0d3e17ba150c25b20ae096c0e8812b05f22dfc1e482a1009a4b421e4c25b03a204ac17c8b7f009a0f242b586c90d524bec06d80bb089e18d497390b31e3a08ca1e4c25b20ae04ac34f825b03a20be45bf856b0d860a6c33d804d0eb20f2415083d8879304ac14d825b0d3e074417c8b7f009a17ba12dc1ef04b50b160df83d284b70b1482e812b04b6179c1e485410cf61b043678bfa8a831a9414d867b0a8243945bf85fb0d86073c6d0875903c5150629b87bb0daa150426d917b0ab7011406d43c98d4a12e48e983c90cf6156a1e4c2b5053619ec0408491079217ec3dd8541225917ee33d90e516fe1b0c5f892208bcf0b14095825b0c9a12a40f6808104f62dfc3e980d50d860eda162d05d02561aa42f1854b1142193416245e38466352425c8c028b6b12ec2a59374858b33fc04082c48ab71b043678bdd21c909ee0df867b0ab612a407f81f703f605ac13d813517e20ede352829b0cf619342ad80ff02f20e7c3cc8027076e13e22bfcd7907761c8a075cd3101d5150653e85b51af1136e00d80c1020a35ac421847b82f232da1f9c4ff0a222d721a2c6810d0a2882134c34d0d8e0fba12dc29505f2038a112c51f142107ae13481eb1a8e089412d820a84d30a54044830f03d6038c6a382690fb63eea134c089061e0a540718fbb01120c3c0f5830d16c6069a0f5c29504d20894044830f03d509a61a28295044a0df4044830d061e19ec09583f303920d24143825d13f23694134873910510d1614a8089061e08940718ad9061a136c1a28c930afe08544968a28868b0a54044830f01c611ec26d829501120c3c11280e315b20c342f183f3125a08540718541030e0e1c3cf878d26b20d122f1c29501120c3c11280e31e81136e14a8089061e136a2bfcb89132e2cac0c3878b207515064958f2f170d0cce30e89f2844b0ccc2a08c1d0a82072404b8341050e0974022822506660a7435e8089061a0c3c33d85370b72036c2da833724be1a9c31a857f0bf517863a68c228a830a741a083f322a60f4a199c089061e0d0418683330a82072414389f9044a025c12e804504660d0414e87d10d420fd43cc8ebd09f115fe32184b90ec515066a383f3852a038c044830f02bd0cce35e8089061a19ec19983f303920a1c1128cdb012e3694022820d0bce17844cd43f3852a0d0414e83f301c6022418790951c0a057a199c089061a0d0414e87d10d7a0c3c33d833303920a1c11280970afe09743f38da5008a083475e85e306450cce044830f052a038c1998d111f750f4e11483f286670224186830f034d096e0e88895069241548a883d30106096a112c225053a0cca26dc0e309b5140e30d896687e70cd40b89088868b0d1459343eda11e1fb2087c60d021e3b5a162c4bb20ca462415a40898ea2022447785408337187450340898112066c15fc1d1089e19c4162419b8ea2150206bc0d71de6105c81040d78846102477a40898336022436786c9057e140c026876d07da1e5c227915301b6035c05d842f07e6380411947978112140c1a486c90eda066c14a834106fa1b3c46989bb0f2e0e2c217864703fe40540c99255201e253c7e44797852a02241a083490eda0fb436788d31376064c1be87e31dd6047c7e4476d8ea202240cd82bf0a0601342a086e5a2a601b406b46d58a6e155a2a0c29501120d24109450381120afc1b38349052a1d44109419b81121b240cd82950692351c10943f387164dd21f6c6c920c10ece1d99021082a3bca1d9c421080e3bd218fc76d14450b2630a8c9e853f) (q (ReplayFast.packedGroup 6 0x2b74152838121c60a8c369807b17da027c1b8881b0e520cd41a18661847e278a19ac337028233f2152c35715ba06c43198b410d7a01ec8e38fe717ce19e415289e30686438c5f6809f05861ce48738be4854b0cd41ab8add069a06c43198b411fce2f9c1188661089e365c33182a48cc301ec8e386d31fce19845f343358c662d041ab8add05460d340d8807b238e1b4c7f38be7066a198636490e117da027c1618e7b21ce0dc42a78be510461c6460483888c6701ec8e383530cc218cc36c466180f62fa4326c62317d518ce13f88348a870c54658421b8112299a03dcfe909a216ac81b8e0503622b7403d85430c662fbc310808914ce1c845c68ead051637846a4407b93c638146b78bd5219201ec0448a671e92086a2a1c08914ce150c5f680370c9a3f9c5f39175195a2b72326cbeb03623814326454397d6150c326c61517cd150e2a18bef1d5a2e3434a808914ce16ac0ca91750bda278c56e81dd051e426c3c28779216e06c40db8e0517cd09fe38c870b0e1e09fa1b8c6ad14961a046074359826a0d641b845e98cc619c496692c88ad715ac2f48513162d190e0f6873281233bac8098f430122404230fd181067902560bd8d93213a113c22c804f0c3e151c29c80948c3f15bc0f581c1118505ee22d935302f5179e044834a8bc7303460a86231821178684e85ad08b515fe0db857e8b831f341fc457f811228e22b5c5e91255155624984650e0514ee7a7853b0222046c76c453b9e9e41b4764411d9d9e04740888edc86b7006c1ad452992b62474918893c86e32e5c4ac8ac514e10bfe31d87bc81f7225407d421985fe0dc410c45218042006c0ed451f9fea12847fd439f813e40fa1c9c34d0725031e9438027073e3b04063450d89fa3032153cd570005031e15380c68a0b1a641af448b91fa259406e8eab010e269a1b7c6fb091508661b782188a07454c9698dc889b7188c3be44d18d4635bc0f88804899f4274227804f073d11ce4ed855517e5117e1e683d5250d0cce954848c835b0d4c2aa81ad028e20ca0b2d0a702c908661458333043247f21d8cd9d08bd0d1616691d7091d0cee3af8026818f13440634333813205a46f542fb8a220cea124c6611fbd06fe28881be844b185411241ad828e34120d1c0e3006e022430a877d035a092482c81a30d5a48441a24249835a338c112d05f165106b630a8089035a1df452581a390361de498b81a2835b08940d684bb0a7609063108e7b0a9e43ea112c0891496206c3bc85b713424c5c4da41ad811200dc790861b01d606c430a8cad15e503ae04482c30666053417d8c290a0a0534161833314f203ac61b8a33044903ae112809f01d60b0c199814d173a0bec61481850cfe292c43790e710362d4c15181ad13ea092411f824112be0c0c0438f3685f702241618333029a29e4112814d05860ccc17d89e9186d0bee07582c3066605345ce82c307622bc404f8a4b10361f243bc80d305f6310c28a83bf03aa2b0a1d8c0d3217a1ddc3bc903d0f3e1be437b414d8c2e053419982c309fe3152137d03d0f0609ba178c81b10461de43c6871904fd053604482f106660b0c0a642f181d6038c19982c30662185c82e82f1007614546388ac3097a0ec46ad8c9a876313140698617006e19fc52590d521da206c5bc828d0e521de43e48b551886153c2398b77167906b60c283430cfe292c82590e710360d3413987291b5609740a081ac8667022430d83330c2a2a8a199c2250c360ccc30a89e9187d0cce112809f14960c2640d87c90ef218543be82f981a60adc2e08c42850b1e143bc85bd216d089607180eb81d6484411280eb1dfa0ec2112c2c306124172075c0eb050a0b0c1128c2905160b0c28f851b12be2bbc5ed42498e5206040668cf102c9089614282c301d60894658831305f1089614282c301d6092426d861f044a1f82124c61f112e0b02075c037050a09240758cb106261dec28f850281d703ac124c33319620bfc1898a4b10361de4044861b0c2a0922199c2c30666147c28d84cf0fc2136e1458aee899f0b0c16043338c360a1419944c985fe32c2075c2c301d50dae0db807b1e710a1614583b1068e2d844fc82851b4a13241b58b2c89931bf40c78396813b0c0c04e41458a960512136c2d104d9128e044910488ff014c264443981561eba1e4c5ab08fd09b61368a9c86134cec81c828b06122d821d8c2c320b90c361898ab085f70bec28c8cc685f714644c542f9975e31f428f8cc685d30a2469142c7a6a23672162c5e10c3a27c2161ce0501f50afe331893111b50a961518c91066d0a6e14d850d0a12256a14dc52112e909ee7a4813681f739cc13d80fb0536185c92b427b985a09ec152844e81f72a1407d8cff04f6400c114836719ea00dc4ff83031b9503ee54280fb04f603fc34f844f06ce1bb433890731e3a191c31f82bf03fa377a15fc0ff20e605b404e40fb985a34b41b380891e9209ec07d900306064b44021820f05d204ea07dc27b0606113c07d92c8834b07c40d24267a4be099a150c679089e19a4368429d8aee348214dc51909fe257214bc0d31a4e4c5a13dc0e306ce113c801828b219616b49c4804308660f6212dc6cf0b3509263be8af31a7e258a105c9ab262e26620f6c5110f0d07ae2a383a883c72a2421c8ad083a3236c48141cf92fa11244b241c98d72) (ReplayFast.packedGroup 6 0x3f1a070c3bf001203847d48e81087d038600480e105073b9c091c06b0a510386072817d00b204f429440638b16018a05fc46308e21b72004c70b00123fcc05f8ee7084203845688e3f21ae00c40d38d4901920444044806114921c5438e914d0e1a0be48cc812305050be626e811113fa03fc0b3863c850749ec1458fef0c3a02941414123851e189485e40e180121c2c0d38d491bfa0d9c84e91ab22a619c433183c9117102fe38581a71a92002409180bf14a2427205fc75f00121c2c0d3812320fe3f1c399854f011229246a48ad11c7e02fc93f9199015a0a3c17c835724f60cfc57640bf807e022405f80e08ebf00243a6cff30e7f107c7fe4733834e35247f98ffb20e649342c2927f213a435c0d183c317fd1c2e68e86f685bf161416f80068def376463440098dca1bdc7fa8111017602f484c8fa91f7a118c38584dd26ae1cec83d86b500123b9c83f8fc70f563fe4241872382ae3cf2004c71b022210540048ef71ff2120c79e470b81763ea437b8ff509c6046c03d46f7809a37ec6fe87650dca02fc82785ab1ee2497c34a8d488dcb02249cb463d8c7a3ea236ec7631e791b0e8be89688cdb048c1c54645882a183a31ed3571f79183e6328ef68c17138c26f8fa9094305dc7fd411b88263ff2088c11b1f52042c04481110941046e08d81691f8d180e20d8ffc8c033f1c0acc1590b3917ae0b38fc68b3b059c7de455d82da3fea250c0dd1ef9046e250855d02363df22aec11f1dce042c01f90668a53022406e450d82aa3ef2250c1151f51122e04480e088bf180435386028897124c7fb43c18b063fea1d9c1571f790e262128ffc86d710ac7fe435182e63ef21a7c5851ff50c7e6a98d510da10bae01b8cac8593027c415419d8d3219dc35d8d6f1fa216ac1ea845f0cea240c0ce8816849317ac2ae863b1511085e26280d30edd059664f861718760244645831f02ca073444a850f1819079e3a38701214a1e8c1c482b6832f0a8c41c4091863e0b2431a8197068602441a686f9042e152c2ba824907dd065e048834d032e2f345c0834f06a62c8c6518575028502461648091068643fc37c8c9f0c2e18540f3409186a202445c082eb25e61ddc8d79315028e31dc2a3816b19510d464fc8c0d01122aac06982eb17020d4433c8e511a7a3d7406e81310aae0fec1d9435186861af406986f90ff21ce463b8c3b098a0f0414b92c316461f1c6d790af2086327a175d2f30eee46bc98a8141028e31dc6e7850d18b90b2614386f90c8a12ec10bcc3b0c2e327a0f3cc95152630ea0cbc6fb063e192c0b2c2c9192904760668d3f03020592048c0891555021e6c781a31d55013e31e856680670224015c6f90b2e151c87d845d010e00cc01b802a8067013c08e8033012235bc336909c812343ec561402ba1f61be42cb85470066021c07586dd1a2e0474048804f0b0200ac48d80dc8057000c7ca859d1f3e3e8c76b802b1f362f5c5ef844b1cc6381a027c11d012243ec37c808701d6345c01986dd0b023d2402783d900060eac01b8f9b1f463b5c01584950a32381a08ec6f9006643ec04380eb0dba0474027860a823b43ec37c808701d61b742b34091a1f600cc532861713a9021e04380910df2191c101853c8123021c0d880330df2165c2a390fb023a16dc306819703ce024461241e78c3604720cbc11d21f64dda08ec11d21f61b0a08ec6f9010e06c401985970a8e43ec08e80d321f600cc04381b10b3205f40cb8be1056e1dfc3809391039a27b20cbd0fb032e0f0428b891b12c9065e01986f90b2e151c0cb8bf50a2e246c4be4197810e034c0cb87cf2585065e0d88e2a823b18346398091898a034c717408780661be487d8087110a0d9c9688e05209e065a043c0330df2165c36790fb0b3205f431083d7042e0a2c04390e31bb242b429e8dd702d2037433382090ace059c0b583370a520d4408e40878df2165c87d8217050e021c01983d70a8e18340489091123603747558f951f2216742128be0832f010c7079298812303141b38a71180e2f844f6860d06d500ce48d86f90b2e43ec01980eb0a8e166406e80911a4627e41458435087e021c0b38169212207fc104816b0a7a0bac7558d7f0b3a3e147c485271849024606e90fb006603ac20185991a4609cc0b4816b012210f402c81ff041214f47558f831cde3df47c48f8b1f023d4c27184a1032e174c16881e68123166437c8d23051605ac0b489f921f6037401980eb075610bc39f848b076a0c6c0fe8e5b1ae63a94702905c80671be42cb86cf21f6166469192050dca013c48d80dd040a10f41d5816727364e2c0e0820302d205ac6b183b52596463404892d50c1d00ae01580331dad1b967148d228dab02243be46c78a0213ec48646c394061df2360c30303451afe0448f208d4f027c0d1468f91be00949d3466182ae3d1a1c4c23f071119368ba80e285f31a2c16c926321a10a9698d829884371f243bc82f880f7086c03d82a513c50cd6066818125dd01ee03d8b8d0df60cd203dc2a513c601ec5f786ed066b3f9c3258be6854b18645f5407b80f62fa432682a50e422b7403d91c7066a2fb404f86ad10361de4319c0d3056d0cd6152872116b10a963198b4100f6471c7f38be70cf20a9436c8dc3106a1c641c386610d7a0d0c5f5861717aa1ce40c28be4854b18cc5a0834d06ae))))) (q (q (q (ReplayFast.packedGroup 6 0xf601f8ffa80130024405400d80b63cf4006803d000a3df4041847d013500360498ffb00b63cf4220800d1ff200147be8545013713647f94093800a3df40498fbd02aa0be2049c09300b63cf4220809b1ff200342c18497000a3df42cf846308fa3fcc20c80a1095a1f048ad8ecd02de3ea2050c09b1ff202ac2f5400d9dce029c006409b80b63cf4220847901363fec2cf8ee7001a028c2f5409b8a72446a02dc05b00c63f1a02dc00502b23df2006cff7000a3df4773802d0222016c0068ff8804700147be816902de008a02dc0051efa3b9c016811100b6028425f840301360172050c0051efa11e479e815b0c01016e25d80051efa3b9c016811100b6026e38a913326a63fcc6d3884d1fe9024e0b98ffa80c700140ad8f7c80973ff402185811ff20f741ec85b708c612ac3e08727006e181201fc0051efa05b40b980238a1a3f1a00ac41d1c9e1552002c005002a3ea4011816902ee1662011c04b1fea00547d480bb1bf637f401f836107f242042758e8100450166333835e807f12f400240239c32083a00ac04b1fea00547f98005022200fc01180bd1f7a01640318ee70062024c7fc83b30e2a45349ab87fb04a23fec25b85910ec61c8c7e3409380c63b9c01f80bd1f7a012c7fa80151fe604446fd8dfd0126107424c87151ffe45343fb84dd26ad018e01f852900c601ac0258ff5000a005405e8023015e0fe479e8dcf07da1d8a031c005007e030401180e500963fd421881d92102433a02cc0150e9900fe00a8ff30e7e03940318fbd0136016401f8ee680b33f1c02c813d02ae156c79e409b8aba018c7de81110ff641ec38d809b1dce04b4294409b802a3fcc00281111bfa107477b8ff91e7a1654883876305ce4e62031c16702e63fec27080151fe600142c081111f8e00fc7738031000e0b7c38a871b229a18a4078818905960dfc071403f807e122a003c031000d012e0508f3d00c6012c7d440638136001400a8ff3080e0f8c08884e3017e01ec25b8ff9086e018c2948fbd025a05cc2cc40bf81ca0f8c1e380048143026c00a8ff3080e0f8c00280a11ff212dc05f83e681371d8c79e80a11ff20f8c00280bf1f52026c28f85911f8e055c1a840bf802a3fcc20381111d023b9c77b87152266369c250409b802a3fcc20380050b02044427187a70f6a41ec32a93570a463ef407580bd0135028600a8ff3080e00142c08495017e028404984ad1dce1f047409183264a3ea200ac11105063fd400a8ff90a8a3cf41a78ff706d63b9c305864486d70dac1418ff5002a3fe400284330cda0f9e7d484e300f60f1e2b984f686d70a0c08d8ff4869f00549a98ff8802b0a0c7fa8111092a10341b587c10f7e46fc1a78ff7078e3cf477b8ee71d023ea42718014878f11f43b1436b85063fd41b0840d092a129c002858106d63b9c05384ad08c610f4975436b85063fd41b08529025a3f1c3d5846300d64baa1b0c0891eb90d3e20691830c164c8a141c6e507560134002858105063cf488387630a8a3fe417283dd032a0fea172c111080610bc77380a708e10a0e05d8fa9017a3ef41d58111015e100c2178ee71dee1c540ab914d1f8e1fec2ae40af81763ea405e8fbd015e044412880ed20f61c6c0ab8fc720fe3b9c1b58ef681c316ac7b84093800a160408883608013118c23e844b095900160028093001211e43b1400980120384141421180d608ca070c00908063cf40888ef70e2a453402c800501c20d3c010801b004602ec05e8fa91f7a4d5c26e87cb0112084417285e1271d0b96004840302220164070846305ca08c40ed8fd11ae90d3e3e5809b81123a32002c005069e3cf2025c0bb01124e62002cffd000a3a0407080091dce3fcc7fb83a10806044404d846d1bb616fc7ed804b20d23f1c0ab816f1f790d3e02280050176122a002cff701c23fcc00484031ffa0014022803f00963cf47738fdb0b7e1c5a002cfa90126002400284dd09c2138c7fd8ff508620d3c0b6813c869f14dc1198455080100167d48ff707ce04440048403012610c47fa93230f6a41ec9ab8fbd01c23fcc2dc812d1f8e3c1407682cb000a0d3c231846d0b3e3cf21a7c00908064c8c3da86550f62189c0708ff3074204441e381a30a4605cc1a743e79f5203847f9800908060444773803107661c548a693571f7a2e6c2dc43b39dce044403040e1812600242018111086610b47738ff501c23ea427193531fee183c091c5451e79024e7fc80930b123f1c21f855c812710fc7fd816d0012048c0494015a26645341f3801501d9024e7fc8fc7087e3fec0498ff3009a00242018ee70ac63cf494483b28ac702ac088876308e3118c23e8ff709261e6a21fcff90b06153c0498ff3009a0024088843f1f8e41a47d484e10ac611c4773842f025a13dc4b54471880604442384563822245343fd859c88e3029c38a9166887f002421f852902fa353a1d9c5b9076510fe0498ff301c302ec37240939ff20024201811101c23fec2c18497087e3f1c0498fa91d023b9c1b0c41d0e3e1ad405f8702812702ac24b8583022213842b1809306c23ef43fd873b0d6a11c21b0c111017e12b40b887c1127e3fc48ad836101e1158e05586590f8611c605f84ac887f16740708ffb1ff205a47d484e1092e160c08887fb00c61cec7fa86e30ac61494293908f1fed038607082f982da) (ReplayFast.packedGroup 6 0x256044831b040e09ea049c57300fe153c229828b265e2ee40e6862102f20c347dd80371cf60a6a03fcae1001b05b401990fb02f601fc0b5800c80ff19e4967859280671be4019863e801b00340c8807f011202f203fc00d014243ec0c880aa801b063c00681cd0bce003437c86cf0b2e12f466580af0ece43ec04a8039014219e40538ad5212a059c0b4833d1fa60ae407183b500fe024a057c0a1001a0aec1c680af063602f68a9846704520d2c0b38fd28163223c7d8841509c240ca057c38d21f6028418180ab81c6119c7dd40a18df20b546eb909f0a7a393487e400d8df22214006402b8696209a006c18d0cf20284006838f01120c6c143844f22a608a4334802b0b26059c05f834a80570034050838f01120c6c70286f90c7e27a431a400d801a0224015400d8156028470286f9097618ec2c882c3089e0d9c33886630b5e4144221816b02d2059c00885e9067a07d4006402b8df218fc70286f9005602bc3708596815f381431a844f0cc61be432940ab8516028637c86411c0a18d42ba816b10a63a4204dcb4b14e24d8c5fa407fa6962592015c58f005500be01785490d920e64044807f005e1b2405585030de61bec22b80a1008e0074916809b22bd02ae01089a2814300bc364804708ae48b40bc918c81370a8c109402f817a02bc017807f0d76152405380a1007e48b484a80ab0be602c404d80bf86ea3f4a057c07f014200bc35d8549014e00fc05740bd805e01fc35d8549014e028401f8047015f0ad425c89cd225e123a050c5490142333c28140a180fe00bc0e08229139600bc0e991810a060544057402f80fe15240178679089e4b4c33886630b5e08a40e88151015e333a017c02f0a92028405e814f22820b4a05ec54902f2053c1d340b38afe2c72050c02f0d7615240538457008e14e405880a1003a05e430f40b1808e199c057c179067902862a4802f0d76029c0238539015617cc22b807f014205b42b7817902ee15e4541833d0c3e038c33882ab015e02c405983d1272e010c82383f903fa1ac41ac40b38af202c407181770a9212448c59107202e19c482383f903fa09243588135057a2562058c4b907f218ec8f140af81c61dac05790c502bd02be856832281571b3432f908881430eec35d8549014e011c1dc807f0be619d4151809ba15a084a017c5490136028401740a78cf636f2050c6bb065a14e4368867b008d00be04d84570a9200bc2bd856f00fe026c2a48457005e0ee411481ab003a365c35d80a125ce05e475e81771d461b349b58ceb01c61a540af40a18136152422b802f09720282017c6bb005e011c32e8dbc814315e437b8d488137152435d809b0da20cac194832d101a134c0538e45091e12e405083dc814f152403f809b0d761b44196832906560204050c01d0021026e2a4865d05a501fe2a483430732026c1a185490d76028403f86d081430d0c32f8ebc80ff0a1c05084571ed20d0c12e825500fe335a050c09b06860aac75e409b813615241a1839881370224023409985160dcc04c40939d561fa2031cf590ba63d4202ec5771e4d0116022911e80b71df461c877d0dda192c5a6402d8efa2d3401b8a4b103240f441086e90cfe038c3be805b0c2a243c0ca81cd058603ec48889050c4611342ec85090a9e0f8c016890880b7169c2d4890f032a2442025c9950bee17d201fc025003e076a01ec2730c42370a016ccbb0a0500561a9839e801b059456c800c8013002475d8236801b403c80a4005801a3fdc00a802300b63fcc2168ff9007e04440048ee70046100c0028f7d005a005402d8ff3085a3fe4053805d0e3e1ad400684af1fed008e0028063002a0eac12880091dce3ff401e8ff900463ea42a28f3d085600147be80b100123b9c0888ef70e2a4534076403d9ffa00147be80091dce00b400a800d1fee044424980a70852017438f86b5007a3ea43ff83c1096500f608880091dce3ff421480051efa00b4053805d0e2a4534950400980123fe47fe8425002a024c21783ab001a3fdc0048ff90926012c01e8015012610bc04480091ff200147be858301a629aa004c015086200247e38dfb1bfa024c9a7905100860e2c093876514a2454c304816d2499018e04d8f7c802b00247e38169002900fe231846910163cf200acfa91fea138c0028f7d001a3fdc08892a10e761ee408d93228013018c79e80151fe60024231880a801300fc004803d1ff2161c2a7817d014216641c488a2814300f401f8ff90b0e02ac0068ff7093a01d407780631e7a00547f98049001200f42a78dfb1bfa02847d480af017a02cc7ff826504d63fbc7358fec817b00fc7fc8ff5081a00347fb83a3230600fc7fc860b14d102ce1d5904f07f21a842ef817509d602cc33a8cf3020624bc8c081a1055902be01f803d1ff2161c055800d1fee1f0483740a1800a3df401f803d1ff2161c055800d1fee127425887c122b63b3200ac009007e018c79e803d1ff2161c0068ff7000a3df408880151dce180c04483bf01a628545354009800a3df404d80091fea00fc0318f3d007a3fe42c382e510150026201803f00c63cf401e8ff90b0e02ac0068ff7074602847f984df14d2460c3e08008814300347fb83a3007a00fc7fc85870156127423284ad0f82182c8c18a68807f00fc049cff300b7001426c8f7c807f00147be815b0245)) (q (ReplayFast.packedGroup 6 0xa6403d40e793b6032c5c9827f106a02b451791028197114c056c2af063a276c60380ad013e3a1486a403d966200f432340c189f6144c03d831712a9029e0448a6c806b030435e86f913b6027c33f86ad10361de401a8bf30a8e00bc0538e8501d61d3c53640c18686293201ac09f13b60a8c33f86ad04f201ec1ba83370d4a027c4ed867f0d5a206c3eb87c90ef21ca445288a7028205c40b788130a3225544858a6d1d0a032c43d82b70526310c237803507421712059c09f13b60b242a780b3172603045fc89db209605f45528ac28183276c33f8185159d02ce37d828906d230cc0b38db4815f1bec325401581662a7c00a86fb015e192c54c84c9034502f600a80af18922432059c0150a8602ba00ac77d11f6005454d8195015d005600a80af006e2a7c0598a990bf20a1c5359305151502ce01b8a9f015e02c60e68a3a802b02cc54f80e30b9a02cc0588a9f233a206481e88210dd22a8452c80af0efa188c2ed844d0c2e005481f81dd14ee006c1a6802f13ca1a943f740b39bb229640169137032603740678f7481633b842af80af8d56267a00dc22300362dd405780b0803702cc00d80fb039a02f200dc0b30e56006c8a981bf01f20fca05fc21b103502f64e2861916e502ce9538b75168a145c27e893317322d72058cdd9126502be8ac850116b902862a388dc812b02540e2409b99ca3a6c2058e8e812b15b40b3816b0cca4cda049c03702c9024605989b88107118c0a6407f8c2a24da031c02f08c1016e3788db8805b3c84487800d00c6016c48b802d120a01fc8ac891480ff3c8428d890f001a2432016d159005a3c84487836f1a0e241a031c6c7121100b6016891480732cfc0d140278d22085a011c63b097a167c0368ccb003a336a00fc4bd0aea0d8c5e88c78801b007c2a3800d1952007c03f83af0046151c2b783908047091c03f845a803f009c16a802724861be40138091089e020c04a807f017a02c433c801f08b2010401c83d9073a026c0578e0d0d52008c049800d0b6e022406e80a100c617fc3fa9133017e105c7698ed50e8a3b1205fc3e309ae0fa457280e70935018e2e983e500c63d8c765811309ad028603d84171da63b2c2e980a08163009c048844f0df20b5405880bda1c239c2058c095004e020c04880410046007c706807f08b219e401c80b105aa026c057807b082e02f4361896f0ba63ba205ec095004e020c0488041003e01fc22c8679017a00e605f8175007102c6057807f004e007c16a80b107ca1d7405ec0c90046003429d40b1812a032403f801f0046003429d84d6813702bc048804100fe020c22c80271c1a007c01180950126003433c822105aa02f405f810f016203b404d80c1206903b61f2875c818313a47da40bfa132383408485050d320b8a058c10f12e2185c4ae40af80fe020c22c80271c1a007c01180950126003437c80af05aa0ffc05e902f1fae3bfc7cd81192132026c36190ad0d32042405840af804e0b540138091089e020c706801f00460254049807f001a1be41ff80bd015e42648b880890b36375c85686cf043e199c5b7830f02a60f4c31a82450c8102f600f8528815f008c0138e0d012a0ffc03f808308b2007c049800d1f2e3b447cc8f6d2132490c0848f570226138436140a198b631042248c1a813725444ab84491299024684f80268107009c37c8cc2804f0034049859900fe020c04d801f0122022404a8093001a03747558027014102ae59f8b26804f009c7a7811f02de3dcc2938f5a8143007c04180891d56037403f809b0122008c04a8093001a3b5429d802702de149c763409b80fe05ec0418089003e008c04d80dd1d563b4a04dc07f02f6020c044801f001a026c06e8eab1edd026e03f801f0106047c3d94091839e264a041c07f0586073404a801f1b61009e4be851717e9007e37c80270082198c85680270082024c04a86f9003e198c338800d0b361b3c00e8599004601fc04182c306ce15149758137027e0c4c18180911ce60f4a048c16f02ea0fbc56c8cf88107074c0134041a23a113a013c027213a01fc37c8093001a166c04a83d9075645c496881b101061b3c0118089039a37645218f49045204dc09f816f0606038c0ba83390d6e2f6404d402781261be4006859b00fe025496886cf0046168c33185ad0b5e16ac2e190ad07f60fac82480270112080c1cd830301c62ba45fa8a710256085a013c257004d008e04a807f0cf2008c22783670cd219c433180430fc9008e049800d0df2096c0e6807f26c20284103800d004604e40b78d4480470254020820501120284103853d001a07341cd807f26c207ec7468f5d1e9235346b7909d07f60f2415f80e30122008c05585d3156e0b6c7e540ab9f8219847e640a1812a01fc665844f06ce16b402183d8812b024c25e8032812700340449153012642cc691938b13f209cc11485750c6a38146b78e0b0d0606c40fb820504060f2c0b9817902ee499c30f80e315b22cd49448997129224544418938812715d403f845d0df215cc0bc803902e6024c8a98089001a19e47398229012a18d405086410b1a1684726834b0ce20cf2050c7510df2454c03f8e7304520224006867902e605e40bb8635007219042c685a106960cf433880a1213902562b9807f012602240068e051ade0b542688177012a02867a4813918f1) (q (ReplayFast.packedGroup 6 0x1c403a806f0142200c40087090e0e055c00681390a5a153c30a81610c2e30244574139803604e2050c12b003602840a9815780e201d40aac8131189054e03a80730c72382c29840a1825601d403987df0e1e00340aa812b0cee03a4096807100e6226446a8cbf110e0d0c30d873911650176096801b00e201d4037805d119222740c284c518550176044801b025601c403a805d103e1d0c8578b21118a185405888c080bb006c096807100ea01bc42e90b51119006e09586f3003604d4095805d11a213ec0cc88bc80bb017400d888b068604ac07480a0826b375c095405d80ba01c40378135011202541978014826b006c038806f026a1e4c380887b02a504d600d8eb902a5017609a807100de01cc40f93290e8646bc75c8325069a006c095805d02a70224436405d81121bac02e885710c2479c283802c826b04b4038806f01120cbc42e401b846204ac096807100e604d400d888711320d4c65f87930e02207c466800d0a8e298446988d50efa2d446ec801e803704d4095812d00e201cc0ab801b0de6056443e885d064a4d6417e815282b301c40398cbf10b2185c17b887e8037055c09a8eb900361854440401b825604d40ab8eb9025a21f403a8073001a006c40f87490e02185c37f87a310fe18e48898531033a21c20abc12b00ea01cc3c886ff02ab18e416a8530826b04d41a1812b01d2055c37988b10a8e233427d815482af04ac30b8615016222ba09ac343025603a42a488b0825704b444d8135119e207c3a190af0256231c0388075102505560cc88ba82a721cc1a9887082a301c403a8073112222fc00d90b1197d053e006884081d33b0407440cf80e201bc43d8163019e00b209ac1350c2a238209ac00d11ad04b6229812d00ea01c409a8453118e204c3ef8709029b01bc43d41398c2a230209ac453025704ac096c08910d504ae038806f10f61d0c8d78eb9111200bc45a861711c1049e11380d880ff01fc00a4123807a064c7e681110346244a090c1cd12c1046e2be91ac80b71cf402d411187e222da015c6ed01121ae42a6802a821f021c084cd391a761b42081c3dd0092097207dd39b1ae903e630a8c5a81ef022454340c193d2038a025c4ff011203dc06b80c10d5203e40258c550aa217dc575404b81f203dc06086150c2e012c60c40f981f2038c4f480d681f3038c07b80d701f23154631877d017e02ca07cc6150c2e18c460c40f7801a035e17d80d70bea1aa46a48617182e0f3c7e884b910f210d42d6840081af185417d40c1a4ae325c354800d046501fe13a801a805300a403f8935126e02c430c88e880db348c25e853d1c160824752403d81120c6a014c07f126a24e4288800d0035008e04f86ac803f030400f80230dea383447882d511f20ffc2fc83e51d3a406445890e3062a00a46eb88fe805323ac47388f10d1a0d5c01e84bb0351008e2a581a8803f1bd42db82af0182150c07983d721c60a1c4658e0d0c8e007c36782d507fe0fac6d2873100d9007e70685b707ae03041e186770fce007c090837d2046008c01480d707fe17942e040f3850e3782060c957018203c405888ec81e3185401a40c192b214444a986150181018e031845a800f108400340ef8b6607ca076ce0501f5039e180839481c3146425440cb88061582063c0d3098a051c7f091b716d503060068034815b026401a80ad21c6032c07380c1032a07341a1828704ba120c6c140c1877e039c1ea83cd06160a8c35e8679001a00bc28180c101da031c07084d0818f031c07b81a681db02cc40d87c90ef2032462140c78cf2027c1b88819207a0fdc00686810182031c311851117f9031e01086d70a9e131c83980c6819700d406580e79ce62782065c035013202b415180cb0b5616b41b392d300c64154073820303ee4814989848f02de1b3c84b40e783d243f2065d09d006902b687180a7015a35bc1b381b101ce032c4f640e7806e0dc440d877924022d2430c89be815b02b40d890e3014e003406080ed019600dc69986191691032e8718b0e815b454c87180a7045a00341578e05265e0d2c4f080c1015a09cc065848309020a8431b80e7060603b40798235013e178a076c7d913d9039e87181a6819738146c140c1a4e23052056c0ad165e0fdc343835305e2370c05985e2815b49dc5cb40a7a2a608bc5c74099806a27ac05880af01c62ba203dc18b013100d659d807b168e029c5c9833f006a1af4160883b01822fe2053c03513ce01ec5a389db014e2b8c1518abd08c600bc0568bf30196301c04f80b31cf6206c91486190ef21f243eb83410fba29b4742849f056e310c0da84508197029c59c40b3813e292a056c54f00f62d1c017847321f62fe2053c0a70a9e00d44f38d01015a01ec5a389db1a222a945368e8502fa3cb2056c03500f62d1c5fc80a708e600bc16040a793b600d44f38dc7047e02248f58a6c806b029c5c980350a86301a01ac9db014e2e4c01b8a4b10361de414a8a6d006a2b8c74290bc814f00d41bf80a701c6301a053c03515c601ec5a383430d7a22c437989db01120a1c4658a6d0c8e188439081b11586121412e4035a1c6301c03d8b4701660d346d7814113b619fc04f86ad10361f5c5618035005e2fe46828bf280f7029c05689db01962e4c1a9827f16a220d44aa807b15c6039c526407b8de6276c981893b17f2) (ReplayFast.packedGroup 6 0x16b4251834304ba0fec02484f902ea030a0b0c1f9001a02c46a4415b8dda40dc338866302b605761bc83ee82b70d0c75e40638dda018a0acc0230ec1050e34f837b0f4a0fba07cc5a90bb103de07b80d302b22ea407c8c4b0a2614444b781651bae0c1c62f90eb15f903e607c814282b3114c025816482870034629410182e60cf2033c6ed21c2003451980671a91035e541853480cf02cc6bd800d0d3e2464395810106f6050c96e857b112a00aa031cab30889008e02580670df216d40118067001a15c2011c02300ce12f491e91bd0c62003490f87d48047018c033800d00461a0404f8a4b1919019e06b8a33013e008c340867d14961aa471f81ed162603fc0d283f5070603bc8358a7f0cba19ac0b6890100ce0874941843b09720f7a00dc67904cd006600d801882af006c8fc4155803610e20a9c01b08fd054600d8d2a829f006c72f414d803625ea0a5c01b0e6d04e600d8364826b006c8b5412d86260102095cc9d190a15a45bd411d8c322c2a074c0e9030205fc5d840e9928206144bb40cf8da6375c03a40c980ea02140648dd71e1103260648dd717e9032606480cf0cc61a4c43c8fba819f032486e91a08193075c0a580a6810b0214060c8a9009502f628880d31d1102ce1bb869f1506050a050c34305460ddc75e814280eb16c463a800d00ea31fc63780a112fe2e6427d8c46814301d463f850122b2311a03ac07518ea14440068c6e810f034c28882b7080a468a03ac6a901122a5c63f81a30a22027c20280bf0d5901ce0328d3880e31b1436683970ee501be2e6845e80bb3aac04f808680b300344144045932600343b4404193261da4278800d0a82259471881a6807337042a9401b8082006c01c861b116500e630a80408037010430a801b008a233200dc01b00720dfc071805d103602cc02c88e280bb02243eb878d00e201d402e802f02a9010600d803906fe038c02080c111c602cc40d872911aa003440f88cc8083030400d803906fe038c03787fd103a02cc01188d90d0214c4020801b1fa21454456406f803600e41bf80e30182032429880bd0142010600d803906fe038c351803700ea01bc03986791c0a033c35e82a300820ec48058f4d049a4252067c01b006e01d403991351b0e402a020c6bb0b5601046b78e050cf2006c01c837f01c61a8c01b807500e60a8c3ac890308b6067c80540bd803600e41bf80e301820324298807100ea01cc06785a30c92193c328802310361de43c687d7017a19e470280e9036201044e5852f252e0c9c158811d005e071c42c411d8112218a05ec03900e201d403988d924de02f2067c01b00720dfc07180c1019214c403a80730c26188406788d9023a206c059411d807201c403a80730f1a1f5c65f80bd910200bc05e40cf803600e41bf864c8193006c01c807500e61a0431c802311b2206c0068729103e2342060c01b00720dfc042c0e300c728cc0254059803600e41bf80c08073006c01c8063006e0164064910110ed016600d803900b2068c30a80b311c6368c04240c9803600e4059809f00c6016446c8da30191018e00d803700b243dc37d864b019e01bc03980632192425479f406380b2454c37d864b00c601d403989cb08c208a480540cf803601d4037803705860d9c23a91df1e99032635686810a6102165da853080c7006c01c806301660224064886d00b22cfc4458eb9208a1e3a031c05900c61bec03a806f00e6192c87b9153019e08a479f80852015033e01b801a80c7006c0d1803900c5032600d8059053a012a031c8770d0a00dc356801a8073016440d806301121ca406480390036068c3c6872900e201cc08e8859019e187419283010726212208ec72900e2053201cc03900350326038806f10f6219205ec8131181028630b88ae80c7028437d864b00c5011e299804680c7006c03180bd0192425416140c98df619e46c0801b00c602f401b807500de3d342438f32817b006c01b807500e6402a031c24700c5028640d872900e201bc050808910f62162050c08910361e3475c872900e201bc0398161064a05f41a6932b1092186402ec77d1d72221a02cc04511220034449861511310116288801b803604b4050883d0112217409580450e8e429469f90e310e5011600d812d014220f4044885d00de033403881628037006c02e804501122122022c05d003604ac096806f055e02f4427818500b220dc0c980cd023a212c182807100de3cc47db80451ecd016600d805d017a213c40f87010f460614095831900b2212c6b0875510a902f602e801b025602f45378836817b017400d812b00e201bc0bf80cd02ba1d1c8528d3f21c6212a050cdd9025501760958dd900ba1864422405d80ba0224095817f0142005440f90e30e02215c3d18d611bae21b2050c17f00ba04ac038806f019a05743a38701214a1e8c69f82b7014208fc8d940a1a1c621d202ec12b00ba1874537814e80bb0174095807100de05fc066861d02ba1d1c8528d3f21c6003443b405d811204ac537802d1c1a2184036850b10bd0166871812a803704d400d812b025a01c403a806f00ba0284464889d11a2204c26287df18561c240bf887b02c6211c43680c906920c4402c88668143017400d80a1117e04b4448812b00e201d40378813098a05443ef8c2b0e1205fc43d8163107e0bb405e40a18036)))) (q (q (ReplayFast.packedGroup 6 0x4dfc166848900ee0a1c0aa405d8cf20a1c82e4043807a00d402184151d35010e01e842b006900fe01e8035004219e432d86570cf608c4021803f040a27340fb904707fa026a021c23100420174021809302264d3c0aa8cd1007a00d40b0c41f19c9055601e802102264d3c01a8119885610847474113812600f401a811323be026e04d81191c92335208cc409082e3342089cd191a1a105c653409383fe082408786570cb617c433b8e650c76173c049410f83fe00f4010865b0cae3f0c1ff4043821e010c086c2091cb9010e087805d008600f401a810d19ba3a5420b8eae821f01740218231007a00d404c8e4b021b00f49bf803d0ace00d204cc03d00421b2c9b08099059a4dfc24440998412395c104803d006a103c7324043807a00d401086cb0cf2344c04c8d0907ae0d142468d0d075a10441ee8043194d026601e803508363462041c4230836337202ec23100ba0264041810e81e300d436586791d2a106c2148e8301e23352041c03d006a0434041841f1d05043e04c8e9b021b00f4010914b07f1026601e80350132105c20580831d1d026604c810999ca041e1048e6481e30f5c1ad87b700860cca04cc03d082600d2041c03d0f6e08a202ec077007a00d401086cb0cf2196c32b867700ba0f5c1ad83450106026420b87b701e207fc02185f1255200dc24681650c76173a078ccc1047232e202ec077007a00d401086cb00ba03c41a28407010503c601e86790cee183401b80999be208e471640839bce08e4711405d9bc608e470f403d8cf219dc33d8107007a0264104808301e2037402e8d25023e32aa078c6cb0d9a1b1433d8dd119ca046407840838412080c33b8403004201040848dd119ca043405191cf0b021c7c35a808301d612dc25a8eae821319dc020809f05161dca04cc03d0cee041c732810f0212010404f8098821333246db86cb0d9a1b1433d811901ba0422087ce650042196c32b81ff000a043c72b85d30be219dc6878164821f1b2c362867708621eb201ec107007a195c32f816b02d20bbc04c403d820e07f433b838f007a195c32f816902d60bd2086c6770465041e145810701c600dc97b41078cee19e4143815e81fb106c72a40998d9619e436686c50cee19ec06e810e80430a2c33c867700420a1c1094021820e008432b865f0cba07c43ab936a8123174c04940218132008436586790d9a1b1433b867b0412043404881a3022603f4740810e82273994089815500d64e0a0aac6790cee435a089c6570cba433a048c0210132082408682050cee059414386cb0cf219dc6ee80051cca01542e88e690c76397404881e1022635a41688e5102f205ac7308db71c7205542c385f91909044e26e8e8100e5043632b865f252902661458099004219dc0868041022606c41078773020e008432f86570516026433b810d0082044c0d8820f0ee60bd432e875682270a1c32b865f02c21dcc1018cb9020e357417a811302d636a20b0c4dd0cf219ec107852116d201ca086c02101320a2c0868677050e1b2c33c86cd0d8a19ec0b0809f007a083c2908b69021d05866f882031cc9043601080990516137436586cd0d8a19ec0d8820f0ee6027c03280f181ba0c7a04cc28b01320a1c33b86790425037e0268764815b32f466a85d719d10266010865f0f5100860ff81fd004202b40fa402189ba0264010801d0cf6037c03940ad8cbe1974679810708f502669b8929e80cf0d5c14782b304de1dda01ac03505aa019a01ac0ad006a026430a8c0a8133058404c854300cd02660338105006a1afc0c0809902c2019c08288cb006a188430a8ae7115604345ca40998132304c05680f08303438c033416180ce0414526410d86ae0a3c34385a519a61c844178831106a06e40d985bd0ef22044396872f0e32176485e80b5184e0e1c1d2810d09ce00620a7c4e5029d02b608280668133375c033c18f031a00d404c82cb0112019c0b08619015a26620b0c0ad0ef902660b08035006e0604071829501321a14356881b0ef2082c30c877d032b4cd4656418f831a02c401a418d82c205be0d180890612008a0b0cac701620c2a063c0a1018e43e404293aa818f02840b7818d010a323c042802706260db45c284030de202243be86d3018e13ec0648c61053a05820c6c08502de4e8c020416fa1f202860138dd5014202243be85b7010a323c5e78b27030a1bb498b907704361ddc3cf8387069a14fc602816518f605bc4c240a181121df404286d321c6323c9058513008241e42878a0f019202842358b84804f1a4c34f81810d3605940c6816f0056025434e8c450cfa1b4c0c780d3004e1dbc1124027963a315c0138c72831f06040448eb2831b003401541818182038a0bdc73d22fd05be2d285a9193100ae34e804b0d261a7401585ef0c2a41e207dc03f01f500ae34d869f0d3a1a4c6a482331796198c227909d10f205bc81b81c10e5608a49a98a3709aa00aa0b7c69b0d3a198c84e87752175058e30d8097982e025a081c9cd020501ee189807a82c31e045e54105820a1bcc442820320c10416379864105aa375c31a40c38d1a339a058c0a7009302c41a18ebd009102c6338903680930584058867922a20a8c35e84cf0b5a19bc1a19055050e073412e8049067604146b940b182c245440578195016241545c78287206e073481c866f0cc6) (q (ReplayFast.packedGroup 6 0x27c353877317a614546af8cb3224600d2028c16d00630214310867b0062153c02880611cf63f6401e805e80c3017c0188013000e008404f817900d601c202fc051006a0176284806480a3004c36586cd0d8a013401b831e806300c400386570cba00fc049843109de001c33b8210809b001c33d813101b900fe28a803480631b2c362859a8027004c018800700d6001c01086570cee19ec32e823309ba01cc40780bb09ea10c490d403d80d6001a018ce65006a00c42098e56806300d400b841f1ca9005e00386792349004e33c8677012612f425d80351cca0f5c72a8037059d001e04980070026195c32e89cf007a12e425e8679002d004e0108013198a001c01e86570cbe19dc691803f02f232bc6668031197a0bd4168856b021609b43b8874b02da32d2018c01319ca001c01086c50c8205e401f80310cf2195c32f86cd0cee05b406c8cb5072e41047bb92dd013e01345e34031807a0084216921a8027001c01e8403004200fc049842d02f2004c7368e3b1ae2029408b91670e3a1c340b6874b1b7d004e01f803d004201746b28117000e05e471b80310806018438a914d227e017c6fb88070026014202fc021007e35943628641000e05b40b980d91b66363482082cb05e501760188007007a05e420180a500be1c743868715229a029401f809300ba01bc1318083022e35b2037c06f04f9020e01086c50c8200fc003826304be35b470d904102e60b2c2b28d9480df008436286410462001c32f86cd1d7a049a02ec70d000e01746ff874b02da36b202ec65f0cae0bd438680a5006200f4201826101ea0a041bf805d0216045c3b98d6880bb029402e8d7d1bf239f202ec70d014a1abc01e8403000e01bc02e874b1bf205b46ac405d846200f425c80210cf219ec106852101f613740328e8d1a7900fe0bb8006807b00f4041803500ba1054213803f09763a5201ec03500ba10ac01e80928107008490d86570cee352432e8007006a017420a808309ea10ac01e4083a6de19dc0d38d4909da350c0928e5680bb024c02e8caf015a020c25d936f19560494664408380ba32bc01a80070cf219dc1eb8cd1080e0b3c66a84ed0095017601a80e500ba0584668405d812619e432b86770cba0f5c25d8d4926de13d406f8caa807f00d433c83d71c41001e33c86570cee1974049805d000e00d401f84ef1c420f5c25d8d48807f001c01a805d012619e401f84bb07ae046201fc007006a017408c8007004219e436683ab0aae2734081803f26de34a203ec0211455001e00380930972197433c865709de12f400bc677020d001e201805d012600842168007002e01f46b88e8b1c761384052808f02e202dc6cc40178cae197400384f3012610b425c84bd0cf219dc04180171cd9020e32b865d000e13cc01086c501261904216809900ba020c6b88e3b014a045c04d8df906061a3c70140838126001c03ec6570cba13cc25c84bd0cf219dc00bd08d078a025a003c021012610b402e8175000e391c7458eb71cf201f438e870d0e9605a46e640078126017404c84bd0d8a001c32b83ef002e05a46dd40178126017404c84bd000e028c00b81691ba1005e02e8021012612e425e84030132005c0b48db2802f00c407280a504c601f40a8871d093a1abc03780d50252020c6e2806509ba005a06ac6790cee190c9c0855901aa1812051c42d02d236fa003c42d0806008405180071c76047c0ba91671cda4cfc38e4007804219ec2c2811f000e005438d80d30c5206240788d35070205d469e40f18cf6049406e409980ba024c01080991c6603c46db80fd097a12e4084842d1caa001c38e81750e1a1d2c72841098cf2195c33b865d09de041e0b1908c81fb00d4078805d0d9619e436286770b36108420a81a71caa395c06f813e81e305a404c40cb89fa019204cc6570cba13cc7308d6900ba024c33b8099022e026c6a4813d0276100c25c87631a063bdc38a914d0ff6059c6c840998cf212f425d83d7006a108472a405d81261b2c32b86c50cee19746708099195e13cc270809b00ca32ac0658d4900ba166a065c0651956026c33c8677097a4234664812f196a16143608c4e8133024c04c80ad8042331436686770cf6026c26e8065195602ec8ec8b69194e097465c823d11ea032c25e8034813719dc11984bd18f102666648ce101261b2c3628677025204942cd8cab00ca137426f84d91a9233542168cd08127008490d4083810604bc0928d58810734940948d1e80bb04bc664404d997216fc6684043825e037201fc0350a2a4e1201ec6cb0d9a1b1401a811923ae00f426e804d00ca0c7a01ec679085a1d92010c021007a00d4021803f00ba024c8eb809919a218ec04140998126043c1048e5d007a0084049820923ae017407e80348127017401f8043007a0a1c31d809319aa3a54102809901e1024e01f803d00ba18ec0218035081e043466e405d8086042201fc043007e07fc0fe8cc8807f017401e802107fe017401f803d006a19e433b80930b9e0a1c0b285fd1431024e0838093008600dc672409380ba010c01e80210cee05941ff80ac80bb196c32b85ed1f26008401e80430d9619e433b81ff03ee33a46728cb9006e01741a283d70c1a334202ec0370086008401e82cd19b219e433b937f1b36334466085bf0c223262021c043007a1b2c010805d068a) (ReplayFast.packedGroup 6 0xd4288807d02de1aa4025908d009202740498b1080972b8403e804900950086035816f0d52423402492e3027e2c44189802080fb05bc04480dd1b1e145428c8bd3006a27440b780eb21920a9a00bc08b002e02244d04017811205bc0458017066200fc143808900fa021a049d2230041022e044800d010f144400a4017810a02243be89a5010a05bc058801680ff034c03f407d806e090468a4073868600dc01f8f2b0546292c41086e90cfe05bc0178031245214642a787eb130203fc27b83e307ea320431180f8809301240b580ff06060d540b68b4e809301240c880e2809300fc035807300920c4c20184dd021601f41fa93411a9627dc01b935320323d1c80e860f1de101f65e5803e8093068c024407383460dfc010825880bf13f401a403b812600ec0708040807717bc86b803b00be2b2c5e3403b807601cc02f8bc7163a04ac0188bcb00e62dec01d8c9d163a0d7403e8291099a44f455c838280e7026c0398041012612a2039c08900be2f1c19f80730dfa064404c80870115026602f8bc70d7a017402c4073954e01cc02f8bc701ce2c7401d8c9d1382057c0c5868b26560d34708408b86260f82043c54b035d01ce039805f178e0cfc35e81af00ca4232039cc990d7a423402f8bc700ba21a202fc07d02be017c01d809900620dfc64e80731382036c67b8b1d01a63c5c0a083751b5d01ce01d809900623274045805880bf2dec01d809906fe021c64e404d8f8a34ba01dcc9910d200ec0268b7b012a00c40448aa7028a05f4813404d807602542a5805e8077027c2a48073190a0224026802f069600ec845409fa11a0b84018807301122a9c5bd80db204d01ce0af828900b63bf458e8089154e2dec64c88a918ae48440b285a9004e030c03987771d2d01ce99d821505221bc403984c123e61e3c190834d0ca64caa04cc099013700bc414409986fe32745bd85fb0132315c04d8c8501b60a9204dc68901122a9c13f88350db6153c04d81eb0282020a04dcaa704fe20d436c82910982172c3038c98813332741bf8b7b0bf601f41bf80d316d63d840a08dcf01b5025e8b781e71f41024e37c85b51051023e5b5827502821ddc38983a881170dfc292808716f60d0c35e8064810f00c45e38353028e01f4041c0d316d501f60448aa680bb152c02e406195be04145d6807d174e022452a8061034501f65d6800d0a222e92001c003058d01d600191da80e7000c0e4407180062eaa037c00312410196001873880bb000c6bb405180061b42026c0031be501260108ad2808b0a3c1ab87108087147401a403384764d62018c03100ba01245378031006601240228043020a25e2021c61d0066022401680310092011447989f9003d00c60188043013e014407581b1010d00c6001808500860144018802300ea0bc4026881b0e52027c024854b00c22d9c06980870fce2824570824316ed018605f80228063000c011881b0ef2027c02880310092086c9798087017a13fc5d98515166606c41468ba3006a1af407586a514be367423040438092003402140518092022402880890062295c04280750092068c01188191046187430d903d0e32267453a86f90976152c01e8a45253a420c6f4405f80061f9c5864051801a2a42019c519006200cc02891590a022e8a019c17f00a2145c064803322c2017c8718105160d00ce28b80350092032404490e3097a28c457a803280bf145c064804900a21bd48b090e100be18744d8405f8a2e00d44fc804880a3000c28b80c9011201240188bb7152a05fc0668f6116da09c42a587e723410136006804981120124028805f002a033c03a804d14623afc8ac8a8080bf01248718049019e017c0248061160a248c283915915ed018602f803101d201d4028804922c233dc8ac91e880bf37640244051809200c40288dd91281014601880491762141c8ac8ba2809b438c024c03100922ec42888bb680930224024801518da31ac01b86171842145430a8087006a319c0d8889480930144288804d16da31ec024808a80a31444784404d8112014454a8185006e21bc026405180a206c490087790f3e2e1c28780c880a3014402ecf0918f618640588a0c80a301447028037010a0564178807480a3010c01182f1009b146c0644043806200840d18b0680630864018403d800629ea018c03108a600f401881a30a2214546338631006a0ba4162403d98e6114c14f40318062114c05791a08063030401880af006e065408e89b0806302242298a9503462a4405786ab1339008616580e2802f022455440138dce1acc09c814d00aa0b5a003c0a90269000e03e80070026081c00180310cee19ec00b8eaa800719dc01880170082000c0108679007a013402180511a5216fc69180e080a319ec06e4043800e004c36586cd0d8a19ec18f80431d02374408a8d7c809b001c009867b1a82010c7408dbf022a35c201ec00700421b142e34017807a000e00980070d961b343628035000604c4026831f0826107c6a180171a8101360658034800700c40098007004219dc33d82071b4a3aac0268201076e0084366825d0d9619e43628677063e34a469a8d41000616fc11e8a1c806301440098007006204cc36586cd0d8a017c0328061155e00d402e831e80cb004c0038031026619dc9b8823280c312f44fd405f800e1b2c33c86570cba))) (q (ReplayFast.packedGroup 6 0x4416c87890e5a1ba43d085dd070a015c003402b802e00bc023802701120184016896d11e206dc32082730f29008e0158023006a16dc4da4035805600d401186150c360a1c4948af301e6016c0218b14803f00bc4788fb912b9000e00f8002803300640de40638332000a030c8cb000501765f1800280b74c140014059a1ba000a028c6f50005013e34b8002809700645de404980322f12023c01900c1010600c8b9e807f00644a2403d8032250a01dc01913ad00e600c88ea806f0b5400140358632000a018c0031c1a000c0158319005a0094007402f8de6000a015c7510005009e6ec8002804b01b40014023860a000a010d1590005007687180028037034400a401988a6000a00bc1050005003626186890b91000e0018021006d000e01880b11a160034001892480230a3c345852a801f145c01a400980a60062001c6190005001600b803d007200ac00486ed000a19c4323800f04120814358844f0045003e0049211001e0b847524005800a08a400d8379020100168a980090dda191c05980390012484435c828b003615f403a8011003a07fc10486b1000a01ac01a83db018900160438123032600140488fca803b078c21e83da8023006c00e8009010200bc22383790021006e376815c8023009400e81732319003e027803480131bb4004869f01ad002600492110dda009c0fa82a906f207bc0074009811200e41bc800900e200ec1a182e124221bb4013844507de18ec2bd8ebd0a9a0aa43b584850902336c1ff81cb077900266eb8011007e00e4004837905c2022435c804102da05cc36f81771d5200c400d81370465010601c86ed00560fba01fc37904964ac40b990a8802300e431d802b00c500261bc9211007e18ec17f80630496199c0b9833d041202140088025209a002201fc6ed1c2a00fc01191531942140a01fc039097e0de437680410d9e42a40b9803f04a5010625f843108660de450b845d007e00ac1f78173067a01a41de403f80b6425411482a90286128a01ec15b1bae00c201dc04708ee117200bcdd70006005c01c8619004601f401b4017814e005a01ccdd7001a00c600b80028043000c05880178c2a005a001c039006200ec01b802f007e008c0068051004201cc001803d170e1e7c3bc92f30da900ee01c80310076029c0178e7280770084039804900a200ec01c8031000600f400b807f005e00fc53e8b870f3e086c3be81c300f60102024c059007200c4024802f007d012636a8003007a0084039835300b200e401880d304fe020c7b08835028205f46e7804b0d1213f436d9253006900ee01c803100060084039803d00ba0d5c34580890efa034c01d806700a2012c2a38065099a023c01f403b804201cc001803d01a643aa01cc003007a149401d807700a2008403981850a2606b4020803f00de017402484fb010a012c0cb834d00720e1a037c02100e6000c67b803c809300ec02885130082012403f84fb00963f3c07f83f509720874077806e809302c402480890efa0084039803b00a2034c0c28096807700ec0068022807700ec01f806586861af403280588077000c01e802100e60d4c0a380830da9005e00b803a80b3005c02c4041802e0102043c0170221021600b816480ff005c414407b802e4e8a03bc017191101ce00b8bce80bb005c5934051802e323a025c01718c1012600b8a24807f005c5c2403d802e3292010c017007e2e1401e803100420a543be8049052a2752024c14725de060c5b5403f802e00f401884c500a2000c65286bd0042012c02e8c89191e02243be8049051e1a2c1a390bd052e41dc3bb83bf1f9e42bc01f85c91ace19cc33386710b76110401d91d51f1a28fa028c08913a9012e00b80af1051012600b80aa807f42bc81e917321a100f600b86bb00420d1c37d80af00a215244144037802e3eea010c0170042323c006815e8043005c7dd8017144a187401d8d0b1f9d000e00b8003170a00845e7817b006e046c6308c8f0a0e04b2001c01700060104010807b179d000e00b80890efa0a4418e8037191e00845e780cd066a0acc018877f0e0245940a08003053a141c6304003802e00dc64780890d72141c630869d0aee33ec66f800308b500de0068017007600845e786b902be20a402e80c680430084059801701121df40108b2701a64c5c3bf8705006e323c04a80312586005c3778095001a00ec1e28c3d007a2c3201bc01701121df40698185006e025c5124037802e02243be837f0b02028401d80d3164e4c5c3bf87011f4201dc7b58273024241da011c01702bd008600b8021004600346474023802e2e14044877d030a009c9799027148213ec3bc8031028231843cf8e930aee09a41c34021802e0084647801715920162010c01700760dfc2c080a0802f005c0588020802f005c010816f0a32144428a803f1301005e01080b1006e00840b780170046270a01fc9f90069005e00b8021010a05bc0119086802f038c0108511002e008e4fc803e802f008c40d87790042005c042808900e601fa01bc3131962008601b8017004201240d882ea806f00dc025802310361de400b8087036218ca043c049004101f668589248097008402481b10096021400b80d30a220adc1158b1880970034010404981da00fa010c07d0a2a00d42888089009203ac29081e51d1a075401040498a2a) (q (ReplayFast.packedGroup 5 0x34002800f000e0022007c0171919003627d80370042000407b4007802e012c64080110036001a004c0271305001e0048022800302240004003811200dc0008059009e017c07b40018002003c0038001002218740138003004231a2000c007002a0014017801100c6000402380190026144c62889f90335000600385a50022005414780270a02130c27d801d001a00043bb803d217227e401c401d805e018c0028027004a2622000c001243a48d200cc02f00c600140138975008e000439081b70c36007a003c015005e005c00e8027002200a4031828f000a001c4c7803f003225b427d826f13021e744124007800e004c2808c588053003c0088015000a005c013898f007e0004881882f0ef22fda00ac023003a005c0138927005e018c2808afa802700045314011804e00c401685130029002e0288063004900261ab90bd0eee1de481e87830f3e440c6c58385070e000425282650152004c31740078a02011a000c62100c2005c00e89b50002022426d40018012004402a800b00021694147862b0c5a1a1c1ab8043184e039400380350a9e1e7c40884c109ca00ac02784f28023002c000828f0c5618b4004909b050a0042004c02900be0022014c0010c46188402e861b0081002e30e80018c46000400b8048801300840234001802e0d5c000828f0c5618b4343800b063a00cc2ea81df0052309c01d90a50e6a42dc85e81b5008a371c1c2879f0e52458427280b902a6052c00487410996052471a8079102901160008033007642948b6403b8d0e18b431580010baa00a46138357051e1e844188387070a362c13b823f05621ddc2e484e5017204540a5402986ae00a2019c357051e426c014c7850e5a1de43d0824e80170d5c14786210016426c39687a1070a00bc7bd400b86ae0a3c315862d0d0e1754014878f0f1a4294396879f184e0e1c3ad800a80531a1c316862b000201542ea803b004e01140198028808b1a1c316862b000201542ea803b06ae0a3c3108033008a00bc7bd804c808b00845af403b851e0ac4022875323d61e543bb82770b9202e4272814b030e13140ab400b86ae0a3c3c7870f0f1a429439a88350f3e42f405a8d8b070e053c1c240018c42000400b806100750006147862d0d0e0d5c02b80530002002c04682dd0ea61cb40dd87a10e4a4d7c1c240578c42016c02b804f06ae0a3c315862d0d0e010c84d8c270baa0394003854f006a1e7c40884c109e5016e147862b0c5a188402d400799ee001c6e3405b802e0d5c013806111ee21440218d2e80af005c0308a00805718840159161008d010e39687a1006b0e1c00383848023169414783570d0e) (ReplayFast.packedGroup 0 0x6e000404480030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38852 : (runProg 6 (evenMask 217) (s38852,get4 s38852 0) p38852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h42 h44 h46 h54 h64 h78 h79 h84 h106 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s38852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3808,(R Z7641 u116 116),(R u1 Z3 1)⟩,⟨(R u84 Z1004 84),Z5279,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5692,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6416,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4399,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5382,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1961,Z5838,Z1961,Z1961⟩,⟨(R u57 Z3020 57),Z6600,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4785,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1426,Z5479,Z1426,Z1426⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6060,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3318,(R Z6876 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u14 Z771 14),Z4883,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1614,Z5579,Z1614,Z1614⟩,⟨Z2454,Z6232,Z2454,Z2454⟩,⟨Z3570,(R Z7128 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,Z7769,(R u65 Z31 65)⟩,⟨Z1047,(R Z5303 u117 117),Z1047,Z1047⟩,⟨(R u44 Z1833 44),Z5725,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2825,Z6464,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),Z4471,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),Z5402,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1995 7),(R Z5865 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),Z6652,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z573,Z4804,Z573,Z573⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5499 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2262 44),Z6104,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3372,(R Z6899 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),Z5202,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z5607,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u108 108),Z6276,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3616,Z7164,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u54 Z1092 54),Z5329,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1871,Z5791,Z1871,Z1871⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6512,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4627,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,Z5425,Z1336,Z1336⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨(R u126 Z3198 126),Z6715,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z599,Z4830,Z599,Z599⟩,⟨(R u126 Z1533 126),Z5523,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2345,Z6138,Z2345,Z2345⟩,⟨Z3445,(R Z6990 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u84 Z894 84),Z5224,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u42 Z1723 42),Z5636,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u54 Z2579 54),Z6320,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3691,(R (R Z7360 u28 28) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4279,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1135 7),Z5350,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5812 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2954 121),(R Z6558 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4715 u117 117),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1369,Z5447,Z1369,Z1369⟩,⟨(R u44 Z2196 44),Z6018,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3257,Z6764,Z3257,Z3257⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4854,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1571,(R Z5555 u117 117),Z1571,Z1571⟩,⟨Z2418,Z6184,Z2418,Z2418⟩,⟨Z3505,Z7061,Z3505,Z3505⟩⟩,⟨⟨Z935,Z5247,Z935,Z935⟩,⟨(R Z1764 u106 106),Z5661,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2652,Z6368,Z2652,Z2652⟩,⟨Z3750,(R Z7520 u116 116),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3824,Z7653,(R u1 Z7 1)⟩,⟨(R u84 Z1013 84),Z5286,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1821,Z5697,Z1821,Z1821⟩,⟨(R u54 Z2722 54),Z6424,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4415,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u120 Z1223 120),(R Z5386 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z1971 u118 118),(R Z5843 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3030 57),Z6612,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z543 u67 67),Z4790,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1431 84),Z5483,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2250 44),Z6070,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3323,Z6886,Z3323,Z3323⟩⟩,⟨⟨(R Z783 u15 15),Z4888,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5586,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2472 44),Z6244,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3577,(R Z7134 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z35,Z3875,(R Z7801 u116 116),Z35⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5312,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1837,Z5732,Z1837,Z1837⟩,⟨Z2840,Z6476,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z342 7),Z4495,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5407,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2035,Z5956,Z2035,Z2035⟩,⟨Z3071,Z6672,Z3071,Z3071⟩⟩,⟨⟨Z578,(R Z4809 u117 117),Z578,Z578⟩,⟨Z1475,(R Z5505 u117 117),Z1475,Z1475⟩,⟨(R (R Z2316 u46 46) u61 61),Z6114,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,Z6924,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z853 65),Z5209,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1678 1),Z5620,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),Z6294,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z7217 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4191,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5334,Z1105,Z1105⟩,⟨Z1879,Z5796,Z1879,Z1879⟩,⟨(R u57 Z2939 57),Z6524,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,Z4647,Z440,Z440⟩,⟨Z1340,Z5430,Z1340,Z1340⟩,⟨(R u57 Z2097 57),(R Z5990 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3203 126),Z6733,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z625 u15 15),Z4836,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u126 Z1544 126),(R Z5528 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2382 126),Z6150,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3455,(R Z7000 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u84 Z901 84),(R Z5231 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1739,Z5642,Z1739,Z1739⟩,⟨(R Z2611 u118 118),Z6330,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3708,(R Z7444 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4299 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1143 7),Z5355,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,Z5818,Z1928,Z1928⟩,⟨(R u121 Z2958 121),(R Z6566 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z509,Z4770,Z509,Z509⟩,⟨Z1384,Z5452,Z1384,Z1384⟩,⟨Z2207,Z6026,Z2207,Z2207⟩,⟨Z3261,Z6812,Z3261,Z3261⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4868,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1580,Z5561,Z1580,Z1580⟩,⟨(R Z2427 u15 15),(R Z6194 u28 28),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3521,Z7073,Z3521,Z3521⟩⟩,⟨⟨(R Z942 u20 20),Z5253,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,Z5675,Z1788,Z1788⟩,⟨Z2658,Z6376,Z2658,Z2658⟩,⟨Z3757,Z7558,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R Z7736 u28 28),(R u1 Z14 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5292,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1825,(R Z5703 u117 117),Z1825,Z1825⟩,⟨Z2735,(R Z6444 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),Z4443,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),Z5391,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1976 u118 118),(R Z5849 u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3034 57),Z6628,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u44 Z550 44),Z4794,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1436,Z5488,Z1436,Z1436⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6080,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3333,Z6890,Z3333,Z3333⟩⟩,⟨⟨Z803,(R Z4894 u117 117),Z803,Z803⟩,⟨Z1653,Z5591,Z1653,Z1653⟩,⟨Z2489,(R Z6254 u28 28),Z2489,Z2489⟩,⟨Z3594,Z7147,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R Z7825 u116 116),(R u1 Z39 1)⟩,⟨Z1076,Z5319,Z1076,Z1076⟩,⟨Z1851,Z5737,Z1851,Z1851⟩,⟨(R Z2850 u56 56),Z6492,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4535,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5414 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2054 u56 56),Z5964,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3119 u116 116),(R Z6684 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z586,Z4814,Z586,Z586⟩,⟨Z1487,Z5512,Z1487,Z1487⟩,⟨(R Z2321 u61 61),Z6122,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3422,(R Z6936 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z864,Z5214,Z864,Z864⟩,⟨(R u65 Z1695 65),Z5625,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6304,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7276 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4229,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z5340,Z1114,Z1114⟩,⟨Z1894,Z5801,Z1894,Z1894⟩,⟨(R u57 Z2946 57),(R Z6534 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4671,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1358,Z5436,Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z5998,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6741,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z644,Z4841,Z644,Z644⟩,⟨Z1555,Z5535,Z1555,Z1555⟩,⟨Z2402,(R Z6162 u116 116),Z2402,Z2402⟩,⟨Z3470,Z7040,Z3470,Z3470⟩⟩,⟨⟨(R u84 Z905 84),Z5238,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1751,(R Z5649 u117 117),Z1751,Z1751⟩,⟨Z2620,(R Z6342 u116 116),Z2620,Z2620⟩,⟨Z3729,Z7458,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4315,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5361,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1937,(R Z5824 u117 117),Z1937,Z1937⟩,⟨(R u121 Z2962 121),Z6576,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4775,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1391,Z5458,Z1391,Z1391⟩,⟨(R Z2237 u108 108),Z6036,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3294 126),(R (R Z6846 u28 28) u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4872 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1586,Z5566,Z1586,Z1586⟩,⟨Z2433,Z6202,Z2433,Z2433⟩,⟨Z3547,Z7077,Z3547,Z3547⟩⟩,⟨⟨(R u84 Z952 84),Z5260,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1793,Z5680,Z1793,Z1793⟩,⟨(R Z2663 u116 116),(R Z6394 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3787,(R Z7588 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R (R Z7752 u28 28) u116 116),(R u1 Z18 1)⟩,⟨Z1027,Z5298,Z1027,Z1027⟩,⟨(R u44 Z1829 44),Z5719,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6456 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4455 u117 117),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1254 57),Z5397,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u7 Z1987 7),(R Z5858 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z6644,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z557,Z4799,Z557,Z557⟩,⟨(R u84 Z1440 84),Z5493,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 (R u42 Z2258 42) 44),(R Z6094 u116 116),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3353,Z6894,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),Z5196,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1657,Z5597,Z1657,Z1657⟩,⟨(R Z2502 u108 108),Z6262,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3610,Z7155,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3985,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,Z5325,Z1082,Z1082⟩,⟨(R Z1867 u116 116),(R Z5743 u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2913 120),Z6500,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4603,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1322,Z5420,Z1322,Z1322⟩,⟨(R u120 Z2068 120),Z5974,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6704 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4824,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1497,(R Z5517 u117 117),Z1497,Z1497⟩,⟨Z2336,(R Z6130 u28 28),Z2336,Z2336⟩,⟨Z3428,Z6951,Z3428,Z3428⟩⟩,⟨⟨Z884,Z5220,Z884,Z884⟩,⟨(R u65 Z1703 65),Z5631,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2561 54),(R Z6312 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3651,Z7298,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4259,Z141,Z141⟩,⟨(R Z1126 u118 118),Z5345,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5806,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2950 121),(R Z6544 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4691,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1363 u28 28),Z5441,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6006,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6749,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z657 14),Z4847,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1562,Z5541,Z1562,Z1562⟩,⟨Z2409,Z6174,Z2409,Z2409⟩,⟨Z3498,(R Z7051 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z910,Z5242,Z910,Z910⟩,⟨(R Z1760 u106 106),Z5656,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2634,Z6356,Z2634,Z2634⟩,⟨Z3737,Z7487,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4351,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1203 u20 20),Z5367,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1954,Z5831,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6590,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z523,Z4779,Z523,Z523⟩,⟨(R u84 Z1422 84),Z5474,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2241,Z6044,Z2241,Z2241⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6858,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4877,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u79 Z1595 79),(R Z5573 u117 117),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2440 79),Z6216,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3564,(R Z7085 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u84 Z998 84),(R Z5264 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5687,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2669,Z6408,Z2669,Z2669⟩,⟨Z3799,(R Z7592 u28 28),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,(R (R Z7650 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R u84 Z1007 84),(R Z5281 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,Z5693,Z1818,Z1818⟩,⟨(R (R Z2691 u20 20) u56 56),Z6418,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4403,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5383,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z1963,(R Z5839 u117 117),Z1963,Z1963⟩,⟨(R u57 Z3021 57),Z6602,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4786,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u84 Z1428 84),Z5480,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2247 44),(R Z6062 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3319,(R Z6881 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z772 14),Z4884,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5580,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u44 Z2459 44),Z6234,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3572,(R Z7130 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R Z7774 u116 116),(R u65 Z32 65)⟩,⟨Z1049,Z5305,Z1049,Z1049⟩,⟨Z1834,Z5726,Z1834,Z1834⟩,⟨Z2836,Z6466,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z339 7),Z4485,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),Z5403,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1996 7),Z5868,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z6656,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z574,Z4805,Z574,Z574⟩,⟨(R (R Z1470 u30 30) u61 61),Z5501,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2267 44),Z6108,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z847 65),(R Z5204 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z5617,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6284,Z2507,Z2507⟩,⟨Z3618,(R Z7165 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4031,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u54 Z1095 54),Z5331,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1873,(R Z5792 u117 117),Z1873,Z1873⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6514,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4631,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,Z5426,Z1337,Z1337⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5984,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 Z3199 126),Z6716,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u14 Z605 14),Z4831,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u126 Z1535 126),Z5524,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2346,Z6142,Z2346,Z2346⟩,⟨Z3451,(R Z6992 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z895,Z5227,Z895,Z895⟩,⟨(R u42 Z1726 42),Z5637,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2596,Z6324,Z2596,Z2596⟩,⟨Z3692,Z7406,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4283,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1137 7),Z5351,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,(R Z5813 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z6560 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4719 u117 117),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1370,Z5448,Z1370,Z1370⟩,⟨(R u44 Z2198 44),Z6020,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3258,(R Z6783 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4855 u117 117),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R Z1574 u15 15),Z5558,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R Z2423 u15 15),Z6188,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3506,Z7069,Z3506,Z3506⟩⟩,⟨⟨(R Z938 u20 20),Z5249,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1765,Z5672,Z1765,Z1765⟩,⟨Z2655,Z6370,Z2655,Z2655⟩,⟨Z3753,(R (R Z7529 u28 28) u116 116),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3825,(R Z7676 u116 116),(R u1 Z10 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5288 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1822,(R Z5698 u117 117),Z1822,Z1822⟩,⟨(R u54 Z2723 54),Z6428,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z302 7),Z4419,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5388,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z1973 u118 118),Z5845,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3031 57),Z6618,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z546,Z4791,Z546,Z546⟩,⟨Z1432,(R Z5484 u117 117),Z1432,Z1432⟩,⟨(R u44 Z2251 44),Z6072,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3325,Z6887,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z790 79),(R Z4890 u117 117),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1637,Z5587,Z1637,Z1637⟩,⟨(R (R Z2478 u46 46) u64 64),Z6248,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3589,(R (R Z7135 u28 28) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7809,(R u1 Z36 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5313,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u44 Z1838 44),Z5733,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2842,Z6484,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z343 7),(R Z4497 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),Z5410,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2051 u56 56),Z5958,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u44 Z3079 44),Z6678,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z580,Z4811,Z580,Z580⟩,⟨Z1478,Z5508,Z1478,Z1478⟩,⟨(R (R Z2318 u46 46) u61 61),Z6116,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,Z6925,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),Z5210,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z5621 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6296,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7248 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4195,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,(R Z5336 u117 117),Z1107,Z1107⟩,⟨Z1885,Z5797,Z1885,Z1885⟩,⟨(R u57 Z2940 57),(R Z6526 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u14 Z446 14),Z4655,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1341,Z5431,Z1341,Z1341⟩,⟨(R u57 Z2100 57),(R Z5992 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3205 126),Z6735,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u79 Z637 79),Z4837,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1547 u78 78),Z5530,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u126 Z2388 126),Z6152,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,Z7001,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z902 84),Z5234,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1741,(R Z5643 u117 117),Z1741,Z1741⟩,⟨(R (R Z2612 u116 116) u118 118),Z6332,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3710,(R Z7446 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4307,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1145 7),Z5356,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u54 Z1930 54),(R Z5819 u117 117),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2959 121),(R Z6568 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4771,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1388,Z5453,Z1388,Z1388⟩,⟨Z2230,Z6028,Z2230,Z2230⟩,⟨(R u126 Z3291 126),(R Z6839 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4869,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u79 Z1582 79),(R Z5562 u117 117),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2428,(R Z6196 u28 28),Z2428,Z2428⟩,⟨Z3524,Z7074,Z3524,Z3524⟩⟩,⟨⟨Z943,(R Z5254 u117 117),Z943,Z943⟩,⟨Z1789,(R Z5676 u117 117),Z1789,Z1789⟩,⟨(R Z2660 u116 116),Z6380,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3759,Z7560,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R Z7738 u28 28),(R u1 Z15 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5294 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u44 Z1826 44),(R Z5704 u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2745 u61 61),Z6446,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4447,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1244 57),(R Z5393 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1981 7),Z5852,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3045 121),Z6632,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z551,(R Z4795 u117 117),Z551,Z551⟩,⟨(R u84 Z1437 84),Z5489,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6082,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3341,(R Z6891 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R Z4899 u117 117),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1654,Z5592,Z1654,Z1654⟩,⟨Z2495,(R Z6256 u28 28),Z2495,Z2495⟩,⟨Z3595,Z7149,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R Z7830 u116 116),(R u1 Z40 1)⟩,⟨Z1077,Z5320,Z1077,Z1077⟩,⟨Z1857,(R Z5739 u117 117),Z1857,Z1857⟩,⟨(R u120 Z2856 120),(R Z6494 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4539 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5417,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2055 u56 56),Z5968,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3120 u108 108),Z6686,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z589,Z4819,Z589,Z589⟩,⟨Z1490,Z5513,Z1490,Z1490⟩,⟨Z2323,Z6124,Z2323,Z2323⟩,⟨Z3424,Z6937,Z3424,Z3424⟩⟩,⟨⟨Z873,Z5215,Z873,Z873⟩,⟨(R u65 Z1698 65),Z5626,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6306,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7280,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4235,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,Z5341,Z1119,Z1119⟩,⟨Z1895,Z5802,Z1895,Z1895⟩,⟨(R u57 Z2947 57),(R Z6536 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u42 (R u14 Z459 14) 42),Z4675,(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,⟨Z1360,Z5437,Z1360,Z1360⟩,⟨(R u121 Z2126 121),Z6000,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,Z6742,Z3211,Z3211⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4842,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1557,Z5536,Z1557,Z1557⟩,⟨Z2403,(R Z6164 u116 116),Z2403,Z2403⟩,⟨Z3471,(R Z7043 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u84 Z906 84),Z5239,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1754,Z5652,Z1754,Z1754⟩,⟨Z2623,(R Z6344 u116 116),Z2623,Z2623⟩,⟨Z3732,Z7463,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4319,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5364,Z1182,Z1182⟩,⟨(R u54 Z1943 54),Z5826,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2963 121),Z6580,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4776,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1392,(R Z5460 u117 117),Z1392,Z1392⟩,⟨(R Z2238 u108 108),Z6038,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6848,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4874,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u79 Z1589 79),(R Z5568 u117 117),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u79 Z2434 79),Z6204,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3548,Z7079,Z3548,Z3548⟩⟩,⟨⟨Z958,Z5261,Z958,Z958⟩,⟨Z1794,Z5681,Z1794,Z1794⟩,⟨(R Z2664 u116 116),Z6400,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3789,(R Z7589 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R Z7753 u28 28),(R u65 Z21 65)⟩,⟨Z1032,(R Z5299 u117 117),Z1032,Z1032⟩,⟨Z1830,Z5720,Z1830,Z1830⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6458,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4463,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),Z5398,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1990 7),(R Z5859 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),(R Z6646 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u44 Z559 44),Z4800,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1443,(R Z5495 u117 117),Z1443,Z1443⟩,⟨(R u44 Z2259 44),(R Z6096 u116 116),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3355,Z6895,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z823 1),Z5197,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1658,Z5601,Z1658,Z1658⟩,⟨(R Z2503 u108 108),Z6264,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3613,(R Z7156 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3987,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u54 Z1083 54),Z5326,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5745,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 Z2914 120),Z6502,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4607 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1325,Z5422,Z1325,Z1325⟩,⟨(R u120 Z2070 120),Z5976,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6708,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4825,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1498,Z5519,Z1498,Z1498⟩,⟨Z2339,(R Z6132 u28 28),Z2339,Z2339⟩,⟨Z3430,(R Z6957 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z887 u20 20),Z5221,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),Z5632,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2566 54),Z6314,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3663,Z7300,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4261,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1127 u118 118),Z5346,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5807 u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2951 121),(R Z6548 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4695 u117 117),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1364 u28 28),Z5443,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6008,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6754 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z663 14),Z4848,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1564,Z5551,Z1564,Z1564⟩,⟨Z2412,Z6176,Z2412,Z2412⟩,⟨Z3500,Z7053,Z3500,Z3500⟩⟩,⟨⟨Z915,(R Z5243 u117 117),Z915,Z915⟩,⟨Z1761,Z5657,Z1761,Z1761⟩,⟨Z2635,Z6360,Z2635,Z2635⟩,⟨Z3738,(R Z7491 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4367,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5369 u117 117),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z1955,(R Z5833 u117 117),Z1955,Z1955⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6592,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4780 u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1423,Z5475,Z1423,Z1423⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6048,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6861 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4879 u117 117),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u79 Z1598 79),Z5575,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u79 Z2443 79),Z6224,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3566,Z7092,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z999 84),Z5266,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5688,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2674,(R Z6410 u28 28),Z2674,Z2674⟩,⟨Z3800,(R Z7594 u28 28),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R Z7651 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z1008 84),Z5283,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,(R Z5694 u117 117),Z1819,Z1819⟩,⟨(R (R Z2692 u20 20) u56 56),Z6420,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4405 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u84 Z1219 84),Z5384,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1965,Z5841,Z1965,Z1965⟩,⟨(R u57 Z3022 57),Z6604,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,Z4787,Z535,Z535⟩,⟨(R u84 Z1429 84),Z5481,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2248 44),(R Z6064 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3321,Z6884,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z774 14),(R Z4885 u117 117),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5582 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2461 44),Z6236,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3574,(R Z7131 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,Z7776,(R u65 Z33 65)⟩,⟨Z1054,(R Z5308 u117 117),Z1054,Z1054⟩,⟨(R u44 Z1835 44),Z5730,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2837,Z6468,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z340 7),Z4489,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5404 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1997 7),(R Z5871 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),Z6664,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z575,Z4806,Z575,Z575⟩,⟨(R (R Z1471 u30 30) u61 61),Z5502,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨Z3382,(R Z6922 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z849 65),Z5207,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),Z5618,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),(R Z6288 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z7192 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4035 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,Z5332,Z1103,Z1103⟩,⟨Z1874,Z5794,Z1874,Z1874⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6516,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4635 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z5427 u117 117),Z1338,Z1338⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5986,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u126 Z3200 126),Z6731,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u14 Z606 14),Z4832,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u126 Z1539 126),Z5525,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2347,Z6144,Z2347,Z2347⟩,⟨Z3452,(R Z6994 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z897,Z5228,Z897,Z897⟩,⟨(R u42 Z1729 42),(R Z5639 u117 117),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6326,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3696,Z7408,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4291,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1139 7),Z5352,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1925,Z5816,Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,Z4768,Z493,Z493⟩,⟨Z1372,Z5449,Z1372,Z1372⟩,⟨Z2202,(R Z6022 u116 116),Z2202,Z2202⟩,⟨Z3259,(R Z6791 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4857,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R Z1577 u15 15),Z5559,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R Z2425 u15 15),Z6190,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3517,Z7071,Z3517,Z3517⟩⟩,⟨⟨(R Z940 u20 20),Z5251,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,Z5673,Z1773,Z1773⟩,⟨Z2656,Z6372,Z2656,Z2656⟩,⟨Z3754,Z7531,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R Z7696 u28 28),(R u1 Z12 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5290,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u44 Z1823 44),Z5700,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u54 Z2726 54),Z6432,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u7 Z303 7),Z4439,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1235,Z5389,Z1235,Z1235⟩,⟨(R Z1974 u118 118),Z5846,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3032 57),Z6620,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z547,Z4792,Z547,Z547⟩,⟨(R u84 Z1434 84),Z5486,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2252 44),Z6074,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3326,Z6888,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z791 79),Z4892,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1644,Z5589,Z1644,Z1644⟩,⟨Z2482,Z6250,Z2482,Z2482⟩,⟨Z3591,Z7137,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z7810 u116 116),(R u1 Z37 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5315,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1845,(R Z5734 u117 117),Z1845,Z1845⟩,⟨Z2843,(R Z6486 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z344 7),Z4511,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1282,Z5411,Z1282,Z1282⟩,⟨Z2052,Z5960,Z2052,Z2052⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6680,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z583,Z4812,Z583,Z583⟩,⟨Z1481,Z5509,Z1481,Z1481⟩,⟨(R (R Z2319 u46 46) u61 61),Z6118,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,Z6927,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z856 65),Z5211,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z5623,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6298,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,Z7272,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4197,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5338,Z1108,Z1108⟩,⟨Z1888,(R Z5798 u117 117),Z1888,Z1888⟩,⟨(R u57 Z2941 57),(R Z6528 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4659 u117 117),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1353,Z5432,Z1353,Z1353⟩,⟨(R u121 Z2121 121),Z5994,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3206 126),(R Z6738 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u79 Z638 79),Z4838,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1553,Z5531,Z1553,Z1553⟩,⟨(R (R Z2396 u78 78) u106 106),Z6158,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3458,(R Z7025 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u84 Z903 84),Z5235,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1744,Z5645,Z1744,Z1744⟩,⟨Z2613,Z6338,Z2613,Z2613⟩,⟨Z3713,(R (R Z7451 u28 28) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4311,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u7 Z1146 7),Z5357,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,Z5821,Z1931,Z1931⟩,⟨(R u121 Z2960 121),Z6570,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4772,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1389,Z5456,Z1389,Z1389⟩,⟨Z2233,Z6030,Z2233,Z2233⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6841 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4870,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1583,Z5564,Z1583,Z1583⟩,⟨Z2430,Z6198,Z2430,Z2430⟩,⟨Z3545,Z7075,Z3545,Z3545⟩⟩,⟨⟨(R u84 Z945 84),Z5256,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,Z5678,Z1790,Z1790⟩,⟨(R Z2661 u116 116),Z6384,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3763,(R Z7568 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R (R Z7739 u28 28) u116 116),(R u1 Z16 1)⟩,⟨Z1023,Z5296,Z1023,Z1023⟩,⟨(R u44 Z1827 44),Z5707,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6448,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4451,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1245 57),Z5395,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1984 7),Z5855,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),Z6634,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u44 Z553 44),Z4797,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u84 Z1438 84),(R Z5490 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 (R u42 Z2256 42) 44),Z6084,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3351,Z6892,Z3351,Z3351⟩⟩,⟨⟨Z811,(R Z4900 u117 117),Z811,Z811⟩,⟨Z1655,(R Z5594 u117 117),Z1655,Z1655⟩,⟨Z2500,Z6258,Z2500,Z2500⟩,⟨Z3596,(R Z7150 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R Z7840 u116 116),(R u1 Z41 1)⟩,⟨Z1079,Z5321,Z1079,Z1079⟩,⟨(R (R Z1865 u108 108) u116 116),Z5741,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R Z6496 u28 28),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4547,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5418,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2056 u56 56),Z5970,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6688,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z593,Z4820,Z593,Z593⟩,⟨Z1495,Z5514,Z1495,Z1495⟩,⟨Z2330,Z6126,Z2330,Z2330⟩,⟨Z3425,Z6939,Z3425,Z3425⟩⟩,⟨⟨Z881,Z5216,Z881,Z881⟩,⟨(R u65 Z1700 65),(R Z5628 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2556 u117 117),Z6308,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,(R Z7281 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4251,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u118 118),Z5343,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1897,(R Z5803 u117 117),Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6538 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z469,(R Z4679 u117 117),Z469,Z469⟩,⟨Z1361,Z5438,Z1361,Z1361⟩,⟨(R u121 Z2128 121),Z6002,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,Z6745,Z3231,Z3231⟩⟩,⟨⟨(R u14 Z653 14),Z4843,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1558,(R Z5538 u117 117),Z1558,Z1558⟩,⟨Z2404,Z6168,Z2404,Z2404⟩,⟨Z3472,Z7044,Z3472,Z3472⟩⟩,⟨⟨Z908,Z5240,Z908,Z908⟩,⟨Z1757,Z5654,Z1757,Z1757⟩,⟨Z2626,Z6348,Z2626,Z2626⟩,⟨Z3733,Z7465,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4343,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1184,Z5365,Z1184,Z1184⟩,⟨Z1951,Z5827,Z1951,Z1951⟩,⟨(R u121 Z2964 121),Z6582,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u79 Z520 79),Z4777,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1393,Z5463,Z1393,Z1393⟩,⟨(R Z2239 u108 108),Z6040,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3302 126),Z6849,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4875,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u79 Z1591 79),Z5570,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u79 Z2437 79),Z6208,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3550,(R Z7080 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5262,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1799,Z5685,Z1799,Z1799⟩,⟨Z2665,Z6404,Z2665,Z2665⟩,⟨Z3793,(R Z7590 u28 28),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R (R Z7757 u28 28) u116 116),(R u65 Z22 65)⟩,⟨Z1044,Z5301,Z1044,Z1044⟩,⟨Z1831,(R Z5721 u117 117),Z1831,Z1831⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6460,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4467,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),(R Z5399 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1992 7),Z5862,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3056 121),(R Z6648 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u44 Z561 44),Z4801,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1447,Z5497,Z1447,Z1447⟩,⟨(R u44 Z2260 44),Z6100,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3357,Z6896,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),Z5200,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z5602,Z1659,Z1659⟩,⟨Z2504,Z6268,Z2504,Z2504⟩,⟨Z3614,Z7158,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3999,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z5327,Z1088,Z1088⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5748 u117 117),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 Z2924 120),Z6504,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4619,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5423,Z1328,Z1328⟩,⟨(R u120 Z2073 120),Z5978,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6712 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4826,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1499,Z5520,Z1499,Z1499⟩,⟨Z2342,Z6134,Z2342,Z2342⟩,⟨Z3441,(R Z6961 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u84 Z891 84),Z5222,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1706,Z5633,Z1706,Z1706⟩,⟨(R u54 Z2573 54),Z6316,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3665,(R Z7322 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z163,Z4263,Z163,Z163⟩,⟨(R Z1128 u118 118),Z5347,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5809,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2952 121),(R Z6550 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4703,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R Z1365 u28 28),Z5445,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨Z3242,Z6755,Z3242,Z3242⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4850,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1566,Z5552,Z1566,Z1566⟩,⟨Z2413,Z6178,Z2413,Z2413⟩,⟨Z3501,(R Z7058 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z917,Z5245,Z917,Z917⟩,⟨(R Z1762 u106 106),Z5658,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2637,(R Z6362 u28 28),Z2637,Z2637⟩,⟨Z3739,(R Z7510 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z270,Z4371,Z270,Z270⟩,⟨(R (R Z1205 u20 20) u56 56),Z5371,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1957,(R Z5834 u117 117),Z1957,Z1957⟩,⟨Z3018,(R Z6594 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z526 79),Z4782,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1424,Z5476,Z1424,Z1424⟩,⟨(R u44 (R u42 Z2244 42) 44),Z6052,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u126 Z3306 126),Z6864,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z758,Z4881,Z758,Z758⟩,⟨(R Z1601 u87 87),Z5576,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u79 Z2446 79),(R Z6226 u116 116),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3568,(R Z7097 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u84 Z1001 84),Z5267,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1815 u67 67),(R Z5689 u117 117),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2680,(R Z6412 u28 28),Z2680,Z2680⟩,⟨Z3805,(R (R Z7595 u28 28) u116 116),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,Z7652,(R u1 Z6 1)⟩,⟨(R u84 Z1010 84),Z5284,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 Z1820 44),Z5696,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u54 Z2720 54),Z6422,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z4407 u117 117),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5385,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1968,Z5842,Z1968,Z1968⟩,⟨(R u57 Z3029 57),Z6610,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u79 Z538 79),Z4788,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1430,Z5482,Z1430,Z1430⟩,⟨(R u44 Z2249 44),Z6068,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3322,Z6885,Z3322,Z3322⟩⟩,⟨⟨Z777,Z4887,Z777,Z777⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5583 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6240,Z2463,Z2463⟩,⟨Z3575,(R Z7132 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3868,Z7798,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5309 u117 117),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u44 Z1836 44),Z5731,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2839,Z6472,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z341 7),Z4491,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z5406,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨Z3069,(R Z6668 u116 116),Z3069,Z3069⟩⟩,⟨⟨Z577,Z4807,Z577,Z577⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5504 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z6112,Z2310,Z2310⟩,⟨Z3384,Z6923,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z851 65),Z5208,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1677 1),Z5619,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2512 57),Z6292,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z7200 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4047,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,Z5333,Z1104,Z1104⟩,⟨Z1876,Z5795,Z1876,Z1876⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6522,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z436,Z4643,Z436,Z436⟩,⟨Z1339,Z5429,Z1339,Z1339⟩,⟨(R u57 Z2095 57),Z5988,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3202 126),Z6732,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4834 u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u126 Z1541 126),Z5526,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),Z6148,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,(R (R Z6999 u28 28) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z899,Z5229,Z899,Z899⟩,⟨Z1735,Z5641,Z1735,Z1735⟩,⟨(R (R Z2608 u116 116) u118 118),Z6328,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3707,(R Z7413 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z182,Z4295,Z182,Z182⟩,⟨(R u7 Z1141 7),Z5354,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1927 54),Z5817,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2957 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z503,Z4769,Z503,Z503⟩,⟨Z1375,(R Z5450 u117 117),Z1375,Z1375⟩,⟨Z2204,(R Z6024 u116 116),Z2204,Z2204⟩,⟨Z3260,(R Z6808 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4858,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1578 u15 15),Z5560,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R Z2426 u15 15),Z6192,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3519,(R Z7072 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z941 u20 20),Z5252,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,Z5674,Z1787,Z1787⟩,⟨Z2657,Z6374,Z2657,Z2657⟩,⟨Z3756,Z7534,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R Z7734 u28 28),(R u1 Z13 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5291,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1824,Z5701,Z1824,Z1824⟩,⟨(R u54 Z2729 54),Z6440,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z305 7),Z4441,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),Z5390,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1975 u118 118),(R Z5848 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3033 57),(R Z6622 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z548,Z4793,Z548,Z548⟩,⟨(R u84 Z1435 84),Z5487,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 (R u42 Z2253 42) 44),Z6076,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3328,Z6889,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z794 79),Z4893,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1649,Z5590,Z1649,Z1649⟩,⟨Z2484,Z6252,Z2484,Z2484⟩,⟨Z3593,Z7146,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R Z7821 u116 116),(R u1 Z38 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5316,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1848,Z5736,Z1848,Z1848⟩,⟨(R Z2848 u56 56),(R Z6488 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z387,Z4531,Z387,Z387⟩,⟨Z1288,(R Z5413 u117 117),Z1288,Z1288⟩,⟨(R Z2053 u56 56),Z5962,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6682 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z584,Z4813,Z584,Z584⟩,⟨Z1484,Z5510,Z1484,Z1484⟩,⟨(R (R Z2320 u46 46) u61 61),Z6120,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,Z6929,Z3390,Z3390⟩⟩,⟨⟨Z859,Z5213,Z859,Z859⟩,⟨(R u65 Z1694 65),Z5624,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6300,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4227,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,Z5339,Z1110,Z1110⟩,⟨Z1893,Z5800,Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6532,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u42 (R u14 Z453 14) 42),Z4667,(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,⟨Z1355,Z5435,Z1355,Z1355⟩,⟨(R u121 Z2123 121),Z5996,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3209 126),Z6739,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z641 79),Z4840,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1554,Z5534,Z1554,Z1554⟩,⟨Z2401,Z6160,Z2401,Z2401⟩,⟨Z3469,Z7038,Z3469,Z3469⟩⟩,⟨⟨(R u84 Z904 84),Z5236,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1750,(R Z5648 u117 117),Z1750,Z1750⟩,⟨Z2619,Z6340,Z2619,Z2619⟩,⟨Z3715,Z7456,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4313,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5359 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u54 Z1934 54),Z5822,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2961 121),Z6572,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z516 u15 15),Z4773,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1390,Z5457,Z1390,Z1390⟩,⟨(R Z2236 u108 108),Z6032,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3293 126),(R Z6843 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4871,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u79 Z1585 79),Z5565,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u79 Z2431 79),Z6200,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3546,Z7076,Z3546,Z3546⟩⟩,⟨⟨(R u84 Z947 84),Z5259,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,Z5679,Z1791,Z1791⟩,⟨(R Z2662 u116 116),Z6392,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3764,(R Z7578 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R Z7749 u28 28),(R u1 Z17 1)⟩,⟨Z1025,Z5297,Z1025,Z1025⟩,⟨Z1828,Z5718,Z1828,Z1828⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6452,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4453 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),Z5396,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1986 7),Z5856,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3047 121),Z6636,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u44 Z555 44),Z4798,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1439,Z5492,Z1439,Z1439⟩,⟨(R u44 (R u42 Z2257 42) 44),Z6092,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3352,Z6893,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),Z4903,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1656,Z5596,Z1656,Z1656⟩,⟨(R Z2501 u108 108),Z6260,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3609,Z7152,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3983,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u54 Z1080 54),(R Z5323 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1866 u108 108),Z5742,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2912 120),Z6498,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4595,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5419,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2067,Z5972,Z2067,Z2067⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6702 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4822 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1496,Z5515,Z1496,Z1496⟩,⟨Z2332,Z6128,Z2332,Z2332⟩,⟨Z3427,(R Z6949 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z882,(R Z5218 u117 117),Z882,Z882⟩,⟨(R u65 Z1701 65),Z5630,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z6310 u28 28),Z2560,Z2560⟩,⟨Z3649,(R Z7297 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4255,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1125 u118 118),Z5344,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1902,Z5805,Z1902,Z1902⟩,⟨(R u121 Z2949 121),(R Z6542 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z480,Z4687,Z480,Z480⟩,⟨(R Z1362 u28 28),(R Z5439 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6004,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6746 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4845 u117 117),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1560,Z5540,Z1560,Z1560⟩,⟨Z2407,Z6172,Z2407,Z2407⟩,⟨Z3491,Z7046,Z3491,Z3491⟩⟩,⟨⟨Z909,Z5241,Z909,Z909⟩,⟨(R Z1759 u106 106),Z5655,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2632,Z6352,Z2632,Z2632⟩,⟨Z3735,(R Z7472 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z247,Z4347,Z247,Z247⟩,⟨Z1196,Z5366,Z1196,Z1196⟩,⟨Z1952,Z5830,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6584,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z522,Z4778,Z522,Z522⟩,⟨Z1421,Z5473,Z1421,Z1421⟩,⟨(R Z2240 u108 108),Z6042,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3303 126),Z6856,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4876,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1592,Z5571,Z1592,Z1592⟩,⟨Z2439,Z6212,Z2439,Z2439⟩,⟨Z3563,Z7084,Z3563,Z3563⟩⟩,⟨⟨(R u84 Z997 84),Z5263,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1805,Z5686,Z1805,Z1805⟩,⟨Z2668,Z6406,Z2668,Z2668⟩,⟨Z3795,(R Z7591 u28 28),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R (R Z7768 u28 28) u116 116),(R u65 Z23 65)⟩,⟨Z1046,Z5302,Z1046,Z1046⟩,⟨(R u44 Z1832 44),Z5723,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6462,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4469,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),Z5401,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1993 7),(R Z5864 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),Z6650,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u44 Z564 44),Z4802,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1461,Z5498,Z1461,Z1461⟩,⟨(R u44 Z2261 44),Z6102,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3359,Z6898,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),Z5201,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5604 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u108 108),Z6272,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3615,(R Z7161 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4023,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u54 Z1089 54),Z5328,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5749 u117 117),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6508,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4623,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1331,Z5424,Z1331,Z1331⟩,⟨(R (R Z2078 u72 72) u103 103),Z5980,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 Z3195 126),Z6713,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4829,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 Z1530 126),Z5521,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2344,Z6136,Z2344,Z2344⟩,⟨Z3443,(R Z6980 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u84 Z892 84),Z5223,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1712,(R Z5634 u117 117),Z1712,Z1712⟩,⟨Z2576,Z6318,Z2576,Z2576⟩,⟨Z3689,(R Z7355 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4267,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1132 7),(R Z5348 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5810,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2953 121),(R Z6552 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4707,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1366 u28 28),Z5446,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2194 44),Z6012,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3254,(R Z6762 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4853,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1568,Z5553,Z1568,Z1568⟩,⟨Z2415,Z6180,Z2415,Z2415⟩,⟨Z3503,Z7059,Z3503,Z3503⟩⟩,⟨⟨Z932,Z5246,Z932,Z932⟩,⟨(R Z1763 u106 106),(R Z5659 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2651,(R Z6364 u28 28),Z2651,Z2651⟩,⟨Z3741,Z7517,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z292,Z4379,Z292,Z292⟩,⟨(R Z1206 u56 56),Z5372,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1959,Z5837,Z1959,Z1959⟩,⟨(R u57 Z3019 57),(R Z6596 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z529,Z4783,Z529,Z529⟩,⟨(R u84 Z1425 84),(R Z5477 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6056,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3317,(R Z6867 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z770 14),Z4882,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1606,(R Z5577 u117 117),Z1606,Z1606⟩,⟨(R Z2448 u103 103),(R Z6228 u116 116),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3569,(R Z7118 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u84 Z1002 84),Z5278,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5691,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6414,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3806,(R Z7596 u28 28),Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38852 ok38852)
