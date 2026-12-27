import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s32279 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 891813891221798932) (lf 90117)) (node (lf 2886000675) (lf 1035913683047514136) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 918833285130944564) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777063) (lf 16443179168) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9731907717) (lf 117656804573208) (lf 882793498230161434) (lf 9731907717)) (node (lf 15637881009) (lf 1026932871938015256) (lf 15637881009) (lf 15637881009)) (node (lf 121510062301381) (lf 8486421108292781178934) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 7674476113383164837896) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 98965375156276) (lf 7674728330355460833316) (lf 14027071633)) (node (lf 1369121227842879504) (lf 1035913683047809052) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916693) (lf 126450682888256) (lf 14295916693) (lf 14295916693)) (node (lf 3449251) (lf 7305658325498614562824) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 136347495432203) (lf 1071961177267748926) (lf 1269787)) (node (lf 136901614297269) (lf 1035922479140831276) (lf 136901614297269) (lf 136901614297269)) (node (lf 105785658223678075989245982) (lf 1035940072937799756) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211569) (lf 720658413146783756) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3285391) (lf 8191291198819703324692) (lf 1204359)) (node (lf 55528894275589) (lf 819754091852234776) (lf 55528894275589) (lf 55528894275589)) (node (lf 98530627489893313900199942) (lf 8412670159695316156468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1103492970520854566) (lf 1908841) (lf 1908841))) (node (node (lf 112710479126669) (lf 810733703893778460) (lf 101166211137574) (lf 112710479126669)) (node (lf 783720904639398026) (lf 1117018059967332376) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1026920779055136822) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 5682272789415183171592) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161207443) (lf 1035926879402246196) (lf 909828290939273254) (lf 14161207443)) (node (lf 12148170915) (lf 9150539909450900865052) (lf 12148170915) (lf 12148170915)) (node (lf 14967038103) (lf 1035945568885194816) (lf 14967038103) (lf 14967038103)) (node (lf 3162383) (lf 7674638242969750470664) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 963882479503720524) (lf 1071971072872398928) (lf 15944730714125)) (node (lf 69823350956091) (lf 918828890439909420) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060556337312) (lf 9150611998930776129622) (lf 122060556337312) (lf 122060556337312)) (node (lf 3440955) (lf 7305658327697637818380) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 1044923084547358742) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1116992771199516696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 9150620987438333214772) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040878251) (lf 134705745166440) (lf 16040878251) (lf 16040878251))) (node (node (lf 647215) (lf 1026906486276390940) (lf 108864000491590) (lf 647215)) (node (lf 103915728511141) (lf 6715425576528734748700) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396576851988690042896) (lf 125351037042746) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130791) (lf 6272586614173472079880) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 1116992772475125814) (lf 8560226090190170095654) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 810742495222071340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909840411) (lf 112158642372680) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 7305793433487435923464) (lf 3326231) (lf 3326231))) (node (node (lf 103914654638221) (lf 1026938371845161046) (lf 8560226106682844512324) (lf 103914654638221)) (node (lf 21475369022) (lf 9150620983040286703660) (lf 21475369022) (lf 21475369022)) (node (lf 6778806341) (lf 134700912934920) (lf 6778806341) (lf 6778806341)) (node (lf 3162439) (lf 8560181039900245147660) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 94567060045848) (lf 882806692101259286) (lf 73735)) (node (lf 12416508069) (lf 119852807749656) (lf 12416508069) (lf 12416508069)) (node (lf 14698520779) (lf 963870381587300406) (lf 14698520779) (lf 14698520779)) (node (lf 13503584176538181550126) (lf 1103509466014089296) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7600842271574581133446) (lf 918828891312324652) (lf 1044946174962630730) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 9150404801462079504412) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 1117010363385823290) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 891800696276959240) (lf 2007261) (lf 2007261))) (node (node (lf 84023517438318590189256710) (lf 126450682773515) (lf 882806693846089776) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 819749698637578284) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853149) (lf 126452293746760) (lf 14832853149) (lf 14832853149)) (node (lf 3195173) (lf 5534689831825006821388) (lf 3195173) (lf 3195173))) (node (node (lf 10805829787) (lf 125352782102539) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 954862082686664756) (lf 15235342531) (lf 15235342531)) (node (lf 57731273482311) (lf 1103509461450686476) (lf 57731273482311) (lf 57731273482311)) (node (lf 3342673) (lf 909815095591780372) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 1071957876316946452) (lf 155659)) (node (lf 11476967587) (lf 819749693805658136) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964839618) (lf 1026919677798449204) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407143526567) (lf 134705073881182) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 221195) (lf 119856096296984) (lf 7010510430214329516058) (lf 221195)) (node (lf 1044936280432230564) (lf 981901273039798296) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 990906280989769924) (lf 8412670160794827784246) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 679987) (lf 5682263782215928414216) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 918833285130780683) (lf 828755801064947750) (lf 1543675923)) (node (lf 11879686289) (lf 954848888547246108) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 963882476215304256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 828755799051681800) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 112159246352456) (lf 999906881764573252) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 954857684640268332) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038159) (lf 963886876946251860) (lf 14967038159) (lf 14967038159)) (node (lf 3375413) (lf 765699906978791436) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3359091) (lf 720660612841160726) (lf 1335435)) (node (lf 11611185315) (lf 918833285130780696) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 8043744285419708792884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 134702523875376) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835717) (lf 85765799510027) (lf 999890387479543846) (lf 112711552835717)) (node (lf 24741897609229) (lf 136347898544152) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 112155286831162) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 6272568599774962565128) (lf 2007221) (lf 2007221))) (node (node (lf 1220629) (lf 1116991672963498036) (lf 1071957877524906022) (lf 1220629)) (node (lf 819754100241744018) (lf 8486466129995403804700) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122609976533143) (lf 1117012562409111616) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293455) (lf 891813890416492552) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 1117004865827602443) (lf 8560172060188781084734) (lf 1279038238836817932)) (node (lf 69823350956063) (lf 9150539918246993887276) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778806307) (lf 8486529214475047567450) (lf 6778806307) (lf 6778806307)) (node (lf 3244351) (lf 8560054939110678544396) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 6272640665065582018582) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 112155286781976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 100060390441014) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973761194) (lf 1103509464806129726) (lf 15973761194) (lf 15973761194))) (node (node (lf 1302673) (lf 1116978477548142599) (lf 130854233047150) (lf 1302673)) (node (lf 846773498580123812) (lf 7822230220953321111580) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448525) (lf 954875276826345530) (lf 14027448525) (lf 14027448525)) (node (lf 16577781943) (lf 7231817306008113594376) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 9060286522) (lf 7010555475006696325162) (lf 954848892909928580)) (node (lf 34638307680279) (lf 8043591158634331406380) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558295504352788506) (lf 1035944469373550664) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522841) (lf 8560172030501967134728) (lf 3522841) (lf 3522841))) (node (node (lf 8117288054694580748428) (lf 1117010364392734806) (lf 8560289158177139441734) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 819754092523339828) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1103478674856214536) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 7674521155976508391444) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 100064618266648) (lf 7305766419586253045782) (lf 1122439)) (node (lf 11879637129) (lf 8456241176) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 1116992771199598646) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 5534653800828964536328) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 1026915282100977708) (lf 7010510435711887654948) (lf 5435957261)) (node (lf 11879702699) (lf 918820090991296540) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 119855223881786) (lf 14698602707) (lf 14698602707)) (node (lf 69826438225983) (lf 1044923083607834632) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118208171532435) (lf 8456192011) (lf 1044936280431722544) (lf 118208171532435)) (node (lf 135802102669463) (lf 954857684640153644) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804045) (lf 9150539935839179931724) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 6124985642184786214924) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 126452293746699) (lf 10671579287) (lf 10671579287)) (node (lf 42336097181763) (lf 1035926877187293236) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273252903) (lf 1103478675661520916) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 828752501322055700) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 7453367392674450538516) (lf 548883)) (node (lf 12013854883) (lf 918828887084204056) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 7822338320538517733428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 134702523777060) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 126452897726488) (lf 8191210137324945391642) (lf 1269899)) (node (lf 1044936280432214152) (lf 116556688949272) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 990906280989720716) (lf 8043744286519220420662) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007251) (lf 6493920521460625080328) (lf 2007251) (lf 2007251))) (node (node (lf 3422740499) (lf 954862086377865268) (lf 8191120071929467584550) (lf 3422740499)) (node (lf 1466419) (lf 8043699236229295472668) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 112158642372672) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293449) (lf 7453250292487068925960) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 117656804573256) (lf 936857586492899398) (lf 120407060603027)) (node (lf 1414164371814563866) (lf 1116987273641525292) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1004422578034032798) (lf 8486529211176512684116) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3506485) (lf 909815095054909452) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597603) (lf 3375481) (lf 738678309885607958) (lf 1597603)) (node (lf 12148121765) (lf 1035926877187244056) (lf 12148121765) (lf 12148121765)) (node (lf 963883583311200390) (lf 963869284760207412) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712016103) (lf 1103492971191943216) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046280383705464964) (lf 85770967253020) (lf 1044928582776586282) (lf 7527046280383705464964)) (node (lf 3288703013) (lf 774704902110019612) (lf 3288703013) (lf 3288703013)) (node (lf 13893198023) (lf 125351036977210) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 7231799291609604079624) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 100064886734902) (lf 8560145025396877279270) (lf 46732801155093)) (node (lf 169328347742228) (lf 8486484144393913319452) (lf 169328347742228) (lf 169328347742228)) (node (lf 1761493) (lf 125352782102592) (lf 1761493) (lf 1761493)) (node (lf 3227925) (lf 1044936277747367944) (lf 3227925) (lf 3227925))) (node (node (lf 103914654638235) (lf 1026937269984591883) (lf 8191291221909447508030) (lf 103914654638235)) (node (lf 96114251522628260181950494) (lf 8486466138791496826924) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 1117012562812010586) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 8560081960708442816524) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 9059893259) (lf 7305658333195195957270) (lf 13221568645)) (node (lf 12282290339) (lf 125351036928024) (lf 12282290339) (lf 12282290339)) (node (lf 12101532530700077006856) (lf 981884780365168694) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 827437) (lf 1103509465208782916) (lf 827437) (lf 827437))) (node (node (lf 1433739) (lf 85770967695388) (lf 999906880153960516) (lf 1433739)) (node (lf 846773498580074636) (lf 8486313007608072929308) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432081) (lf 112158642372666) (lf 14027432081) (lf 14027432081)) (node (lf 206716307161192) (lf 8191047997842755108872) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954862087519248516) (lf 116553870163979) (lf 891813892698193962) (lf 954862087519248516)) (node (lf 65424633159703) (lf 819749694476828716) (lf 65424633159703) (lf 65424633159703)) (node (lf 999920078253867210) (lf 1117010363385823304) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 8560181037701221892104) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615890572) (lf 1035947767908483083) (lf 8781695136252470034526) (lf 8117414157133615890572)) (node (lf 6644359235) (lf 7896026217641687826484) (lf 6644359235) (lf 6644359235)) (node (lf 125909316706469) (lf 1103490769484300296) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 738678309751390228) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 9060220952) (lf 8560172038198548529174) (lf 1122313)) (node (lf 15637733513) (lf 119852807815192) (lf 15637733513) (lf 15637733513)) (node (lf 5167996941) (lf 963870381587365942) (lf 5167996941) (lf 5167996941)) (node (lf 16040730801) (lf 6124949611188743929864) (lf 16040730801) (lf 16040730801))) (node (node (lf 9731940489) (lf 1116987274648551468) (lf 8560054952304818077732) (lf 9731940489)) (node (lf 11745452199) (lf 1116978477548388380) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1117019159478976570) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884026638398) (lf 7305649318299359805448) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 963857191810515078) (lf 116553870213127) (lf 7674737344151785357360) (lf 963857191810515078)) (node (lf 135802505322647) (lf 1035922479140782124) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909938767) (lf 963882478899740748) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 7010429357724455305228) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 819740897712504856) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 918833285130879028) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 1103509461987557396) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 7305658332095684329492) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 7674737328758622568468) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1026915279751708696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56629748359235) (lf 9150503893848021368884) (lf 56629748359235) (lf 56629748359235)) (node (lf 8781695141208057757862) (lf 1103512761596231716) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 24740957921293) (lf 136348770959384) (lf 101166076919844) (lf 24740957921293)) (node (lf 10994520702000933650442) (lf 1026940568519524376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6376005711) (lf 9150566945342316298294) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 7453151213295266594824) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 981883680853491723) (lf 8191147093527231856678) (lf 12013707411)) (node (lf 3557187603) (lf 918820094346887196) (lf 3557187603) (lf 3557187603)) (node (lf 14430134471) (lf 1035944469373550656) (lf 14430134471) (lf 14430134471)) (node (lf 3244301) (lf 828759097586614280) (lf 3244301) (lf 3244301))) (node (node (lf 981871590655615114) (lf 136348502523976) (lf 936859785516154954) (lf 981871590655615114)) (node (lf 12684992669) (lf 8043699245025388494892) (lf 12684992669) (lf 12684992669)) (node (lf 14966988961) (lf 1117009264277127252) (lf 14966988961) (lf 14966988961)) (node (lf 3424567) (lf 7010501415318493364236) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 882793497961725974) (lf 1409359877)) (node (lf 15369412773) (lf 100059853537304) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489704943750) (lf 981883683269722164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908965) (lf 134703329247300) (lf 1908965) (lf 1908965))) (node (node (lf 647185) (lf 954848892238331932) (lf 936845490254381104) (lf 647185)) (node (lf 97318390292621) (lf 8043555121041219354652) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 112155286896698) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 8191029983444245594120) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516339626131) (lf 954863182198259723) (lf 7674737338654227218470) (lf 99516339626131)) (node (lf 103916265447573) (lf 1026906485403975708) (lf 103916265447573) (lf 103916265447573)) (node (lf 16644751572) (lf 963882476215304264) (lf 16644751572) (lf 16644751572)) (node (lf 3211543) (lf 7453340364479616499720) (lf 3211543) (lf 3211543))) (node (node (lf 103914386186381) (lf 1117009264881107028) (lf 8560181070686570725444) (lf 103914386186381)) (node (lf 12819218590) (lf 9150566939844758159404) (lf 12819218590) (lf 12819218590)) (node (lf 15504007331) (lf 1117019159881777254) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 112159246352395) (lf 7674611229068567592982) (lf 11074183301)) (node (lf 15503646887) (lf 4832362520) (lf 15503646887) (lf 15503646887)) (node (lf 12175256455500821782538) (lf 100064014319670) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 69826438291535) (lf 1103512763877933126) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 819749693805658123) (lf 936857584882286662) (lf 1695879)) (node (lf 4228259887) (lf 819740898383806492) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1117009263874179130) (lf 6107603027) (lf 6107603027)) (node (lf 16712130793) (lf 792721504474628104) (lf 16712130793) (lf 16712130793))) (node (node (lf 30238650343447) (lf 119856096297018) (lf 7674737340853250474026) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 7896026213243641315372) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999919527894007962) (lf 1117012562409111624) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391773) (lf 8191291192222633558024) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 119856096591962) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 819754096684089396) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 1103509461182251016) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342667) (lf 101165808386068) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760533807327459983364) (lf 112159246352408) (lf 8560226081394077073430) (lf 79791760533807327459983364)) (node (lf 12416491657) (lf 8456306712) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082829) (lf 100064014434358) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857454665904) (lf 7010393326728413020168) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10805715081) (lf 819754091852234763) (lf 855785095276511268) (lf 10805715081)) (node (lf 16040452263) (lf 954848888547180572) (lf 16040452263) (lf 16040452263)) (node (lf 1531270608053633044) (lf 116553870278720) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 6494001586253917896712) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 119852807749643) (lf 882809992917844030) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 918828887084367916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364418591) (lf 8486529206778466173004) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260715) (lf 7674512144379207122956) (lf 3260715) (lf 3260715))) (node (node (lf 88521290514576) (lf 918820090991050776) (lf 88521290514576) (lf 88521290514576)) (node (lf 97926681079912863791333380) (lf 1026919677798383668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214755541699262988326) (lf 1103496267982045206) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440987) (lf 7305703368091958116372) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 936849887495585812) (lf 155653)) (node (lf 3422871587) (lf 1116978477548142616) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289221) (lf 954862082686779444) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288199) (lf 134703329050692) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 79174032212100) (lf 117657073008664) (lf 891800697484918810) (lf 79174032212100)) (node (lf 15637815433) (lf 1117004865827602456) (lf 15637815433) (lf 15637815433)) (node (lf 114912724033677) (lf 9150503894947532996662) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 8190984947447971807240) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 98965106786356) (lf 7674737337554715590692) (lf 14027202705)) (node (lf 1369129474381430800) (lf 1116978477548437532) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14832804037) (lf 136347495497792) (lf 14832804037) (lf 14832804037)) (node (lf 3514795) (lf 7674593206973476683784) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 136348770959424) (lf 891820490707484740) (lf 50031738724379)) (node (lf 16711622839) (lf 1116987273641459756) (lf 16711622839) (lf 16711622839)) (node (lf 14967070935) (lf 1117004866230616140) (lf 14967070935) (lf 14967070935)) (node (lf 3244337) (lf 7305586270103599759372) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3309935) (lf 8560226080294565445652) (lf 1335431)) (node (lf 10773132750418740527108) (lf 98959939239960) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217785703672605851654) (lf 8486457135990288580660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 1103496269055787046) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552868493) (lf 810733698323546123) (lf 882796797167697958) (lf 112711552868493)) (node (lf 1417261) (lf 125352782102552) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1035927978309894198) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 720658412878348296) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 1035926879670681652) (lf 936849888703545382) (lf 12013756563)) (node (lf 12148170899) (lf 954848891365916700) (lf 12148170899) (lf 12148170899)) (node (lf 16577650887) (lf 1117010363385823296) (lf 16577650887) (lf 16577650887)) (node (lf 3211535) (lf 8191147077034557440008) (lf 3211535) (lf 3211535))) (node (node (lf 1279038238836817932) (lf 981896874993221643) (lf 1071984267011932264) (lf 1279038238836817932)) (node (lf 35738356211743) (lf 8043735273822407524396) (lf 35738356211743) (lf 35738356211743)) (node (lf 1859683) (lf 1026938371241181270) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 828755799320117260) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 7231862349700968775702) (lf 4630618117)) (node (lf 1368103) (lf 100064014286872) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1035926878798266420) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040681643) (lf 134706147819630) (lf 16040681643) (lf 16040681643))) (node (node (lf 81605370723245044590002182) (lf 1035913685262712860) (lf 114361558630480) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 810733698726395932) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 126450682888250) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130775) (lf 6493947543058389352456) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136348821) (lf 100064887291958) (lf 8560289140584953397286) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 810742495758942252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 50033349713947) (lf 963886874261880904) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 7453367386077380771848) (lf 3408153) (lf 3408153))) (node (node (lf 121506840682637) (lf 1026938369496236043) (lf 8560289157077627813956) (lf 121506840682637)) (node (lf 175926223028272) (lf 1035922480751755308) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806309) (lf 1103472077786349576) (lf 6778806309) (lf 6778806309)) (node (lf 3211591) (lf 720658413683654676) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 94560952975371) (lf 891813891356016662) (lf 188423)) (node (lf 11208532105) (lf 125351036977176) (lf 11208532105) (lf 11208532105)) (node (lf 14698537163) (lf 981884780365217846) (lf 14698537163) (lf 14698537163)) (node (lf 1958119) (lf 1103509466953613406) (lf 1958119) (lf 1958119))) (node (node (lf 1187857) (lf 954857688062918700) (lf 1044949473497514064) (lf 1187857)) (node (lf 4228243495) (lf 819740902544556060) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 117656200593466) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 909815094786473992) (lf 2007229) (lf 2007229))) (node (node (lf 84023517546404981246148614) (lf 126453166161978) (lf 891813893100847152) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 94562295431212) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810645) (lf 136347898544200) (lf 1810645) (lf 1810645)) (node (lf 3227941) (lf 5682263784414951669772) (lf 3227941) (lf 3227941))) (node (node (lf 10805829783) (lf 125353654730852) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 963869282075623476) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 134700913033236) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 936836693356052500) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 7231979442191768993812) (lf 286731)) (node (lf 12013838499) (lf 94561892663320) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 1035926877187407924) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127008828350631) (lf 134705744969832) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 125353386082328) (lf 882806692369694746) (lf 352267)) (node (lf 1044931881714614408) (lf 1026937269984591896) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 936861435992506508) (lf 8486457137089800208438) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1666396739890462770) (lf 720657313366704136) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812111379) (lf 918833289358835764) (lf 7010528451209908797478) (lf 1812111379)) (node (lf 1450157) (lf 1026906483658915868) (lf 1450157) (lf 1450157)) (node (lf 1761367) (lf 981896874993221696) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 7010528434717234380808) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897477251082) (lf 112159514787912) (lf 1044942878038360132) (lf 85232590957989897477251082)) (node (lf 32439015923739) (lf 963864884029227052) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967038111) (lf 8412697198885266473044) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 855771899526365196) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 3391859) (lf 7010456384819777716246) (lf 1597579)) (node (lf 12148056227) (lf 963869282075574296) (lf 12148056227) (lf 12148056227)) (node (lf 127007486173379) (lf 8412679166894570913844) (lf 127007486173379) (lf 127007486173379)) (node (lf 1621353597059760200) (lf 1103486374122078256) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552966797) (lf 85771235573788) (lf 1044926383753330726) (lf 112711552966797)) (node (lf 3020251173) (lf 6641602571436743295004) (lf 3020251173) (lf 3020251173)) (node (lf 14027448519) (lf 116553870213178) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 6493929528659879837704) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465171) (lf 98964502642699) (lf 7231979452087373643814) (lf 29139004465171)) (node (lf 1482805) (lf 9150548916650155622428) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 119855223881792) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326223) (lf 909828288926007304) (lf 3326223) (lf 3326223))) (node (node (lf 156132597465100) (lf 1117004867103031372) (lf 7674737351848366751806) (lf 156132597465100)) (node (lf 34638576148527) (lf 954857687458938924) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024067) (lf 9150612001129799385178) (lf 6913024067) (lf 6913024067)) (node (lf 3277119) (lf 828759097855049740) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 6494001593950499291158) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 116553870163992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 918834384642457654) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973564586) (lf 1103490773510832196) (lf 15973564586) (lf 15973564586))) (node (node (lf 1433745) (lf 1116978478555529244) (lf 1044939577892864062) (lf 1433745)) (node (lf 792728653582860428) (lf 7896017197248293535772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712335) (lf 981896874993221690) (lf 1712335) (lf 1712335)) (node (lf 16577650871) (lf 7305604282303086018568) (lf 16577650871) (lf 16577650871))) (node (node (lf 954862087519248530) (lf 4832313355) (lf 7305703380186586021930) (lf 954862087519248530)) (node (lf 30239992635415) (lf 9150395803058917769260) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287405265141786) (lf 116556688949320) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162395) (lf 7453376393276635529224) (lf 3162395) (lf 3162395))) (node (node (lf 8117414157133615939732) (lf 117656200593419) (lf 8781650087062056714310) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 819754093060210740) (lf 5033730115) (lf 5033730115)) (node (lf 6778560549) (lf 134702523547656) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 8559964871516177481748) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 100064886702104) (lf 8191210135125922136086) (lf 1237127)) (node (lf 15637815463) (lf 112155286896664) (lf 15637815463) (lf 15637815463)) (node (lf 44535388921925) (lf 100064014368822) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 5682227753418909384712) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473609) (lf 1026915282369413164) (lf 7305658340891777351716) (lf 3288473609)) (node (lf 11879702695) (lf 954848888547131420) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 1035953265466703930) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640414) (lf 6272631650169745866760) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118209782145171) (lf 9329164346) (lf 7305766433879904206896) (lf 118209782145171)) (node (lf 105015642841239) (lf 963864884029112364) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832803997) (lf 954875279644983372) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 6272559594774731063308) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 126453166358630) (lf 12819095707) (lf 12819095707)) (node (lf 46734143692867) (lf 1116991671687921716) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808365639) (lf 134702523645972) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539285) (lf 7305649324896429572116) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3506535) (lf 7674728321559367811092) (lf 548899)) (node (lf 15235080355) (lf 954857684640038936) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964839556) (lf 7896125296833490157620) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805189808295) (lf 1103490771363348516) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 126450682494987) (lf 7674728324857902694426) (lf 1400971)) (node (lf 1400875) (lf 1026938369496236056) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8486466144289054965814) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 828743704423596040) (lf 2007219) (lf 2007219))) (node (node (lf 5570224147) (lf 963869282075574283) (lf 828759099599880230) (lf 5570224147)) (node (lf 3691421747) (lf 8412634117704157593628) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 963886874261880896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326217) (lf 7674611221371986198536) (lf 3326217) (lf 3326217))) (node (node (lf 120407194820755) (lf 117657073008712) (lf 999907981276201030) (lf 120407194820755)) (node (lf 1414162721943142426) (lf 94566456295468) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1827037) (lf 9150611997831264501844) (lf 1827037) (lf 1827037)) (node (lf 3522869) (lf 936836692819181580) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 747685509140365334) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 1116991671687872536) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 8412697181293080428596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908967) (lf 1103496269726875696) (lf 1908967) (lf 1908967))) (node (node (lf 7527046286980775231620) (lf 918820090991050763) (lf 101166882226224) (lf 7527046286980775231620)) (node (lf 11068262641749675245580) (lf 774704902646890524) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 126450682822714) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 7305586267904576503816) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 100064886784054) (lf 7305793449980110340134) (lf 46732801187861)) (node (lf 103916265447603) (lf 9150566931048665137180) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711868629) (lf 1117019159478976576) (lf 16711868629) (lf 16711868629)) (node (lf 3277077) (lf 1071957875511640072) (lf 3277077) (lf 3277077))) (node (node (lf 121506840682651) (lf 1026937272601968724) (lf 8560226103384309628990) (lf 121506840682651)) (node (lf 105015575691422) (lf 9150548925446248644652) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789603) (lf 9150621013826612281444) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 855785093665898508) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 94567060045835) (lf 7674593214670058078230) (lf 10000375941)) (node (lf 15503515811) (lf 126450682773528) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1026920777309962294) (lf 1663051) (lf 1663051)) (node (lf 630829) (lf 1103496271203270726) (lf 630829) (lf 630829))) (node (node (lf 1695883) (lf 85770362912779) (lf 1044942876427747396) (lf 1695883)) (node (lf 1433647) (lf 9150395794262824747036) (lf 1433647) (lf 1433647)) (node (lf 1712273) (lf 963886874261880890) (lf 1712273) (lf 1712273)) (node (lf 206716307161192) (lf 8559982879317617229832) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1237015) (lf 117653516009483) (lf 936849888971980842) (lf 1237015)) (node (lf 11437260579116744491030) (lf 819749695013699628) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253867162) (lf 117656200593480) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293467) (lf 7674755336560062316552) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 1117012563684425818) (lf 1302559) (lf 1302559)) (node (lf 97322144410151951708749891) (lf 8043600170231632674868) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108474179749) (lf 1103492968507588616) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244363) (lf 747685509006147604) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133852209157) (lf 9328656408) (lf 7674737329858134196246) (lf 40133852209157)) (node (lf 12416589989) (lf 125351037042712) (lf 12416589989) (lf 12416589989)) (node (lf 44535388872717) (lf 1026920777310076982) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638077617) (lf 6272523563778688778248) (lf 15638077617) (lf 15638077617))) (node (node (lf 10805715085) (lf 1116987273641295883) (lf 828759099465662500) (lf 10805715085)) (node (lf 12819226795) (lf 85770363158556) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 126452293746746) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 7453223270889304653832) (lf 3162371) (lf 3162371))) (node (node (lf 963870385950048390) (lf 116553870213131) (lf 8191246178216592326704) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 1116987273641410604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451415) (lf 8412697194487219961932) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 85765799510040) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 954862082686713908) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427854647335) (lf 134700913049622) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490135) (lf 7674593213570546450452) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 8191246162823429537812) (lf 1204357)) (node (lf 1351717) (lf 1035922479140667416) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 918833288486420532) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076843046387410583718) (lf 134702523793446) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 80999653353768227677749252) (lf 9060728856) (lf 855774099891798052) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 1117012562409111576) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 981884782781349942) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 7674512142180183867400) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 981883684142137396) (lf 855785095410728998) (lf 14161191059)) (node (lf 3959873587) (lf 8043735265026314502172) (lf 3959873587) (lf 3959873587)) (node (lf 14430134423) (lf 1117009263874179136) (lf 14430134423) (lf 14430134423)) (node (lf 3260685) (lf 7231916385199915925512) (lf 3260685) (lf 3260685))) (node (node (lf 981870491076804746) (lf 136348770959432) (lf 1071967774337515594) (lf 981870491076804746)) (node (lf 103915929829532) (lf 8412634126500250615852) (lf 103915929829532) (lf 103915929829532)) (node (lf 1810641) (lf 8412697199984778100822) (lf 1810641) (lf 1810641)) (node (lf 3522871) (lf 8560027917512914272268) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 891800697216483350) (lf 2483101701)) (node (lf 15369281669) (lf 100060390408216) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 8486529193584326639668) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016101) (lf 134703463465030) (lf 16712016101) (lf 16712016101))) (node (node (lf 385035) (lf 963856087935844363) (lf 999895885037682736) (lf 385035)) (node (lf 103915460059301) (lf 8412490002516081475612) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 116553870278714) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 8559964864919107715080) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 1026920777309929483) (lf 8191246172719034187814) (lf 117108525670547)) (node (lf 101716973625493) (lf 9150620974244193681436) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 1026932871938015304) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 7674701293364533772296) (lf 3227927) (lf 3227927))) (node (node (lf 88521223348365) (lf 1117009265149542484) (lf 7674755369545411149892) (lf 88521223348365)) (node (lf 105015575691422) (lf 981879285223211052) (lf 105015575691422) (lf 105015575691422)) (node (lf 1859779) (lf 1103458883646619656) (lf 1859779) (lf 1859779)) (node (lf 3359043) (lf 936849886958714892) (lf 3359043) (lf 3359043)))) (node (node (node (lf 13221666949) (lf 117656804573195) (lf 7305703369191469744150) (lf 13221666949)) (node (lf 127005875298467) (lf 112155286831128) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 100060390490166) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1648378493358686254) (lf 1103496271471706186) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433759) (lf 819749699509993516) (lf 999907979665588294) (lf 1433759)) (node (lf 7449485359) (lf 7822239228152575868956) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 116556688949306) (lf 6107619411) (lf 6107619411)) (node (lf 16712130745) (lf 101165808287752) (lf 16712130745) (lf 16712130745))) (node (node (lf 47830836387863) (lf 125351036928007) (lf 8560181056392919564330) (lf 47830836387863)) (node (lf 11437512784544503480342) (lf 8043600165833586163756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810651) (lf 119855223881800) (lf 1810651) (lf 1810651)) (node (lf 3440925) (lf 8560226073697495678984) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 1035953265466703883) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 98960341942324) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 1103512759717183496) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178833) (lf 855771900063236116) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205138888510980100) (lf 116557292929048) (lf 738678310154043418) (lf 9740205138888510980100)) (node (lf 15637880997) (lf 954875276826345496) (lf 15637880997) (lf 15637880997)) (node (lf 121509793849541) (lf 7822338321638029361206) (lf 121509793849541) (lf 121509793849541)) (node (lf 15973613744) (lf 7231754255613330292744) (lf 15973613744) (lf 15973613744))) (node (node (lf 11879456905) (lf 819754097556504628) (lf 936849888569327652) (lf 11879456905)) (node (lf 16040583343) (lf 963856087936139292) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 117653516124224) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 828753600028393480) (lf 3252619) (lf 3252619))) (node (node (lf 153933305790484) (lf 125351036977163) (lf 891817192172601406) (lf 153933305790484)) (node (lf 9076653869361651826838) (lf 954857684640202796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913148743045081579550) (lf 9150611993433217990732) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309867) (lf 8191020978444014092300) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 963856087935844376) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 1035926877187342388) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608643271) (lf 134701181567012) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490139) (lf 7674638249566820237332) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 999900282278887444) (lf 286725)) (node (lf 6644097059) (lf 85770362912792) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311429) (lf 963869282075738164) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 134703463268422) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1138699) (lf 119855827861528) (lf 909815095994433562) (lf 1138699)) (node (lf 15637880969) (lf 112158642372632) (lf 15637880969) (lf 15637880969)) (node (lf 121510062301325) (lf 918834387998048310) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 8559919828922833928200) (lf 811091) (lf 811091))) (node (node (lf 7674638256168252833928) (lf 98960878764043) (lf 8560181053094384680996) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 85770363207708) (lf 11879702701) (lf 11879702701)) (node (lf 14832803989) (lf 8456306752) (lf 14832803989) (lf 14832803989)) (node (lf 3547567) (lf 8191102041038283653128) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 8456241163) (lf 909834889216999492) (lf 50031738740763)) (node (lf 16711622837) (lf 94566456229932) (lf 16711622837) (lf 16711622837)) (node (lf 14967070927) (lf 8043744303011894837332) (lf 14967070927) (lf 14967070927)) (node (lf 3309873) (lf 7674521151578461880332) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3342703) (lf 8781587009179482718228) (lf 1597575)) (node (lf 10773348923200854310916) (lf 98960341893144) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 9150539922645040398388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 1103509463195516966) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293049477) (lf 810733704162213916) (lf 891803996422455334) (lf 95118293049477)) (node (lf 26941055131685) (lf 1117019159478976536) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1116992771602710582) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 6051207670890045292552) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 1116991672695062580) (lf 999900283486847014) (lf 14161240211)) (node (lf 12282388643) (lf 8043744272225569259548) (lf 12282388643) (lf 12282388643)) (node (lf 14430036119) (lf 117656200593472) (lf 14430036119) (lf 14430036119)) (node (lf 3244303) (lf 855785093397463048) (lf 3244303) (lf 3244303))) (node (node (lf 156132597514260) (lf 1026932874555457612) (lf 7305793463174249873470) (lf 156132597514260)) (node (lf 69823350956087) (lf 8412670155297269645356) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 1035945570495938646) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 7010528436916257636364) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 7305649325995941199894) (lf 2483200005)) (node (lf 56628540137507) (lf 4295442456) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729259986953) (lf 1116991672091082804) (lf 57729259986953) (lf 57729259986953)) (node (lf 15235375275) (lf 1103490773108179006) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187979) (lf 1035913683047514123) (lf 122058140024926) (lf 1187979)) (node (lf 103915728511117) (lf 810733699129049116) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513254010252525584) (lf 136347495497786) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16712130743) (lf 828747002958528520) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136283269) (lf 4295442443) (lf 8781650069469870669862) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 7527082324569524437036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224275530) (lf 981901273039798344) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424537) (lf 7674728314962298044424) (lf 3424537) (lf 3424537))) (node (node (lf 103914386137229) (lf 1035945571099918422) (lf 8191291226307494019142) (lf 103914386137229)) (node (lf 21475369008) (lf 1116987274044571692) (lf 21475369008) (lf 21475369008)) (node (lf 7047258181) (lf 1103473177297993736) (lf 7047258181) (lf 7047258181)) (node (lf 3227975) (lf 828744804740546580) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 98965106622488) (lf 936849887629803542) (lf 319495)) (node (lf 15637733541) (lf 126450682822680) (lf 15637733541) (lf 15637733541)) (node (lf 14698504387) (lf 1026920777310011446) (lf 14698504387) (lf 14698504387)) (node (lf 1958095) (lf 1103512766159634536) (lf 1958095) (lf 1958095))) (node (node (lf 1140957193) (lf 954857684640038923) (lf 1044957170078908510) (lf 1140957193)) (node (lf 7449468967) (lf 85766202408988) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1026940568519524410) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 936836692550746120) (lf 1810621) (lf 1810621))) (node (node (lf 84023517546408279781031942) (lf 136347495383051) (lf 936849889374634032) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 94562832302124) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810637) (lf 8412670172889455689804) (lf 1810637) (lf 1810637)) (node (lf 3309861) (lf 720657313635139596) (lf 3309861) (lf 3309861))) (node (node (lf 12819112095) (lf 1117019159478976523) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 981883680853540916) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1103472078591655956) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 999887088139354132) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3408231) (lf 7674701299961603538964) (lf 548875)) (node (lf 15235063971) (lf 94562295316504) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 1116991671688036404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941383) (lf 134706147623022) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 125351036649483) (lf 891813891624452122) (lf 614411)) (node (lf 1044936279761125512) (lf 1035944469373550616) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 990906280989769868) (lf 9150539923744552026166) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023669) (lf 6051198663690790535176) (lf 2023669) (lf 2023669))) (node (node (lf 5570207763) (lf 954862086109429812) (lf 7305676356389798494246) (lf 5570207763)) (node (lf 11879686289) (lf 1116978477548503068) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 1026932871938015296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 7231889363602151653384) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 116557292929096) (lf 1071964475802632260) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 1026915279751938092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245099727) (lf 9150566961834990714964) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424565) (lf 882793497290637324) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3506547) (lf 7305604289999667413014) (lf 1335443)) (node (lf 15369281699) (lf 981883680853491736) (lf 15369281699) (lf 15369281699)) (node (lf 127008023044291) (lf 8486466143189543338036) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257893) (lf 1103489672657010736) (lf 15638257893) (lf 15638257893))) (node (node (lf 6346382602072256233604) (lf 85766202163211) (lf 101166479573034) (lf 6346382602072256233604)) (node (lf 3020251149) (lf 6715389547731715719196) (lf 3020251149) (lf 3020251149)) (node (lf 14966989007) (lf 117653516058682) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 828744803935240200) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004497941) (lf 98965375664180) (lf 7305766428382346068006) (lf 29139004497941)) (node (lf 169328347856932) (lf 963856090620674076) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804116066455) (lf 1035953265466703936) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178773) (lf 936849886690279432) (lf 3178773) (lf 3178773))) (node (node (lf 88521223397525) (lf 963886874261880843) (lf 8191246185913173721150) (lf 88521223397525)) (node (lf 69823216705591) (lf 8043744281021662281772) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 1026940570264436826) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 7010555458514021908492) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 828753600967917590) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 117653516009496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 954863182198292534) (lf 57729796874249) (lf 57729796874249)) (node (lf 15168258218) (lf 1103496271069052996) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695889) (lf 1116978477548142603) (lf 891820489096872004) (lf 1695889)) (node (lf 846773498580123788) (lf 8043591149838238384156) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712333) (lf 1026932871938015290) (lf 1712333) (lf 1712333)) (node (lf 1117028512710705334) (lf 7453178234893030866952) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 954862087049461892) (lf 9328721978) (lf 8191147095726255112234) (lf 954862087049461892)) (node (lf 34638307581975) (lf 810742499382820908) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 1026938369496236104) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195163) (lf 7674737322161552801800) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615939724) (lf 117657073336406) (lf 8560226109981379395658) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 7527091336166825705524) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 1103486371437723656) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3457353) (lf 720660612706942996) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1368199) (lf 9060171800) (lf 7305793441184017317910) (lf 1368199)) (node (lf 12416508041) (lf 116553870278680) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 918834384642572342) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927441) (lf 720652915320127496) (lf 16040927441) (lf 16040927441))) (node (node (lf 5435957257) (lf 1035922479140667403) (lf 828755800930730020) (lf 5435957257)) (node (lf 12819243183) (lf 981870486714007580) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 1117018059967332410) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640382) (lf 828752500516749320) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782210711) (lf 9060286528) (lf 7305793455477668479024) (lf 118209782210711)) (node (lf 105015642742935) (lf 981879282807029804) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 8486466156383682871372) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 6493920523659648335884) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 136348771008632) (lf 14966579355) (lf 14966579355)) (node (lf 55530236715075) (lf 98964502691892) (lf 55530236715075) (lf 55530236715075)) (node (lf 56631493189671) (lf 1103489670777962516) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 7674584206371291693076) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 8560172037099036901396) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 963864884028997656) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 8043699249423435006004) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1103496268921569316) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1663115) (lf 126453166161944) (lf 8560172040397571784730) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1035945568885194776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 963870384271835190) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 7231790284410349322248) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 963869285632622644) (lf 7305703377987562766374) (lf 10134659219)) (node (lf 3959857203) (lf 8486421093999130017820) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 981901273039798336) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178765) (lf 8191120055436793167880) (lf 3178765) (lf 3178765))) (node (node (lf 711654513434574986) (lf 125353386082376) (lf 1044943977549987910) (lf 711654513434574986)) (node (lf 12685058221) (lf 7822338316140471222316) (lf 12685058221) (lf 12685058221)) (node (lf 1827025) (lf 1026937271729553492) (lf 1827025) (lf 1827025)) (node (lf 3359031) (lf 999887087602483212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3424633) (lf 792721505414152214) (lf 1089541)) (node (lf 15369347237) (lf 98964502642712) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575395639430) (lf 8486484157588052852788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016103) (lf 1103509463866605616) (lf 16712016103) (lf 16712016103))) (node (node (lf 139275) (lf 954848891969896476) (lf 882802294725836848) (lf 139275)) (node (lf 97318390292645) (lf 7527046286976412385308) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 136347495432250) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 7453160220494521352200) (lf 8523800679) (lf 8523800679))) (node (node (lf 83417800140907063963435012) (lf 100064618414134) (lf 7674728331454972461094) (lf 83417800140907063963435012)) (node (lf 103915996995733) (lf 981870489130188828) (lf 103915996995733) (lf 103915996995733)) (node (lf 2040023) (lf 126452293746752) (lf 2040023) (lf 2040023)) (node (lf 3293461) (lf 7231979435594699227144) (lf 3293461) (lf 3293461))) (node (node (lf 86322065875085) (lf 1035944471588290644) (lf 7674737355146901635140) (lf 86322065875085)) (node (lf 12819284142) (lf 963864886713696300) (lf 12819284142) (lf 12819284142)) (node (lf 1892579) (lf 1035953267077333092) (lf 1892579) (lf 1892579)) (node (lf 3440961) (lf 882806691430170636) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 100064618266635) (lf 6494019608349008805910) (lf 11074117765)) (node (lf 12282355879) (lf 136347495383064) (lf 12282355879) (lf 12282355879)) (node (lf 99739700883462732043010058) (lf 1035927976698921014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 200117827764268) (lf 1103503967784779846) (lf 200117827764268) (lf 200117827764268))) (node (node (lf 1302663) (lf 85771236130844) (lf 1071964474192019524) (lf 1302663)) (node (lf 3288719403) (lf 810733703289798684) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 981901273039798330) (lf 1728595) (lf 1728595)) (node (lf 25233924214) (lf 738678308946083848) (lf 25233924214) (lf 25233924214))) (node (node (lf 30238247673875) (lf 117657073008698) (lf 999900283755282474) (lf 30238247673875)) (node (lf 11437512784544503578662) (lf 7527091331768779194412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253801626) (lf 1026940568519524424) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326235) (lf 8191264170624869285896) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 119855828156506) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 8412535051706494795828) (lf 13356277955) (lf 13356277955)) (node (lf 1099005867797004484) (lf 1103496267042521096) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3260747) (lf 765699907515662356) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40133852274697) (lf 9060286488) (lf 8191246163922941165590) (lf 40133852274697)) (node (lf 11879620745) (lf 126450682888216) (lf 11879620745) (lf 11879620745)) (node (lf 5436448781) (lf 1035927976699035702) (lf 5436448781) (lf 5436448781)) (node (lf 15973810384) (lf 6493884492663606050824) (lf 15973810384) (lf 15973810384))) (node (node (lf 11879456909) (lf 1116987274916986924) (lf 7010555471708161441828) (lf 11879456909)) (node (lf 16040452267) (lf 85766739329052) (lf 16040452267) (lf 16040452267)) (node (lf 186922681647172) (lf 136347898544186) (lf 186922681647172) (lf 186922681647172)) (node (lf 3187075) (lf 8191093033839028895752) (lf 3187075) (lf 3187075))) (node (node (lf 963870386419851398) (lf 117656804573248) (lf 8560181059691454447664) (lf 963870386419851398)) (node (lf 9076653869361651925158) (lf 94566456180780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451407) (lf 9150566957436944203852) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 7305577262904345001996) (lf 3195179) (lf 3195179))) (node (node (lf 10805829789) (lf 85766202163224) (lf 10805829789) (lf 10805829789)) (node (lf 55531042086981) (lf 963869282075672628) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 134702523662358) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359067) (lf 828755799856988180) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 8560181044298291658772) (lf 1335429)) (node (lf 55528894275619) (lf 1116987273641295896) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 7896161325630509187124) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 1103489671985922086) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000833945388945089052676) (lf 9329164312) (lf 891802896910827556) (lf 81000833945388945089052676)) (node (lf 11611234467) (lf 119855223881752) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 8486529194683838267446) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 8191020976244990836744) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1026919677798285323) (lf 882806693175001126) (lf 10403111059)) (node (lf 3691405347) (lf 8412670146501176623132) (lf 3691405347) (lf 3691405347)) (node (lf 14967038151) (lf 116556688949312) (lf 14967038151) (lf 14967038151)) (node (lf 3293453) (lf 7305703361494888349704) (lf 3293453) (lf 3293453))) (node (node (lf 981871590588432522) (lf 9060728904) (lf 999913478834339920) (lf 981871590588432522)) (node (lf 1564735) (lf 8486421102795223040044) (lf 1564735) (lf 1564735)) (node (lf 1810593) (lf 981902374967394390) (lf 1810593) (lf 1810593)) (node (lf 3359035) (lf 828753600296828940) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 936836693490270230) (lf 4630585349)) (node (lf 125906229502117) (lf 954863182198259736) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 9150611980239078457396) (lf 57729259987013) (lf 57729259987013)) (node (lf 2040041) (lf 134703731900490) (lf 2040041) (lf 2040041))) (node (node (lf 385055) (lf 981870486713761803) (lf 104465953980478) (lf 385055)) (node (lf 95119232770189) (lf 9150359765465805717532) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 117653516124218) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 720660611901636616) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283283) (lf 1035927978913873974) (lf 8560181054193896308774) (lf 117110136283283)) (node (lf 103915996881045) (lf 1116978477951549468) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909905995) (lf 1035940071326974024) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277079) (lf 8191210127429340741640) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638229) (lf 116556688949259) (lf 8560199085085080240196) (lf 103914654638229)) (node (lf 105015575691422) (lf 9150611975841031946284) (lf 105015575691422) (lf 105015575691422)) (node (lf 1859747) (lf 1103463281693196296) (lf 1859747) (lf 1859747)) (node (lf 3227973) (lf 1044936278015803404) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 85770966892568) (lf 7674638250666331865110) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 116553870213144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214411) (lf 918834384642506806) (lf 13893214411) (lf 13893214411)) (node (lf 1648386740299874350) (lf 1103503968053215306) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1695903) (lf 94561892663307) (lf 1044943975939375174) (lf 1695903)) (node (lf 3154468903) (lf 8043600157037493141532) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 1026938369496236090) (lf 5839151171) (lf 5839151171)) (node (lf 16712016057) (lf 855771899257929736) (lf 16712016057) (lf 16712016057))) (node (node (lf 47832447000599) (lf 125351036928011) (lf 8191291210914331230250) (lf 47832447000599)) (node (lf 101717107957927) (lf 8486322023603420708908) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853205) (lf 1117018059967332424) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 8560289124092278980616) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 1117018059967332363) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 98960878813236) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867796758692) (lf 1103463281961631756) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211601) (lf 882793497827508244) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205143286557491204) (lf 116553869885451) (lf 765699907918315546) (lf 9740205143286557491204)) (node (lf 15637717129) (lf 963882476215304216) (lf 15637717129) (lf 15637717129)) (node (lf 112713566560397) (lf 7896125297933001785398) (lf 112713566560397) (lf 112713566560397)) (node (lf 15570960560) (lf 7305541231908302716936) (lf 15570960560) (lf 15570960560))) (node (node (lf 14026940553) (lf 98959939239947) (lf 7305766427282834440228) (lf 14026940553)) (node (lf 1450033) (lf 981870486714056732) (lf 1450033) (lf 1450033)) (node (lf 186922681532436) (lf 119852807815232) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293443) (lf 7010510420318724866056) (lf 3293443) (lf 3293443))) (node (node (lf 153933305790472) (lf 126450682822667) (lf 936853188446388286) (lf 153933305790472)) (node (lf 9076653868811560468630) (lf 963864884029161516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288357382577569822) (lf 1026932873683042380) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3457325) (lf 8559955859918876213260) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 981870486713761816) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1116991671687970868) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643239) (lf 134701315784742) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539291) (lf 855785094202769428) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 1044936278552674324) (lf 548869)) (node (lf 11208532131) (lf 810742494416699416) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 981883680853655604) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 134704134357072) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 106507) (lf 119852807421963) (lf 828753601236353050) (lf 106507)) (node (lf 828759099600830600) (lf 963886874261880856) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 121509793800333) (lf 8043735279319965663286) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 5534689829625983565832) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 98965375221812) (lf 8191291207615796346916) (lf 1204243)) (node (lf 1450159) (lf 918820090991411228) (lf 1450159) (lf 1450159)) (node (lf 14295802005) (lf 954875276826345536) (lf 14295802005) (lf 14295802005)) (node (lf 3383707) (lf 8560036922513145774088) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 9329164352) (lf 936856486981271620) (lf 85231410240267290920763402)) (node (lf 136351858475188) (lf 918828887084433452) (lf 136351858475188) (lf 136351858475188)) (node (lf 14967070879) (lf 8486466160781729382484) (lf 14967070879) (lf 14967070879)) (node (lf 3326257) (lf 6272586616372495335436) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1204363) (lf 3482023) (lf 8560289130689348747284) (lf 1204363)) (node (lf 10773348927598900822020) (lf 98960878764056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768226848774) (lf 954862085505450036) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 1103512761730449446) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479093893) (lf 819740897712504843) (lf 936839992696242214) (lf 112710479093893)) (node (lf 26941055131661) (lf 126452293746712) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 4832362554) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 6124994647185017716744) (lf 2007253) (lf 2007253))) (node (node (lf 7748434236364146507923) (lf 1116991671687872523) (lf 1044936279760633894) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8412679153700431380508) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 1026940568519524416) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260687) (lf 882806691161735176) (lf 3260687) (lf 3260687))) (node (node (lf 156132597514252) (lf 1035940071326973963) (lf 7674728344649111994430) (lf 156132597514252)) (node (lf 69823350956079) (lf 8486457131592242069548) (lf 69823350956079) (lf 69823350956079)) (node (lf 6778806339) (lf 1117010363788755030) (lf 6778806339) (lf 6778806339)) (node (lf 3211583) (lf 7674611223571009454092) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 7674584207470803320854) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 4832313368) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 100059853570102) (lf 57729796874309) (lf 57729796874309)) (node (lf 15973761226) (lf 1103496270666399806) (lf 15973761226) (lf 15973761226))) (node (node (lf 1187975) (lf 1035913685531148316) (lf 127555698163816) (lf 1187975)) (node (lf 103915460010125) (lf 810733699665920028) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513254010252492816) (lf 8456306746) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577781975) (lf 7010456377123196321800) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733704834072708) (lf 9328656442) (lf 828759099868315690) (lf 810733704834072708)) (node (lf 1499191) (lf 7822230229749414133804) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 1026937269984591944) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490073) (lf 8191237149027105013768) (lf 3490073) (lf 3490073))) (node (node (lf 6936696433977169445004) (lf 1035945568885194763) (lf 8560226107782356140102) (lf 6936696433977169445004)) (node (lf 1597507) (lf 819754092120686644) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1103475376321282056) (lf 7047258149) (lf 7047258149)) (node (lf 3260743) (lf 7305586274501646270484) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 98965375057944) (lf 1044936278686892054) (lf 581639)) (node (lf 12416589991) (lf 136347495432216) (lf 12416589991) (lf 12416589991)) (node (lf 8043708269824413548682) (lf 1035927976698970166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958063) (lf 5460866824533992112136) (lf 1958063) (lf 1958063))) (node (node (lf 3288473613) (lf 963864887317676076) (lf 828753601907441700) (lf 3288473613)) (node (lf 7449600047) (lf 85766739279900) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1117012562409111610) (lf 14295916691) (lf 14295916691)) (node (lf 16376365244) (lf 999887087334047752) (lf 16376365244) (lf 16376365244))) (node (node (lf 100615985488019) (lf 136348770959418) (lf 999900284157935664) (lf 100615985488019)) (node (lf 135802102669479) (lf 918828887084318764) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810589) (lf 8486457149184428113996) (lf 1810589) (lf 1810589)) (node (lf 3162407) (lf 6051198665889813790732) (lf 3162407) (lf 3162407))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 1026919677798334516) (lf 1613893) (lf 1613893)) (node (lf 65427989127239) (lf 1103473178103300116) (lf 65427989127239) (lf 65427989127239)) (node (lf 3424597) (lf 1044923084413141012) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 7305793440084505690132) (lf 286739)) (node (lf 11476983971) (lf 94562832187416) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 98964502806580) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941351) (lf 1103473179177041956) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 125353654517784) (lf 936849887898239002) (lf 1155211)) (node (lf 1044936280432230536) (lf 1117009263874179096) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 990904631520952460) (lf 954863185017077814) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 6124985639985762959368) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 954862082686615563) (lf 7674611237864660615206) (lf 1812127763)) (node (lf 1450129) (lf 85770363273244) (lf 1450129) (lf 1450129)) (node (lf 65426780905495) (lf 1117004865827602496) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260681) (lf 7305676339897124077576) (lf 3260681) (lf 3260681))) (node (node (lf 120407194837147) (lf 116557561364552) (lf 909835988728627270) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 1035922479140896812) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245099679) (lf 981901275455766612) (lf 122610245099679) (lf 122610245099679)) (node (lf 3473717) (lf 891800696545394700) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597587) (lf 3252619) (lf 8191048005539336503318) (lf 1597587)) (node (lf 125905692565667) (lf 1026919677798285336) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023109831) (lf 9150548929844295155764) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257893) (lf 1103490772168654896) (lf 15638257893) (lf 15638257893))) (node (node (lf 7526974222789667537028) (lf 85771235622940) (lf 891806195445710890) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 774704901707366428) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 119852807749690) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 7010438362724686807048) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 100059450884107) (lf 7453340380972290916390) (lf 46731190542357)) (node (lf 169328347856916) (lf 8412697168098940895260) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076798001593970114710) (lf 1117018059967332416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 999900281473581064) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397517) (lf 981901276059746388) (lf 8560181067388035842110) (lf 88521223397517)) (node (lf 69823216705583) (lf 8412679162496524402732) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 1035947769519194202) (lf 1876195) (lf 1876195)) (node (lf 3350935) (lf 7674638245168773726220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 7010510428015306260502) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 119852807700504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532530700077023300) (lf 963870381587251254) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 827469) (lf 1103503967650562116) (lf 827469) (lf 827469))) (node (node (lf 1302667) (lf 1116978478823964700) (lf 936856485370658884) (lf 1302667)) (node (lf 846771849111306380) (lf 8412526031313100505116) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027432081) (lf 1117004865827602490) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 7674539163777948139528) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 112155286781963) (lf 8560081977201117233194) (lf 7822230220957683957892)) (node (lf 65425170161687) (lf 819749694074175532) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610245001371) (lf 1035945568885194824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 8191246156226359771144) (lf 3244315) (lf 3244315))) (node (node (lf 8117414155484147122316) (lf 1026940568519524363) (lf 8560289163674697580624) (lf 8117414155484147122316)) (node (lf 5570617411) (lf 7822239241346715402292) (lf 5570617411) (lf 5570617411)) (node (lf 128108474425541) (lf 1103489669972656136) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162443) (lf 7305604288900155785236) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1630343) (lf 9328607256) (lf 7674728322658879438870) (lf 1630343)) (node (lf 15637880999) (lf 117653516124184) (lf 15637880999) (lf 15637880999)) (node (lf 42336231399437) (lf 954863182198407222) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040927409) (lf 6051162634893771505672) (lf 16040927409) (lf 16040927409))) (node (node (lf 5436219409) (lf 1116987273641295879) (lf 7010528450110397169700) (lf 5436219409)) (node (lf 16040468655) (lf 1026906483658801180) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 125352782102586) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563509310) (lf 7010501413119470108680) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 819742003734659206) (lf 112155286831115) (lf 7674728336952530599984) (lf 819742003734659206)) (node (lf 135802505322663) (lf 1026915279751823404) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 9150548943038434689100) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 828743704692031500) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 774704900767711256) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 98960878862388) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780423) (lf 1103496267847827476) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408215) (lf 828753600833699860) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 7453376399873705295892) (lf 1106053)) (node (lf 15235113123) (lf 981879282806915096) (lf 15235113123) (lf 15235113123)) (node (lf 47833655337027) (lf 8412634130898297126964) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 1103509463061299236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155085) (lf 136348502523928) (lf 8560226083593100328986) (lf 1155085)) (node (lf 10994466657705893576714) (lf 1117010363385823256) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 8412697182392592056374) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 7305577260705321746440) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 981883683873701940) (lf 7674638259462424887334) (lf 10403094675)) (node (lf 3557187619) (lf 9150503880653881835548) (lf 3557187619) (lf 3557187619)) (node (lf 14967038163) (lf 1026937269984591936) (lf 14967038163) (lf 14967038163)) (node (lf 3195149) (lf 8560054936911655288840) (lf 3195149) (lf 3195149))) (node (node (lf 8043492070650799079562) (lf 126452897726536) (lf 1071965575314260038) (lf 8043492070650799079562)) (node (lf 12685058205) (lf 7896125292435443646508) (lf 12685058205) (lf 12685058205)) (node (lf 1826977) (lf 1035944470984310868) (lf 1826977) (lf 1826977)) (node (lf 3408183) (lf 828752500785184780) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3449251) (lf 101165808402454) (lf 872488965)) (node (lf 12148056197) (lf 100059450884120) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575865442438) (lf 9150566944242804670516) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712016101) (lf 134702926594110) (lf 16712016101) (lf 16712016101))) (node (node (lf 253969) (lf 954848888546885643) (lf 891809493980594224) (lf 253969)) (node (lf 103915728511147) (lf 7822194192156302082076) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972615) (lf 8456241210) (lf 14966972615) (lf 14966972615)) (node (lf 8523800663) (lf 7674521149379438624776) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980732527781374738436) (lf 918834384642424843) (lf 7453376409769309945894) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 9150611967044938924060) (lf 103916265447589) (lf 103916265447589)) (node (lf 2040021) (lf 136347898544192) (lf 2040021) (lf 2040021)) (node (lf 3162391) (lf 7305766411889671651336) (lf 3162391) (lf 3162391))) (node (node (lf 103914386186389) (lf 1035944469373550603) (lf 8191246189211708604484) (lf 103914386186389)) (node (lf 12819284126) (lf 8412697176895033917484) (lf 12819284126) (lf 12819284126)) (node (lf 15504007363) (lf 1117018060370149476) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 891813890684928012) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 9060286475) (lf 828755799991205910) (lf 13221601413)) (node (lf 15503581351) (lf 8456192024) (lf 15503581351) (lf 15503581351)) (node (lf 12175202411205714526218) (lf 1116992771199549494) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 1103509465343000646) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 810742494416699403) (lf 909835987118014534) (lf 1433735)) (node (lf 3288719399) (lf 819740897981153308) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 1026937269984591930) (lf 5839167571) (lf 5839167571)) (node (lf 25233924200) (lf 747685508200841224) (lf 25233924200) (lf 25233924200))) (node (node (lf 47830433718291) (lf 119852807700491) (lf 7674728333653995716650) (lf 47830433718291)) (node (lf 11437512784544503578646) (lf 7822239236948668891180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990912328639266970) (lf 1035947767908483144) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375389) (lf 8560199052099731406856) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 119855223881739) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 8486322028001467220020) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867797004452) (lf 1103503963624030216) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293515) (lf 792721505279934484) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9739988966106397196292) (lf 9328721944) (lf 8560181045397803286550) (lf 9739988966106397196292)) (node (lf 15637815461) (lf 136347495497752) (lf 15637815461) (lf 15637815461)) (node (lf 114912724082885) (lf 1116992771199664182) (lf 114912724082885) (lf 114912724082885)) (node (lf 15973810352) (lf 828739306377019400) (lf 15973810352) (lf 15973810352))) (node (node (lf 14026940557) (lf 94566456066055) (lf 8560081973902582349860) (lf 14026940557)) (node (lf 12819226791) (lf 918820090991345692) (lf 12819226791) (lf 12819226791)) (node (lf 186922681647124) (lf 112155286896704) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195139) (lf 6272640657369000624136) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551422750854) (lf 117657073008704) (lf 8191291214212866113584) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 94562832351276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364418639) (lf 981896877409255500) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 7453151215494289850380) (lf 3244331) (lf 3244331))) (node (node (lf 10805813393) (lf 85766739034136) (lf 10805813393) (lf 10805813393)) (node (lf 97926090784102505085681668) (lf 981883680853590068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 1103489670912180246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 828759098391920660) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 7674755343157132083220) (lf 1597573)) (node (lf 55528894341157) (lf 94566456066072) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 8043735278220454035508) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 1103490771497566246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 774704900767711243) (lf 936838893184614436) (lf 81000834017446539126980612)) (node (lf 11745452195) (lf 1035953265466703896) (lf 11745452195) (lf 11745452195)) (node (lf 6375989323) (lf 9150611981338590085174) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 8559955857719852957704) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1026919680415924276) (lf 891813892429758502) (lf 12013723795)) (node (lf 12282405043) (lf 8486457122796149047324) (lf 12282405043) (lf 12282405043)) (node (lf 16577716439) (lf 1026938369496236096) (lf 16577716439) (lf 16577716439)) (node (lf 3326221) (lf 7453277314084833198088) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 954875276826345483) (lf 1044949475108126800) (lf 1286173)) (node (lf 35738356244535) (lf 9150503889449974857772) (lf 35738356244535) (lf 35738356244535)) (node (lf 1712289) (lf 8486529212276024311894) (lf 1712289) (lf 1712289)) (node (lf 3391803) (lf 7010510422517748121612) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 999887088273571862) (lf 1409392645)) (node (lf 125905692565637) (lf 1026920777309929496) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1026919679543509044) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040878283) (lf 134704134553680) (lf 16040878283) (lf 16040878283))) (node (node (lf 647199) (lf 1026906483658555403) (lf 107764488863812) (lf 647199)) (node (lf 103915460059277) (lf 774704906270769180) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523156041) (lf 119852807815226) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986667575) (lf 6125012661583527231496) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 1035927979182309430) (lf 8191291208715307974694) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 810742494819418156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909905947) (lf 1117004865827602504) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 8560145008904202862600) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682645) (lf 981902375571374166) (lf 8191291225207982391364) (lf 121506840682645)) (node (lf 175926223028272) (lf 1026915281496997932) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1103464381204840456) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 7674737324360576057356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 85771235328024) (lf 855785094336987158) (lf 1105927)) (node (lf 11879637157) (lf 117653516058648) (lf 11879637157) (lf 11879637157)) (node (lf 13758980291) (lf 954863182198341686) (lf 13758980291) (lf 13758980291)) (node (lf 13503584176538181550126) (lf 1103503968455868496) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695919) (lf 94567060275244) (lf 936859783905542218) (lf 1695919)) (node (lf 4228243499) (lf 8412535038512355262492) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 1035945568885194810) (lf 5839151123) (lf 5839151123)) (node (lf 1121531563521933496) (lf 882793497022201864) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84022336846697872777953286) (lf 125353654517818) (lf 855785096081817648) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 9150404810258172526636) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853197) (lf 125352782102600) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 8781695088973470040072) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 1117018061242564708) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 918833285130829876) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 134702523580428) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 891800697082265620) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205143287027277830) (lf 116557561364504) (lf 855771900465889306) (lf 9740205143287027277830)) (node (lf 12416589961) (lf 981896874993221656) (lf 12416589961) (lf 12416589961)) (node (lf 121509793849485) (lf 8412634131997808754742) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 7453115184498247565320) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 98960341893131) (lf 7305793448880598712356) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 1026906483658850332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916741) (lf 125351037042752) (lf 14295916741) (lf 14295916741)) (node (lf 3318163) (lf 7231871349203642138632) (lf 3318163) (lf 3318163))) (node (node (lf 153933305774088) (lf 126453166161984) (lf 1044939579503476798) (lf 153933305774088)) (node (lf 12416639157) (lf 981879282807078956) (lf 12416639157) (lf 12416639157)) (node (lf 12913288357382309134366) (lf 9150621000632472748108) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3178801) (lf 8781316788803793485836) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 1026906483658555416) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 98964502741044) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 134701986873392) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211615) (lf 882806691967041556) (lf 3211615) (lf 3211615)))))))
set_option maxRecDepth 524288 in
private def p32279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4af404f4ad795ae0e94572473390421cca9a0c06f2681498e3e087088e43030c9318720a69f0c1c070534d8e9a1f0a9a5c19f03f14d261e6845aa5374a6c061534785ba49f29a2c7c30fa321043e8534381260ba407053418a4a05c299fc06101861c8441f870900f6001493f53398dd2160294ec46909851f16061929d02c11c9606187210e4a20fc41787090f8a4ce4210533d80da0bac070533b88921302999c1d701124cca99cc00700f54cde28592dca66b0d349435333821e0d3496e5331868e0ef2997c037013d1ca606187291006208c32f532d81d612749905329892a01841e69328a6570184994c44308454c9e07584a30bd24c82970c2dd25c14a0e94180c28e571cac061532581861c8441f870900f54c8e38687dea643111495bc061256d4c7e39080c2a58b0a8c180527fa4fe09223d5c7ab018520ae421882b0d151dbe04d92c50edd484e02c9212a63b018498e407f80c201fa98ec03b00ed4a9e030927aa50f018495388030ede091c0078005250d4a9e03087110e7e4a9a94dd29b04991eae39388210f554a2e00a80c325161bda3bdc8030ef54c6e0f78374a63301ac0f8852102e11ef641787bc8f971ebc3e552bda57a030a391c72301854a361c480c3251a061a98bc2ef0ce94c5698183c4a6270184072809b00f24c463868718852b0e2414a530f85da0ee2986c08b05294c2e1d083bea61321243cfc8430f3d1de64108778a60f1f843d7871ea60b1dec962c8030e390b0e04780f505864b12981c8350f694c0626c92748e071c0c3f452ff8d5a1b4a926c8490fef210c3fb479da49a1e7241ac83710694bf639480c2a5f71fcc403884c8fcb210c3f252f9862a0cba97bc3bf24a7494c3ce52f5a4ce0cb2979c4cd0cf54bc618a832ca5df1e4c3dc883d0da94bb618d83ad071d49e60799278908b211c422926aa5d72ee42b98bb2a5d312bc070529781e24a5a973c06b03de0d8c0b752e581f207e296dc31525b54b8e061928b0ee91dce41f8772a5c3030c94d927ca5bf20bc3b5470d905e1c32966c06525994b7603180c3253a059237ac0c30e421bd43bf8302a5b70cb4921838ea5b3211c3ce46fb8ed61bec40ec81d0cb54b5e06e83bca5ab0cb4968d2670da51c5e9688716a5a71dd4968c78106014b3e0269206a59b00e403b52cb862a49a693486d2a593210438b52c78c7a19da962c05501594ab6045806504024ab414b92c38ed24b064208774a5374a6c3b552bf80ca4ab295ec721107e1c5295dc0e7055e0c0294bc08f009602b23b3c04b009a073a37fc7670ede1bd437f87090f924a5a95cc72501854ade06187210e4a1bd437d87090f8a4a5e94b807aa56b20bc3e252b38ede200c3e452b18f0a0c02957c4b30b214ab61008248a5570f342868428a553030c39086f50efe0c02953c0770006057a952c09b05fe4a8e38b878190821e02950c095253f12a40705299a532030a39dc82f0e754a7639d929b905e1c9294cc727242e057a3c2c6ff0f094a5e0038422a4f3023c0dd92788e6f20fc39b527b80ee030c93d8708a52b20843a85285a50a1d9a949c1d502bd4a4641f87668e9b21043a647c1907e1f02947c0c3251b1d34945c8410e454a0e9418728833302440cc5289822a05ba39ec73d10421db2943c15f00ee1cdc942c83f0e111cbe420872ea507091c940c6ff0edd49fe3b780c30dfe1ca293ec201048d49ee41f8720a4f3014c05651e98192032c1de479ba3ca1b420cec09103390ede35691e8876b0edc06d83b48e0b1c143cd5277865e490e921879c8423084410986a0a4eb13dc3f486d50e071c0c41d52738d5a49ac383c707108949c60508490a4df1abc31386d0a4db060c0d247918fd20c543818791065d49ae35686eea46748cc3ce5269865e499e419878b90861e2a932c8330da94976354925c8e0320d438087b5077d1c1e38388310da9498e37a87db0985498626b84f6a4bf1aec20e8510a4bb0c7c1a0525b82520cba92cc6a30c7a1b7a92bc689065d495635686d4a4a71c1c3d852518fce13da927c6b90ddd493638387b10781492e1e0835724931ec43cac8470f29491e26d85468f1b1e341e087010f6949164229243908e1e22920c313065d48fe2af86e6a47b05741ab523b8eb61f9e41b87e68feb1fd442387568e8f1c0c3a352398ff6201c3d152378fc648d642387f4a467211c41852318e021e641ab522f8fc61fb642387eca45b1d6c915c8370f1948a60ae8512a44f0bcc15052258abe118424445d58d4a1752911c4d709e9488610482bb0541149e2948527024d48061ee9200a43f04540a3521d86021d9c41f877ea43701bc21986c7086148663e3921790421cf2301c4330bf717ec30186a0841b034c06c80328417082c10686a0a42b01bc2588430a4270cec0a3521181f2078c0fc520f8cea19f4177920d89760382905c5650919482624a84c4a40f03e4041c0690105481608a8148a40715942485201812a12c423351ff8d5208e42ee51fd895647ee03783d5086547e603480fd010547de2558430a3eb15b48f9c3990dcd47c62b686e6a3df083c1504809908620228f6c5650dcd47ae30891d4a3d31b4c8f3c6ed23cb20c48f1c8471089478635886d4a3bf04940cb51dd8d661b528edc4e509ce00ca8ecc6d50d060cb28ebc31b073e0e328eac20f05e209728e9c41d089d) (ReplayFast.packedGroup 6 0x77c817540d83b2075c835540ba5921f0a7d7c0ed01ca03ac7d75409879a1114a03c42324c7498c03d535383ce04049a9540580c61434412921902c9500e39b8714a80316d432353ff81ce11bc021809ea7fb159c0e8404b809602ba9fdc11d039116362c684e90aa14fe60f4811d03294fde2f1865aa7eb19bc14653f383b60d340af53f189d2156c2c18550a7df045c0f081ad03294fb61ea852927294fae0ca8199024a15429f4c1bf037a1b9a941c08900ca0b8c0eb92828f1f1674373435f8a4a05cc1af91f68c1b16f43c746078c0e183435053e78bbe10da9f2c52527394f8e0e181c10dcd4f862b586e6a7bf4afc1c48369a7aa1da21afc35f06d24f761f083df0d414f6e04582df25c61cac00993d98f961082946c08b05be4a329ebc397067d4b8e04582df07124b8a9ead2c105314f4e2b28488a7a34a1412453cf890a070c05753cd869a04249a3873d02bd4f2e2558432a79305342b581cca78f07f498e93c5a50a091a9e1c6950dbd4f0618f833ea77f12dc21c519b8936125c8cd918f0bfe10ca9dec7090932201a9ddc3d50a4a47da9dcc06b03de03829dbc037089211cc03c9311a62202729dac5af0ba94dee16e82010116019495c92df26f54d6e035935aa767036c0fc53b181ca00dc03b53af85c24ae29d6c5690dcd4eae1c481d7030d4ea60f281f8a74f0e64167520d83e64832995c1ff052e4cac11253a58292054408c833ea74716d432653a1879210829cfc66501c14e760b8802f08614e6e99d840e86d70dc41b586a0a7330b5c2f2865aa41b0bec90653978b5e19329cac4b708614e1e9c38134a7270c541c6539188e602729c7c51d08614e361ea840aa71700c42065389a43a09229c3c7370e594e162868164a70714840ba53818c9a16bc2de8240a6ff0f5421c537d868e4b729bdd331048d1d460c3875105314de6386807aa6ef12e48fd53758d521a8c1c353738dfa1e229b8c4990f5b201c3d6536f85f64db625c80e0a6d7015407982c726d307040565367a68e1cf4949536585f60eca969c2d525a54d8e2e9840ea6c31c3403f535f8e1a01da9abc5d326a30f5420752b1a5621c429a4c7b707814cee1ed83d90d414ce60ec8806a6670d54997c7950f114cb616a82a503fe4b4e9698296a6571d8c3bb529b85ae039c02082af25354c9e9558170a62700dc0739312a63f039c16b804103fa0abc12387692592026c0cf9210a6271c5c04d52ad822a484a955c6cb06e94a96292843086f74b7c123437386e61a641bd457583be15d294dc08725491dbe043876ea4ff021c9a8484780ca49fa421c0652535180e037860290830134041483f811a4cb241bc2d7264d1bfe03386fe8ed701943b5429581160a52417c0ed267520b604693489053129c99c482785c64cca412c49f2555208e0439312904301bc9ab481b892e4caa40cc087265d205616e92ac80f7018403d407780c201da03ec06100f901e60308078830f02240c3424780ca091a04fc087013d0a5e0458296831302240c4418d81120632212c0670849108e03384228137021c04d4457811a115a210c067084110a60338428884f019c213418b8112062a125c0650495093e032824e849b0194126416580c605920b0c06302c1058e031816282bf018c0af4455811a115222cc08d08b10276043809c8533022c14c445b811a116a407c837101d1fc641b87f08f3320dc3cc4745906e1d123acc8430eb11be641786f8902320bc40a4763905e1d8a398c82f0e61201e41f931e8de720fc37947cf907e206a3dcc83f0f9d1ede3dc87b68f4b1ee43d247938f721e4a3afc7b90ebd1d263dc87488ff7201c3fd47f3900e1fca3f4c8070fd11d76403875c9017209c40847cd904e1f3237ec8470df90f4e42383d28f5f211c40546558f5e195240bc7af104920163d7881690071ebc40247e18f5e1f823dfc7af0f7d200640188228ecb200c3b247bb9042200237bc8410ded1d8642087608d1720b434546fd90521a2a32ac8190ca90f4e3dd83d2802b1bf400a46f98df2005237bc6f700291bce3798014a68f01949a35293821e018c94952278126489a910c093244147de03791f688cf025423340b3811e02ca058c08f0161175e35285d686871aa41a151eb80da47aa12ec06d04b90a8604982a0a3df024c8f7443380de10ca0b7c06b02dd05d6035817482ef01ac0bb40af811e02ba056c08f015905ce035817282e301ac0b845dd8d4a17722ecc6a50bb1176e35285da8a131a9c28443418d520d021a2c6a906890cfe354833e8dbf1a8c36f51df8122477a0cbc091032d06560488194833702440cd443580de10d221bc06f086d10c60378430a42b0f7490a52cd80a2481a8eac06d23a94a260f18fe180d64a223c7c5bb00651df63c788270ef93e4607592cc839301ac0f1816e838f072437281c68f033e440d08fe08eeb1e043ba527d809603c404147ad8fb613123d5c021005e10ca2bac57125ba05942ba873f0f520ec22b8c5730ae21eac1d847798d2a193221cc06f08711d463bc87508f53200c3d6476b85c6075c1c4927d07621dac41787a88fb31ebc3ec474b907e1d2a3b7c2d701ce49f4153876ea6bb01b40f1836502dd4d6e0f180e0a5c74b8c14c535980a247e2393c2a525510926032824881871c9c0615357820612ac070535582064d4e25680e0a6a3)) (q (ReplayFast.packedGroup 6 0x54b6224906caa5701bca9584430892403aa95c06f00d23a5c21d8e9482ab05640aa928aaa53110c2249182a817502c04e5527888611047ae5525826213f2a91c06b23a201a476d55218042005c0a48397029947467ec8179206d2486127873d02c9230e49091f11185472e0bc9064a28b01a47735143a396450c89d85e32289472e8e891c90bca472a8e8c5e90be24742a8fc0d701aa01b403583b906e554761df951b8f6e213a4bec39912f954663c5832eaa2f3f1c2f48fcaaa2b544444551f1872e47c2436c86525e221b2a89c89110ea1074440551180de01b42d6861aa4c304c4930550f8e1e1f1c2218421000e01e2a86c2d7108d1bfe37f8248a49707540eb924aaa1749241e0550983fa541e1728248aa0b13049bcd3790fbd540e1068432aa0312e421954ff88fa53f61eb8466a9f7042c0d08188a60b0e2415394fb030e000c0079304a9f71d4c94a877b0e360a54002809aa9f315040c6530585aa4c12a7bc1d5021e0592a7ac06303ba4bf2a79c3e50d4153c616e824ea9df076c0b254eda84e1b5aa75c1b702a12436a1294e4916b22d448689ff02622c72486c12d02662a2a45aca2f159e04bc61048a1921a228409888b4921b04bc096890c8feb01ac0b8802701c1069e3fa81a6a9d31abc36854e789c252fe36586a08d031a0434194bea9cb159c2d054e389d215444ed852ea9c30794a3452218b5e4e5c9108646a9bf118424754558bae175402e9454859b0e6405582cca9bb0e941e053a3812a024c9d154dba31a3ccc21f9196a9b308c41a253d1a7a201eaa6bc095011e482a3bcc09501261de2a6ac12f24c1534e47a809501264e5ca68c65113bd3e8e1578fa2a0fb0b7440347e98aca41f2345c68b0fd213d2a67c56d091924463298910a99b198c33b54cb812a024c9cb54c98472175aa63c8330f164be2470d4c111c1531609894c2a983025404994c0a9874bbc19754c18c9e4e5c47554b7846a0b2aa5ac313025a0cba7d6c2a9054a3eb287ac8330f164bc27cccf99054e43d283ec095011e13342464f89812641f47c481a11fa93e2604780931f11244604a80930ca252d245cc4d909ed229604a80910aba52da43fc8a51172219c099887e917304bc0968910914b217c4528131117148f635f923ca45f1afc0ae812f0a2648bc27b54bf89ee52f619794bb8f261faa9e4c08f004e006404893c9038d52e60478093059952de2718556a9670e54a59507d8126024483e5409893a5022a5ad397134952ce11882cea0ff023c0488f8ba0fe3f6c0d08f8aa46348c4425470586ae1c1441e46f384021bcaa58d32f06ad52be01380cf02dd52b602b80b08cff19fc3428510842b085410b86a0a957022c16a92fca95351641cc80aea94f12741e68429294b4d1422d54a380ca07f437954a1821e1f12a4fc55f1099527617181df2571526e0738e6ca93307f4111549781ea0ae4058549583d60652a49c6b50dd9524607f948f83ca0382a46c0ff2917079c0705489a00611247ff5487897210da15ac2e9056a521610482a0a90743048b1917b28df0794a37441f821e0754031872325724b7437b92df083e093a8ecc3c10f661ed43c5883523b152060278082908b2114418547f88da11ac7b9547da84e4772926d24d0a8d51ee08080f31ef10d6e24b844324c6109a1a9c3530d060d6aa3cc347076951de01b846d01394c161539304a8eb01640a6530d8e2a026a982c09b260a4c32a39c61104b951c60ea810f030d51be17683b2a8db4c8c261546ba6be1c62a34c09305e60382a33c0eb00ed519637b870aa8c71ecc1e047c580c61f12a2fc05d006550ee0ff82a926191dd62db86c90d410bfe16a82ff0eea4c32a19c2d503fe0a9414b49e98a3a279625b843693b712c4a2f49d1863e0e5c1a049c783d60bcc1d949b78a62102a4d3d22b0f6925f62b680ab03a125863f3884a91db08c419f48c58ac61b9a449c6ad26012136274855282a3045c0ca414b82a2006c0a547fb909a26dc3fd88c52866279404480870a6a224c4e3812f09ae06a491d84f6909b50cc29b89e48ff723b44e8897d286627944f48089011a14d429b89c7136e1adc2b994190ff6213437783a112c123b6a31839911da50cc4f286510ca6276c4d384610c6e4e5ca1d922185ea4882a31c56128662794a30c6a30dcd517e1ee8432a8bb02ac168545b8c76175a209c2350c6d1026204801f0825516607b80b0a8af015c23e945587ae102a31bc6372841514e23093f0a86f20cc92a454b8ae6152aa19d43310661e7ca1b545189c61422a27c3a107215136365852ea8971b2c1bb54498ade1baaa23c313074a0d5aa22c31f0685510e20085daa8831e8491592f8a87f15bc2a9543d8fce1e82a1dc65113b650e62d78646a86f25844f4808901160e441d0897ca86b157c2308550a4a316cc01947f9a4a21fe2a19d25513d150c617983b8a85b50b4197414182821422a17c5b30b6200caa16c6830da950ae2718550a8531a943735427a6060f02a12c1f703ea0382a11c133035150862d785d687270c541c9541f8112021c0d3541d8f4220d436a541b895a134c070541989b21522a0bc0650f924ad494092b900160922a0ac08f01e60382a09c6e5091150462af8556a81f0f54218540d80ae02ba848c389076140be81781d5281940be817902b03ba4242817c1db03ae) (ReplayFast.packedGroup 6 0x3a1c22184452046167c7f34e8780d2009400b840b0a0e1034036806b1d0e3a3c74f850d0bd226dc29b89c52a2216b436485d704720e1a102c025002e5574089c113040913e6035806903ba3a8a122c7e509f108162f68205048a3a6422284cd20453a660348e98848b081403482451d33133474d424589021b741e785ed040a091428681dd094601b41408e991f8e120c23e8ff31ff6407c04683cd02213f1e7bc8fc38b3e3d9274cc469048a07741408e990b3e09ec7eb80e5006e01b402f8fd324fe3f4274cce991ff509160358fc90b3e3f0a088c2d701d6111402f9589257201cc95a81110852003c12292dc9d33039401b806d1fe6017c93f8fec922f1f0c1a8c7d108ad08161e785ed09461204034844308823a7c034891706a201ac74381dd08d2017c3d680ef0409245e043808d1cce11f474c45ed89020f3c03785ed122e406403780691d2e113480e8ff90dba01ac7e381dd093203b40368ff100be009400b8fcf211a4ae4395876325be1f847f5840d08d213127f5c5bf0ba63fac01d81fd044e53fe123832b068e0e1a7e7c06f1fbe14ec03780691d2e113480e8ff90dba01ac7e381dd093203b486d856f01aa031c02f8fcf0e56200c2bd850b0a72158c27f85532abe47b48c7c1b103f1405e0fe82469f9f031c0378017010e02340448f75202e3f3c0d7847d015d3fe6036806f1fe20b5c1408ff8a11b03640378087011a3dd4a7f9016935f01bc035869b0d2a14ba2f6c5ed122f141cabc45ed80de167c7ef4481a1b60f9c1e7806f004a005c240958b2b26102c20784770bda4004ab1806900de463c2b7806d211a15542a089af0c720a3410d823909fa245cac7c7eb0f260cc22f6d58b2b26120403483cf2b1e3a4c0348025002e102c23b8f2b08d2436caca8f3126c619cc2f68eecab2b0f34034806b1d5a01b477d84a300be17a441287c30fa211542a08ec52ac7558c373558fab2655e4222958b004a005cac9840b090611a41e7806d00d6017c7e28fef1ede401c0ee803701ca4d8c7f4927f2b1d564eac585072b23167c7ec558f8ce63fdaac5c06f00d2562c283958d9d2640042219002ab17562cabc9002ab17563403484432b155636037958e890301bc281958d0902563eabc9000ab1b01a4281958baaf23a4a240c025002e140c205855f2a9611ec2b684810dca0f3c2b7806f00d600842218445200641948cc908f233e053c286854126c60cfc4df869f0d3214ba381c70309e9562607582d7100e1f14384800300ed561e72984491c9551ae0108017072a0e640a352bf8402211a875c2dd257d3e86075806f00da43ac7d0803b055e51ac40c533583b64cd2422c84525fd06f60108017067206f40a355858aca102aac0c2af255149fe16b81fd055e49faab2c0c7002e559293fd27f013e106c38c92df049155de1d98f369dd7035c034802305460a847758e6f054a39caabac6b325a24902775c2a7055e3baa86dc025002e1a9c352840e879f01a486d83cf0b2a167c77341138a0e044a1e7d0db079e01a401280172aea56047ac843b2aee3d1aac0c3cf21b655d42cb95810876009400b957700d23b7aac1c021002e1aa4353814cab03164c1e790db2aea560406b806d00d2017c0108017004637547818f2d1eb61b74ac185071e8a1b9c19c8147033e0e64aa281c505420d1c7408f1300860a043b78f20ab0701a46ea85932af556060348025002e110421e95771e8919fe33f85f4aaeb436c034806f1e9e165c77050db80de55d4224843f2b0201bc2ca859f21b556068e2859721b155d6aba83cea5df4bbc97c557fa186110c860557da19a110c86755778a0e55daab9d573237d55eea9086e6aaf3009400b95778226102aabac0250042005caba8507081e102c0a681490d4a47c2abac06f2aea110c8db8597219955d6aba91bf0b2e433aabac5952ae7167c868501b90661e2c92043cf879e01bc80d85971fbd557e03780691d2e113480e955f2a550f4624194a90dcd0f3e1e7844307a13f9601280171fc718bc2074e91804a005c206862d2a250f461e890210b3e3f921e8c5950b2e3f8a1e7c0691d3a01a42cb8e8a86a301a40368e8f05ae08161408e908407081410186fc869717c417292b9256a10a400883d1079e4b741a8834b0da21bf44185515887a3d12937c8970daa49bc36b86ab112218843149514aae316b42eb45ed843601b403482868227008400b814d02921aa48f8411185ae017c39192fd2a1a1bdc94085f30bda044408982470dfa055441886d1112d55be17193348c3b1e2c19846198c3a1a5430c4fed84f63fb2ab6c03724f555ae8c89569887e461a9b1c025002e4d8aab3c00d085155960e280acaac70354a755163a2a20a9c8b15561832a420e84181a11f1d557e01280172abb18e4206555b8d121a0c288555980de01ac81d81791fbd555e35686eaaaab118432355538a9e552aaa8c0ab0921553e0fe950ca4d70e84935554d879a1152aa5c0d500420672aa4c0d701aa0eeaaa3c2810cf5551619c8386aa871e2c19654c7a98e1b5aaa0ce8b2a7f39b40d08ebcaa7b01a4043808d10b239dc23e8f2aaa7721443e24f3385ca0b5c799866f1e3154e6a948f28aa6f1e3497c553580de01a479484411e6154ce1c1951ea80f004c0029406aa6301bc03580691d761104759552f80de01a477484411dc1))) (q (q (ReplayFast.packedGroup 6 0x1bc036844d227245c48d582d701d64cd27e0c06f00d641cc22690769f1f216c037811107d2167c7c781792b0e0354063859d0dce07e477c83992406218432988789f1f01bc035952d20e521667c7828110b13efe7df84490896471a7dfd1b5089a46e27c7c2810b3a3e3c03780d701aa031c035802303f2167c3738399054209cc7e0844d20e6440c7df8ff122b13f06037806b20ee44148ad8fc11fe305e415488609f1f0a0442c8ef981aa031c9f181f890b301bc86d8e570896392a1f4c85b022201bc8608859216e0fa47c782c51df201bc702844d1b7a43627c7c06f018e005c0588ff11df30a0486e43e980de01ac81d810900da429409495590072017c01280171f1e021c0728ff31df21c6404e846904e6427498e81fd0e161bdc39783e9026e4334279840a9df301bc7c780e50252556477c4ff380de067c7f990829ff3076cab74ff3804203540ca4859822201bc860885b01aa008442c819f2ac2044442d806f218221640cf81292ab201b48528f910e221e1416b80eb018e005c96280ac9fe3113422590d90906433242cc06f00d640ec08481292ab201b48528f910e121c2c3b0872f259203ac01c813709e63fc486c8ff3219a112c1f783eb21ba02747c7827b213a528c046885908f2435a7f9c06f004a005c2058469090602747c74ff180da01bc85280d7004a005c01184bd08921134abe90dd26c6103c84e85bf03fa089415182a5054242ba7f6c4f3026d3fae281840a9f9f157c2464ef980724d7a6dec59b0dcd216e037806902223ca46de885b1dc13a6626694a89d1f031c00b82bd0159270604582010ded216e034806f00d63acc084859f0b2e3d347a781dd1d1e3a6442d89c91df23c741408f510c52189c4e089c504e655c277cc06900de01ac75981dd093201b478080d701aa0b5c07792dd068e3b2e1a695769d3301bc034859f00d63acc2cb8f4f03ba3a3c7a6849902123f3c2b3806d1e0214c47f58ecb01123be474c833905023c74077882725ba51e479b4e9980d201bc6e88025002e102c8f886e7070e0d1c74c4ef980d201bc7a6806d1e0237441718f37076a0d1c77c4feb80d201bc6e881b10dcd3f3e06a80c703f13f2601f81a1026d3ebe06a802103620652740c025002e158cac24dbd80d201bc7408f4d00d63acc6e88dbd02ba056c770859d0b2e3d3c24c8ef98dce3a66036806f00d23c0406b80d5018e017c01181f903820e6473e82a1010e03a49708f0e9d1f01a40378f4d0b2e3d3c24c859d00da3c046e880d701aa031c02f8025002e008c36e85370672102c373846903f2067c0e083991cfa0a84043803f01d202747878e89a0fa1c526dec06900de3a047a6806d1e0201ac75980d701aa031c02f802310a23a3c2ce85971e9e077424c8e990a6e36f4744846903f207041cc8e7d054203a478782dd0f593a66036806f00d23c040358eb31e52374406b80d5018e008c37381f9072e0e640d8838705423b2c1a393671e1d3a3e034806f1dc13a26034806f1ba247b46de4e8180d201bc73dc59f1dc136f643d806f00d2009400b887908160fbc7a0476f8d3614221e7c06f00d23b7c772843b1dc10ce60378069040a3d047a684471ea108164718f4908763d6a0dec43b1e050556740843b1cf5044e78d843b1e4104460888113079e01bc03482051d1e0ce46de81551dc206f474b41559b7a0ce403481551d2a06f476f415580d210f43b7859f1dd2055427cc2811db10556034806b0ede167c751850d1d1610f477484f9094636f419c856f05ae1b9c13d8e891dd6526c0aa476f887636f419c80690ede06f47724e8f8222044c746c06f00d23ca47938edb0876167c7964e89a8d65592743c06f00da1b1c30d4dbd8042005c2cd85630ace05243b749af80d601a475888e988763ada471c4412a291dbe034952b1d350ce60348021002e1aa4353814d1b79055606a806900be00841e4833907320e543b781951d1a399c74481fd0092021c20f815529410ce647389af0a62176c47183f311d108160888113079e01bc036806b00d23c0477d8ea71d1e3bfc286843b087a3c0c783859b040a5484a35827b0a62559414088e71dd63be2102c06900da3714373411180de01b4088820508920ce489c859f21490ce6102803d08960444743859b0b3e0ce23b7c021002e051a19cc0d700de017c010801700463f7c86090dd1c0a1b74373833928d6051cab28281033e55147c790b705420d1c3b790ae9d0f08142248111022601bc8c890192b0e3a1c03790d9037b06f43734e878042005c2828567029117b6384807686770abc04f42058222044c0379183201e392c86681bd0f1d0446102833b022218cca894111822610fc221806b022241bc2cf903889030d1c421411180ea0cec10284810dba1114221843f079e128c089806d03ba143442d89c904f60a042f69135220245bc0fe81108bdb01b402f866d0b3e428c1a590d48903110c21f811300de55ac2cf90be8677110c21f81130676404c2cf8fdc867708142408443087e044c0369135230e142c01080170a6205240a6833b220207f486783cf088610fc089806b20de07748c386dd00da44d425181ad03760a048498faf22de0224088c11108325432240d5830b3614c4abd4205888a110c21f81132382167c8694113879e009400b84810bda044c2058507040a) (ReplayFast.packedGroup 6 0x354063806d00d2017c011952f1e0e165c8f6952703ba07e40cf8399013a0a8438a907d1e2d216e01280170816216625e920a90ab02740cf9494837b01b403481bd1dfd1d960348edf087a0a0477447039f221c2c9648039013e0a8c0848f910e121cdc9f9870b2592111401c805f0042008c381809d054e067c0d0876504f6432c91390b08ecb426ca4a907a87a3436c1e84703810e1c0a39ac43f0886111401c810900de01b402f957d214e438c39a8f93010e039413d909f0e0707f4381931d082e519239ac73504f6427a39ac06d214e00e402f81fd0e6a11f414090df217202341e694651f211c0e0fe808701ca4c7438487372522528c0b08419017a0922243c6d709b21c0a1e1c12900d254fc0e3885c87471a5c34f837c808f044409483a32a4601a40af806b008e3ab4221859f2395011e08881290746548c0af806902f23a34023850d10c9011e0238069074604440bc8dcb0252548c0af80d5018e167c796849707863bb40fc8e810b2e3cbc0ee848708d254f4373819f00da01a477d80d700be008c0e083991cee0a84074809d1d123c22243c5971d0201a46e580d901ae009400b8023081626dc27f89a10dce07040d883991cee154c47382a108da119c1548f10878701a41d1811102f2121c73b8087008e01b477d81292a46057c06a80c700be009400b8497088254d407485d326c6103423481f90b2e14c429b819f1e5e25d44e4809d03ba1b5c38a883d100e1edc16b82e30785121e03483a3022205e46e58129090e548a023c069074604440bc8dcb0252548c01f8047008a39dc7938eed090f121c9b586e68747057c088806b00d20e8c756810910aa3cb424b9535138207742868e8f1e32216c3b2885900d20e8c088806b1d5a042442a8f2d02be125c21d8f271382077428688690e7254d40368efb00be3e0c9b18eed03fa1bdc1e68f2b08fa39dc0748f330f893e0e29888808ecb01a41d1811100d63ab408488551e5a057c21d8f2710d21ce439787652a6a03540638025002e102c20684f30ba63bb4022934b026d216643487390e5e0e8c034815f10aa3cb421d8f27022201ac7568109010e0004a9e8e7708d22162747c06900d63ab40368efb05ae03bca9d49c18eca0e8c034886490d31d941d1806902be04440358ead02120fa4432c5971e5d216e02282771dd921562cf876580d20e8c76d43d1818e005c24194a91d021b9a1d1c15f088611141d1919f0b3e431a1d1c3a301d603940af8443087e1d948b291611f560f4485947658ce60e8c072815f0886031c03780172ad638fc7dd957f090e1b9c16293688e6b031c0128017081a02c442c85bf05461cd43b28224890f009400b84871fd50e8e088803900ee057c2228443074621548cf43a38e160e8c42a885b0222057c221806b20ca042439792c9007203540128021002e21a4205885909e63eec09b8fc9033e2192434c0d5004211a423e8fbb013a067c0d08865832a423a42dc11102be110c0359065021201b4891870b0e5e1c2401c805f004a005c8cc808d079a528c4e090fb22a64d8c2e984f30a06103409b819f1d1e123242ac59f10aa057c22190c290ab01ac2ca903702221c2439b815f021243141f4c1dd0a1a05821d1c15f087e01b488e8443230e1c243e7806f00d219b433994db22c212942f882db0cb5057e088806b00de0e8c831885b02f20fa401c859f232203b42f683a310b60444035806f20c605e408483e90b3e464407685972326077424c8855073a1cdc0af8347290601bc036911f00d2017c01182fd05ae201c045808722a23edc14382bd244d2156035806f20c601b488f805f06e645ec171834d10aa4a6242cc0c7004a005c057840b033e3fb21e8d0db018e005c9e783d087473e3c088885b07d2216401c806f00d6167c7e086dd04f60e8c0bc807520e6416c822886520d23fc44348f829fe301ac037806d02f2414401c805f010e0abc7d0812d0b2e526483a8763093252727d0c2af03fa0b5c25f87190ec64b7ca7f949890d3436c77c486580d601bc036905104f641140fe82d721b60354063954903f20d1c0cf82470ed24b2425f8ef91f0512fe157809a8747216c08883e910b201bc7c7859f1f821b7401c806b1fe203b403b87090e6e12fc1d1905b02124fcc8b595490b2e0d1c8b985ab83ba057a25fc06f0b3e3f0413d8859007201b40359051222a0424035806f00da4144076885100be01dc38487370b5644b416c81db100e12fc24a88791f4211f489b45ab80d601bc03690512a920d1c2cb815f03ba44ea1d1c0ed112e188401c82d71f221c2438587110e6e4a443b0878504f621941a386b30da220e441e880b0f6e552443483a307820c0a1d1d29105ae07f4124885100de01ac02f834d074617d42d585a529460894113810b055e04ac8168f83035e21721d1c30309360e8c403486980de01ac82290fd02124fca432c06f00d621a49e3824706fe4114007887110ca4fcc8ec4ff18222216c1f4806f1f1e167c7e086dd112e18841f3885900da44e48b8844f05ae03ac3e6883904f61b4488186b3278d3f0642c80d701aa01bc0368fc102f221447f885971fe6113489c9171238a0b5c07581dd26624a1a7f9c17900de01b402f913d238e45d48e482d701da3e440ee93bc9fe33f04037806d1fe244f48e39175235e0b5c07693349fe3)) (q (ReplayFast.packedGroup 6 0x11c0af80c700d2005c06c859f0b3637043b28ed90dce3a64034859f04090366088812902be011c084815901b201bc03583cf0b2e044c0dec6910d1a14ba089c06902be05640888047079e165c0de859d0252042406c850b0406044a0decf4702ab10ec7ac4113894607740de833901aa031c03486e70502044c0fc8ef905ae0e5c0aa8387010e039c9be40d9840601a429c86a70ac614242718333079e165c1e1843b1e8e143419b89bf087603640638069004a005c4d084671e8611b42a081551d92106e0d780ae8787165c06c80d500d200940108f591e8a14344df83371342119c7a9854108de3b3c0aa81af032d0cde77c92028667036403480250b3e165477387650a1a3b644df954b1d7a1504771846708f2081619b8e6c840701a436e8205097a167c199843d1dbd05661018025002e106c7f1804704061b74088815f02b211ec1e1862107ce140c22887cd107249ba281c11102be011c0ac820308f60f0c036873507a20a042988f830b2a3a442868469215242ec7ca80eb0e0511ee20d8047040605640af81110b3e09ec23d8fe502f2214401c810900da165c7c184170a1a44fc88394a30e123e44140917688f7011c101859f08361b74310815907ce057c0348025002e11443e688390b2e3d64286847b0a623f8a23dc6d71391106e23d850302b20f9c1018621022205e422887cd107201b4023859f00d23c0c36e815f0b2e3d64286841b0a6227144e485f30da1106e740815907ce080c310811102f211443e6883900da011c86d859f00d23c0c36e815f01aa031c01280170816106c37385f30da207e44dc839702622492281c04721b611ec2cf82030dba18840ac80d701aa031c011889711221abc3688833107a1e2c3db8e810dce07e477c887107320e5c43082a110da0f1415282af1f4d11ee02382030dba18840ac83e702be044401280170786225ca8988910a161abc368883310721f943e684511f0626dc39a887b08ee4fc4442841f89b213d21e1c10900d205e477283d1050239b476c8337a93601a40368ed705ae021c2ca914503ba128c28692dd068e0f0a101c159008e057c088806d00d2080c0bc8333083e0cdc23d8ed71dca17a42988595138a14348a2447b80da01a42cf8f030bd214c42cb89c50a1a3d6219bc179083e14dc28190db004a005c373847b081a16b4a8885d70d920cdc1c3447b82f2107c29b810900de01b423d84f98b6a186a23dc5df21b6035406386c92a9211ec0fc91f1070d11ee03680691dae3b9476e84770b2a076c1a68ee3280a451220fd0db004a005c207840b083e16b4a888e870db614e220fc06d00d20ccc20d85e91e06167c76b441b936a04c409788c2878755241a68edc866701a47ad859f1dd1080e1018537008e080c36d815f004a005c20795110a6a544a101c85102b20f9c088810902be009400b88970666103c205853907861b5441c88310f9a226c20f95111122106420d862708a200e410181dd03b62112101c50b00da017c0b087390e82200c37b847b0b3e11dc2ca90ab21ca4384101853d0af511ee037806d00d6450487182030b2e1354297441f912e009400b8333081e0f0c86d8e810daa20cc3c586950bae107c37343338666225a20fc21b008e0cdc43643c38d561abca88889086670ccc0af806f00da14c47c184012a261434287888b0c3218a432b86d11062478c375889a8667057c037806d004a005c20589b70a6e3e0ca8988970a1a143c30c8657113606c638386ea82b305640af84410886436c023811100d23a0419981b11df23a120d8d0db04f61b7424b80d5018e01b403486e7050207e477c8399072e06c47388e6f1cea0e1c7758e6b008a07f407782d7068e214c20f43339d02110c86d80c700d2005c7368333016247cc057433380d2110c736847d1dc60f34234952f092e0cca1a5c769048d0cce03482811db203bc26283510fb905660af8443097a04440238069012e00fc0748333069614c41e1952f1dc611b4905806900da3b5c02f8025002e103443c85d31daa056427c43c3804a005c2cb83c3081a18e4220844300d23d5ca93846d0a1a26821e1c09710b10dee38b833a869704440af8047066603a401f80870882125c22190db02120364036806900be0094298853706f654bc78385972a4e077428689c906963d7c43284670a76190c2bd8f170f760b74061437b8222057c02383330a6e13fc28180e9007e110c86d810901aa031c036806900be0dec13d8597078611a48f68865050214340fc8f231e0a3bd41cc82af02b221821e1c02501b2436c06a80c708ce154c8c786e686f704440af8047066614dc01280d90a06110c034801706f6103423385d31daa057c221806900da3b5c0fe80e9022200fc04b80870882125c25e804702521684140856f0a9e3b64a9f81c71d7a0b5c46588d12536107c1d2884486f7110c034806d1dae0ccc28180e9007e025c25e805f08d216841408ed904f63b540ac9553078505660fe82d7067649fc38c815906f50cce074803f012e110c25e90db0212009400b840f0816216c42e86dd0b9e14e4285886508f604a48f685a10a2e147c2c186a12a960ccc0e388a10785219623480d5018e01a42cb91ed03f2067c0d891f1013a0e1c38c83470e7653dc0b281dd1da1217686d8443004a005c205846901d2021c220849701ae) (q (ReplayFast.packedGroup 6 0x48d42a351418fce107a89fc6b51a9d418e0989062a27b04c4198513b87de488a89bc839101617da883c2530c35441600e80310815440e31c823b0bb921d60238874a20310c430c50ff8d5a1acc3578ca2a1fb07940e550478d5a530a317c6c904b216b4317861689ab13543449046a1cb547437650e18ae6555a86fc4b90861411e92d85089f93136c7e450438c6a1b7a778d043208e112421d8ef0a08f411c2869102a08743fc28690429fc73f8c19850db80a602b286bd1bf238a10fc7ac50d58cae19da804c4012011434e0968edea1a3014c07a80ac814f15a405384030921203e40785f49dc716cc11685d69b031ab43578d808d071a0c77150cf80a61242866c55d09c6017402c85088e031c0436950cb8cae0bf433d50bb85fa0f1285cc56d24e142de09884f6a16b017420750b1862620ac93250af82623be2855c0f3015942a60978a34a14f52f427e50a5883a189c36a8839101617d2851c3130d7a1bf284fcc3d0c4a310284ec5dd0bae1014928509b9a2e42463288b7aa11b4c5c33e507d8c7219f283dc6c906f13b9e26b8ee7248127de09889f6a0ef087c7f6cfed23b941d618780e0a0c752f4930505d899a168282dc15d20a71fac3a4817aa0a3133433a5045861e4d3a820c6c50c7a40fe1c186dea07b195c33d40b380aa02ca81dc21f20730c4c196503787c653ca81ac6df2067099c33b5031896a0382816c40b0bb540a617e82c8a037188ca74500f82663be63408ef89dbf0e9476f43e587ca0f5c804c6390ba93a462d68e90a00b12a425a867a89f7495c27d4ed78c623b5a7f9c30b0cf93fc69a4884e9fdb0c4c97a4feb85f619ea7f2c6c70c3d3af675e86d49fc7499c36b4fc98ae61512429c0950066051c42941418ad2100c0a04fc1822e051a7d6c39f28f93e9e023899c9f43011c4cc4f99808e25b27cac3a528f93e4e0f583b89f2306041c94f8f805e007c0a64f838d5a3e0a7c2d3150da93e0e09893009f030c2c1684f5f8d720e943764f33899a3b52791d24327253c5e1d092ff24664e4a789d2f924ce4bfa783c31326e64902782d2450dd93be636a8eed90661e2c775c7e513813b9ea5d84f69dc74bd436b4edf8f1a490276ec8330dad3b6631d8e749daf1b0430a4a05826604c45024ed5861619ea75ec61d10653ade27686a089eb1364a0c923709e93ab6099813113e93aae8f188688e4303bc3904ea7878a4c0c3694e8f89ae3a3a752c39324864bc2751c3a119d93a661f992229d2318bc2eb4e8f8d6249d2746d01b23b93a267fe90090dd24012743c1e101c13a16356941c9d030e8496d4903808e240a73ac2350bb939c611a85d69cdf563c27e498d808e2632736c6390bad0c2618482d093934c2437649c58c7217724e0d25709ed26fe076950493730b6498249b583ae4a324d7c1d725c52686076950e92eb3eb47cc492580ca52721adc0ed06b523c60ee940491cf0b7c84848e3894a4fda468c1db2799232e07e88408a1f12f4287433383c20cca461c10b1f910cee020833a91431114471489b83b253e244bc55f29bd224635394e6911703a49c8488585da5242440c4d7245d152e26d854a90f703a49db429585be0a52414c1df105120960338824904700dc41143d1892a0f4243cc56d2aa121c60f1817090db0be4a394869874a493a432c0f729512066072881890c3194ca60485d85e247ba42dd15922ae10fc78948598c6610ca429c3d70a1121463b2895c8f3717c42f947658112022c1c9473589760bd40704717896e1474a07470781e64da2381c69d0c351bfe34f83788be7501c37f453d840253c228fc6bb0d621adc6dc45178d961b2421a450f88863efa281c1fd05c6091a025c0f1009512fe0269204890f138c2a9415183da054223dc5b900651146356879b0dd50fe61ea91f687a30f2c2358454879f17fca8043c38092111c2e483f8867316ec22f8646866706cc2ad81968407159c8f9415f8072519a0acc20704b9044e02b80ac8223014404140d9803e10c202fc5f12a0d011e06c804702be04440898159088a10fc01c85950b3e017c05b806b01aa01b401090392066410481f83d10dba0a0413d81d91f0240d48189029032a067c7d0405f888a10fc01c85950b3e01ac036805f207240cc820903f07a20a042518f81206a021c07282d70e46201c96487610e1201dc13d903103fa0abc25f812d04450566089859f00d601a406c8ea2822701ac06c806902b2057c08990db1d02035406386e704060e640fc8ea2840703640ac815f0226436c740806b00d23adc22080472a621b7408882811d5601b4753827b1d4a07f4373804501de009400b83331cd20abc47888610406239c4db853108d2103c19d85bf066f1c643b182248667031c0358069002e02b40e08ea284071ac4368883b0e8e05f20acc15f01b2044c0358047022200e4221844520f240f436e806b21b609ec823828120ba03ac035806d20a6035406381f91df2067c7d08f84822701ac4d7843f088641ba06cc15f00de056406c843f0886044cabe85972ae6077410141138b3e044a102c5690a11044e08880d902f221440af8445087e056402385950225080e08880d902f2057c222843f0212128c28683e911023e0c3a0853510f6200c44b84870af5044e036805f21a2428c86981dd094614341409589216903660ac81110212) (ReplayFast.packedGroup 6 0xf9c12254c98c4253245cf93c317360e1436f86c1173a18945c353c3870a08e49e185d6a9935324ad08b9ca9931884a648b9b0c522e1aad1c5b50d410e061c086deab43189c5c3559f82862742acec4b308cd566e2da8616ab3315dc061559785264e4a802d0050cca191aacac6392841203e407884aab271884a10558f80ba52f2ac5c5f10bca4652918c6b92462493a94fc1e10122040494f558983c20652ac3c0ef09854c960309324ab0b18148fd478781de0c0426187e10f0d543e0c4950f00f1560e24e83cd0841085e15082170c8d4e160ee9384aaff16bc3245579aaf21eca243c55d090d55f6075807aaaa70e74aa9557b862a411aabcc79f2ae155de0999240aae70c4ca975571862a0e3aab5c4d70a2155960c092ecaac710fc8e0556180da01ac34e955f8d2a0de2aaec3150df95196a32807a89f31b0427c555986360e7c1aa555380de01b403586c92a0e1a741be55518ede176a4d0c4971341239e0eb88e68677039c19d54ff8ab653fa970c56125c1552e08a8870a7b7075c9ed457580c615d294cc0632531466e24a919aaa93112401e8078aa8b0c2c1188290a2d7498418a916aa6930e649a448ed872a23b2a9fc13325f154f61ca86e6aa77016c205526d82024ba2916d26d245a4be2a9ad4270da554c618a952f825a530a7f5c2ed1fd554b626c812f247713dc91d926caa570bbca46518fa31e5252a64c5ad2991162635285892a4f0e5c9db53cf873202ac11a8f808b130f9431c84cd0cfa19d417e8657276a4f3c2008588a79f3e647d08047133a252435683a121c9162631c83e50d4a14e4266867d061e423433a87e90ada4f3c2c484b529ca4f8c90553cfa84a4f3c0705523811e0254247552182d60de2a8ec37704c20df2a33d11528cd544e34b8699024d51663a7873b29ed0f9631c83e51f4f08d4a1049b981ce26e22c6c5610b191bc61d08bdc87cb18e49da951109fe54442038fa70c7219f4a2c84d3099619dc2b58ee30b5e501c33385d707ca544c10d86f0880f101c88155158d3a1a541bb50ef84a208627d3c307061e54442b586390b5e17542eb8407295a086c11690ef264e138c23195130de3240c7cc80471f4e1bc44a45513914a15aca5e80e10a0e4b840c881e7038d544631c902caa1f1d34385460f8c1e1a82a86c017004a102a98ac6c70a7128de1d08a36a05b16bca2a902c83e707cc1dc458da62a155c2c681ed01c1541e364861aa27b1e2c89e549980b6053294dd4991a6d451636591448a3f147c94d4f0587423c1497855058cce539c33d54ff8b0621328e8d1d11db553e620e8da6a977107c5bf54a3854a0efa8a4c6630c91451e15293928de30e849828e8125e20a4c0c087890c92154c8f186570ade1bc2877d32729460f9410494ba9d6f1b1c75b50ed90ba41ba816d32720593e8e8a38fa321d93e964ba91491f4a0abc87754bd812a52f25a7c3a507422d3aa79c3a1071d52fe88a94bea9e30e7c5ec506f8c3241bc90a52e183224b82a5fc4e9297d44068379100a9d304a47f154e785d20bbc32454df85d20a82a6dc1e902e143e68af8fb3055e43e2445c043111553060f4811d02dd52f61eb8032a05b50e42d79407003a00c481654bb81be0a82a54c10902c1528e2d786490c9a19941f2c3e508cd0f8e1f18466a9430de41ba81ef02e14b8e2d792e28f1b1e34196525181924942a2cc4cd28b152760b68378a93712dc219549999ea0e7c652549587420f02993c5af287219341049406a2e30c7ca5f516fa64e0dca790cf2122de10fc8b85491aafe3b6a0c7c18f0aa51c16356870524a94d7e36491150d414c269af9308a9070e8462454799a360e8466c547386f20484350546b819603241dc54678d963adaa0ec5d70d3a0cfaa03c64d0cce0a82a02c13900654fde1908323006544561929114a79f162c2d052e3a5c6192288ac3270065412e88a850d2095455e3569156a79b1bac37886b519e20e8469941b18d5a06c29e3c0652b114c2665a83ad18d10e461d086ef26120e429dec4db0ae6497a9dbc5670dcd4e462b78450a6fb336c9788c26a6e702aca6749c9874227241c84c4f87420e94627536d87420e329b4c39f14ad4d9e36686a0a6c732ac1d68c5ea6bf0e941d08c56a69f323c66d91d71a394d2e0b6944ca693159ca30411b8232046c3505335864e0dd298bc1e507714c562b08550a60b4bc41d08f22a6030e945e652e38b5e4b8c73852fba1ea4bfa971c399046a19bc16449af840226ba970c4f10aa54b162c5816d0a5d4a6e3578da4a51b2f241d68bdaa0df1b1c30b506da0de3ac4221906ca50f33ec62d815d14b149fe02388dea4eb0f5421a5229851e520414450b18ae648a22e1c5c3216149c61d283bea453136c914526f8d6e490c3755267aa361bb2932c3a524b73fc47af52578fa21f72928c0cd0b212e663278b98982b193c60a51078c9e2e8223dc6c70d4216dc23d45b98b72441a926c3fd0a11490e97d8512a46f08ac11b80328eeb13ac3ba522fa60e1302858c6b32161151e2a38788a40b4cbc19751f18d6e136c2b9924d0ddd47be1898131065d479e2d2882aa3b30fcc6b551cba48a40e28e4c6b70d722f428e2c3f3083d464e1e0918f934e0cba8bbc78b0e8545d600e802d029945ce037936ca2d704c4a5e515b8262429a8abd1e70da9451627586a08a8f))))) (q (q (q (ReplayFast.packedGroup 6 0x1a64381461b8032031404145e7854a3db22f0cf670b923dca2a1c55b0aad0e2e4cd89e68083186c020838b2082279a1c5c61b134a179c2f185e10faa41044f6896701a2033c04a802b0032024c04883b913060e847858f391d8e524c1c588490b0220ac34d854313a6229495889bb082226ac1fa8f348fab41044ef461b8082269430d85e90faa0254049864a8fab27ac49f86b90cae25fcb0e89628c370344014825d019e024c0488ef71d7e0ef477e8389128e24c41d2896a8b030254049864c8083034406780410b021b241de45818b6a188430d804101a2033c12c83bc8447142c0b840998a0e103a020c9a500ce025404780850056006404980910082088ca578e7912ea40bc2c08ea11cd23aa475c8eb50a82128c1e6809908aa11a4237840d1d61026616f854107121f5c3ea87d90ef64a54395889b03160264007829492eb088ca578e790f8622944ba8e6b01260254788808f1ce600ac00c840f0b2a262c7864e6b8f86229404a808f0056006404883891cd63b3420785951d92262e24588a1131525d63e188a5005600642078595114225323e1c0d3019e14d42c845818c42088c4ba94af1cf2177c0478027012602442c08e831da23c541c482df1cf61f0c960874d287651c477a819f0342484c74e4e7b812a3d541e6849d00560064211843d1cfa3d1a2c0c1db0bbe0254015801901260244251850d0b023b34788838905be39ec21483c91e8639f629b840e9cf702540498f11011e39fc2518067010a1f0c95a92c1257250ec0738ef304e63c7a2c0c5df011e024441287c30e9a160473e8e6b0712043c44d4581904a1f1c3dd92170a1a128c0ed809301223b04087854129ee39ec1d685809cfb177c41292b50946076c033808501220b7c73e92b901ce03a47618ecf04ce19c430c4e798bbe02540488f391d8e39e47578e7d1e7939e604a8f39011e39e401580190a6e103c2ca88a11e6a122c4c5c46f131539f62868541294d25d636086210dbd088e3608621070639f2020c5df134a034c06880cf018a0254049862113da0104364896704b2541c4c1869d07420df479c8f0b1dfa1fd424e83cd21d6142c95940419d9627b42ef89a51282260c1d28387012a3ce41e6849d01263c2c0478e7912820caca5788991d5e057421487c30f921d8494090eb1dfa09841338eef12ea01040ff82229d9727b43108ecb0d9239f2765c94113060e947924e7d84b2186c34e83749cf7024c0488ec11d523c54412934d113526969d1802b00323b2c4d287e90819269604a808f1cfa3d2c7a0846f134a39ec24549a5934a18944c5562993be266e312899a8ef31de436f4ecb93ce034406780270052410412e893f1e0205bc7658eb2ac4f276c9e5848c865300c40178328ac4b0c2cb11c63329991dbe2b484010ede510ab10c5b3045e510ab0fc39504620b22b0ec3a124cf499ca4a412b863204ac197561b874255e4a4a56159bb25854730561985f6192251ec0f9290127c65108a3d026627c2b0bc6a30d4e14e2b0ac4431cad584e08481dd02c158460cf940aac1f2024aa186870b99583607680eb1c65058e0848162ac1707f412552d18d664b4481c56098b9a1a1c19656078c9e2a0a98fce351c2e378498f8e24ac0b0f04981901aa5674acc214560385ae0922b00c27b1b9557fe23e8410a1471694851540b81d2560c236940aabfb076ca54554981da5522afdc46d137d57e63599534abef1a943539350abeb0374256920eabe72c840988ad2abe3193c58b49fb945627ec0998a868deb03bc37a55ef8b6a1922833d12720ce0d348bf5029852640a29f0c6a707324f82af6c51d242957ae353837506f207bca39889102e10546a0881510aa14e2e00e938aa63b03ac98e5467a8ce00caa95c4bb2a5540fe362903eabd313a41f155e580c25792af3c317065d579603180671d65490e35b92430ddd578e1d6831b071945262da9148abc30abc073921cabbf15ac28453c186fe4f02aeec4cd27a5576e3319400abb3024c17a926cabaf45ec2f4911aabab34d465983ad18cd1e6e252879aaba7039403d55d1895610da97bd1d7073e4bdaae7c7990fe20d5c3448514a103546ca6e4f8da10206847c655cd93be23d410f89289faf3f5c7e8833780820abc19b833aab9700ac20655c9806e026aae3c10f02c157160878188ab8708541505027a04e143480e55c187b61032adfc215244d56f61718806ab7700dc03c55b9832a56ce00d95b2ab6f0c6c1c755b583e205d27c3c08b01123e1a37ac2db0de90bfe0ff82a505fd56ce017840cab6303ec33e55af806200bc194933aab5b447c1a6917aa9b70474a6d55ab809a0532ad4c17502e60324ad3c01b0105569625883dd087120162f295090ee2201431555a1a82e108ca8cc00d2993004c4234661894e1982a23d27d050d4ac62309410974304540b94b9b8262546255ac0eb256201ea1f2d2f116cd0916a648b45048a2e7c5c3862917360f9455a8ba10d5a2844a988b66a40b12542614b9780ba0902122d205172e0914a648b45070628445aa8b7906262e841d29193026214cc5ca5205848a53245a28537172a0e0c5088b5502621afc5d0831314222de40ae9205288d091612285371729091631086df0d862e5c3608b9d0d8a2d54355869529922d1426b8a11170e05740988625083a2e6c28a85d50fde) (ReplayFast.packedGroup 6 0x14dc2c994610a26195443b903f0ade1bac42487f114ea29b45398a3b09ae1694415831b148d21de6a686510c9e2e2c69c82c524051fc62b786eb10961fc44248877131e31bc8588d450b0e41d243bc7e509ae49bc0ae8c7324c219445e5839516a5144e33a86631a9635846a98a790d7640fc63c84d702ba22042898b0f0fde0e5c3f29261181d195635b913e870319443278b86805719d433e802b07ce218433186570ade14d429b8877070229d45368a7914de29c435d888e870319546a58d5b1ac2354c26c841f0d761f8c3f6851302ba31e43628381181e45ac663465585fa226432a86eb1092213c3f287b7083e0f1467e48999a92350c35d86eb109e1edc67c930b1975195635a8d491aae107c3f58d010caa330a447c6eb12c2107a430c67d111e218407d811090c31e0433a8665211a19f433189e910c2223c015948d113211142208ee4913b0e8462a48998f0219d4332908d0cfa198c4f48861111e00aca46889908863ba244cc7810cea1994846867d111e00aca4690e2911f19d433189e910c2223c4508895238210fc7ad4895888610ec7a4488f8cfa19d433189e910c209fc447919f0876462a447c43d0882461a430c8610f0219d4332908d0cfa223c7a88fbf0056225483a402b803200aca658e7c912b21840f390dc911f218433e827f2329218633e886101f6020c13f80512306111c8c848618f0219d4332908d0cfa0104a4688611dc121fe321848c90ef19f43c08587061e483a435d455081121863c086750cca423433e8041291a113486c4815803a00c420747818a6e011c3c084cd2a1a26249da864f13291e0629a80471322267435b86750cae25b4b0e89488cab1edc985447189b204bc27b42ada3ba48cc8eb40418fd20104047809329662182020d4cb055a0104049891f0c46452449142ad90fe21ac0968019004e0cac0cf814710ee1e047c4808f1fb23d941568471102a195438f881902fe3a2c3a1827904fe1e2caf38fd6902b3e240478f65055a010431185c7102a3f441308fd290ff010404994cb111d1e0604a808f01221e04842486ba99621fc1958877011e024443581c70ad6262c283952310c121ae049914910d5223e44791490c46225243fd4cb065621dc04780910032009c0a681c710fe0104049914911321ab477c8ebd0b8e26ca44cc04113d6188c4f148838ad21004a91487790ee033c06287e9299607e444187d510c222260478093274d1f5600c80290fa9220e06780c503f2532c43b80190052220c12083992971220e3f4808f01260b2c430c91110c2091243bc0cf018a07e4439c39710df1aa49db486b8082231c31188c090cf420443447d5861609023bcc095011e1232020c093229201021c5c30b0ced034691c85488083010401580190052009ca814041871601041bf831f11da4104a694041a7460e2c06880cf005209741d9804112ce251c4b1838512d621acaeb4041871601043bc898280834e8c068802904ba0e2ca578041019e0ecc3ea877912820e7c35e8867133626944f64867871608e4b1447798c421de23eac38b274618844f38779870a1de23e1c6990d3a18521c5c86700821f0c4948071011e024c310886f061652e43ea82cb0732277c1c588cf12ce034406786c904b21c0c14783b92a3a4ab4734889890df532c02087c329a223d2433c0410f86219c18594d290cf01043e1862110ce19f437289291282260c06880cf012a023c0138019012602444b383b3073e21bc16583990436233c96d818313a622942aa89bb029e16640998fda90df0e7c04a8019012623d49c0893e90cf01043e18983128203440678019005252e447a896707660e7c49f94cb04811f5e0bc8ffc8f8721bc0678027208205bc43380d1018a006404883b30f86051c0fc87d710e621ac815907f02f2217a439c019004e051c496896b113a39a446a47d781223f323e1c0d1019e41041d9886f004e05bc433808f0032024443b81c70252053445287c30a661f5c4b58943139a22741cf815d205521be013904110ce023c00c809110de21dc0e3812912660532437c8731202033c0628027003202440a381f9115e04b47e6486b87420e9449848678c420344067808f004e006404888ab10ee071c094814d207e0ecc45287c30a6624cc3eb8943125a22744e6896b06360e7c97c86bf02ba52c23ebc867019e009c0b7886f126225544ac83a50fad219e067802702de23ec433888910d6220c97c85731d561e2247dc915120e23ea48ac3a1120e246c3eb8914926724044398933128e261c18a92f9265e1ae41d683570a6605744bb4907862a463a43bc02b003214d429b859f29ae102c4d58877129a241c4c7916b132526ae31084451f7d22ae06780c503f222ac29b887e915700640138147012a023c04888ab12ea1e04068808f00523d947ec80e5006e0e0ca0485df0bd209747e948ab8032009c0a388ab01a2033c73983b3135539ce04983831cd63fd41c48ffc935726ac0498fd49cd7034406783b89cd3033c06280930122067c09681f91f9a3f544d5c3891fb526962f2961c9337018404a808f010a024c048910b21123e7c897904f225a43a40ff80e5006e043c22283cd28c9262e1cc93c892ff458c7db4975a1063f7a020d4cb008124fe04780931f491f5e0ae857320d51f560478093296d010630d80408e07)) (q (ReplayFast.packedGroup 6 0x1847b281e303c2079c0f28f611ec63dec7b88b1f1ede3da41408f11102d3e262b18508902f0b9c374808903a603743958827102e142c286865f27ce3dd27a5cf891ed20b942f28f4b1ec23d940f381e51ef63dc4374834d049a1dc440b865e9f132c7c7aacf611e97078c7b247cf894a129c2508f750f9e3dea79cc50d084d2c7e77a8b1e9e3f092c7334b1f84963c7c0448b1f1ec53c7e7338f7105ce074c7b78f6504ce09bc13081e71eda3df47b38f7b01d600ec25386e929ea4c9440084450896113432f8f751ee63de42ef91fc9e2303ac7b64f0b9dee3db277ec9ef1ef93bde1338f6e9deb07947b24ecba81e3dca761c06f00820384a3482d305ee0bb47b58f691eda080476182490ee2205c9cc4ec7892612ac7bc844d01da131a637c0ed264923ee25c8438900b03fc9ad4761892a0f2c22b45e784d209c47b6862b1ef91786034824b84da3dba034c9e31efa03e47b48805259a01a47ba8ecb240e52047b5801f006a3d9c2f082010bcd01a62cb8f7b259a3dcc4028f6913c63df402080f900d217a421e83c90946108c3e492b525021f7c8758f6b05ea092c7b081e326b649b425a8f791eee31bc7b680ef11f5092e7b489e31efa17a49668f73087a0f242cb8f7b0946108c3e4928121d63dac3e39217100a092c1a68f6f1ee209e413f81e51ece3b1c7b6424b8496003c9c245e7aa02177c87587690ec23dbc112827f0bcd20169668f7f1ee6278c7be8f69147a20142238ef38b3e3de2402cf670bc22012777c2811edd3b462258ecd88660f547b94ecb897203e4034809329c20bd47b880e126b60b8c0f08f611ec60d34765873f2502405c40e4ecba9ee142c903801f21bd3b1e17a809301f201a4aec8f791a4a0382761c0410bd217947ba936f1efd3b067bf849b01de177c16980df0a163b047b0806303b6093c7b482f11ed652ac400865f0dd23ae2127c1db00c60d3449092b925ba4b7c007824e9243002400589209d8310b49524ebf849e1cf4a7b4eb98a3a3dea75acf6106da3dc2758c2d5169d3abe942807a9d5703fc7b24ea982de3d826a4c50b0a1a3522751c1dd03b23d847b193fb1ec918063e0836123d647547ba85df0c02109c2228f7c9d43150c2c84e9d9ede09847b3481d903a3d9a745c4431d0716547bc4e7f81160b7c95c4e7d817202fc24b84950932126c7ba8f771ef63dfc04a95a52a561dfc7b64e7ba676517a1b2cf6f06ca3d8273cc1f102e139ce22089e31ef934960fe82d701de12ec25a8f7b1eee3d94046849700ce2e1c69287c9256a4a0495c824703ba07641a38f6127f63d8a692c3cd1a4a108c2f48f7c9cd32e1c7b680ef007601ec38987e109262e7a713c0f928f6399c5c38d57807633ca6a4c1771ec134e61418f6c9a4b0f3424e9583084634947bf85f104e23da2692c50b1a4a35147b081e31a7135162868d438b2e3dea69cc0f902e2536c0ba87f500363d8c1a382ef05f60bd417c91f91eda3dc47b58f691ef203bc10092829a4b142c06e84bb1ef614347b081710036481a679c0ed00f531be13f8f6e973f03bc2634b87888610ec73392cd1ee52d3e1528300968f0d947b74b1f83c23d921b0c3611edd2ade90a8f7494eb019439588470fb2004c22d4a6f81164afa500ca37140128e6009805e946f03bc17284430f3528463368f7c940f0b5c0328847255207ec10082a3244e3daa500ce67103b09e47b748118002002c9e8477f8bbe079c25b806f0c2217fc7b48f7d05ae0104334935301c23de407c8e67089a1dfc3e7d5ed1eed1dfe0468495267d18ae16d85e3092e207416d80ef0efe0c042f1844110221944315477f85b61f3c3bf48e39eda0b6c07784430f363da447189f984c23dba471cf6d13f23df422182db01de3d9c01d807b0e121f3e3e788e293f30b6c07784430f363da44f7c26f1edd27b60e98f65039204740ba8f6303b227ae2908f7a93cf017c7ba49e3850a3dba4efd4412ae1274e187867d01fa0a42498c6110972276c4988432939b2a045898d731aca54b466649bb8c9e306a4d9c651220d26963278a109327264c499499b8616587a4c9c6511169263e7518d2e930725ac4c18651130d262eaea8cf3073e328a4c3cca11a620e7c67749838ca225de4bb8c65075a32c24bbc3a50742314a44ed5d5074a22724b6c5230a321a824b5c96716a22d8c1d68b8492cf2d3c5b0839f16e9258e07792d292c322ac9b48a6892b3056414848ab9156290a4aad309253525368ee8ca0928f346c581813317f9250e3278b9e92832264548493f8a5a1a82499c933127e2adc0988aaa927f04b40978b469267284c4f78133140d063e2b0818e92630f84326492d8ada1222494d47f2025248e491901f08de3de2491c47308d63dda48fc0ed26f223ea48dc0ef2659245629281791be9240602b86a50d4e24020a7c05b029d24061eb95fe91f711ac90248f591ea17942f48e5891eb389c2f18e1e91db015cafb48d587ae103a467c6c1118f198cacd48c180221082457ca01163e04c456848ab946e28e244cca0521522b5210bc2170c9500ae2ca802a8ff313643fc8544911f19441f994ba91031ad4b0e487793fe193c4fc4861874a520a3f8cc8f19b60e7c68e478199c632541cf8d248a23136c2884593a9ce144e33386768057218433a86630cca195c33e908d0ade1e0401593b50a6a) (q (ReplayFast.packedGroup 6 0x3dc422c8f6f06c627b222cc49304963da4032811d1ec602247cf801b25fa4ae43959281256a1f642938f7f08b212c42548f751ef217c451c80cd1036020c7334459823a3d8c0448f9f0926092c7b480650e561f642938f771efe124c0448f9f00ca1cac3ec92fd100250e422c85411ef612dc7ba85f10cb51166249802f0036116c22c83cb08d210347b94527892612e425d84b51eea3dec2958f768173092c7b48065023a3d8c0448f9f03ae02e42408527092612e425d84b50e563dd47bd8f770fb214ae2a0882c8a4f02e4240811d1ec6075c1258f690112048408f8f9f00d2377429385df0c0e3dd42968f6b0a56190c7bd8f770946150453a452d9f3e08049ef452b8c82190c35085430a55149e013802100d2038405c8481023a3d8c1258f690242047c01786610a4e24fc7bb4527805e02e429386131eea120408e8f6301123e7c0eb824b1ed2019408f8121004e008403480e10cc21cac3ec83cd00ca01a46ee845b0a7614ac350864111c514ae29585908a4f02e4240811d1ec602247cf81d704963da4032802f023e0484013802100d20384330872b0fb2149c94a81071bba3dec4d78f770a82226c1c48f6b0c821a8422d83cd1eea14b447d49af9ec624fe032864311c726bc7b546619bba19847bd84a3093e3dd47bb881f91f618fc49f46618c263dd424b902e8c2714a447d45278172120408e8f6303ae092c7b480650112048408f8f9f005e377406185271ef6184c24b84951eea3ddc29486072b49184e05c811d1ec6075c0448f9f04963da403284810186009c01080690926182e81780e08a4f37742518f750c0e5402240c021004e01a40718fa501c212bc7bc40b9823a3d8c0eb824b1ed23e7c010802700d23dfc24080e31f4a03847bc84ab095a3dd47bd85f10dd202e440f866081733e947bc84ad1ef612a47bb854101721eec2be44819efe04747b181d704963da403280891f3e17f429392b9256a120428585251eea17c4a648428890304747b180891f3e075c1258f6900ca149c97e8801005e12047bd860b0be210d47ba460b8dd23e7c33044818a4e00bc9df8f752b6a092c7b485f1023a3d8c0448f9f03ae1202293c11f023a129c25284a11ef63dd47bb85272b4917f603485fd0d8e1b240ba45fd8242047c6ee95a284972d1c12545e7894a179c73388e3088609ac95b85e31ef9092e090811f005a377412e824b1eea108e30586130d41092e6ee8121023e00b412e86091efe177c08e8f631f3e407c1258e670bfa12947d280eb1ef23db425484ad04d63ddc7bd8f7d079a150422294a5084517f612585fd1ccd407e6ee8121023e00b412e86091efe0084013806901c2407c73385e701fa3de280fc027004201a407080e30242047c016825d023a3d8c7cf85fd9bba18247bf84a50bbe022403481750d8e1a842fe8f7d088a27b495b4f9f85a640ac7bf802d203e3e7c331825ca09f165c7b2502fa8f63d927cfd01f1dee3db416c8f9ea057407c16d8f0a9ce7059490c95828c1f110c7398e668c131824307501f9ed20b8c7b882d31feb4c5c7b24f5583be27b41b18f709e234c8c5cf4ec78bca0b9412487710fc23b1a011c02d00d23aa42ef802304a63da2011cf110052008c0348f55011602347b58f7705d212c47edceab01c13d56172849b1f4a07ec4234f118052008c0ee81db1ef63d947b884b711093afe172850d0be23afa69cc5df0c22206c7ba4b1f89360b9c95c481785de4ba2393c08b0e4d0d7e25b938e80d301a458f8f7a80d3205c733806906be3de47d28f551eea3c447b481d301ba032424c948101063d9c00f805108663dcc2ef84471fb6553c69c481780d20d7c7bc8f551eea0374224844d1ee63df48fd85ff102e3dfa034c35f1ef201a424a8f7709323dec7aa95ed1ee93f6e1af8f791f4a3d547ba8f111ed20374046808901763ddc7b183dd03d207ac7b08f71049e142c218406980d23d9230bc7e1098101a61af8f791f4a185c7888f6903a601a40f081e51cce3d8c7b8808905c64cfa7d2c0ed1f49185e2ef86171cce3d547ba80dd019210cc7eac01f0105185e2ef8f551eea074c06e86170866276c1ea8f771ee602347ea46179e22185c7b44fcd811602347e68f6a9fab00f49924f559faa3d527ebc43b27413f567b2835f1ef2125c7888f6900d207840f381e51cce3d8c7bd8f7101da1434413435f86be3e927e8c5e11ec93bd64f18e6686bf0d7c7be88170cda3dfa1afc35f01d63db440b86711efd0d7e7e88f111ed2074c1af8f750bd21114ad0861785c63bd47b8435f9e223da458f8f7b1fa2074c6ee86171eee023440b8f7f1dea3dc449292df1faa3d8429290df005e0d7c7b74fd585c60d3442182470bbe003c99b94869fa70ad47b5461787ba3c447b4862101ba276c90d85df1fa63dcc01e844b00f61c2494890eb1ed616d432186169fa748544ed84770a6216d44354fd18f9e3dfc58f8f7b0946127c7ba8f770cc6276a7e6c6431eed3c460e98f650bc207840f381e51cce3d8c7bd8f71102e02247bf8f6f04de099c1308f7d1eda3d9c07582d900763c447bc8fcd264a128c24f8f751eee18444ed4fcd889611147b98f750c2247f2788c44d1e213efe0758fa59eca1784733430385b60c0a7cfc3611ee13d2e22680ed1e2312649924d399a723df258fc1e71ec9205e3e78f4b1efa) (ReplayFast.packedGroup 6 0x48342ca8597020a278c33e453d8c0a3efc1818f6901723d8412b8f750c1614f4413460b84ae3dd4010802700d213b2302cfbf00be3dfc1818f6901723d8412b8f7505f63dc41a6860505e7128c24b8e831ef5017e1818f6901723d840ea82571eea3e7c2f884a500be182c7b68fbf0c820d341798f708c17017c12b8f7506063da405c8f6105d20bb47b58f7104020d3475f86411ef63e94741405f84ae3dd41818f690be202e47b080690c16017c256845b869a0ecc7b8405f84ae3dd425283031ed217c405c8f6103aa02240318f9f25fa1cac94087cb0c82197c7b6845b00be399c00980050852057493d465f81723d841818f691ede095c7ba84a503aa3e7c044806325fa4a042f882732a123d9a320c2571eea129405c8f6103aa3e7c04483031ed217c4421460b84ae3dd425283031ed217c405c8f6103aa02247cf8347108612b612b8f7501723d840838021004e01a40718fa501c23de425684a91ef623c47bb430384ae3dd405c8f61020e0084013802d00d20c0c30580e31f4a3efc7bc8f6d05d64cf440b935504ba12a47bf8f7b068e09ac7bb8f7d0bc623c2305c60b01723d840ea808904ae3dd47cf86411efe3dbc137826d1efa399c2f193208c83022405c8f6103aa3e7c03183030c16030c90b82571eea041c01682f904ba0d1c9c2835e8c17095c7ba8021004e01a425284971efe3de417c926d1ec90c0e1818efc8c0b095c7ba80b91ec202240ea81071f3e4b7429ec50d06bf413c7bd43038302095c7ba80b90042009c034862106060be41af84ed8926125c305435f8172095c0c0862106060be424085df01723d840ea808904ae3dd47cf8f6f04da4c847334303aa261f0c30a869b024d095e05c8f6100c63e7c6ee84ed0a7a177c302835f1ed218447bf84231ec602240ea866125fa1e1440082571ee23bdc7b68303074a197a12bc53d06be3da412b864109d9198629e835f1ed2095c010802700d2038c7d280e109563de2211c123024a108a1afc0b91ec200bc33081dd06be3dea330c0b91ec213b41a68f711f3e14f42ef860505e619061a3861380d20eca179c2ed05e63db47b58fbf14dd1816276834701723d8401680690f9e3dfc4368f690bfb0d349b28f708a7b00bc29e84328a873e7c8ea8f6b01164c9229ec4ed068e02e47b0802d01be09747b4852d869a0ed47b844ed81723d847cf8107005e13b424984b7096212ac7bd8f771ef207740468fa525ba142c21a84ed096e3dec05c8f61092607742558f791f4a3e7c2588f77011a018c39587e125fa4a04066801b0bbe020c733852d1efa18141268f688a5b113426344ed9f8e00bc2188eb91f4a00bc21985df086213b428580b91ec23e7c0838ddd03ba126496e808912423d8c7b48123084514aeac28f7c887310e403d4459aafa10e6002824686d3204442142ff8e7a14f2125cef71ed106161a6824681733e7c083802f1bba047408f81211ec6022405c824b030a3dfc17782fb05ea0be47b68f711ed63da47df838900ca17f417f8f750c263dec40f8f771136127c94742ff817206147bf82f91ed20da417a8f6b04023e7c1778f6d049217a47be82fb1ee24d1c7b78347023a3d8c1c48fbf04f63d9c16582a512ce0bfa1b4c0b9030a3dfc17c8f69023a3d8c17d8f7105ea3dac1c482011f3e0da20c2c0b9030a3db417482eb1ed63da421c876908b2177c875445988721da405c81851eda0bac7b482e91ed608044f380b901be1eaa21cc11d1ec602e40c28f6d05da3dc41748f6b07120bac7b482011f3e4f520c2c4591eea06147b480b901be00bc12b8525087111660c28f691fa2399c030811d1ec602e417b8f7105e23dac7df80cb020e01a425289b5033e07e47b241859f7e06147bd84a708b1116e7df85f12a9e207222cc24b00ca04747b180891f3e4ae495a92fd250201a422c8f750be2017c4218013068e10a4285817488b302e406f806927c90ef601e8ecc830b00bc0c2849b094a3de42958f74830b3efc125811d1ec602247cf80b901be00bc03481851eea17c442183472705092e05c80df019604747b18121023e00bc0108027017e07640eb8f7b1eca3dc490685e1110a0bdc7bf8e671eda3da41258f75146e3bca125c0691bba3b0c2948f7d0bf610e205cc11d1ec600bc22c845b1eea02e40ec8f7b030b14a421840b9804e0084034845901c23d94a3d81851efe20147b6849b01c602e47b8824b1ed204747b18089077a281a295c52923ed0ef622d8f75077a3ddc2ef85252b49116e0c28f7f004e0084034845901c2092c7b48f9f1eca038c2f0947b170e1e6c73343bd80d202e47b8845b02d60ef222dc45b1eea06147bf84a108a6009c010806908b2038407180b91ee2092c7b4811d1ec604847cf802f0872177c2968ea11ef5116e0c28f7f04963da42f88542830b009c010806908b2038407180b91ee2092c7b48065023a3d8c0448121023e3e7c0178ddd10363ddc416852b0cc21a8432083bd1ed60d1c0b58201268e1da496f92c10fa24ae414c818508b514ae03480b90a563dc2416cddd00d2047c09080b91ee2206c7bb85df0c0e150c7ba481b8c7e14ac3504543804e0084034845901c2038c1258f691f3e12747b285e128f62e1c2f98e668a5b02240ec93311085116e2da845b11f60f347ba452b86e20ef222cc4590a4f3e947e344598172)))) (q (q (ReplayFast.packedGroup 6 0x3f447338fbf00d228dc05c8443092e3dfc0d98f6b01260bd4070806b1ec2065c42b807f80c2201c95c93250e4a1c2496f800500fe0574123419783b6065c7b841b380063da47e88e67004628dc7bf84150172017c1298f7105f6095c0cb8f61277202447b181d905fd065e17d805f00d237740ea81dd1ec63dec7b2809101c23ebc37381b30a9a065a12bc0031ed2080404584971fa2399c221802305ae3efc030805f00d2201c95c87250e124b7c285807f048e057412b425380063da4100808b092e3f44733844300460b5c7df806100be01a412992b90e4a4b7c2858247069a095e0b88f6084a7125c7e88e670886008c0018f6905ae017c03481db1ec2094c123877125221c24abe800702e2142c9ec425383b63d841a389ec849700ec03d87110f0a3ac2001c00305e23dac0118fbf13f24cb47b3400380063f1a0bbc2571edd000e036802305fa3f44733806913de3df4020844d01c205dc2948f750c563dfc2a184bb096a09747bd8f77068e13b41b2850d1ce6560c00187cb0e2608320bbcfd11cce3df40118fbf00be01a412d8f750c2212dc258842f1efe3dec7bb825904a605dc12584ae84b7008c315866b1efd095e7aa824b83ba3d82081c03d0205008e0118f6c841b110c679402380460dba081c449123d008e1258023008201a42f285e91efe3dd417791728047008c035806d1ec23da4081820d0a5a24f2106c0231fa2399c0378f75088a01b47b48527068e08347b382731edd040e7e88e67004601bc7ba844500da3da403585270c421c0c08183470d920de41398f67041b582c01d8eae8207008c08180d70c25040e7e88e6700da3da40378f750a4e3dc417182f30959008e0818f7f008218847e88e6700d20ef40118f690c320b942f0934301c23dac29382ed011643ac7b8876d25be1eec10682571ec2076c1a687cf06d108367e88e6708963dcc38b87cf124a3dea011c3bd02063dfc0208069267a008c7ba825f1ece149c2f3402389260bac020805f00d220842158f790bfa00d4106825b004517f67e88e6705d6010403488211ef211347d28cf30e261f8426343bd877a092a2f3cfd11cce111401d849300be01a4a04807b1eee1c2425987c11ef6109c79c83651a910ef60818f7f1fa2399c03482e50bc24d0c7b5852721d64a4438483bd1eea129425643bd9fa2399c7688fd11cce0ef403d45e185ca3f4473384930a4e12b47ba8ec704023dac15a81fd1ecd12b622285f2820701047e88e6700d2040c1778f7901c23e9425c84b51eea3ddc99487c92502502401d8f6704be3da48758fd288730d1c1afc34d1d510bfe98c8f7a81733dd47b480b91ece179c7bf8a370c560bfa05cc2d700ce3e94249805f00d228047bf84b509763ddc7bd808d079a183c1af95a125fa201c95c85e925021c2495a8f7d084235241a3843901710d7e02f806903ba3d947b085e106be399cac187c90f964a0438984ad0871179e17e8d251cce39a47b245439efe12ec7bd80671f4a124c103820f1ece3dac16a872709da3a8a294cf6d1f7e14a4103820f1ece4cb47b5452989623ddc25b8f7b09723dfc7df805f04ba13b478f84af889a12ba276c1dd03be3ad2257c061011a0b6c2498721264a51fc01a83d5041912b61a3816e890302347bb445b87aa0f3a1b7ceef1ef90d7e02f80690445095e02f806902e205bc2858529068e3dec37488290ed614ec0ce8f628207040c40b405f84ae3dd4179805e85ff3bd47be40b984fa399a02fc35f05fe3da402f8fbf1e15017e02f8f6308b60dbc1a3802d05fe3da417b825d1bba04940918609138e3dac0458f7f0bbe02e47b081dd04ae3dd40318f9f00421cac2f387cb1ef220947bb929f1ec90dbe17f8f6908b60bdc05c8f6103ba095c7ba850d00be3d8c09281231f3e041c0168ddd270a1d043e5848125ba022c046800d1ed63ddc21485df04ba19141b786a08903095c7ba8fbf090212b47b684ed1efd116e17f8f6904ae3dd4010802700d212bc22d80e31f4a3efc7bc8f6d102e0bac7bf84ad09db178c1358f7c88b73dc422d82571eea041c05c8f61095e4e143a087cb0e760bfc7b481dd0a1a017c7b1812300c63e7c01692dd1cfe00347b5842905e2177c7e6825d1efe512c37489ca88b712bc12b8f75020e02e47b093850e821f2c17f8f6903ba14347cf826708b63db42108fbf001a4b72257c2ff1ed202e47b081dd04ae3dd42868f9f068e3bdc7b68f6f1f7e09b4130845b1cce3d9c01d807b0e26150c99287cb0bbe559a22dc26f04da3df42228e6685ff13b47b682571eea17f47bf85f105fe02e47b08069095e116c25642ff84ae3dd405c8f61020e0ba41768f6b1ee20d3417f93848bfb13b47b680b91ec2077412b8f750a1a3e7c083806905de12047e692dd08b70d1c22d453d8be20c0a276cfbf095f02e47b081dd04ae3dd42868f9f060617c47bf8fcd01723d847cf81dd04ae3dd4286810700d24b741a385fc8607505ca8c842880bf0c0c02f8f7f0042009c03482ef09023f6c02f8f7f01723d840ea808904ae3dd40318f9f092612d425d84af0e563ddc7bd8f790f960f34286860f08410c0e7b680b91ec20c0c7b484ed069a3dc41a386050c2513b67b6860504ae3dd4010802700d213b47b6853d1ee23efc02f8f7f01723d840ea808904ae3dd47cf81070042009c96e850d1ef6) (ReplayFast.packedGroup 6 0x3dc05640698d3a1a541ba405f846a3a42011c49903be201a007c2fb291d00360a591d0801322ac4b083a5075a2912003c49901d211b42a081890eaa4a543ec871b08aa001c04e4005800a453c15490f6800b0abc15390f080071174a0040019eca000400180ff1eda0b647b882d51ed60b6c7bf82d71ed203040028f611fa2399c0048f75001a1c246a28600801b000c07f8f6d00123dd400082d71ed2389c74e400980020b647b882d51ed60b6c7bf82d71ed20d848f5400180063aac0008fc709323dec25e82f31eea000c0638fd1020a147473e40018002000c0658ff48003000c05f800301c63f447338061000a3d847b881db00024ae496f873b100e1c2406680091ee600347b4834d2ade210c22c81851f8e177c039800f041a53bc7ba850b26fd003601180051ec23dc40ed8fd11cce018400180e30002201c38480091ee6003401a803b1ece081c00180cb018e03147e88e6700be09742ef8033297a0f547bb82651eea20fc7be400d800a3d847b881db1fa2399c030800301c60004403870900123dcc7b28f6f28f6098403f8f6680033dc40028f610006031c02f808b011a002c7b58f7700023d9c104958f1ee600243849291030a27e47b4400980063f447338223205d00060468f77001200147b08f7100063d940008f69069a140c3b69291242e1c24a778e270a162ada000c00300463d94a3d81011fa2399c0458f6b001a000417e80e323aa3dbc1378f7d089a01ec38487c11a7219e2011cf710006008c7b4806901723dcc817805f01163dac107808d1eee000c063958f1ece00240008347000a3d840668fd1097a3bdc082807f0e121cdca77850b281e3dd49c28d4280ff3f44733800301c6033403d8e2700fd02e600180b9017f3aac7b640b980d2022c7b58003205e000c07180b90e221e1418082a310b902e67e882231ccd01a60028f6103b6000c0718fd11cce018440387091f8e01a41118f7280d300147b081db1fa2399c030800301c6201c38480cd018e031402f8ddd097a3bdc0828f6f06ba0d9c0348f670076389c992807f9eea11342954069840e39ea011c347000a3d847b881db0006038c0668fd11cce3d94a3d80ff1eda008c0348f73281e3dd4221807f0002002c9e2957c80d300f41118449264a1c240059291048d008e00180051ec23d941218f7103b6038c02f80690a161b2c413824f06fa3d8c2ef869f032a06742b080230a3a538a011cfd11cce000ca3d80051ec2038c7ba944d088601fc2a78480800b000c7558257049a3db40118f6905ae095c28580b90e121f049488005017e06cc1248013084902fe12b850b01721c243e080051eda008c7b482d71fa2000c948805f1ef2041424b84210026091c1a381c8800b02e438480231ed2095c2858fd11cce110c7bc81b30a4200147bd40b980be01a40b78f6d00463da412b850b068e27ac16b8fd11cce000c2518f6528f62e1c1068459000e4f643b8402380be01a45a3816e800b128c3e080031fa2399c2138443205d000e0028f75032e000c25b81771ef5000e0028f750046000c7b4819701723d840ed8f71017e01a40ea8f63012201bc0ee8f7b241a3dfc7618f7d28d23dac16b8fbf04a61c443c28b4f1ede09ec7b3425780be01a40b8425384a63f0c7bc80051eea3f4473382231d95094e0cb80051eea094c7b081dd1d71094e002824d8a4a3dd20cbcfc31ef202fc0028f7500de008c0018f6905ae3f447338fbf00be01a41268f6b032e3dcc01e844904464c94384808d00164a447bb824709620d1ca34835f1ee1065e0028f7507aa09347b580931f863de40028f7500de008c0348197086651a407084311ee20bd47604197817e00147ba802300063da47df84b11eee023412984350bbe065c5038f7084a709347b580690a16094ca188f7084a7008c0018f6905ae3efc7e88e6700c202fc0028f7509623ddc046872b100612dc7bd84b91efe1ba42bf424d9f863de405f80051eea008c0018f6905ae3f447338fbf00c201a4045820114de52ac95c85df0ef6200438682231ee60f54a8084331efe037c37a82990cba0e849bd8f70844700f42248cf2832f02fc01180031ed20b5c7df805f00d210e442140bf800a3dd403780690f9e3dfc05f8f7b0932127c7bc8f77254219a44ed40bf8f9e3dfc05f80051eea008c7df851d1eca1dfca4340b9800a3dd402f80692681001602f8069017202fc00240b980be01a411183471d52065c7e88e670046000c7b482d701723de40d98fbf0be607747458f7a844702e47bc8fd11cce008c7df80031ed20b5c0d984ad14223dfc37d824c832f017c0348005800a088c0cb41b38be206ca0cbc00500d6094c24e84a31eee065c7bd425381723de401180031ed20b5c7df83030a7a06ce2f48a111efd065e05c8f791fa2399c03492a11d1602e47bc802300063da416b8fd11cce3efc3cd8f7f14220bd42f48f6b21d61dc494887cb0e121094003957c800b02e47bc802300063da416b8fd11cce3efc00285df032e3dfc50884ad09463dec05c8e82832f008c0018f691ec202e47bc82d71f7e129429e850d032d00167b0802300063da416b8fd11cce3efc03081b31efe17c4252853d0ff6211c4218807000a05742f641b381723de401180031ed23f447338a110bd21fec41b81979ef616647b240b9882a008c0018f6905ae)) (q (ReplayFast.packedGroup 6 0x25946628ce711721f8c3f591e30e921e4c0bf817b025601d42ba92dd0dd612843fc4837825a22ac44d83c119ce1ecc413c7e51171163641b886d0266209c2c68183151120de41b8a8f2af6292a41bcef91536295445c831503061f8c96c94f2849314c429a834f07320e541248895106e04cc77c8aa919ea54b46d84837906e336c9168d8e915704b444d8cd9245a363244dc3c10f661ed43c58835285922566138bed187254b451a424987320e5456a83950a6a0e64298834f1646225459989fd15da096c12492ee912b22543e78af0912b1e4444a886c8f231e4445c4895940a3be243fc5310a6a0d3c1cc839510fe225457c8b03158a42bc4fa48958a622ffc44a900f1a39225629a8d3690ff0e541cc887f112a2fdc5f98bfd144a224e0978892912b21fc44a8d291a3632d4a968a66912b21fc356889514c2297452284d9026648ea44ac12d25de3be4655487f95fa2be45818ac51f0627d2436c86d2be604bc0968c2490db2a3c50181331465215e1d283a1178d210ea788bec907f2f6c9768bc8906f04b44a0482d873e56da3ecc3a1073e2b8a1a7c583069d05de1f981768b1b3a143e8434f869e1b941cc884d27f21b2cb1294e286c3133433e434f8a620e641ca834f0b1a1f64416839f07422b8c3f881331df20d8463c817707ce0fcc76c8810905b0e541cc8531069e1f642c683c10f661e7cab8818129fd1f662c68395073214c41a783b5105a2f641d08ac1179e14d40a583870fb22882416c58d072a0e64298834f073e51f42c68395073214c41a7839f076a052c29a8a3315a620b4612458d872a163441b853517f920de1ca858d17922ffc1cc8531069e1ae41d686e524e61b542b78833109a1e7cab2482d870e1f660978ffc8b1b0e541cc8531069e13a4372858d072a0e64298834f0b0614d469b93090fb120a631e802a8fb314c41cc8395128e31a418a86e5109a060493b95b68b1b163456c900f18bd163635986d525de20cc418858d0f3e478c1d692ed0fb2493a1a7c6e5102e0d3c65b8c470d722f6c5728313148a54bc29a8cb4869f0ed429a8387069e2f1c6268c570f9f209c77c434f869e2fb47ca8bea869f052c18988271f8a3ff41a783a50f9e33d2413c82715d604c44f94827826604b45254825801242f240fcc1b179a2f7c1d095f8903b0b8c16f9108830b0b5c0fe95e10309206e31c8e74902f14849fc884c902325dc4c347d9830250fa3e8c3a12ae11f3ea618bec832b06542ab419b8246066a1c5c63d0715061617181848f93110444a47c38936561a3ddc1d713711eae24e954c8eff11ac3b0477d889a355a1b6c4971fad0bde1b682f68ee318c4467476d8ad249323b5c0e52b751cf601b95d285db0bb498b451f8d9e147a394c55d28550dde0dd83768e4f021c7c347258c764f0a390d55727991c6e03393da8e230c9ca3947058d624292381c49323351bfe35491708a3f1ab428f46fb8d964b1237ac3d507be1422355d21507f21232341c959051d19fe079940c883703cc20d466b83aa571a334c2a72b91198610492268cbf015c1eb847d0819197607395808c831a5c37f462f83be1ba4394462baa72464230fd495260649520dcc56d0aae06e47e74615873e184a276c41d09d9184e18d923c8c231adc1d0930b2a361bba307d2150911182e0f581988c1304bc74742fb845a0bea302c2f9051d180635388c48bfb159482e45f38b4a18942fa45ed8812103c02b920a8bcf021c03080e52ad9163e8b7816e8b1b34740998b04831f163423180e10b1e063a2f0c6391f4d176631c8e708967141c259409980b602621b4c15d06d116de2b784868b33060cadb4355a4920d522bfc31b1055130e24b84c28a9b02e434d92b08a87018c030817c8a7b213c296c7b7292914ae87a92548a53183432645278a4256d2281c12d02622be20a8c4e308c2054428444fd8c461abc96a44ed8d761fb43d7867e832b06540cd81ed0aa112ce02d8f8f081d12be04b82a71f4512b69ee843089030074016814888b3032c9d94455805a00c4882909d081d10e6604842f98020fd4601442dab62020a215c8af085604bc0998a3088572a340968c2285ef07bc17b83b2884b0e7c1d68d04882b12a423343bda4c6560a1bbc0f306df014c0574369825a05ec8bb924086cf1aa49fb86a086cb313c6304361a61232921afc6530c9e2eda1aecd750ca62ee2181c587031d0bfe01882a105ea0ce217dd42f0bb10bce1198f8085e30e7cafc42b3a07249147af42998cce4e7a102c4030409096e12d86ad056630e414c8dad0d5e36bc6ad86290d06087cb128bba85671ab43578daf0d66326c35582b3063e096412b837f17760de41ba93d703de51ac1dc943103f20bb485990ad054a4262159c6ad0d5627543588d9d0d66326c3578daf13b20c7c159825906fe548491b42b38b6e10b415982650c3d0ace2db842d0c290a6635686b319361abc3178dae84b71abc35686631b5d095e1ca82312781094e16582d10dca21fa127c02f003e051a126c249163604b460f4249825e04c45664247812a01b417c9030841f0254259948a800b00147d88f9b054a3ea2103d065200605e479641b38d2e1a7c1bb4197a8725704323417782661e4427e40f785661df419640c78d5254f2060c3ad0636057438240bfa5da0eb40c0943f24e502e6230864c80ff) (q (ReplayFast.packedGroup 6 0x1d340c544a189e213bc01944238936131a1e3c63b207d0d3e269867a869b412c88c43218fae3c9217bc0930e690b7e0449338852b34f46b383f31af107be072879a833315141a78af2830f43d4368415f8d4e4eb209ad1dd23ca3d7a092d1a32b16449a03ed00300fa049409a839502be0d1ca2286f31f764fe484781a121864fe484781e3242211640fc8f2d290a038c07f915322ca1eec334917d0e320bdc96f93472245057e09a839500fa0494801815f023e0d0c3798fbb076a4fe484781a1021645f40eb8187252a06648a987bb07120b7c8b2825f224608043a84199a7f2423c04482b510ba521417a916522460b4c8d080e700ca030c25385272339061e9fc908f22fa075c1a7818682bf261c0924135a00601f409293f9211e01ac92e8345068252bc191813522ca0b0c15a825f1f76454c891803f03420804032815f078e48da0afc10b01121be43a793ab02bd04d692e83410646049409a815fa2fa07bc0b7413586820c8c1a2925d200601f409293f9211e53643798fbb03421eec8a9948501b605ba092c125026a0d1411886f2826b04d48b281252186419403e839526d61c1c94b90fb288a006c79682072b12423c0af83b522f9057e98e87090ee603ac7fc912310ba454c0ff82a5052904d609290c320ca01f480182c321f60d141a19445072a1c1c34e8321252e015ca6f8207230e176c8a9946f22fa20442e488d1233e09ac8914125a18601f48018fbb024a43ec1a28343288a0e5419183212b12423c0d0813522ca537c8a982a9155a2abc558839f28de45f209ad0031f76430c03e812506860c8cac4908f03421a6434f8345072a511487d906506560abc4dc8aad155e2ac4396839f03ca45f2092c2312006430c832812522ca0ad412f9153224604d417688d122f904d613a8206824b400c7dd803f010e430c832807d0656039c092820910ba521491382f52246036c169917d2342076c1a68135211e06843968109270e4a4a09ad0c320064194084807d03321cb494c84a1094e181a092cfbb2006430c03e832b22a604d40d0908f03c21cb40af9153054e400c01f80e70e32027c234832b218604d40d0908f00fa562409183410dca07840cc802f00360b54043906500c604948c887310846250c0ee919d0a9e46649ff91870ba21032211c07d21861cb480190650212108c1a3929903ba165c8ce473189461274303d19d0a9e4662211c42312d645f2211d619076504960918125005e006c71f873123324fac9ff949b096e461c21186070c0610342e891008e6348544ed85b512d9057e386873102be3cb2398c1e125c91cb69728206826b0a9c0739003007e4194084809b0e321cc409a8a3d040d1bce03e8055015a03cc861407d93aa0e5c1a08323068a067c801832b1e5a018401c89d120ca081c08481350e5a1ccc387807700fa057c05a80e5008e45947dd82b504be023c8a991230de648da4e8c39706820c8c4e889868de70f1c37949d5872e0d1451e90c293730424073803f1c7e04d439687310e6e1c6404d82a722a62174adf912327e645f24c3c16f03c6430a4a1c08b05aa4ae23d5c7ab268a560a464c565099a20ae33e848d01ea044a40dc37f13a1044e24681130911137e26f8d7b0ca62ef226fc65112850916328864f048902f61cc8b0d073220ac59d85e1166e137c58b80bd16420fccaed866308c2206c59991410f4120ae1cc85e1166e092459580bd1642135c1ca8ad315e20c5435d85a50dfa1f8c74c8b0c89bf0e641248b2b10562cec35d80bd1642135c1ca8ad315e20c5458683ef09be168c345482b873202f45908af1072a2b4c1248b2b161a44ec3f5879313723a4410d92f089bf0e6426f481b87322bc4581839515a62cf4af783a12b2d02f61cc80bd130d17ce25a94fc89bf193c2ec8b36853b0a742de90ee817b0e6440d8b37072a2b4c578831511922334581824916560a8c18584cd0cfa19ec58686330cae2cec35d85a5083a17cc406878b0f3e20ac19684db09ba137c10e82210df227543a787772ae24e4c0c480bd052d206e200881a9133060444c49d595e20e8459e49b98c9e2cda4d7c5bd0431261e58b864f0bc22cda4bbcced0c9e333a1aac355078120b60c1882c92cf2fdc562818317b525860f6819892b30e7c3ce882c928f0e7c8c94941876a42f249fc1310f21209e4138832927b31943278c5c92430cec95192ba923f32a43278cb084a7094c33d48fb9492193c52848f190c2331a471c7a107e64502467d115006616f444848c58032572a457c45305264e5a281c50314b922ae1d087ce913355e41e0489595ce04b4523489385ba080414b487f896a119a41bc1832c351fe604782ca8fb33fac1dc47cf87824c0c97f458d91322504591812d184d151e0c1854725f115d602e93568a8b2b5c1a7c7d9160a0eb456c424d849a2a240998a2c84930d3c1cc83950a6a14c443f82490a8a15d42c68b3310da2c843c88af08b1b187c3e78aea8aeb2b4c30f8ac28a8b092443f8535072a14c41a7850b073215142ba8a230c3e28ca2bac5750b1a2fac4498be48b1b54b430f8c368aeb309430f8be08a8b16340968907106e434c1d383a90ff233644a88cd50d5a1b548238f85106620c441d868906321d643fb91e30e8e06ac0bd80e70aea4b74aab84a10a891fe61d483a721a604b44838ef90d02) (ReplayFast.packedGroup 6 0x34de688839f19a134962b7890c99ef161c51c462f894e18ba679c133214d330e1f78294802b1e1400a4cb9a4a21682270c6a709c126ae93e828a914326ac4508f41088e3d32653cca118ef187c6294c738d5a1bb2630c62900d9315e359831329893126581806c988f046c0a44c258146123260bc239278108ee11d822d00652f962d885b315c92f3653785a096072c0c2f08c170d9e2c0c2c48be5179a158c352839b0dcd30861cd8600982f2c0c3108fa70c422c0c3678589205a2f9631086a50aca5084373823907352f363108ee300820dfc18f823923fe175c1a185b115ca54ea264c4d109920382295d255107a1edc419879f074214ac8a3930a9293252469d4bbf977e194c6be4abb9626194c55d4ba5974a194c6b24b158c9e2c52581cb030c4e2f346af8be51606189c5e6861f19812f965818627179a33fa581cbcd160633ac5e68b031a5a187c6da4be18c9e35b25e6cb030c4618a46808d610c3e330a5dbc6271b692e1e02395b9090d155e271855d032a045c2ab4b858dca16825b7c6630ce92d3e026850895cb05145724b47899a17b4aee41ef83de0742595c30f0ea12c86269867c960f1b3c29c4b038c422bd63648259118d2bc618a821b25e92bb63288b8495d70b6455a817e95cf15cc935454789b6151a572c13d0065269e97889a726151c4638894a091ab3d7c865927089d713341dd937310f2017446a447b89d611ea159c65704360aca56cc06d1a06358c63b8ad9181a2b9458690d314ed2b9656c806d1ac633141da8c771aba0eb43288b91070e38dc1014ad980da357432786511a7e2abc5c846198ca22e4a2bfc4d90afd01b60368ad90d6610945729255106620c43cf87950c320c6c97683571f2a060457a9287030653fc67e4ae5a8fa341205fc4e9017d01b656c8ae700da2b9430f8a59018214c467d4ae7884a2b64a3e8ca68c333e54653406d8c322b6457286b310e6187c67c8bef00da296230cccbb10e61862572ccc71f5a341256ccc791892187c62d4ad782ba0c6c1d68ad724792ade1d691e325b22adc9274ad78f2e48c43cf8ab78ade56dc0c08486955f159406348f1881e0f5c905442590c2316c4308425194d2186478839f10c231e2546c12d25952a260d3854889c3138423d4205824e08140194a7583c605d2537c0cd01ba07e23d5c5410f5511be2378a6b94d611b42358fb494d746142398fb888df3eec8cc846f230d29761cf950b0c25251e18a8946948b42ec1dd42cf87320b3a4fbc28d051212b607d80828287050c40d4329865212b20f5c1eb21f9181e4c889f6802f005c30342f7802e0bda3a8c0170ea1128600b84a08ba3005c2e848cf802e233a0c7c017031d28e600b90448a53005c294420f802e083a22ac01708a9243600b890c88f7005c23d4367802e0d9a14cc017053128de00b92a0945b005c73d4a27802e563a007c017001d284600b935e940f005cafa4a05802e4a7a500c0172a5527f600b94bc93f3005ca5f49f5802e4fda4f7c017222927b600b923690a7005c42949eb802e4d0a442c0171109279e00b941493b3005ca12499d802e506a4ccc0172419038600b80e08067005c0194997802e476a4cac2770cf52646099812f144d26361fa8a6a93130fd4583497d89ae1aec2d2868a9293194c5c64935825a54da481d0271f95237e1df829305fa0b32458c64f19ed21d63278cb88e0f410463946fd8ca22d0a30ccbdd215e291a238c18308e250f4adb460d852619222e0c0570e0d15fe2bf85c1083d0b3e05582ce89f3470c8de854121290d662f69224861b005c306430587322d9217dc01705f507be00b813f280904d600b80ab07760c14186856d12fa073c3a884c908ba4dca06bc43f2269035617281ee80df08f4a0e406d82624bba035c55b0dcd011e2ae9450804b4a44384957c802f03540238f99002e0dfc1c2893501ae2662010c69f0a11005e0368047132e21d4481802100d601bc094812d11621a9c02389990d5e1b5441888330f16252497883150436005c3b789890406276200bc56b0d4e1abc0238025002e26542d2821f0dfa237c26a839923da1032037c04700da265c01089990d5e1b54419878b12064be44a4406b80da011c4cb80211332240c43a90af1319008606a890310ea011c01080170dba54cc29b8935131a053418991ef02621e243ca806b02ba14d44c8406b8d7a01bc035951706b101b6023806f00da04d430c84f91f4104d60238633026a267230cc635133104d6036806f0c32195c0238f99026a455caa9893493c70c4c83149d98ca649fa4eac39f2946475a4c3c39905910eee1cc945c816f02dc03c40d581aa3e847cc8047077601b403583732ac20e74023806f00da0f04a7687b50c4220d4a8386d50d5e265a1ddc935008e035e7d6894881ab547c31e80d701aa0eec4c38f9893a356b4834498780de01b40238935133a0e944c386df0d82575c4cb49b98b4a44da4c3c06d00d6419a473d5550d3650d2468c4e323bd143e2878f5b2ac6471a3e4c6470c9a0bd4ae1450f8a1e1f247a847d7999a194c5b747bb8ca22dca3cdc56d09211d460488e86887310e461083ef182d1cd639a8fbb01de3eaa39ac0e701d24592398c4b12bd24852396c2a51f2d19a633484c48de7060c8f84669a60e027a303d1db0a1117468a294668a8b075c47383890f4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260c1da80bfa2f202b629c8ad913061c9487f8c830da220cc4a4879f07de35144e68d7d017e3332010c09901021b940104099815a016c040833d1ae20e5c10985070131084e31c8ee313a6020c43b40ad81020e5c0568481067a35c4109863d13a6210443b421381020e5c0568eaf067a27146b883b5072a1b9456c8213259e232c2d0949b130645f48bc843b22f5084e040833d138a0e5c05684811d5e35c41da8395130614e419e89c515b20e5443b82171d9a19b43398595050e475412e864901b61a6c34a8ef2815b020419e8d710d52051429b85310d9a02b44e989f7010621dc2808210815b14c40408537028a04f419a86a90426232c14180830cf6031428080ac842735c429880810a6e1b3419e89c515b2051409e8335076a0e5435489830a02084c3508eb901260c32109c66f12da0a1c17c821304b925b63368ecd12da521a6b8c081072a3c72216c05126b210b2010c0210a1208ac11b833e979b27a4ae88bcd086d32e665c8082804300841a14d679aae14226a1c81107e61fc2641c3f11a860fcc3148c8305e2341a641cc8329da31721d6cd67075a0e946544d6798960e8462e486f867e1422040c86f010135263278aa09a173b6c78f90be99eb537c1434ccb8ca2287a1f0c3e10c8d31f62f285e32259313e3f288110fe2193c45c8d0b19960e846bb4c4d8b762e9617f8efc8f0318ac21243658f020d941d68c4f195926566b08d630c46357a4c8c5231b6d25d631386291b2125265d2864f0ca22e52488c62b07030e044a4478f9e7a46b422191b08e4b1c943c78d9291c316ec23247f18fe24d8c1d083a5189921de1488e710519217e48888e08f1f0fbc1f98d7a8e4b0fc41f98d688b07265433a452f8d824962291c65117890d1655083418ca2287219fc69b0b02265a191c3b51a9102b6186866326cd02060568ef501f6020407e8f391d5a09f433e42319ae231f41d28d08815b02b400c8027076a033c06281f910be3ce40a440ad846202b4354878e815b0cfc1a0869924b202b20cdc56528c102b619f834106460d141158237006608e479c86a90a722b640cd80ad23da10220cdc3410d321a7c1a283b523a20024291819b19ea02cc7c588768a47160c9f883dd0a5d02b6a60852502de03240568dbd12e90cfe79c85230e4a02642918e990a6a3ce41da86a924b21a6419f8237029200bc21a89911b7a18aa291cf390a4608e49d28d672205148e79c80991e722b6429c86a90dce3c742cd862b0a32085c29189db07c21f2279cc5630d521b9a78fc43f2181217ea57808f012247440048f8b10bd264621290bc846308c44c886332a8933d64fa82ff19e9085e219950113b6037c10b4f1d8c6645242da95db0cc643b2232d4070c8d0656017855d08ca06524bac3b512ea06647664f1b81b60a848a4864904ba4fd41434f0b8ca22a82780d6071541155e232855699eb1a7477e89f4994b36c46528d99167a11c467a4eff8b02174277ec45f0c993bde51b86469deb5204041804d06890c86190905e88f74e8c23d4ef39fc214ba768c5411ead3b367688ecd087e11248d54ed1a34e3cd422191a49d773b4475d447b8b6a11ea4bac9752a8210fc7c68ef288f73adc23d803292531124221916c9247248c49490109de73f7421f8fde9ddf12244ed850e9db300bc2074ed1a0f211248384ecd9e6e10ec79d4ebf9b5615cc6d04ea39d7e3bea474d06d1d4623a2765cd6f1b0615cc6ba4ec78c562b62759d2eb178923a64748eb29d8715a42474ec19d8217942f491969d83447c2f191289d7f447c221912282ab3d1c0aa8f4e9a8b351463f4eb98c92192c04a830c9d6b016c6234eb180b6103a755d0e71f3a0aa488440d781ae3aaa757c02f003e0522756d3a506893aae7818eff08763c0206bc0d70892110c89940d781ae44e2754c039006e0002450cf1b08763c72287c8a10a1d3a8e224843f20e53a866d08dab0ae636da315c62b1d4255a47964daf83fa36bcb0147af8f5e1f8a750d52908763c9a74ec0df25ad026602d8099005e05226b3cd6706893a66360838520853a3e57f81831a4d3a2e35786b11a4108fe11f95508aff1f942bf44018ede1004b10823f847e005a743c0ed00f13a0e51c867a9cfb153c0f692ae9cf7193c683422f845e176a73ac55b018d140e75685029ccf05cc8e84ac790f227f49b949918616399a303c9910c0e2b1a739c45913cd39c6175825c974308e44e24b8582e605d4ada8ba1023e078c5c283409cd3298c3288a0c96a32d443288c64982730ac3278c129ccf0b2416891d5288d389e20089c497cb510c4418be50edd3776266903c8edb0e543004135873204d2211c0ef0845115601484548a0b133490140d3819a034a272c4e50ed906fe0df8505029536be16b95e09af31afcae7418f89d2063a503c6b32ae512be17e84ae88ab007422a41518abe0542003c1d9000d034e0698a069acf016c9d2430981460c22208c05b0821072e4ec81ca9acb0fcc1f88a7a9aaf1a7c27384e513da0d0a6a4c98322fd35161f98c7a9a870fcc1f88cc88cbb021c32e4775863e1b241bf825906f21aa40b5877513d934ee1d686129a732a8c51f83a514c52ad616b8ab49317193c64242f3a5e240e462940a587320294179406f872a01ba44ec89d1315179e0ee84a70bcd259e5818ca10c46328a41fc967107d) (ReplayFast.packedGroup 6 0x294454c8ae714c5095632885cd0b4a286a05cc0b90f9201a20a4c641024e182c1b940bf80fe08ac11b80bf06aa030403f8149160e086611b822b063e1aa43658eff06f20dd42dd816b1cd627b20a4c07f029208dc11580bf8c021b9419e886f081a56cc05f414980fe099412f80c104aa08dc115831f0d522c1c77f869b0cee19f433280b30df6134c42f80e080ff030418f83550d5251149e093d70dca052410c86cb03e2051409e807f119e024c0478095018a3ae42468083052107c6365831f27ae4f04a2286a907720a2414f84810d961b940f880950c7e174475a90ce851313344334219829203049e086e5063e0d549eb9445160e051409e87bb0ffe0c340f9c251043227dc24886430cde19b41439297091907c6372848d2826014c9cd414981820d54a22831f03e205240a2813d1122217c1864149818207c436593c1063e0d549eb944509023abc2fb83b905120f7420a829f0cca1a6c12a8eaf090217dc0f9944b097e05b40b5814900320a644e988591d5e104448841f38fb207cc498934a882b192c20a886687bb1bfc23286490cca57a21dcc31f27ae0de498d861285131b9427482550f92205ca2541f181820d54a22831f160e051409e87bb061a0ee40f883dd0aae00c41444557919633d444743dd90ba3ae414fc8cb052107c6a22813d028a0c349e086e5063e4f5c271819515ca094410c829f03e10ee60608355288a2c1c09e81450f760c3418f93d727821b94a8283dd00620944af5869703e20ee44fb866f118a0a1a1dcc64708ce03741dc916e83e31f248b7837303e24fe424343dd81820d54a228b07027a05143dd830d27825414372831f27ae00cc23282a10aae0f5c1ee884d111e23169038cb8909b2444138884c917326cc5df488fa9420a1c14686950cde1922433c67b04d619d2426c2690cf91ffe1868ba500650a2620a82890c8d0a46336867105210a263368671051117de42e922729be17dc1b947c99f2607cc2a944918f924344339850709211f2633d88cb050d1eee0678e6b0b0205c4a8a4613863e0dd4a22930f06f217de25f828680ff0ff481b8ec300fe504a2e0c6b10d5e367a291c5a50bed11c63a5818c870b060c2a4435586fe03021a2c64f16cd0806266954720a1066650b88b9142503061618201018200841c2895510e6066440880091cea1db455787f115b204bc3148c4f1db908064c180c180420e1435480c108e20d141ca8e750eda21cc8f687c912ee0d54b03820115c23264a968c8c84030804af843559542327c1008b36868b11c40108385068a36dc01083850a450d16354952700420e142388345193e19445af4345868a03040108471070a17041008abd0ca22cda100c31b0d720f044ac88672c3a0d543d987b50302492c0c1856f094e0b943cf87992bc6184c100857b0ffe4b0414b86511b5636842ad884c8b831eec676434580420e141a28471818211c4557888e88e3030478e847128fa3284b028ca288e33c740608021070a11c42e08c610f9d170664e87cf0c4e2b62238c0c11e3a3eb4a3e8c5318aa188c3e740c180420e140608d2f18d232d418d8471133639d43b682931a52346c56c88e3071911c60608021070a1702060c873018229a46988cb718d62c145768e750eda34ac2388d1c818303044cd8aaf05262312060cb5110e623847348e85018256dc478891f0ca22ac248fc8e110e639a474295b70306030447881812bc60a4c12286510a9a2dfa478c1811a3e53fc74748e1996219445b1479d8f3a475a447c88f28fa262c65048c5a4aa20cc3cf893d2bc6247a447d42724a9091612294ed0e491f266528aa886bf0d7c6b947258c9e19445bc46cd911e2dea2e0c5c11a5d181642794928b8319445c1450181be0972203d2152801084ea4395d10ce9056614c8e828167276c10b809980622382040d5231acd00860ac8099042602cc0108081072a0e5c2668407252e014447844078132084c05984cd0fd202041ca8d7102b200841cb840708b229bc2e0920b07ae103c00e823704ba0d0c143869d1e3628e2203c9831281056629b80210132084c059840309ca35c404083b5072a0e5c37286a915b214c43f484cd24ea1b345c28d5713ea1a841a185830cae199c31f815911921234310827d26d6260c8e8840714822a9454b841d13a1101e1db8ccb1545084e11c8e6d0d3a0d0a05fca2711c102ce0108d71017e10b40598409220a08e443b40b3810235c405f8021085a02cc1ca8213118a4e2cad9887729be08dc5138528842708e42038212858708e4aca40bf804202646b88081076a0e541cb863d0c7223149c595b30812260c6ab85310d9a02fc3548a2d068502fe354869d217a165c5379589090e53f43e440b38cee18143414021974202646b88081072a0e5c37280210c7a496436186970d3214241a18bcd130609d405984cd24060b0c1b040b3876a02cc05f4275a90209d459040bfa2fe02fc8bc8501015a0c84a608b850b3e3e2a280cb0913122c2a05fc0bf1e6a11148d240bf889610f479b40ad94da2634539402181020e5c1ca8d7100422b6437280bf015a133490192971ddd02b656c8983076a02b48bc83358e4a25d43138cc2815b260c1da80ad235102fe04083951ae200844c18397076a1b943108335252e141405f433595b2260c1da8335099a57744ed8ecc866b)) (q (ReplayFast.packedGroup 6 0x52c4999003033206ac24c817f006e0512089c7e9099a159419c867b04020c3c141811308ba276c51c862b0b163ac449985fd03ca3a220f8c4cd0aca16fca298461244a123408985ed00ae0c3c855834f0b7613bc2d0865706f615bc36b88310ca207c20b5c16b15e62c8c571857f166907b62af8461247e1a443478551282255540f6866705321324612407d95862b045668ad115960c6c03e4465957e403c5d544638ca22d821d4c21f030d0e5e2df865113262aacaba8aac86ff138c1bdd555286a195c9c843758cae1832178c0150292086c327837505e218a47f68c6c85e3052410d92d10292086c62e837b190245241498c4b1e2e0bc21bdc4fd062a312a1bac64f06ea193c1cb43758c523002148c6332c46576c33185b504be41ba0a4c01502910916a978a6282930dec0a4829116060914aca8c3f1b461ac41ba41498d5a0dec58186d30522118c0a4842d2b2a091435686d308ca20cc3ac8be719ba0ea41bf8844875315bc2b98ce5090e060447d812d03490dfe1d383a90d5a1b4c41887ed10661e2c3ac8451048a56544ad8be711f60dfc096955b1f0a06ac19884a50cb9119641891e310661e7c5678b2715de1f44573926b030216dc597414986f62c0c0a4446396060914aca8aff1a3e2fe465883150d6249a40968a6286f7118c1bd442d8a5a20f21bdd595048a2bfc49e801517f2281c5314291802a10b41489595048a118c2328b0309020dec67794c7025a2a8a1bdcb032b2a1ab497f8833107a1d643db94951d4e0bf41bd4481960622e445587d688cb2c0c1229595157609242324463848a5654408846328fa3282231cf95048a565463b4291848a56542168be705222c0c2314291ab2a0914148447b84921802232caef16720e843568f1720521c02148cbd51f2a30fa0a4c42d2b2a09142328291029111965f38463915630fa216c0152b2a09145fc8aff14c604b45038c651606531c658441584920e6a1ffc82725fd091600a82450c9e26ec4d98b190c9e33441ff96251b010ffe18a952f15090dee12482d1012e06ac09688fa848b193c1ff8651048a2c0c97f883d0f6e565420a837b292a23ea1bdd2ff10761d1c419878b0eb21ab4a7688ab1f0a0e9c5ef812d066205fc0d5822101d60dea20acbf119523c4c0968a5a87ff091458183fe882352545ef440582660cc42e584fa87ff4bfc41e87b715ee525457443f5825a531a1eec5b514210ee61d295f8872f207c5f8424598c209121c2c01518150916122864f05e3321468882f119a109161da80150d9e0e1c32783ad076e195c122830b0cf6167c85e437f97ce2944a978aee86f32a0454583ef14e502b66b280ac86eb2ce45518a8d19dd0d7e328864f16890d5636789950c522eda0cac4e3032900a600e8028868716ec77e420589ca08120e5c567039507be1cb81ee85f70b9c317402980520bea126c19f04990cf621f8ab4863f121ca758b8685bb167c33d429f825a151a148c32b116a3c4c577900f19ad05266ca81491545095e1fa83f11a9508e61af8651173108de25a89d88457161423187288433344c41e87b71b12525466941f389b655720a4c131029107c65da8bc309da2e4a0b5c13302931a0477686d0828b03a4334414386ca109420e889c827f0b74995413d8ca22d5209cc55b0aa50306abf94390542037ca7e40b99cf20df2040d3472586224a03ec4db23cd0056060837f063e005412c808100fa1b1c1ba8e6b002a0c7c363837f04b241ec0b58775077205142704081802a01f4060831f06fe1aa4a22822b046e11ea03ec0c1002a1b2418f835504b21aa42da8710802b005482080c080433c8449488a0802b00541cb80c1182e0dfc03e80810172008203ec021002a0e5c060825706fe206c9e0813f027208ac03e4081802a050c060401581820204365801506fe008414880b9817207c2040c539002b14c40608257004215a418f837f002a04f40a287bb00fa0c3411581f2802b0084060831f06fe095ca22822b046e0cfc00a84612562119404093f92abd0056060837f288a08ac11b802104ae02cc11c831f002a01f426682190b061994040814902ce1f6414f8374858753e46b1429f93220dc40b38591053e19445b98b831d662e441d0878e853f0a246ae8ebf0f1d08e611c8be4852308e45f286a9174216bca6583ff080a311c1a1869d13ea10142ed428b885a0a2a05fc7ef0a2900861aa802120820d540108257058602fa144c98f1b6d095634d85bb081a142210cc27d04e902fe26f8015802a095c060407f8076083200ac2c306aa00543198af50041005605f807f01820d5400a80b984320206132825f06c1005605f807f046e08ac060831f06aa2c1cacf807d004e04f400a905111920d84332846104be28e40b3814880fb1eec3ff401580fe0994060851f16061b440608b0300fe086c1158237160e0cfc05f83552b3e15a404083e7099a160c33382a10172095418f87e90ffe0524a6d866502ce1fd42c885fd01e61c9c3ec806908ca114c0718153020e195c28f8469106620c440491e3002a01f46988d2721c2347a03ec6510b9a16945c0401590761d1c41987f7101253b403e8f8502fa20742a18ea9002a0a2422883a926e10a2659c8cef1b4636b426d8384802b19442e683010b52169c00a42558a3e1b4441988311012478c12a8aa31526) (ReplayFast.packedGroup 6 0x1b4c41c880b0c1a148e86a85228c1b1ab4369883d0f6e5254a108be68c1700545fd801511562fa22fbd55917cd176e36785d796060e1a2e8c08b275d172e8a387008b873c8c97c45bb880a518a2d5c78b0fca16ea202c7e50f1610122ccc5ab0b3233ea2ddc32f0d1242da2cccd53197a166432a83a124ce16ec6a686570b5e55fc14993050436175ca2d86211e2e35422ddc5991a9e354c32a8cbd19f616cc6a885bb043e3c144d3865705fa4b1a2ddcb8b0b32353c6a98cbd19f616cc6a89041071631c432b85b78a7a3d7a2d9c62311550ace159838a8b57005460245998cc616642d4c05f1e391666203818715b1101e2da84071dad164e60792f1198d144e36992ff0a2516466818d591ac630345868cc503063a022c1cd631a060e8466245138d5e358219ed179223645ec792915f007a0cf2269c6f117dd12a608485aa89433aa403c431182e227e40b742f585ea025433e8675211a12d431f85d50bae53f402e83110ab6153c59585a0862333dc09c822d09410bd604a84a90b5e4ed4a1082f529fa0f5c269886b0b26121c51b81930475048e350820b0246289a17ac0950b5e0bd42c9899c85eb12a49da858729f90826033808d093a4ae20e8c2d7202d07360e881cd022e56aa0fbd3e11e3907be5818c6081ab3cac79785411d89015628986390ace144c2cc82090436024c2c8801b003e017402780550cc207dc0f7863304ca09ec15080b301b60bd42c185951a16431456c80d522de0c4486486e91abe303c6b084fd1ac5035688d8f2522f63ecc06a918083ef024c0fb81f50532167c2c145a7aa024f2c33a45998c7a144e10482a1056a144a2c8c209002a0902244d2152ba249d42444329865210c22c2d14d20aa14348a543d18a9a495c1e8457f8bfe521a2afc0e71285155e36585908a9b1254235882e8a8f10ec261451f8e6e1f0428684a311820fa228acd7d18fe0e9468645098b2e562409c44ef80363b62276c437086a03347ea44e5872e10d2270cfb71cee110c7dd42cd8d2e0b32268c02d00360902264d11f0946449225fcb03076d12968018fff08764002248c08302222d3a240cdb705121bcc6764155a1ae05542218449236d08be2d9822e86f71b2c1bd40218c1e0082232c6c50dbd118e13e85da88bf0a6433a4105814604121cbc24f0de90e1655e812d14390dee193952086b3093c27241f1864a07c2191c32504a2082c10a89ae859b1a6c34f8710858b0fcc60841878d9209640c3429d9726087c6074257a42a1aac247421784ae47620f8c229053906e61618db880b3016412041878c66231a0a2c3f307e2341a09dc0930ff101b603e814501560e64151856d033e1b3c00a830b014a0eec1da813b09a201b43148187070e020c79891691f7a45fc16c9312830f19b4373827b04fa390c7148dcb1bbe38dc17393128277051403e80ab06160eec114821b059a029400a83990ada16fc43c9373158e0f9c229846108be190c33c86210c661b5c85a8833027620243fb81cf0b9a060434286870b4a1524aa18c34828b133403e85bf0fd2051431086290c4641448468b6f0cae1994486856f0362259c5e190770709051600a807d0d9e0e1c0a2860106b23c74036821702b214c40c3846109c606e20acc1f503ee05620c3c0a70bfa49440419490828b1b3c00a8387064616fc3678015070e313419c8633042e01b41da81450da220cc162879f0fca19440f8896b030e4e4c8be917b043a258c221915f05063c921acc3fd08be24b20acc1c1299e025422e8158864716fc19140a1a416191c32680a105ed0ce6230835885e303bc0758f2c83e32da48e28b6c82d719445b4407d802a01f2089d1af0be244c203ecc6105e205ac089815f0492086487f81ed099a1b4c03e82f1043243fc369883123c620cc3cf815f049207b403681f11e66195c19c837b25a20e5c26d85c2872f0d94671859916590dee64a8ca3069f16943824339a1c20d941db41f1a1fe1b4c41e87b71062478c419878b05e213340f8833911aa3eb4674433995fa52d453041f1869e318a03ec83d0f6e20c48f188330f3e43fc0f8833900fa0dec46a882d17d90dee5ec8bc715ce2f420b5c2f10226086487f82f1022608640b54339907e2ffa10cc4cd0cc63b520b5c37b05e2133408981ed0da60b1441e87b7106220cc3f2806d02d647143f8821909b60f0468c90a318bd05ae369883d0f6e20c48f188330f160ce41a788d502d6363a1bdc2f1099a044c0f686d3058a01b417884cd022609248f6830b0cf6195c36988330fca1e7c3c581ed076a0dec8e287f1076e391c715934f12364df21bdc6d3107a1edc41891e310661e2c19c834f2aea3d7c2c6434f9936525462843399a2a318cabb8afc858b20f43db883123c620cc3f281f1058a47146078bcb11aa2fba162c83d0f6e20c48f18c2717e623545e741f1907a1edc41891e318722f4c46a8bf683db1fa4266856508c207b4912848d00ae028c16282bf0cf6153429481930531044e08981458d5a1acc231411382260bc41cd815e82270bc42668145022606663198b6e828b0bc426686d3106220f48f187b70ca22d4c5c988d516ed044e17881f10da6051441981130fca19441b082fd1f0a1b320a2c65108ca2d32089cb0725fe20ec3a388330fca1d6432885bf0d9e0bc426684690226195c2288387072e))) (q (q (ReplayFast.packedGroup 6 0x3e74009911d003201fc105819f1fde00fc1bd850b2142078c2c78325018a088e893804100f6447c220940b224227f40288efb06b63b0417784b526b508567ce8013223a006403f820b033e3fbc01f850b01d2021c25e807b1c36044477d80610a4a146c290911f1d464494264940b224202541eb8215009e446c30681df103a01744038eab2619013e1b585310b9e013c2348408842b067c7ce8fef007e1b2c8508e1b05d2085498b911b03be026a105d0a10203078c03d81f881c73bec01b805b0a1612f41ec83db07ae0f5437f9121223e3a8cb08921e80ff004c88e8015022a0be200cc013223a42849668018808703a4917809c8033004c88e828f050e174c02e8efb003200547ce90a11c3612cc7f78179209a010c88f8497009e11a4236807f0819013e01b89be80870f5406285250c16013a00cc4bd214201ec70d922902223bec751828707aa15d427f85071fde05e482680c50a4a013a009cf9d01d201ec239801308761124223911f1df6449c13e80830506439c00f9113055e0cec1e7871d22521e1416d830080273e74239804307ce12f4009810101c6082c04a912109160f2c1fb801509e6009c00c890b029a04c47f7420b9df611cc07490a101fe51b411140e380263bec7ce87bf01c504060098efb22263e7415e84730e321f4c3ef88190f860a9c89491090c861d84890404f8bf610d2009cf9d0d36006400f804f009a439c7f78101224e17242398043214201ec91480ff04161d8c3de83c300260fea105c47301d207ee3ef84c0831721c4826410188e603a4141911306761c7c3f087c322520f3c261911e81ff126c24c912914024492009c0130262089a064d109103a032204dc0870542190c151912901360b9c95e40f5a42a4482078c0150299038e389873c819b1a7434c85071d6903261c480890ae20e24044818b0a8a4a54acc40c5823e1494438407f87ae448203dc07b0b2e428203dd12500f6447c3638f9d214203e403f865b224101fe07c8efb006e03c40809123093219544df80ff222603e477d808700ce040489184990caa038c06680c9018a386c23484730c8618fc88e910907ae53f416a80f50eee4b043bd870d0e4653d403f81d9209a0174843811d062103d615382d500ce0a5ca1981fb21ce289c15e855f03b20774843811d209903c689486d1010e019c08091230932195407180cd0192386c16d84230fbe1f743ed90a10e1a4b24403802305be03e403f81dd2236421c77d865b209a00dc890811d10aa11a4239816f29b644741b895e90416289a03fcefb00fe439a03dd12500f603c489084c71f3a03d42bd44c7a24a01ec0789121098e3bec07d857ba2260b6c16a91290c864422263c1012246126432a84c70fbe0af6386873c81e3040489184990af61f7c38686d10caa0b6416d82d5223603c47ce873d0cd103c68848101224603c477d865d224e1df487382bd0cc1197689481012246116c111911c8af71954080912301c613042368f9d01ea2e7c889407b80f61b32263c6550202448c07184c680f7040489191250932195407180cd010e01ec826806303ba201c39587db10061304234847308da447489092010a7615ec285940e80f7040489191250932195407180cd0196031485080f9100a3bec88980371e2201ea32dcefb006e040489184992bf6195608091230caa449c22686688cab19e40809123019a196c22d85ff223a19544ed80fb01e2448453591131f3a197438a87b90efd196e33c80cd0d3e1aac88e91fb281e177c292904d0cb61b4688980ff2141196e32d86cd9f3a1b1e07990a08cb70404891912905b6449424d80e3010e53d4400865a8d57040489184490cd319a477d469f8202448c33c80cd0e2e147488e84310892007c77d869ba40e428233cc1011d4619a607c90a08cbb0cec13e90e68203040485046559df6448c751844923f64472325cdf10dcd191e10d9594839f073c1498f9089e30e7c1554191832213c495846418436564a317c02f2b66011c23346138d824c52303c60714da2c240968c02824f29bc22c875126b6049a306c9ef255517dea9f8789246a4b64a0c88af07250efe26c81331e0d0a961528cf085570aac09492f90f121e2c96c87b311be4e4a155c56d01560e6444c81ce854b36e42fb82a525e21e2c15542a59a660e8415293930f3e0aae3d98612854b086c15582fd05260a945e0898706561832155c32b1a660e841df89a70f66086c3cf939305260aac5e0862f1afe193c6d992e30c1918be19582cf0c19184ea4a8d328c1b34cc1d08c41167624d455245f7802a31022a7c95500da2042291c54f2b39107e34d869d024d0be62839498848728bc3278a288423148c130826f002a08446069421213d084629b83830d46099c1378243002a183430985f717ae310c5fd8a311876308c1d283f30cee195c17c8f5f04ba212442587e50f32107c1a986db186a057410884e9185917de30986250cee005461f8bd517f21ae412186571ebe212c3cc85f68c27090c00a8c0f17de2f2c35c86770cae3d7c42587992ab22f72306c26104de17741c1826104de115412e82f92065182e27f840e8baf1abc4dc901a8a47005429185d7187e099c13783611375175e13095948a47005436785d70d5a0054133826104de090c36988391016182ca10860d0a462fe2306c0150d5a) (ReplayFast.packedGroup 6 0x3e00c8fef000e013c7ce800f242a447c0099123008603a40d090a1210e4b3477d8ea309421c2403f904d0a3e03062cb912480ff0474438404f80ae01ec23e80af295a0f5c9f0840a8087448c00c8fef007e01ec03f804f0182447c02181112239010e24b8042818303a400c8fef007e001c28e8525224a413400881090e724b24397888b013a04dc88e846909e601449c6404fa24603a400c8fef007e030488f9215224211b424a804f0139030689180191fde00fc24b80c1223a010e239843b00850306105807fa24600647f7803f000e3bec03f8475019901fe89180071df621ec88e80e91d46113403f83d5224e4484381947708da013e38f87e10989004600c8fef000e142c29296132099003e28580191fde001c03d800f00fe57b42929125209a0774a5492170e1e1dac0888efa801f033c007820b1df5003e07480c9223e125c00c8fef007e0f5c2858007134201e439992950e121c2c38987c125921f84210801101c6413429091252142003c84381d90342230ca7d809d104613cc29d84690546441420485f30181003e28583d7223e0324074800700323fbc01f80790e261f8424b87090f82108400880e3209a07a429091250a36019c043809500f6530402784b501c2003c16980232235013e88f84970a16001c00c8fef007e03a403c87090f82109c033808722523b04893804f22360b9c011404f9c36013a071c0071342485c24b866b07d2421c892929d0a45032625e807b02223a8a03fd5ed00f64494064811100fd03261eb84b12436276c90a8e1b01921cc42da81231d2214c420440c9a42a142c258847708fa448c7ce80e90932026c058c5252099026e04380191fde001c03d810903ba1f141698751214101fe77d95ed242a142c00c8fef0072001c843807f08d211dc23e912302c23e74074904d0342032404e407f93b616d49008487081218b4a2a405b8a8253ea01bd5492646153200cc0371c36026c058807f223a016c28383d500324d44a9d81190aca095cb1385ad1d6d01fe067809b00f6210477d807f0932125489295ed224102c6067807b006e0dbc2b2809b097a02c429885070c1d02c603d803706de159486d80c70295026e03d88411df6447c00991231d46125c076807f223a141c05884690982026c3ef40b180fe44740768037000e01eca06953b1f3a0f5c3b591210e2611b430b407f806e001c03f9549264620ba01bce1b006e3e7403d8053016200dc7ce81c51c3647b2058c203016100de85081151df600dc078911d00b6067c00381ad03ea421c07a904d2512552c2cf912301c605840668469136d05862928ea281eb167c08781d51df603940308087000e448c0eb87370376058424b84950a1603d488f41d7a2463bec01b80e5000e1c543849477013a1dac89084691d460f5c4db92148377075400387370e96201c949947105a60eac0a7c3470766446a08ac0f104164472078c19f000e01ec4208efb10f6033e0099122819b1dac07293108193500c335404d822a0134078409b9df6001c9b0407f80f611a4239836f1f39006600a814e800f4284003859f2245004e2cf90a0800f01ec00c90a103f2001c93e8013223e42840f1904d03ce44942868019000e12f477d8ea302f23fbc1bb9279155e052c29885988033001c85081c1038601fa009c00724fa001c25e90a11c363bec00980191fde0ddc93c809b242a11fc12486e681374f4c1bb4019a1423bec0bc904d03c614940098019223901be442828e8033536c8439215273a448425b91250a820f42009c007214201ec70d83d500263fbc0bc904d03c61494062871702ea536c166921524ea145c89290870ab244842fd8541224e2c0c22686df1ab1004e1ea81bb24f207e406e940f0a0e033475885190296180c03740079c36004c88e8007209a026c06780dd042a3bec0bc8fef00b6141c00c83d5281e3ac490d84330a3216b41b3811b05f10066009911d000e085477d904d02f23fbc28390a101360784843810f03ca446c0f391250032033c07f81d31f3a03a404384bd223e3a8c28681d722420f5c0648eb12a7616642e7949f0e36442432191291fca0b9c3748d6125ba356c6a585ef0bd60d2429f868a81933e74850809b03c2421c0f39125223e085425e8ea3000e413428681d72242079488d8019019e03fc03180e9010e449c064911b210e190c38d9108842b428400992cd2239075e23687aa819344a476082fa8137004c88e8007209a428403d8e1b02223bec0bc8fef27d207e203fce1b0dcd001e00c8013223a3e7407484bd2142078c03f954b02ea05c4a6d8fef068e00b40138107210e00fc07f81a103ae447c033820b1d4616642cb9125000e0764890821506e2446c04d80c8842b0bb499a420ba59a42820ebd0a100fe552c7f78f9d29b6421c0d081e302e2041c009911d27da48548928007224101fe2928f9d2142078c03f8fe11fde00fca609087034200640b7802701fe006c28580e9097a01ec88f806703ae4484a0580831d45075e85081e31fc23fbc01f94c1210e06840b78107005a082c88d81d7136a442404dc2e90135082e0f1816f004e3a74442407f8a160064009911d1f3a4284365837b00fe3fbc01f820b033e085489380411606089c4428535054e447c11184410b72502c1529121096a3b02153c4bd052f12e433a4227842a)) (q (ReplayFast.packedGroup 6 0x27540a041519abe2c2c67f83a1126a29ca0a7cd5f1aba2b645818f13029e2c2c0968a72829f33fc6af8d5d0d5a2b6458186d3107a1edc419879f25f6086c1d08f172616172c0a0c29305fa261c5c640198cea006433e4137802a3022068c18301a2513a092c6630d821dc4318903482471b3c2c4411f89c6011c44b8151036a4ac208ed4e9008d046675d81792046112480a41158ad21002080c33b031a068a07fc86d00fa22d207ac1af1ce503c62818ac481d311a40a440e38c9e292203bc4e30aa6011c8668fc08023038c00880c1145d004603b8a330c7a01dc0088a3281cf198c20340e38182090a03cc5af201101de51a8a2500f21f3c31180771461037e2ee85d50b6208ea067c607085610744fd40cd8d6a1aec6d340c18182133483e830b019a03042b286a5099a1b9c00a81590735033606086a50aca1b9c2fe80cd002a0c2c31c802b0b120e6a066c0c1099a41f2060c639018103262c88513106620c43c591e30b2631cc870842519fa004c65f40c1818219f42cd94210d4a1b9c17a9220818318e417a80c0818b060c2fb40c1a87216bc3379421056a193205bc3b50f020cf2058cb73178a0e845c140ab9d82049204dc12f025a2f3a048d27d039901fe271819106fe0504186407b899e42e2008c01120822882008ca350a6a28ac35f836105fa414432b8011144901e61d08a2280ef28940c38a2122920a4c1568a2280df15cc693405ba15e3652027c56d073202ac0e782ce808700c400f8240806f03ac125401985fa195c8724013874212fa008c3a521c9003e2b285670291001e17892d28007033c0079121000644740218efb000e00da001c07f07aa000c2858431096e44941fc912321be49d40218efb2142003c89080071c36004406294db14ea0b3484385fb0ab21504893844d14e1004603f850b07f2448c03f84b7224a41340ee80431df603b489480dd01be01840079121011a00647f7800700221c243868737163e053c254401180863bec07680191fde00e40038076800701fc008845b07aa013c0099275000610c2009c04f0026003c9058531009e159403f90a11c36015c9a893e3214242ac1249428809f010c77d8013224603b4007912100fe013c25b912500de032402d406f8026448c007912100fe004422d846d1f3a015c0cb405b800e29f2027c07f00220f5421891fb0a6215d474884088023010c77d807f001e448400c8fef00f6386c027912309560fe403c904d00de3e740728595224a127c0ee801101361ce4843874d00b501be241805700dd01e69dd807e809f449c0218efb00fe11342cc80b1000e010c77d9127089a00647f7803901da01e438487370e1a12f4020807f214201eca54866b03ba421c89284b7009e1d42021c0132142003c00c8fef000e01ec966920724fa006c7ce846f091600540218a29033e0684099908714f607844688333092101fe009807f223e003c89080191fde001c89180b72b061f2c38980911df600e474340918122067c02180cc816f0244850819f00863e740e081c3035e3a8c3b3920681234284080809080ff01fc28590a10122006403d8871004e048408f812680ff142c8508091001e448400c8fef000e067c05b8efb007203a403f90870b2e167c89291231d4607642a080ed2a1d02de28590a10122078c03d95a702e1024688f90a1209a0304071800f2242447c1e6849d01e2003c890911f209a038c07383cd093a10a405b80191fde0424033808d000e01ec0b183e90cd657f41a39125210e446c04889991d82449c13e90e7008a115c3e986f903fe271c88440e7801e44841e6849d122d02de826911f001e448400c8fef000e3bec01c80e701ea02dcac140f5a142167c75140f186a21ce2073d04d223e4284060c50d018102de3e387cb242e1c4c05b94a881c741340678469001e4484850807b08da11ac7ce911d00ae19fca56841b033e421c07180ed259a3bea071c1d500323fbc084911f2142003c89080e30e721cec3a6820903120b4c2a0912503ce279c25d912905b60b8488982b92211038e25e80191fde04240079121223e127403390a1011a001c1f4912503ce4b3477d8ea3007201e40dd8708819300443a087e1241101be0578865276d003e850859f2246039c00780c8809f036c8918efb01da018403d806f2236076c14780ff13d639fc884400f800e003c88e80e31df6552438987e10e1a03b403080e7009e3e74078904d10e201fc0f1801b210e022407a81d9018103d624b800f223a025403d92b905a6038425a91290ba20b6c8848547222611a4a4b40f181ce03a4003800f223a038c77d95490e121cdc1f480c081d300647f781070212062a073c00f223a001c07387092a92038c77d40e78a16003c88e87c10e6e0db488f851d00224492071c04f019b49f47ce404f801e4474027850b019a447c2cf912301d211cc1b6849708764ad40fd40cd819a03a406740cd809e1494826851d224a12c428580191fde03340d0859f210e448c24c809a809f00647f7804f210e0684066c59f0085013e043800f223a00647f7800700fe41340848597224a07740278a0505a6485488f84c907d214343a087c50f96039407393a11df6444c21e8283224d013e03f904d0b2e449400c8fef0212003c88e80072246013c064d215223d013e21d849707d214343a087cb2741) (q (ReplayFast.packedGroup 6 0x3460aa80151146026c44f8089011603441588ea5115103460aa809b113e00544518313028e021c04580f70436087c31b88be8137026c0aa8089011a021c06889d711a6064c4de84d91511064e0a380d102aa234c04d89d70112023404385331396136c54440d1828e104c105809b01a225e44e78193072a24644ab83a1126a221a0c9c09b028e066c0d940d1828e082c351808d0116069c10a81930c9e270c12486e70ac626c426c80d112b90856044808d09b6021c544420f91fe1d944a241a78112021c0d3814701120234a0c854b041e092429b89ac841f051c35186e70336158c4cf420b8416051c04d8155117a022404694190a9622dc29988ba84171ff43d2820a8137026c4b481550136234c04d941f0eae4b643b2820d802a24aa0c9c64f12f5026e0a381550112021c04d88ad0ab6031c4a288ff0eca1e8c3ae94230a6e25ca04dc09b018207b40c9895c8137022404583a1289e08343d1875d1cea026a106c155041a03040f688bf0c9e22ca106c147126a104c44682a30032051a04dc1550135082e0aa8089011622a4a2788ac828f0554466941f0eae4b640a3896482ab05544b2815513020054493820b11e6022404587651d4a1e7c10d87b3148a26a4327858913b9082e0aa80890116005449389651d4a086c10f959513b908260988ede836b350c21241b38c9e268a0c9c64f129d0586327896e82ab4d2400a85370a6a05540c9890e82ab0224046808b02aa23fc482891311fa030448e83f309ea246449586b707222724327856f0cae239c4844155836604c40aa88dd018205820d9c86303531944060888c83270224045897310fa26b447289510eca3a943d0821f0f3226c430a83c712710586098865102aa257207ac0f50eb648ac3f38161026627020b0c01129aa244a07ac089010e508c07a41478eca051a0aad4410ec9051e00a892681eb06a4079c12f002103263278d08816f00545fa409ba83e228a04ac64f1b5501a6324887f0c99019607582d7243a074202ec0ff00a737ac373404b870a2d2a024d21523ee122a01fc0652b7900de4f8809b15b604c45604031886a10dc0188500804b1b9412480c727c229bc0128537000d00961cb8430800f4f8422c8a6f000e00943f495dd099a100c283920b057e03d4079864d0a524d6c20f4025a7c2001c2cf85970e520c2c22c931701820a8c33e802502920aec51e827b04ca08cc32680692b8202da012c6e5018e092405e80250c9e36842408daa804b2a0c60c8d6f1d9635d414f8cce800f03040128037000e06d201bd3e114de1b9406380370b2e14242438193063d00dea7e8467049e3e22012c00727c229bc27181b507c5001e00382b70c860b72003c03f000e49f414182ca800f167c01f8621012a4f8422c8a6f0dca031c12482a306160b2c07a80f313ce197c107935b03ca121c012826f0c56012c2cc8ad908d2545412c86490cae0324003803705e24cb48a891550a1a415a01bd16722c23c6424c8049137d001e8a9916503fe001a012c30b059603d424393e108b229bc4f381e501e64d6c3728621018e092415186a7050e079c1a383a31f12093c1bb8053028e0f7423481070402195c02e85990192009401b808122ba45642869058806f3c0c8878037222d0096012834d01de4cb488690490a1a4442012c0810b0a0b5c01287871e1e128c78a405d84920a8c37288e91d9a035c010815505c60584a778ef103a21da496f92c10f0601720b0c7390e7e4b043c2805d91260c04077885a807f02549f0845914de1b94063824905464dac16082bb147a08a4119899710a609ec2cf82650436188439a803f0b322b6498b933500d20dcc36486492a96195c3178461019100fe31584e100ba141c1eb840d2b1a11a401f809f0e321c54386877304ca000c44991511e1208348a940af8a1e0a04315404b81e6023c1b7940d015e012c7c48161003e167c0d984311d8d00f601e8ab483f718f47f941e986264ccc92040f581ea06bc53741d783ae005400886510032038a0f3c015070d038e0608a5103ce07ec41891e303d2293452b8a550ca2282c07181ed149e43840fcc6571e65079e52a81f903ce29420fcc1f914a907ee52b92ff14a907e60d686270b52294a0f4c1d7002a295c52a81e725fe20cc00881e913e610142988a4a83d329540f38a570022194450592ff10661f943c5880901c607a452581f907e606b20fcc4fb025204d410d960883d3194423d8a0a83cf18a40d641d996061b5a0e7c6b3039d075e0608a50839f48ac41a90390c821b4a00cc63d039e14d40928a1b2082287c5068a09142a1aec1d28019099a26920e7c5370d46080c19581bb208218f429a85bf081206b46b2814b00120ed48d4900b0c4a039c21541bb8c7a06d61858360835b054452c8015035a29e45238011062a0e843c641ad835a29dc53c80150022087c507838b2082291c32b85b7147506b66248a791156291a07ac1e101e9033635780cc83430754ae2411591060452014c02d0051065e01d92a6831716bc12a4163a79e13aa0b0c22f047d05460608136804b00ec01281d0826f04dc660414f96064bfa0a0c48505a104de09b814f0e0e33fc6af81410f161ecca4a4141829e05045398d5f10d247bc6a385330b3215cc56b8d548283357c1a381511092213c3c5879f0f6e0bcc8eb930b0436) (ReplayFast.packedGroup 6 0x1c060813701ee177c1c590410cae193c0a08151839e31b20a0c00720820e2c185863d02821b940a882cb23aa190c145848e82a30e2c3339041061607ec31e82bf08f219342de825d1355050618581fb0282518207bc0c1026e18640a8800701ee0e0431e904116a6073c105c65720a1073e1d28ff1292505460a88b768367191c96841a7a4fa21049fe400781822b640d380c1026e001c0d641a782a22e442f081a71a7e160c6818d6302a22e446628219054a06a679986570a5a18120a8c0f70b7e05420d3c64f026d04fe15689d5027e5562046cfa3011a1cb47d5419b88c64ed20b5c2f91ccd058e35a83751e09013e0cd816b152a069c15281d910661e2c6908015185a058c66f92f125f2086c094812d1652013c5f041a7a08205ae6d28c931a4200546168163034e35b466f84f11652434c54a4163976206a40b58a95176200546168d212082058c64941a98ca2367a0b5c2a5002a05ac61641a78c9e066e0608d9e82c70c4c0cd832d065e40ec8f7821b0252367c6c3876f02c5066e3c587b307820e7c66f416b82d6324c0ec88330f16565410d92f119bd05ae3238fec82c7194c6b6411398fa044a0a2c16b1a32030468b81451a3600545f9816309fa0c546554163828a346c0608d1702c601b473d41638182345c00a8bf3043a08840cd8cf9061605ac68c81451a36188c35785a512e20d1c0ec883310721e2c405864f1a0e3ccc0b1865715f232ac68e83b70bae17d409583af083200fa0a2c6a30336030468b816b1a3200540dd863d04062fcc67c8409028a052c28186252029066e060909a82d7030468b96252121053e0b58cd681eb41045b98015167e2d941f98b75029e20cc3f2952503ad00fe07a834a8017002c01f41978016065a0c9c00b05f5008e005802282c3002c637414780163d2a09ac00b2515047e00593c6822b002c3d641018016249207ac00b0ded030e00580c28133002c37c403d8016211a007c00b2551001e04c803d160600540c3851310661e2c3cf80f5043e001c00781010616080c1cc888902c6261c34782930536401443a92f9072604a40c081ca82032e4c5c78b770b662d92007c60725f242bc65d400781ea02645818015000e0a749f08cc707ea2c3a003c6010d4e026407a8221043e2c0c0c38513107a1edc41d87471062478c01e800f0d9e00543568101029214c427281151e66001c32b94490bf904565bb8ab3025a53b457583c4820347cc1828b8f0b662dda04cc0f50ca20264353803d001e1b9c08088330a6247842cc4099807a16fc5818015022a303c601864f1802133408f83ff180e07b423080990671047e00a81290c0e04d437e4115960604540a792fb106618740988cba822b352c0988fe2807b061c10d803d0c02194458180f50a26040441940f59606005407a41018f1618749788305112900f60c3821b0b7e2c0c00a8101007a144c4198651168644f45c4403d8546080c18581630812045413d826504fa372c7148e39007a000a08ace511c6a390413a82611bb200f47124101830e086c58180150c0e144c419861d01eb303c5f784d329d903462fe899925e501be0378d30818b10bc1f882c48177005460a404f809e494c52240b59a56005461c80b51b622a7412d86d5106620ec41e87590f161d1c3db80bb166a52d4096812b2a623e140bd83c11d7a076c16c821b076203a43d3874d2592040205dc0b5017616246d640bb817619449f08bba817702d46d88015153a30e48578d8e816b34ac29a8d9d153a410464d8a5d19d1026e09885aa811b3e8c25782a921e5022e23b953a81131a249214087a79603f47ea407994ce01e45418d490b5e01e454186530bb2287203cc1d7010e2a6c00a8011011216245018079018a2a3a044caa903ae021c54d80150022022441b8a028113075c1d08aa1002a00441558340810f021c50e80c11e15021e0f680c11e0102162c48ad48017021c042883303b202344b4820d0116026c04491d70f4248ac04392f7010a20cc35987972ab202d400580bb01a2406c81d938881a3022c043809b0112475c3d081cf13c102260428833010e1b5c00a88f901160224752821b2b26064c49d864f126d02360439437010b05843cf832b0eca021446e865101ea0452042c19b0656051c3cf80d1043602147138114810b051c0cd879f0eca021c353808500da14c44a981f1011a100c1fe899712960f743fd81f9069d02363cf87650ad21fdc3c58089011a047c26a81a681a311a43cf8765010e0cac27987f70f162024044808d06620cb481c81290d0e1a2449780d1160604542e683e7023e069e2a4895683371e7c3b2832b129e194c46e864f0bc204520c9c08700da24ea0a3c14702c300543cf809b0112022c47e944f1255051e04381470f3e1d9485780870d9e038a0a3c79f002a25443b2890e822b214448e40f5ab2a23743fb878b0112023410d832d0ca61a244a78549264e11844ab40d1929e04544a8409b810e03044bd809b00da058204dc015010e26140a788330f3e083a043c09b01ea021c00a88d6810f03d404d886301ea026c06881470112021c09681a30eb648aca5a904111b103d60d480f501a2051c0448087025a19440d1875b245652d482080c1127503d600a80d1028e14d407a8537121d0556929930a81ef194409b40d182aa03444539041028d))))) (q (q (q (ReplayFast.packedGroup 6 0x15602a80430ade195c228800b0dc21b8c35386a90122163202ac023001600ec37086e30d4e1aa493e8279012203a40298de9000237941368de705ae2482029c6a70d52052a021c02300161b8437185a101fa09e40d385fd0291008e35286a30d4e008c33684cd000e39042048e390cc60cd2011c00b00761b8433e80231c7617fc1e789e9003e481c2d040238016001c71f843b1c724b34700400b8086002c02a8dd1000e008c6e7843b0b2a3752011c6a50d4e102402180551ba2019c01d8dc90046034c2418057120219ec6ea840f00ba58040298dd3092a00ec6e4868f01da0bfc32640ed801600ec37182a306120b2400781d305ed034e01180430d4a1a9c2048469007637246dd80d31bb60b6c49096011b85034e6dd86a50d4e1024234803b1b921b84336848d07ae42d46e1892105aa190c6e34023808600ec011867c8087010c02ac00b0b2a002c01d867d0cf614742bf4043800e002c0218055089210fc2ca8e5280ab001c35286a70812002c2ca80d28087010c00585971c09010e003800b088613342cb8e0680171a9c3528043001613342044043801603b42cf80ef000e015401d86a70d5203dc21f844b099638146ff8e0b008603ac3368df31c1a077416d84a701fe37ec0cb817910b23e3c6f140ff800e112c13d8e0a81ef167c70140ef8016167c70440ed8016167c70040558016008e2cf8dc08017008c6e580232c2e01546df85251ba237540058dcf01bb10ec003400b804601546df8dd51bae126402e86e10d4a1a9c20484ef0b4211a497384c526ba37343ed8dc503be002a011d61700aa00ec33d867d0d4a1a9c030960d01ba03bc0038443089203b420484ef08b611a40a88e551c5e4b9c24c8e4500461312077c03b0cfa149472980071cbe128c71f803b1c66583437086a50d4e10fc72685a109de4d7497381c91c46391c1a3810125be074413d8e1481db149406940dd9bf206f4003845b089237da011c7db05b2008a02ac0552c2d034e7258e4d0886373a02ac03b0cfa18cc0a981bd13b6034c06e805503ba397c6eb81031cb9037601d8e331b92040c7184055807619f43198153037a276c33d80d3079e007c017850b000e018c02a8dd51bae374c02e846b01ba014e16b80531b89037624c811480ab1a9c35484491cbe396c24f80551c46047c0bc814d1bdd034e01d867b0cfa054c0de83cf003e00bc22d850b1c9a373c7168e4f09320774069811f1c3a09bc71c40d38d4e1aa40bc814d1bd9017601d960d01de372202ac26f1c7d014e1378dca809b1a8c35385390b2a06f2021c6a30d4e149429c403bac2e00ec34686330086099c4634043807618cc352868d0d4e3904aed88c716de001c1348dcb089638e423b840880771a3c2c08043009a00ec07d868f060e0a6477b845e809b0a0c01d404380760a0c06d803b01f604dc37086a50dc61a8c35386a904fe010c029804d02d2050402e40538b1606f4041801f0b4d010e3468693293900ee09b868d0d261a8c02a804302de0a9403c80530436072c9ba80ed1c4a376401d80d301ba05b41be88851c15034e6ec83070d2228e424980d31cc6051c72b944d0be20d8c7328e490ce20b8c0ef961502c23982076c1370d460154021816f054a01e4029821b03964dd418380f71b8a00ec07680ff1472051e410829681ff1a3434980dd02da0df44428dfc81db142c3488e1f11ea11143388e2301da0ef471084b50df628e207bc1370d460154021816f054a01e4029821b03964dd42f485e501ee05b41b18a3901a603fc01d85251cb2391472a867105c6077c0a38e5281ff374425c8dda81ef1a8c02182a50bca17a409b830f00aa05bc03c80530436072c9ba830b0d1a1a4c1be80b31cb226640de405386161a3434981cf00a64dd41398e0f0bd217947098e19097228e40b6837d03ca37ea029c6e10d4a1b8c35386a9051a372c00184d10bd251d471d891500a5010e09b86a300aa0c1c185868f035a073c0218b030ce2079c32494850519015613b82810395010e353830f060e1a8c18586e10d4a1a3c37186a90cea073c0208b0303ce0a64146804309a251d402980ff00aa063c0f580f700d1073e70b82731c8106b609b821b03964dd45818281035a167c70541ad8cea39846ec81ad000d072e37086a50d4e0a346e586731c7e001c22484431c7238ec20489db11da12320d6d61526ee1124728416f86161a9435186a900821f54ae68e1682a338fc2218e3a826f09ac133826905d61b8435286e30d461a9c3548dcb1c82010409b825d003a00b40a6805301fe05046fa8179076a002471b41418dc605bca6080dd039504de13382690d46372c12f8e11007609ac720830f05d6142c58182a5026e05b42928e3b0bc611147218671048e38fc71e80ed077904de349944b262e380207bc54f1c6d001e0a880f7024a001a07bc0f718ea34040608137002a302c3288b8f01ee3584003864f1a7a0acc0a040f781ee0546820800681ef054463c8d0501ee005460781cf07322c3c6638861126a06b20e7c1510d7a073c09b85a5002a303c00386a328c2193c6a0856d247e15a458780b5077e352a0e7c0f70826001a0a8c007018204dc07b838b2082195c0e781bb0c9e05420e7c1cf0436001c07b904118b600545f7838b0cae10948e59492839f030409b80f70bbe073c0a088b0839f) (ReplayFast.packedGroup 6 0x894151846109bd04063d98100820734bc07f82ab25b60ac45de4101a92a34ba07fc1550fa103de00a8c3c81df46248c28541211503b60608408819312e400540b79d9215047a1404f809e02dc0608d1f0ca206ec5be40b7818202da027cd23009e297a05bc0c91a3d013e05b80ed009e347a076c12301d902de037801517ea0764419878b028a04c497c8cac809f1b3c05b8d2301da07dc02a804f1d162df46568623075103b657d806f002a2c0c5fa812d298e32b2005c00b065103a6005832280d7002c03540d9801647b2069c00b0dcd030e00595ae8177002c8fa40b580164f8a04fc00b0235025600593b6810f002c350406f8182008a033c217000d014e3278c7a8047002c0298023000e18a403e80670406193c03683b90279019e005802300da01f410189b280ab002c10140538016008c03e820300da1c92011c053004631944088cb100aa14c468f40559a6247849398831156e01ba029c015194e014c61f86b300aa3fb47468833106220f4022879f0f2a1edc09f8cee80a73e54653402380ba013402e802300ba3e54029405d80ba019c51f8f9514c5019e02a883d0f6e019c0a294dd1911019e02a809b106501766508aa318ae365202ad255129900ee06080551a4e00ec0038055028a0fcc530806718c632bc18d801522b62fda02bc62b000d015602a8057002a030461940558016015402e91f500ae02ea02ec0570ca200545a4405780ae00ee29b803a80af025403380c100ba362c01d80870262025429a8ee700ad0256328809481330c4c1d2878c812b00ec04a80990a6a2eb204cc0b5012a019c5ad83a5062600ec043923d0a6e1e5c5cd8ba2810f02d404a8a17010e194c53f4087812a285c01d81d7010e087c4d382fd099a18f433e4067a08200ee05a806700aa030c2c4809925fe027c01d8da8813f019c061809f00aa162464b8ce50636349c1d2914905263a141c640c38016027c033806d0b7e01541018238813f019c5818095013e2dfc4558b6c813f019c0ec80550b12194404ccd27085a339204ac00b04060152048cb031155019e0338d75012a17841ae806780aa019c2c48daa80cf339c05a8d29074201543288bb90556005461b405580aa019c043c0c11531019e3288055002a0044033801900f101ce1f9800680cf019c03e81d9107a015453081d70a5a02d2033c0c11532015602a800680bb030464b405580aa021c0338d2900ba04b467389070169019e02a805d025a096c03380911d7a226c7c286d5140e54c4a97821b05b220cc418883b062e0c6407487590fda1d1c2a1817f02f60cdc039807503b6068c0c6874f0ea64a5439d80990f52030c0b28417076215dcaad40918182349a033c25b00aa0174096807d0c520764965883310761d643c586510c3a1d1c095821b044203a40bf817b00ea06ac0d2809f03aa11c438a405d80ba021c00a8bf7186e096c7c282fd0a6230a40608c33017600541b092f30c66195c1a78c3480bb01540438015049a01745fb8c37183e096c30486d5016a20cc41d861f1f2a1d643a381a502f60754087945903190176043805d00ce03046d5406780aa021c02e8d8d02ee339a02ec05504b602d492a9531106601742028cd480bb03048578d8a80ab01740438b3300aa18843148b2f0522508202ac05d010e2ccc0c3805480bb021c0338b2516662cc40608b2f0ca2193c1a78ab903f22c4202ac015159a017402a40678a62021c5998015159a019c77c8b1a810f021c29b8067002a052c29a80910dba034c6c2809b0e8605ec0bf815300e20e0c6488313214e0f9c2258fe70b3e0462069c0150a6a14dc0a5808700ce024406c806100e601d41c180d30e861ecc3f7817b02ba055c0ad8c63190e2b748b5926120c61a0426b87e30fd61a1c18b875f034a06343a78755252a0264401841707d60f4cab5849f0afa030c1d383c081b3005429a85370296021c03380910dba05fc3a1903f01a7019c3c592410fca498464340919fb229bc2cf80911d264b3490380d9094902460389489281e5632043d041002a14d46148acd17a6057429b8c1f049a414ca6a405580aa01f464b4067825a04c458d405d83662b7202bc0c11b350156021834700fa00545fc831315fe1acc1224053802a2fe2021cf95068e01f402185df0d6620441aa953480870d1c03e8f9500860d1c8a4829310221e74677404d802a30fa021c34700fa36d201dc627000d008e00a8bd48017008c005803b008619dc13e82852c2e09c472180030a4a014c2f88e3a8087010c011803b009a19ea021c0430d461a9c28e85388087008c01d86770016010c02a9617010e06f202ac5df001609f4142827100a7002c01d927d1c2238a40018daf1bbd010e011803b0cf5008e02b80430046002c01d86e10dc61a8c35386a904f249f4048886d00a60a14136828b00a9015e021802300161b8437186a30d4e1aa407c8279259e020c30d927d00a20a1402a886d0ece078414c405580761b8c16886e10d4a1a8c3258de51bd237b400085c9055e2ef2021c023001600ec37086e30d4e1aa4021827900ae0174967927d050a0b446f08e351c2e192c157805480bb1aa42ed40578cae008c8ab839d0016010c13c927d050a09b49ba800b00761a34349834716064c7c1be4055943e2eac0988b4c8087010c2b786570d4a01540d8866306a9)) (q (ReplayFast.packedGroup 6 0xfe0028c448067001459e4027800a2eca011c005169500860028ad2802718940034005802a004c0028c210045004e0378187004600140218149046a00cc29880210b82009c01180050086052411a855d004201bc5818233043600540ca840d00ee04742ca8bf900262f9a019c021000a010c0a48235004601bc0ec88330f1614c411982290436005401d833f0ac600cc0c5812906622b3c615803f187d00ce0028043029208cc1148023002a158c30080330c9a01a401788528087008c03785e12c4a3ccc32b853100421704581815f004e11442b780250bf9009e0108005002a2ce46778c3f2a622a8a00bd2e100750016011856b01a6001402380170b3e056200bc69700de1b243658047002e17f403780470d2a1654050846108ba155a00bc047099a53942b783030076048c010800700de076441887ed004e010c3428da324be36d2002c023002e13fc01193e1004601bc023801708060ff400a812301d22e5c00289ef010e168c02d81910076009e091802300de0764418856b004214c40698043009a33bc04a8da2800b011c091802300de2c0c2b580210126009c04788eb0ef23ae4338866d0009005e0118531002d016e07487fe802f008c023806f000e15ac02d84cd0a0a57740af807b014e49f40e281c1242a005c05795df01a217f40168251064a1a5c05c405b8fd2011a026c12300de076441891e3002a00845fc8c2b187e2b9c5f34047804614c4011856b01a60e6409188b90087008c0378187000e0e640ec88310fda20e43e68b0300b6013402e841d277a00ec27188a5060608ac0238a3907ce010c25e844e808f008c27188a5060608ac51c8047008501760378021012234b2026c015004230ac0268bae80b7008c0378187000e00840ec88310fda20e43e68b0312be337467593bd0076138c181822b1472010c25e91d307ce011e0238595036e04e2021c06f030e076441891e30d9e19ec32b86671a4a1c82011c0430bc2008a021c0210086298c5518a510742019402e404380d6010c010805a80d7010c857806a80cb2c0c3e740238182008c0ec80650042345c6ca842d029d0196032805d8086008402e40658042010c032813103b220f43db88330f1628645518a511cd24bc4158930a80cb0764419878b1dd6010a026c0211a3e14ac66e40438042030400a8bf9002a0084060804d008601945ea404d802a0084026812317cd01363678015033e00840368085009901b600a80210c3e048c5fc406b8042335c30f814480cb008461f81d9107a1edc5f3949517f100fe0ec88330fee00842b9924703062f9a019c2bb07320522010c64f006601fc9f0807d004200cc03f803f0292086c5818d1119524bec3b68bf0807f019401f802119a1019603f806500aa008403e814915e20762032c03f0042005460d403f83de4bfc41e87b7292a07bc97f88330066008403f860100aa0e540a48ae917be086c30e812d03ad00ce03f803300aa01f2019c01503b220cc01f821b0f160084327803317e24bc46544033804200fc10d81d91066193c3c5803318364bc46684033807e01940ec88330436193c3c580210d9e01ac857803280d7076441e87b70821019601f821b0042193c0ec88330f1630449788cc8807f076441987e5000e00fc01d91c5028a0084581864f1ad622ac664403f80fe00840a4839900d500ce97880e2804301fc03681d910662c0c08580210436583c1f380d9058e1412010c07f061600cc0108360806701fc085832b00da16fc367830b02760eec0c381f1000e133406c81ed1e66094c20a82bf0cca199ca4380a9014649f41a180e10c5600cc4f785390966059c086402182160cac03f830b077604ec036818703e2001c0ec88330f160d1c15186cf04de0a142b284cd01b207b47998253082a0afc3328667290e02a4051834301c200cc4f78539020e059caf2810d0252141c30e95e70042035c110808105ae019478683ed007d04362738205024e25842fe401383b220f43db930b2196004a085c07f03da01fc085824901b1042e00a806d030e01fc18581d910621fb458180070216310c61885a51bba1c12085c03b021622ac5f493bd17c5042e5fd93bd009d03d62a8803a8167121c01d40958d6207ca03fc10b022a076441891e3012a001c08c84cd00fe1ab40ac81870bfa02cc2b786eb0cae19d433d82010506524203fc119022a194403f84cd189a001c43981d91072202c4188b03068e043c3f2878b11ee2d3497892f9044208740c38bc30d5e1694aae810d01ea14c45da834f083a13742fc82e5007d03d600385bf06722eac8e2803a80ff046408a86510fd2001c0ec88310fda2c0c5ba80f516d207dc03f8b7100764ef42988b6a823304540ec86510e4a0d142df842d117104562df8022821f16fc41981d90045042e00a839b01b20054327807d0292086c0ec88330f1619441f2835e82070d1c1d68d3681ef0fbc00340459a5e03dc0228db719da0a240818da11d421adc29e86ee820733b4022803b00f214c449f8d92820304bc82d94d4808b0a246768045166e03dc49a8aa0808b01142748015187a015426f8db7256233b41448181020501166db8da119da1adc69783a1008a3fc43774045802a30f418a8d2f074215840cf853b0ade15e4080878b0f3e0cbc196936d071e042c02281ff030206242aa874f0ec6) (q (ReplayFast.packedGroup 6 0xf40298a8b0ca20062029c0050c7a030403c807d0a160514869812d1912014c03a9487191602f4009901c80eb039c0024053800a0304644863d20a2014a01ec0150d6e05145e78011074a057404494dd0aee15e43da87b10e8a1e646bc91e302fa0d5c1a980bd1ebe01d418e82e50079021631a811e80fb005403e40818a6a001203ec0050a6a01f203fc383000901f60a28d89183a2a1c096890719a501ee00a8079028a309c647858d128e336a03cd041000901de93a95d11ffe0464801406f80e6429a035c63b000900a622a802880d3031421c40659d26046c8004047824649d4023402d805a134443b405f820e042c7a6404b8096045408680071e81012e0258f4901ba3d4202ed1c7023a3d6a026c04d00ba017c0328107027e3b3a032d1bb0a82424a02fc115021a02da02ec05d022a04347a3405d9eb2041c8df404d825e13e408c81468097046408d91b8808f3ca4012c123004a4652022c43500ad010e2e28e6e806749d4ae89179023245f2013cf27231241847da85e72319009608a91908043043c860400f8c7a00160608021004e003c00280330a62193c051807f004a013437980e08043003c0518055001e028c0218020804f003c0354025804a003c02e83a1009900860078005004201bc007800501a20094007800500fa0522012c00501c6003e00784cd0fd201ec0198569008e00142988079002a00841ac8027061608041b086570c4218cc069828501c202bc0128105025a169406685f50bfa2034409856f05321e2c3f9808125f2017c048402780f21334019853101c2180409680250bfa4e5480091910a0e141493e814c801f005403280330a620114013804500d201e403d80770096024c0198569008e001435b80e9015e049c2d284cd010a1d0c3d9880d02fe05ec1e083c50bea01d40ad83a7001d02163ac87f70356025c24684531f92022a03dc07b02750196032800480f7001402a807b00cb1944032407b8066021404a853100aa0114013807b05fa1adc1d08047000a03a497980af024e195c2d2880f0dd902560028055029d02160cf803301c20014328806880d703440024047808e01ac019819f01c1011e0028651027600cc29880b100d2011c01380650d6e14f4377856f0ae62264059407b8c2203fc2b78573030202ca035c01500d60014071806b000a0524010806b00f60014068807d874202e203dc06b000a01be327804c80d701ac0028651006614c401380bd01d202ba035c0330a6201bc035807b00fa18cc0198531015e02f40d4804e80fb01ac019853100f901ee03580330a6201ec03ec633015101ee03d803300d614c41d0804f017a18cc057407b806614c4037c091017a0864057406b80d602bc18594cc80d700cc29880a7017a02440198531009e0e84066852d109e082c376405f817a144202dc0f72445010e03780c68067010c0199511014500ce02180950066010c02d806b2b2a017a035c05b0066010c11a805f800a193c042805d02760e840cf80d680b7010c02d4033808600cc02dc06b00f900ce02180332b2a0282019c0430436015403d80330c9e016c00280210b5e017c9828163015d003e32c800e81430014327805500f50256026806b8c9e1784002405b8c9e001411e95948087010c06080050ca2016c0358065189a2d1c229808b09b2001403986511e3a02bc2d286b509ea1a2c0c18315004221cc03b405b8182001406c8043043209241ca80a1015e3ccc01080cd0cae0c540a8814500b60254933415180e633cc01040438182001406c81510432092405781271e66010c04885a5019a02f432b807324461ebc2fa4151818200140a7c651008d03be077811901a9048e091810f000e3cb2091c1231e6105360a68f270236460a0a6c0dd02323ca20a4c64f00f5051e84b91cf0a8247320a0ce9b2046043c80c413f9ea615047ac413da30e3cb408e9190825304a48cc413b802a0082011c02306f104e680381391ffe49d4800810f000e3a4c9ac90028273043408590032ba2400209bc07312f902260449230825f3d747688ed2825704ac86c90e3021e3b92095c12b0236001c774412b9dc2045486e4129a33a15048474127815e004c00241238236467a08fc5390c261b7a003c441000d047621f80068237110c00341198892001a03ac075000d04562268006821f1114003410d888e001a085c43d000d041e2258006817b107400340ad8a76067201dc5530075023e2aa803a8117118401d40818b0e00ea037c55b007501b61eb808a807f16bc0cd40238b7e02b2010c0210046194401f402180420204327803f81820012010c03f004207b40364021804201bc002865100aa008a037c589004101b601d819f00da01bc1d086f3011e105406080d9017a0012074c4cd0331038e327807c81c3028430040d780fa16ec03d40d18c9e017205ec64f010102e649a8078808b1944002c0050089012e002804a80f3001403c40b1800a02c2057c005054902a600281b8814f001416140a3800a137a050c005017902560029478812700144774091800a3382047c005185d02160028d688103001460c407f800a35ba03ec0051a1d01ee0028b1680ef001455e406f800a2ff2036c00517d501ae0028ba880d300145c14065800a2f1202ec0051b05016e0028d98809b00146674047800a2dca021c00519b1) (ReplayFast.packedGroup 6 0x3043288bf8805f014c03c8bc9002205145ff80810122013c5f8805b0fc61e5469d8bda805b014c03d402ba602306a014c05300d1002e00a800a8007000c013c01d0cf9002e255800a8037003c00d402381ee456a00dc0790cae177c01586750cee008c00d91430dd20ed408940258a6201cc0a240238956276c1f084328003084400040218402000200fc0870001007613f80008037099c000400780c2006c00381151d2d006e74f811b2039004e009810d021646aa009d1a7000e4692006c00d0026043408c8f3e80273cec08391b2801b469c79a81152351002603084f70fd61d240bf800902324052004c061022a05fa002c00100fe00543278651001e002446d8b5501262d741008565099a02043328667091201045ac8053000a004c486814b006e240a004c00100fe16fc00480911279002632780010126022432b807f012232044408c4a8007000403e804b00b9000603c803b0182000400a800f01160214ad4817502e600b406d830b0d05000601d80010102000c27684371d3a00cc792400380a60054004801b00020204001800d019e007a006c01500a600240a5800d064247a49d4400380a60054004801b006e163400080810042000c00e8009003d008693e801523aa098c134808d059624ca00fd17b23d24ea4860401d885602f42f8925b009d006e00a80530012052c040800f0271000600a80530012052c040801702723f140008e9300ee00540298009002e052c04081391f8a000403295910049000693e800104fa0a0c1388fe91fee061400140178b1a00dc1d2850301e203cc0a24009801e0ed400d8009002e011c2cf8824802f002400d80470b3e1654040803b24ea014c00a91d102d6431c0368117002e008406a401b807602040048053002a006c00e800f00c61a5402a85d5003e47448ba805910ed007e00f805700a61334011401fa316460c0878f26803b57444f494e48037002401d8053010200542cf801d00363e3c022401b8036167c01d80810012014c03580b5003e485421b848b1d3a0c840119178803f167c00480568037167c01285970012159c040801d003606bc02b921501de023a00ec59f004a07d42cb803b0ace0204031804b0d2e485421a8095005e02b4026401b8b3e00942cb80090076159c040806b00ae48542bf84350062122c23783df000608c428a809505c6019c08c807720c205e4013400980360024040803b09da49f40299359022200948f4917b000e45fc03580350811006e040803b09da49f42b38053002a002408892cd019603ec0e6839912d6050c4bf80290541002630d805301020ed40048283095a047c00d801f086a037c01f8025003a050c0da9182807f12b400f808100a60a0c08f843504d20ed42cf86710156227485e4009876a01c40298081001216542cf80fd0106007c8fb90bd06ca00fc0da90612312143404b400980124b3c00294e4801349f43cd8008803b45e406e917a8013009493e8009013a28f400e4009876a014c0049179021a008c035917e803b49f404e9207003a029401283b524fa014c00a805f22f23ecc7fe90f908e62d140988b9480bf49f44b5805f011a11bc15086452a0902761da808129ca071c85e8e7d08de017a033c0531e4e3cbc2b98066808f014c040811f008d025e8c181111e51025690a89e501e90126024884317fd00a6014881480bf040c1d68c84805301ac116802880bb025402f805c812b3d148e0810f23690016414800481270494002401980320012048c1bb0009022e92c800481130e2c002402b80560012043c6db00090216361800480fb1b7400240638dbe0012021c5c7008501860408061004a0a14031867c80c300140318ffb004a0e0c74d806101d61b748118141020e404c93a83d50e2e503c2ef90df20423a7481281932019018e0028025050214d429b827f1d36408c0608141020e485480983d50bd9014602880c119121944327806316ad01d601e8b1c80c702ec63d4051807a2b6a024c857251901062938a750b4100e601e8ac8806b1e6c02884ef102a27f4a674025800a009400a80352006014c861803914de14d403e8437019e464201cc005007218f400291872186014c012919f0082042c08391911e5a49f4903801b003e037c0118075009100e68618053006a400c9668f2d00724b34796819f004a165c0428fbb28ae070c0d78062810b03949d8870b2592027423480ec80fb001429a8084807714bc0024035800a14dc002803b002a3e3c01a86c10dbd00d6002803b006a10d403ac6c30dbd00ee00280150076461c01a80250c7618d44ed8537029624b40114035802a464401a803b00ae4b3c861403b85f201f42594035800a00940918841207e00248f4917c804b005401a8f2d0076081c0408075242a04f417c84b3004a01f600286d90b9e027a03ac015218600ec01a8207037e165c9f780638252023a01dc0050a6a001486181e329b605c453a81210a6e00143628327010e430c01a84650b2e167401d8129242a04f42e784ee806b430c0029041000a03e429a8a75147a210493e80830222419487d9003003e00d48c38063021214dc2cb919d03ba01d48c88085086901d608583c90946467c13882830006459439a81fd05ae04d2029c537000900f601e8015184e01e4647807d06d22a4201ec005002a052c03c807d0182)))) (q (q (ReplayFast.packedGroup 4 0x64006800b0002004e098831300dd0046029800302890036006800b018201e45518a631a72006c92d400d80a6002c060800d028a000c6ca400d8002002c0608011001a02046d1400d8002026c060801b00f20032008c6bd0626135c0ae80bd173602fa005c05300f203040058ca10002322451f801b0136003642488112925002e029807900a200040058079000a290a005c07300f204c4a9287eb0f264be40028c588007006c9324001801e014c00180010182002c20480290b3e052c7ee80530182000400889928007014c060800b00521024000814b0022020403c8003242a003400b801300c2405494b81151d2900360298079001603042048027076a0032001c0530182002c20480028027014c060800b081200040a58079005e00ac00b89228017014c000814b0022020403c802f004213342b283611056195c00e9215000e163493280368003014c0408079018200043f48021099a0d84846801f003a01241da800d018603242f682370255000602980c100521024008808100f201241da91a9003e024c000912b0026002c8d285e906be30ea009c00d09da004a008c05500a602040088079007200c45ec8c3102022b52018c09101020304609805300f202048e480910072030401480890cae488c3f191e300921bb2017c02f1682) (ReplayFast.packedGroup 3 0x27fc011831300f22b7a004c053000e01d4001800d0012024c54f400980a6052c45a800700ea10240008cf31fba1a24007859f00110036029800301ee024c14a40078126003c02984cd000602041b08213003a10ac0a580068017014c0058145000600040068093160201e40998a6518ce0c4c4f18011009d00360cf8093001900460298145004a429a006c053028a000c0008cb300f20c5469a8a6518ce227435c813123de277c0f485c30f1243ac3ca876906ae1d343c881a08017000c0498d2c800700040058313001a000c09b80530022194401680551755000e005801700a6051400180811b11005e00680010ca2)) (q (ReplayFast.packedGroup 2 0x1c5ce80231435001e02a8006802f000410f800b0026001c05d80030002082450d40138002000c6da8ca300262a9a008c0531915003e0298ba6801b014c6c8400980a6365a003c0530012001c20480010296003401e813300e6003c0219014801b0024003800301262c52004c053000e000403a80091626) (q (ReplayFast.packedGroup 1 0x24006800b00f20044932865701121944007400180f2000400580030026001454f820919390016009800500260004005809900020c4c001821f002e) (ReplayFast.packedGroup 0 0x2a030404980010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32279 : (runProg 6 (evenMask 217) (s32279,get4 s32279 0) p32279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h93 h96 h100 h108 h112 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32279 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R Z7130 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4746 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5352 u100 100),Z1755,Z1755⟩,⟨Z2646,(R (R Z6310 u16 16) u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u84 Z179 84),(R Z4014 u76 76),(R Z7299 u16 16),(R u84 Z179 84)⟩,⟨(R u84 Z1014 84),(R Z4853 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1961,Z5459,Z1961,Z1961⟩,⟨(R u57 Z2940 57),Z6726,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4264 u96 96),Z7541,(R u71 Z369 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4986 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2166 108),(R (R Z5593 u96 96) u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3333,Z6811,Z3333,Z3333⟩⟩,⟨⟨Z599,(R Z4463 u96 96),(R Z7740 u28 28),Z599⟩,⟨Z1424,(R Z5242 u96 96),Z1424,Z1424⟩,⟨Z2427,(R Z5746 u127 127),Z2427,Z2427⟩,⟨Z3546,(R Z6902 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,Z7164,(R u65 Z25 65)⟩,⟨Z884,(R Z4784 u76 76),Z884,Z884⟩,⟨Z1787,Z5376,Z1787,Z1787⟩,⟨Z2666,Z6426,Z2666,Z2666⟩⟩,⟨⟨Z288,Z4058,(R (R Z7413 u16 16) u28 28),Z288⟩,⟨(R Z1070 u93 93),(R Z4892 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),(R Z5498 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6748,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4294,(R Z7591 u28 28),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5019,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2222 108),(R Z5620 u96 96),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3382,Z6834,Z3382,Z3382⟩⟩,⟨⟨Z657,Z4518,(R Z7762 u28 28),Z657⟩,⟨Z1557,(R Z5267 u127 127),Z1557,Z1557⟩,⟨(R (R u112 Z2504 112) u128 128),Z5805,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3593,Z6964,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7200 u16 16),(R u1 Z41 1)⟩,⟨Z915,(R Z4811 u76 76),Z915,Z915⟩,⟨Z1824,Z5410,Z1824,Z1824⟩,⟨(R u117 Z2758 117),(R Z6562 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4100,(R (R Z7446 u16 16) u28 28),(R u7 Z316 7)⟩,⟨Z1113,Z4937,Z1113,Z1113⟩,⟨(R Z2052 u48 48),(R (R Z5526 u93 93) u100 100),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3046 121),Z6767,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,Z4364,Z7625,Z484⟩,⟨Z1337,(R Z5195 u96 96),Z1337,Z1337⟩,⟨Z2310,(R (R Z5662 u100 100) u127 127),Z2310,Z2310⟩,⟨Z3430,Z6856,Z3430,Z3430⟩⟩,⟨⟨Z692,Z4598,Z7810,Z692⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5305,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2566 54),(R Z5970 u16 16),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3642,Z7020,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3982 u76 76),(R Z7249 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z4830 u76 76) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1905 117),(R Z5434 u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2851 u53 53),Z6682,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z333 71),Z4212,(R Z7477 u16 16),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z4964,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R Z5557 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),(R Z6786 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z515,(R Z4403 u93 93),(R Z7689 u28 28),Z515⟩,⟨Z1372,(R Z5221 u127 127),Z1372,Z1372⟩,⟨(R u126 Z2384 126),(R (R Z5701 u100 100) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3489,Z6884,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z733 71),(R Z4691 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),(R Z5330 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2616,Z6094,Z2616,Z2616⟩,⟨Z3696,(R Z7076 u16 16),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R Z7136 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4769 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1759 u100 100),(R Z5357 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2652,(R Z6338 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4020 u76 76),Z7323,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1018 84),(R Z4860 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1971 u118 118),Z5467,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2947 57),Z6732,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4271,(R Z7568 u28 28),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z4992 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2187,(R Z5599 u96 96),Z2187,Z2187⟩,⟨Z3351,(R Z6819 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z621,(R Z4470 u100 100),(R Z7745 u28 28),Z621⟩,⟨Z1461,(R Z5248 u100 100),Z1461,Z1461⟩,⟨(R u112 Z2432 112),(R Z5760 u127 127),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3563,(R Z6934 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R Z7173 u16 16),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),(R Z4788 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,Z5382,Z1791,Z1791⟩,⟨Z2680,(R Z6494 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z292,(R Z4067 u93 93),(R Z7420 u16 16),Z292⟩,⟨Z1082,(R (R Z4903 u76 76) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R (R Z5510 u93 93) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6752,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z440,Z4308,(R Z7596 u28 28),Z440⟩,⟨(R Z1282 u93 93),Z5024,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2233,(R Z5630 u96 96),Z2233,Z2233⟩,⟨Z3388,(R Z6841 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4547,Z7774,(R (R Z677 u30 30) u46 46)⟩,⟨Z1563,Z5275,Z1563,Z1563⟩,⟨(R u57 Z2516 57),Z5823,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3609,Z6980,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,Z7215,(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R (R Z4815 u76 76) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,(R (R Z5419 u93 93) u100 100),Z1831,Z1831⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6594,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4113,(R (R Z7452 u16 16) u28 28),(R u71 Z320 71)⟩,⟨(R Z1124 u118 118),Z4942,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 Z2059 120),(R Z5532 u93 93),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3059 121),Z6771,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4374 u93 93) u100 100),Z7634,(R Z488 u76 76)⟩,⟨Z1353,Z5200,Z1353,Z1353⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5667 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3439,Z6861,Z3439,Z3439⟩⟩,⟨⟨Z700,Z4614,Z7830,Z700⟩,⟨(R u1 Z1663 1),(R Z5314 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z5986,Z2576,Z2576⟩,⟨Z3649,Z7048,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3990 u76 76),Z7258,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R (R (R Z4837 u76 76) u96 96) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,(R Z5441 u96 96),Z1924,Z1924⟩,⟨(R u120 Z2858 120),Z6714,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4230,Z7492,(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z4968 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),(R (R Z5565 u93 93) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3231,(R Z6791 u16 16),Z3231,Z3231⟩⟩,⟨⟨Z532,(R (R Z4419 u93 93) u127 127),(R Z7695 u28 28),Z532⟩,⟨Z1377,(R Z5225 u93 93),Z1377,Z1377⟩,⟨(R u126 Z2391 126),Z5715,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,Z6888,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R Z4707 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1713,(R Z5335 u93 93),Z1713,Z1713⟩,⟨Z2623,Z6126,Z2623,Z2623⟩,⟨Z3713,(R Z7085 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,Z7146,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z4773 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z5363,Z1763,Z1763⟩,⟨Z2658,(R Z6362 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4030 u76 76),Z7367,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1022 84),(R (R Z4867 u76 76) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1976 u118 118),Z5473,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2952 121),Z6737,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4276,Z7575,(R u1 Z401 1)⟩,⟨Z1235,Z5004,Z1235,Z1235⟩,⟨(R Z2210 u44 44),(R (R Z5607 u96 96) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3357,Z6823,Z3357,Z3357⟩⟩,⟨⟨Z632,(R Z4478 u100 100),(R Z7749 u28 28),Z632⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5256 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2453 u127 127),Z5774,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3569,(R Z6940 u16 16),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R Z7188 u16 16),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),(R Z4794 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1813 u100 100),(R Z5389 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 Z2697 120),Z6510,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z296,(R Z4074 u100 100),(R Z7432 u16 16),Z296⟩,⟨(R u54 Z1089 54),(R Z4924 u96 96),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2016 71),(R (R Z5515 u93 93) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z6756,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z456,(R Z4316 u93 93),Z7603,Z456⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5031,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R (R Z5642 u96 96) u127 127),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3415,(R Z6846 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z681,Z4567,Z7788,Z681⟩,⟨Z1579,Z5280,Z1579,Z1579⟩,⟨(R u121 Z2541 121),(R Z5837 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,Z6990,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3895 u76 76),Z7220,(R u65 Z65 65)⟩,⟨(R u84 Z945 84),(R (R Z4820 u76 76) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1844 u44 44),(R Z5423 u93 93),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6622,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4118 u127 127),(R Z7465 u16 16),(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),Z4947,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2072 120),(R (R Z5541 u93 93) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6776,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4383 u93 93),(R Z7645 u28 28),(R Z492 u76 76)⟩,⟨Z1361,(R Z5209 u96 96),Z1361,Z1361⟩,⟨(R Z2342 u125 125),(R Z5678 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,Z6867,Z3446,Z3446⟩⟩,⟨⟨Z704,Z4631,Z7852,Z704⟩,⟨(R u1 Z1675 1),Z5318,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2596,Z6002,Z2596,Z2596⟩,⟨Z3663,(R Z7068 u16 16),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3998 u76 76) u96 96),Z7270,Z141⟩,⟨(R u84 Z1006 84),(R (R Z4841 u76 76) u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u54 Z1934 54),(R Z5445 u100 100),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u120 Z2914 120),Z6718,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4246,Z7510,(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z4977 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R Z5579 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6799,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4429 u96 96),Z7713,(R Z541 u76 76)⟩,⟨Z1386,(R Z5230 u93 93),Z1386,Z1386⟩,⟨Z2412,(R Z5724 u127 127),Z2412,Z2412⟩,⟨Z3506,Z6892,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),(R Z4736 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,(R Z5341 u96 96),Z1724,Z1724⟩,⟨Z2632,Z6162,Z2632,Z2632⟩,⟨Z3719,Z7100,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,Z7153,(R u65 Z20 65)⟩,⟨Z859,(R Z4778 u76 76),Z859,Z859⟩,⟨Z1768,Z5371,Z1768,Z1768⟩,⟨Z2662,Z6398,Z2662,Z2662⟩⟩,⟨⟨Z261,(R Z4044 u76 76),(R (R Z7401 u16 16) u28 28),Z261⟩,⟨(R Z1049 u53 53),(R Z4877 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1986 7),Z5486,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6742,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4283,Z7585,(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R Z5011 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2217 108),(R Z5612 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3375,(R Z6829 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z649 u93 93),(R Z4506 u100 100),(R Z7754 u28 28),(R Z649 u93 93)⟩,⟨(R u126 Z1546 126),Z5260,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u112 Z2489 112),(R Z5788 u127 127),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3575,Z6950,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R Z7194 u16 16),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),(R (R Z4800 u76 76) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1817,(R Z5396 u127 127),Z1817,Z1817⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z6538 u28 28),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4084,(R Z7439 u16 16),(R u7 Z306 7)⟩,⟨Z1105,Z4929,Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R (R Z5521 u93 93) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z6761,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z472,Z4331,Z7613,Z472⟩,⟨Z1326,(R Z5046 u127 127),Z1326,Z1326⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5654 u100 100),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3424,Z6850,Z3424,Z3424⟩⟩,⟨⟨Z686,Z4582,Z7801,Z686⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5290,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2548 121),(R Z5868 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z6995 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3931,Z7233,(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4826 u76 76) u96 96) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1895 u53 53),(R (R Z5430 u93 93) u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2842,Z6650,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),Z4195,(R Z7469 u16 16),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z4953 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5549 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u108 Z3105 108),(R Z6782 u16 16),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z499,(R Z4392 u93 93),Z7668,Z499⟩,⟨(R Z1365 u28 28),Z5213,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2347 u125 125),(R Z5685 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3452,Z6875,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),(R Z4648 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5326 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,Z6022,Z2610,Z2610⟩,⟨Z3670,(R (R Z7072 u16 16) u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z163,(R Z4006 u76 76),Z7285,Z163⟩,⟨(R u84 Z1010 84),(R (R (R Z4848 u76 76) u100 100) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1954,(R (R Z5453 u100 100) u127 127),Z1954,Z1954⟩,⟨(R u120 (R Z2927 u118 118) 120),Z6722,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4255,(R Z7522 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z4981 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5588 u96 96) u100 100),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3321,Z6807,Z3321,Z3321⟩⟩,⟨⟨Z548,(R Z4439 u96 96),(R Z7733 u28 28),Z548⟩,⟨Z1391,(R Z5236 u96 96),Z1391,Z1391⟩,⟨Z2420,Z5738,Z2420,Z2420⟩,⟨Z3522,Z6896,Z3522,Z3522⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4740 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1735,(R Z5346 u96 96),Z1735,Z1735⟩,⟨Z2637,Z6214,Z2637,Z2637⟩,⟨Z3737,Z7121,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z7132 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R Z4749 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1756,(R Z5353 u100 100),Z1756,Z1756⟩,⟨Z2647,(R Z6318 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4016 u76 76),(R Z7300 u16 16),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1015 84),(R Z4857 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1963,Z5462,Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z6728,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4266 u100 100),Z7547,(R u71 Z370 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4989 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2173 108),(R (R Z5596 u96 96) u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3337,Z6813,Z3337,Z3337⟩⟩,⟨⟨Z609,(R Z4464 u96 96),(R Z7741 u28 28),Z609⟩,⟨(R u84 Z1429 84),(R Z5245 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 Z2428 112),(R Z5752 u127 127),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3547,Z6910,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,Z7165,(R u65 Z26 65)⟩,⟨(R Z885 u20 20),(R (R Z4785 u76 76) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1788,Z5377,Z1788,Z1788⟩,⟨Z2668,Z6430,Z2668,Z2668⟩⟩,⟨⟨Z289,Z4059,(R Z7415 u16 16),Z289⟩,⟨Z1076,(R (R Z4893 u76 76) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5502 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6749 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4296,(R Z7592 u28 28),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5020 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2223 108),(R Z5623 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3384,Z6836,Z3384,Z3384⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4523,(R Z7768 u28 28),(R (R Z673 u16 16) u30 30)⟩,⟨Z1559,Z5269,Z1559,Z1559⟩,⟨Z2507,(R Z5806 u127 127),Z2507,Z2507⟩,⟨Z3595,(R Z6972 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7207,(R u1 Z42 1)⟩,⟨Z917,(R (R Z4812 u76 76) u127 127),Z917,Z917⟩,⟨Z1825,(R Z5411 u127 127),Z1825,Z1825⟩,⟨(R u117 Z2761 117),(R Z6566 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4102,(R (R Z7448 u16 16) u28 28),(R u7 Z317 7)⟩,⟨Z1114,(R Z4938 u93 93),Z1114,Z1114⟩,⟨(R Z2053 u56 56),(R (R Z5527 u93 93) u100 100),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3047 121),Z6768,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z485,(R Z4368 u127 127),Z7630,Z485⟩,⟨Z1338,(R Z5196 u100 100),Z1338,Z1338⟩,⟨Z2313,(R Z5663 u100 100),Z2313,Z2313⟩,⟨Z3433,Z6857,Z3433,Z3433⟩⟩,⟨⟨Z693,Z4599,Z7815,Z693⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5306 u127 127),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u54 Z2567 54),Z5974,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3644,(R Z7038 u16 16),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3983 u76 76),(R Z7250 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z4832 u76 76) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1911 117),(R Z5435 u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6702,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z334,Z4214,(R Z7481 u16 16),Z334⟩,⟨(R u7 Z1146 7),(R Z4965 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R (R Z5558 u93 93) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),(R Z6787 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z517,(R Z4404 u93 93),(R Z7690 u28 28),Z517⟩,⟨Z1373,(R (R Z5222 u93 93) u96 96),Z1373,Z1373⟩,⟨(R u126 (R u112 Z2386 112) 126),(R (R Z5707 u100 100) u127 127),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3491,Z6885,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z736 71),(R Z4692 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R Z5331 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z6110 u16 16),Z2619,Z2619⟩,⟨Z3707,(R Z7077 u16 16),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,Z7137,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4770 u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u100 100),(R Z5358 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2655,(R Z6342 u16 16),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4026 u76 76),(R Z7354 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1019 84),(R Z4862 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1973 u118 118),Z5468,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6733 u16 16),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4272,Z7569,(R u1 Z392 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4996 u100 100),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2189,(R Z5600 u96 96),Z2189,Z2189⟩,⟨Z3352,Z6820,Z3352,Z3352⟩⟩,⟨⟨Z623,(R Z4472 u100 100),(R Z7746 u28 28),Z623⟩,⟨Z1464,(R Z5249 u100 100),Z1464,Z1464⟩,⟨(R u112 Z2434 112),Z5762,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3564,(R Z6937 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z7179,(R u65 Z30 65)⟩,⟨(R u84 Z892 84),(R Z4790 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1803,Z5384,Z1803,Z1803⟩,⟨(R (R Z2689 u20 20) u56 56),Z6498,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z293,(R Z4068 u93 93),(R Z7421 u16 16),Z293⟩,⟨(R u54 Z1083 54),Z4921,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2010 71),(R (R Z5511 u93 93) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,Z6753,Z3018,Z3018⟩⟩,⟨⟨Z446,(R Z4311 u127 127),Z7597,Z446⟩,⟨Z1288,Z5027,Z1288,Z1288⟩,⟨Z2234,(R (R Z5631 u96 96) u127 127),Z2234,Z2234⟩,⟨Z3390,(R Z6842 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4548,Z7777,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1564,(R Z5276 u127 127),Z1564,Z1564⟩,⟨(R u57 Z2521 57),Z5826,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3610,(R Z6982 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,Z7216,(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R (R Z4816 u76 76) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1834,(R Z5420 u93 93),Z1834,Z1834⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6602,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4114,(R Z7459 u16 16),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),Z4943,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z5534 u93 93),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 Z3060 121),Z6772,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4375 u93 93) u100 100),Z7636,(R Z489 u76 76)⟩,⟨Z1355,Z5206,Z1355,Z1355⟩,⟨(R Z2321 u61 61),(R (R Z5671 u100 100) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3441,Z6863,Z3441,Z3441⟩⟩,⟨⟨Z701,(R Z4619 u127 127),Z7831,Z701⟩,⟨(R u1 Z1666 1),(R Z5315 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2579 54),(R Z5990 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3651,Z7051,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3992 u76 76),Z7262,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1003 84),(R (R Z4838 u76 76) u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1925,(R (R Z5442 u96 96) u127 127),Z1925,Z1925⟩,⟨(R u117 Z2863 117),Z6715,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4232,Z7494,(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z4969 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),(R Z5572 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6794,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4420 u93 93) u127 127),Z7698,Z535⟩,⟨Z1379,(R Z5226 u93 93),Z1379,Z1379⟩,⟨(R u126 Z2393 126),(R Z5716 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,Z6889,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R Z4708 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1714,(R Z5338 u93 93),Z1714,Z1714⟩,⟨Z2625,(R Z6130 u28 28),Z2625,Z2625⟩,⟨Z3715,Z7088,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3791,Z7147,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z4774 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u100 100),Z5364,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2659,Z6374,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4031 u76 76),Z7372,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z4870 u76 76),Z1023,Z1023⟩,⟨Z1977,Z5476,Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z6738 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4279,(R Z7578 u28 28),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),Z5006,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u44 44),(R Z5608 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3359,Z6824,Z3359,Z3359⟩⟩,⟨⟨Z638,(R Z4480 u100 100),(R Z7751 u28 28),Z638⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5257 u100 100) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 (R u108 Z2481 108) 112),Z5777,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3570,(R Z6941 u16 16),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7189 u16 16),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),(R Z4797 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1814 u100 100),Z5391,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6514,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z298,Z4079,(R (R Z7434 u16 16) u28 28),Z298⟩,⟨(R Z1097 u30 30),(R Z4925 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),(R (R Z5516 u93 93) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6757,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z459,(R Z4320 u96 96),Z7605,Z459⟩,⟨Z1315,Z5034,Z1315,Z1315⟩,⟨(R u108 Z2271 108),(R Z5645 u96 96),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3417,(R Z6847 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z682,Z4568,Z7789,Z682⟩,⟨(R (R Z1600 u93 93) u96 96),Z5283,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u121 Z2542 121),Z5855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,(R Z6992 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3907,Z7222,(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R (R Z4821 u76 76) u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,(R Z5425 u93 93),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6634,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4119 u127 127),(R Z7466 u16 16),(R u71 Z326 71)⟩,⟨Z1129,Z4950,Z1129,Z1129⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z5542 u93 93),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6777,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4387 u93 93),(R Z7647 u28 28),Z493⟩,⟨(R Z1362 u28 28),(R Z5210 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2344 u125 125),(R (R Z5679 u100 100) u127 127),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3447,Z6869,Z3447,Z3447⟩⟩,⟨⟨Z705,Z4644,Z705,Z705⟩,⟨Z1680,Z5319,Z1680,Z1680⟩,⟨Z2602,Z6006,Z2602,Z2602⟩,⟨Z3665,(R Z7069 u16 16),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4000 u76 76) u96 96),Z7273,Z156⟩,⟨(R u84 Z1007 84),(R (R Z4843 u76 76) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1937,(R Z5448 u100 100),Z1937,Z1937⟩,⟨(R u120 Z2923 120),Z6719,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4247,(R Z7512 u28 28),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R (R Z4978 u93 93) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,(R (R Z5580 u93 93) u127 127),Z2136,Z2136⟩,⟨Z3317,Z6800,Z3317,Z3317⟩⟩,⟨⟨(R Z543 u76 76),(R Z4431 u96 96),Z7715,(R Z543 u76 76)⟩,⟨Z1388,(R Z5233 u93 93),Z1388,Z1388⟩,⟨Z2413,Z5726,Z2413,Z2413⟩,⟨Z3517,Z6893,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4737 u76 76) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z5342 u96 96),Z1726,Z1726⟩,⟨Z2633,(R Z6174 u16 16),Z2633,Z2633⟩,⟨Z3722,Z7102,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,Z7155,(R u65 Z21 65)⟩,⟨Z864,(R Z4779 u76 76),Z864,Z864⟩,⟨Z1771,(R Z5372 u127 127),Z1771,Z1771⟩,⟨Z2663,(R Z6410 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z268,(R (R Z4046 u76 76) u127 127),(R Z7402 u16 16),Z268⟩,⟨(R u117 Z1053 117),(R Z4881 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),(R Z5487 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z6743,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4284,(R Z7588 u28 28),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5013,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2219 108),(R Z5615 u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3376,Z6831,Z3376,Z3376⟩⟩,⟨⟨(R Z650 u93 93),(R Z4508 u100 100),(R Z7758 u28 28),(R Z650 u93 93)⟩,⟨(R (R Z1547 u93 93) u96 96),Z5262,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z5790,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3579,Z6957,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R Z7195 u16 16),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),(R (R Z4801 u76 76) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1819,Z5403,Z1819,Z1819⟩,⟨(R u84 Z2707 84),(R Z6542 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z309 7),Z4087,(R Z7441 u16 16),(R u7 Z309 7)⟩,⟨Z1107,Z4931,Z1107,Z1107⟩,⟨(R u71 Z2023 71),(R (R Z5522 u93 93) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z6762,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,Z4347,Z7615,Z473⟩,⟨Z1328,Z5049,Z1328,Z1328⟩,⟨Z2295,(R Z5657 u100 100),Z2295,Z2295⟩,⟨Z3425,Z6851,Z3425,Z3425⟩⟩,⟨⟨Z689,Z4584,Z7803,Z689⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5291 u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5954,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3621,(R Z6996 u28 28),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,Z7241,(R u65 Z70 65)⟩,⟨Z958,(R (R Z4827 u76 76) u96 96),Z958,Z958⟩,⟨(R Z1897 u53 53),(R (R Z5431 u96 96) u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6654,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4196,(R Z7471 u16 16),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z4956,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R (R Z5550 u93 93) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3107 108),(R (R Z6783 u16 16) u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z500,(R Z4397 u93 93),Z7671,Z500⟩,⟨(R Z1366 u28 28),Z5214,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z5686 u100 100) u127 127),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3454,Z6876,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),Z4675,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R (R Z5327 u93 93) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u118 118),Z6026,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3689,(R Z7073 u16 16),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4010 u76 76),(R Z7293 u16 16),(R Z164 u20 20)⟩,⟨(R u84 Z1011 84),(R Z4849 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1955,Z5454,Z1955,Z1955⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6723,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4256,(R Z7526 u28 28),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z4982 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5589 u96 96) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,(R Z6808 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4447 u96 96),(R Z7734 u28 28),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1392,(R Z5237 u96 96),Z1392,Z1392⟩,⟨(R Z2423 u48 48),Z5741,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3524,Z6898,Z3524,Z3524⟩⟩,⟨⟨Z811,(R Z4742 u76 76),Z811,Z811⟩,⟨Z1738,(R Z5347 u96 96),Z1738,Z1738⟩,⟨Z2642,(R Z6294 u16 16),Z2642,Z2642⟩,⟨Z3739,Z7123,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R Z7134 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R (R Z4750 u76 76) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1757,(R Z5354 u100 100),Z1757,Z1757⟩,⟨Z2649,(R Z6322 u16 16),Z2649,Z2649⟩⟩,⟨⟨Z194,(R Z4018 u76 76),(R Z7301 u16 16),Z194⟩,⟨(R u84 Z1016 84),(R (R Z4858 u76 76) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1965,(R Z5463 u127 127),Z1965,Z1965⟩,⟨(R u57 Z2945 57),Z6729,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z386,(R Z4267 u100 100),Z7550,Z386⟩,⟨(R u120 Z1212 120),(R (R Z4990 u96 96) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2175 108),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3339,Z6815,Z3339,Z3339⟩⟩,⟨⟨Z615,(R (R Z4467 u96 96) u127 127),(R Z7742 u28 28),Z615⟩,⟨(R u84 Z1435 84),(R (R Z5246 u96 96) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u112 Z2429 112),Z5753,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3550,Z6912,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,Z7166,(R u65 Z27 65)⟩,⟨(R Z887 u20 20),(R (R Z4786 u76 76) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1789,Z5380,Z1789,Z1789⟩,⟨Z2669,Z6442,Z2669,Z2669⟩⟩,⟨⟨Z290,Z4060,(R Z7416 u16 16),Z290⟩,⟨Z1077,(R Z4896 u76 76),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5508 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6750,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4306,(R Z7594 u28 28),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5021,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2224 108),(R (R Z5624 u96 96) u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3385,(R Z6839 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4532,Z7769,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1560,Z5271,Z1560,Z1560⟩,⟨(R u57 Z2509 57),(R Z5810 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z6973,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,Z7208,(R u1 Z43 1)⟩,⟨Z932,(R (R (R Z4813 u76 76) u93 93) u96 96),Z932,Z932⟩,⟨Z1828,(R Z5417 u127 127),Z1828,Z1828⟩,⟨(R u117 Z2764 117),Z6574,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4103,(R (R Z7450 u16 16) u28 28),(R u71 Z318 71)⟩,⟨Z1116,(R Z4939 u96 96),Z1116,Z1116⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z5530 u93 93) u100 100),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z3048 121),(R Z6769 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z486,(R (R Z4371 u93 93) u96 96),Z7631,Z486⟩,⟨Z1340,Z5197,Z1340,Z1340⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5664 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3434,Z6858,Z3434,Z3434⟩⟩,⟨⟨Z695,Z4602,Z7824,Z695⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5312 u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2572 54),Z5978,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3645,(R Z7043 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3986 u76 76),(R Z7252 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1000 84),(R (R Z4833 u76 76) u96 96),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u117 Z1914 117),(R Z5437 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6710,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4215,(R Z7486 u16 16),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R (R Z4966 u93 93) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z5560 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),(R Z6788 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z519,(R Z4415 u93 93),(R Z7692 u28 28),Z519⟩,⟨Z1375,(R (R Z5223 u93 93) u100 100),Z1375,Z1375⟩,⟨(R u126 (R u112 Z2388 112) 126),Z5711,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3495,(R Z6886 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z739 71),Z4703,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),(R Z5332 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6114,Z2620,Z2620⟩,⟨Z3708,(R Z7079 u16 16),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,Z7140,(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R Z4771 u76 76) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u100 100),(R Z5361 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2656,(R Z6346 u16 16),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4027 u76 76),(R Z7355 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1020 84),(R Z4863 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1974 u118 118),Z5471,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2949 121),Z6734,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4274,Z7571,(R u1 Z396 1)⟩,⟨(R u120 Z1224 120),(R Z5000 u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2207,(R Z5602 u96 96),Z2207,Z2207⟩,⟨Z3353,Z6821,Z3353,Z3353⟩⟩,⟨⟨Z625,(R Z4474 u100 100),(R Z7747 u28 28),Z625⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5252 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2438,Z5766,Z2438,Z2438⟩,⟨Z3566,(R Z6938 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,Z7181,(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R Z4791 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1805,Z5385,Z1805,Z1805⟩,⟨(R u120 Z2693 120),Z6502,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z294,(R Z4071 u96 96),(R (R Z7424 u16 16) u28 28),Z294⟩,⟨(R u54 Z1086 54),Z4922,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2012 71),(R (R Z5512 u93 93) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),(R Z6754 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z452,(R Z4312 u127 127),Z7598,Z452⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5028 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2235,(R Z5638 u96 96),Z2235,Z2235⟩,⟨Z3412,(R Z6843 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z679,Z4555,Z7779,Z679⟩,⟨Z1566,Z5277,Z1566,Z1566⟩,⟨(R u121 Z2535 121),(R Z5827 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z6983,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R Z7217 u28 28),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),(R (R Z4817 u76 76) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1837,(R Z5421 u93 93),Z1837,Z1837⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6610,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4115,(R Z7461 u16 16),(R u71 Z322 71)⟩,⟨(R Z1126 u118 118),Z4944,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z5536 u93 93),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R Z3069 u127 127),Z6773,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4376 u93 93) u100 100),Z7640,(R Z490 u76 76)⟩,⟨Z1358,(R Z5207 u127 127),Z1358,Z1358⟩,⟨Z2325,(R Z5674 u100 100),Z2325,Z2325⟩,⟨Z3443,Z6864,Z3443,Z3443⟩⟩,⟨⟨Z702,(R Z4620 u127 127),Z7835,Z702⟩,⟨(R u1 Z1672 1),Z5316,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),Z5994,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3656,(R Z7053 u16 16),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3994 u76 76) u93 93),Z7265,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z4839 u76 76) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,(R Z5443 u100 100),Z1928,Z1928⟩,⟨(R u120 Z2910 120),(R Z6716 u16 16),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4235,(R Z7502 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z4971 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),(R Z5575 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6796 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z538,(R (R Z4422 u96 96) u100 100),Z7705,Z538⟩,⟨Z1384,(R Z5227 u93 93),Z1384,Z1384⟩,⟨(R u126 Z2394 126),Z5720,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,Z6890,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R Z4732 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1715,(R (R Z5339 u93 93) u127 127),Z1715,Z1715⟩,⟨Z2629,Z6138,Z2629,Z2629⟩,⟨Z3716,Z7090,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,Z7150,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4775 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5365,Z1765,Z1765⟩,⟨Z2660,Z6382,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4032 u76 76),Z7375,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z4871 u76 76),Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R Z5480 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6740,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4280,Z7581,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5007,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u44 44),(R Z5609 u96 96),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3372,Z6826,Z3372,Z3372⟩⟩,⟨⟨(R Z646 u93 93),(R Z4490 u100 100),(R Z7752 u28 28),(R Z646 u93 93)⟩,⟨(R u126 Z1544 126),Z5258,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z5778 u127 127),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3572,(R Z6943 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7191 u16 16),Z35⟩,⟨(R u84 Z903 84),(R (R Z4798 u76 76) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1815 u100 100),Z5392,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u84 Z2701 84),Z6526,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z302 7),Z4082,(R Z7436 u16 16),(R u7 Z302 7)⟩,⟨Z1103,Z4926,Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R (R Z5519 u93 93) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z6758,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z461,(R Z4322 u100 100),Z7607,Z461⟩,⟨Z1320,(R Z5035 u127 127),Z1320,Z1320⟩,⟨(R u112 (R u108 Z2274 108) 112),(R (R Z5646 u96 96) u127 127),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3418,Z6848,Z3418,Z3418⟩⟩,⟨⟨Z683,Z4570,Z7798,Z683⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5284 u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5856 u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3616,(R Z6993 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3915,Z7227,(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R (R Z4824 u76 76) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1893,(R Z5426 u93 93),Z1893,Z1893⟩,⟨(R (R u54 (R Z2795 u53 53) 54) u56 56),Z6642,(R (R u54 (R Z2795 u53 53) 54) u56 56),(R (R u54 (R Z2795 u53 53) 54) u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4120 u127 127),(R Z7467 u16 16),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z4951 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z5543 u93 93),Z2083,Z2083⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6779 u16 16),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z496,(R Z4388 u93 93),(R Z7649 u28 28),Z496⟩,⟨(R Z1363 u28 28),Z5211,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u125 125),(R Z5681 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3449,Z6871,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),(R Z4646 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5321,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u118 118),Z6010,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3666,(R Z7070 u16 16),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4002 u76 76) u100 100),Z7275,Z159⟩,⟨(R u84 Z1008 84),(R (R Z4844 u76 76) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u54 Z1940 54),(R Z5449 u100 100),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z6720,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4248,Z7513,(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R (R Z4979 u96 96) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5586 u93 93) u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3318,Z6803,Z3318,Z3318⟩⟩,⟨⟨(R Z544 u76 76),(R Z4434 u96 96),Z7716,(R Z544 u76 76)⟩,⟨Z1389,(R (R Z5234 u93 93) u127 127),Z1389,Z1389⟩,⟨Z2415,Z5730,Z2415,Z2415⟩,⟨Z3519,Z6894,Z3519,Z3519⟩⟩,⟨⟨(R u112 Z788 112),(R (R Z4738 u76 76) u96 96),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1729,(R Z5343 u96 96),Z1729,Z1729⟩,⟨Z2634,(R Z6194 u28 28),Z2634,Z2634⟩,⟨Z3733,(R Z7108 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,Z7156,(R u65 Z22 65)⟩,⟨Z873,(R Z4782 u76 76),Z873,Z873⟩,⟨Z1773,Z5373,Z1773,Z1773⟩,⟨Z2664,Z6418,Z2664,Z2664⟩⟩,⟨⟨Z269,(R (R Z4048 u76 76) u127 127),(R Z7404 u16 16),Z269⟩,⟨(R u117 Z1056 117),(R (R Z4882 u76 76) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1990 7),Z5494,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6745,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4291,(R Z7589 u28 28),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),Z5015,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2220 108),(R (R Z5616 u96 96) u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3378,Z6832,Z3378,Z3378⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4510 u100 100) u127 127),(R Z7760 u28 28),(R Z651 u93 93)⟩,⟨Z1553,Z5263,Z1553,Z1553⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z5795 u127 127),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3589,(R Z6961 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R Z7197 u16 16),(R u1 Z39 1)⟩,⟨Z908,(R Z4803 u76 76),Z908,Z908⟩,⟨Z1821,Z5406,Z1821,Z1821⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6546 u28 28),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4091,(R (R Z7444 u16 16) u28 28),(R u7 Z314 7)⟩,⟨Z1108,Z4935,Z1108,Z1108⟩,⟨Z2030,(R (R Z5523 u93 93) u100 100),Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R Z6764 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z476,Z4350,Z7616,Z476⟩,⟨Z1331,(R Z5056 u127 127),Z1331,Z1331⟩,⟨Z2306,(R Z5658 u100 100),Z2306,Z2306⟩,⟨Z3427,Z6853,Z3427,Z3427⟩⟩,⟨⟨Z690,(R Z4587 u127 127),Z7806,Z690⟩,⟨(R (R Z1605 u93 93) u127 127),Z5301,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5958,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3635,(R Z6999 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u76 76),Z7243,(R u65 Z71 65)⟩,⟨Z969,(R (R Z4828 u76 76) u96 96),Z969,Z969⟩,⟨(R u117 Z1900 117),(R Z5432 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6662,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4199 u93 93),(R Z7472 u16 16),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z4958,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),(R Z5553 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3117 108),(R Z6784 u16 16),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z503,(R Z4399 u93 93),Z7679,Z503⟩,⟨Z1369,Z5217,Z1369,Z1369⟩,⟨(R u126 Z2380 126),(R Z5696 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z6881,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),Z4687,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R (R Z5328 u93 93) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u118 118),Z6030,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3690,(R Z7074 u16 16),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4011 u76 76),(R Z7295 u16 16),(R Z165 u20 20)⟩,⟨(R u84 Z1012 84),(R Z4850 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1957,Z5455,Z1957,Z1957⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z6724,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4259 u93 93),Z7532,(R u71 Z367 71)⟩,⟨Z1182,(R Z4983 u96 96),Z1182,Z1182⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5590 u96 96) u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3325,Z6809,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4451 u96 96),(R Z7736 u28 28),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1393,(R Z5238 u96 96),Z1393,Z1393⟩,⟨(R Z2425 u48 48),(R Z5742 u127 127),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3531,Z6899,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R Z4743 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R Z5350 u96 96),Z1743,Z1743⟩,⟨Z2643,(R Z6298 u16 16),Z2643,Z2643⟩,⟨Z3741,(R Z7128 u28 28),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7135 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z4768 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R Z5355 u100 100),Z1758,Z1758⟩,⟨Z2651,(R Z6330 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4019 u76 76),(R Z7322 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),(R Z4859 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1968,Z5465,Z1968,Z1968⟩,⟨(R u57 Z2946 57),Z6731,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,(R Z4268 u100 100),Z7558,Z387⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4991 u100 100),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 Z2177 108),(R Z5598 u96 96),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3341,Z6816,Z3341,Z3341⟩⟩,⟨⟨Z620,(R (R Z4468 u96 96) u127 127),(R Z7743 u28 28),Z620⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5247 u100 100),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u112 Z2431 112),Z5756,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3551,Z6920,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7170,(R u65 Z28 65)⟩,⟨(R Z888 u20 20),(R (R Z4787 u76 76) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1790,(R Z5381 u127 127),Z1790,Z1790⟩,⟨Z2674,Z6446,Z2674,Z2674⟩⟩,⟨⟨Z291,Z4063,(R Z7418 u16 16),Z291⟩,⟨Z1079,(R (R Z4897 u76 76) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6751,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z436,Z4307,(R Z7595 u28 28),Z436⟩,⟨(R u121 Z1277 121),Z5023,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,(R Z5626 u96 96),Z2226,Z2226⟩,⟨Z3386,(R Z6840 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4535,Z7771,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1562,Z5272,Z1562,Z1562⟩,⟨(R u57 Z2515 57),(R Z5816 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3608,Z6977,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7210,(R u1 Z44 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4814 u76 76) u93 93) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1830,(R (R Z5418 u93 93) u96 96),Z1830,Z1830⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6582,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4104,(R (R Z7451 u16 16) u28 28),(R u71 Z319 71)⟩,⟨Z1119,(R Z4940 u100 100),Z1119,Z1119⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R (R Z5531 u93 93) u100 100) u127 127),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z3058 121),Z6770,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4372 u93 93) u96 96),(R Z7633 u28 28),(R Z487 u76 76)⟩,⟨Z1341,Z5198,Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5666 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3437,Z6860,Z3437,Z3437⟩⟩,⟨⟨Z699,Z4603,Z7825,Z699⟩,⟨Z1659,(R Z5313 u93 93),Z1659,Z1659⟩,⟨(R u54 Z2573 54),Z5982,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3647,Z7046,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3988 u76 76),(R Z7255 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z4836 u76 76) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1919,(R Z5438 u96 96),Z1919,Z1919⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6713,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4218,(R Z7491 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R (R Z4967 u93 93) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z5564 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6790 u16 16),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z531,(R Z4416 u93 93),(R Z7694 u28 28),Z531⟩,⟨Z1376,(R Z5224 u93 93),Z1376,Z1376⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5712,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3498,Z6887,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R Z5334 u93 93),Z1712,Z1712⟩,⟨Z2621,Z6118,Z2621,Z2621⟩,⟨Z3710,(R Z7080 u16 16),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,Z7145,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4772 u76 76) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u100 100),(R (R Z5362 u100 100) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2657,Z6350,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4028 u76 76),(R Z7357 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1021 84),(R Z4866 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1975 u118 118),(R Z5472 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2951 121),Z6735,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4275,Z7573,(R u1 Z398 1)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5001 u100 100) u127 127),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2209,(R Z5606 u96 96),Z2209,Z2209⟩,⟨Z3355,Z6822,Z3355,Z3355⟩⟩,⟨⟨Z629,(R Z4476 u100 100),(R Z7748 u28 28),Z629⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5253 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2440,(R Z5767 u127 127),Z2440,Z2440⟩,⟨Z3568,(R Z6939 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7185,(R u65 Z32 65)⟩,⟨Z897,(R Z4793 u76 76),Z897,Z897⟩,⟨Z1808,Z5388,Z1808,Z1808⟩,⟨(R u84 Z2696 84),Z6506,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z295,(R Z4072 u96 96),(R Z7427 u16 16),Z295⟩,⟨Z1088,(R Z4923 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R (R Z5513 u93 93) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),Z6755,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z453,(R Z4315 u93 93),Z7599,Z453⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5030,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2241,(R Z5641 u96 96),Z2241,Z2241⟩,⟨Z3413,(R Z6845 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z680,Z4558,Z7780,Z680⟩,⟨Z1568,Z5279,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5831 u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3613,Z6987,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,Z7218,(R u65 Z64 65)⟩,⟨Z943,(R (R Z4818 u76 76) u93 93),Z943,Z943⟩,⟨(R Z1839 u44 44),(R Z5422 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6618,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4116,(R Z7463 u16 16),(R u71 Z324 71)⟩,⟨(R Z1127 u118 118),Z4946,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u112 Z2071 112),(R Z5540 u93 93),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3071,Z6774,Z3071,Z3071⟩⟩,⟨⟨Z491,(R Z4379 u93 93),Z7641,Z491⟩,⟨Z1360,(R Z5208 u93 93),Z1360,Z1360⟩,⟨Z2336,(R Z5675 u100 100),Z2336,Z2336⟩,⟨Z3445,Z6866,Z3445,Z3445⟩⟩,⟨⟨Z703,Z4627,Z7846,Z703⟩,⟨(R u1 Z1674 1),Z5317,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2589,Z5998,Z2589,Z2589⟩,⟨Z3661,Z7061,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3996 u76 76) u93 93),Z7267,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1005 84),(R (R Z4840 u76 76) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1931,(R Z5444 u100 100),Z1931,Z1931⟩,⟨(R u120 Z2911 120),Z6717,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4245,Z7503,(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z4973 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R (R Z5576 u93 93) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6797,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4427 u96 96),Z7707,(R Z540 u76 76)⟩,⟨Z1385,(R Z5229 u93 93),Z1385,Z1385⟩,⟨Z2401,Z5723,Z2401,Z2401⟩,⟨Z3505,(R Z6891 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z4734 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,(R (R Z5340 u96 96) u100 100),Z1723,Z1723⟩,⟨Z2630,Z6150,Z2630,Z2630⟩,⟨Z3718,(R Z7097 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,Z7152,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z4776 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1767,Z5367,Z1767,Z1767⟩,⟨Z2661,Z6394,Z2661,Z2661⟩⟩,⟨⟨Z247,(R Z4042 u76 76),Z7390,Z247⟩,⟨(R Z1046 u53 53),(R Z4874 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1984 7),Z5482,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6741,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4282,Z7583,(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5010,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2216 108),(R Z5611 u96 96),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3373,Z6827,Z3373,Z3373⟩⟩,⟨⟨Z647,(R Z4494 u100 100),(R Z7753 u28 28),Z647⟩,⟨(R u126 Z1545 126),Z5259,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z5782 u127 127),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3574,(R Z6949 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R (R Z7192 u16 16) u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),(R (R Z4799 u76 76) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1816 u100 100),Z5395,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 Z2703 120),(R Z6534 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4083,(R Z7437 u16 16),(R u7 Z304 7)⟩,⟨Z1104,Z4927,Z1104,Z1104⟩,⟨(R u71 Z2021 71),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3030 57),Z6759,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z462,Z4327,Z7612,Z462⟩,⟨Z1325,Z5045,Z1325,Z1325⟩,⟨(R u112 (R u108 Z2280 108) 112),(R (R Z5652 u96 96) u127 127),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3422,Z6849,Z3422,Z3422⟩⟩,⟨⟨Z684,Z4571,Z7800,Z684⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5286,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2547 121),(R Z5862 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z6994 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3927 u100 100),(R Z7228 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1894 u53 53),(R Z5429 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2825,Z6646,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),Z4191,(R Z7468 u16 16),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z4952 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z5545 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6780 u16 16),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z497,(R Z4391 u93 93),Z7662,Z497⟩,⟨(R Z1364 u28 28),Z5212,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u125 125),(R Z5682 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3451,Z6872,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),(R Z4647 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5322,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u118 118),Z6018,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3668,(R Z7071 u16 16),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4004 u76 76) u100 100),Z7276,(R Z162 u20 20)⟩,⟨(R u84 Z1009 84),(R (R Z4847 u76 76) u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1951,(R Z5452 u100 100),Z1951,Z1951⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6721 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4249 u127 127),Z7520,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R Z4980 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5587 u96 96) u100 100),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3319,Z6806,Z3319,Z3319⟩⟩,⟨⟨Z545,(R Z4436 u96 96),Z7724,Z545⟩,⟨Z1390,(R (R Z5235 u96 96) u100 100),Z1390,Z1390⟩,⟨Z2418,(R Z5731 u127 127),Z2418,Z2418⟩,⟨Z3521,Z6895,Z3521,Z3521⟩⟩,⟨⟨(R u112 Z799 112),(R (R Z4739 u76 76) u100 100),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1734,(R Z5344 u96 96),Z1734,Z1734⟩,⟨Z2635,Z6202,Z2635,Z2635⟩,⟨Z3735,(R Z7118 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,Z7158,(R u65 Z23 65)⟩,⟨Z882,(R (R Z4783 u76 76) u127 127),Z882,Z882⟩,⟨Z1779,Z5374,Z1779,Z1779⟩,⟨Z2665,Z6422,Z2665,Z2665⟩⟩,⟨⟨Z270,Z4055,(R Z7406 u16 16),Z270⟩,⟨(R u117 Z1062 117),(R Z4889 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1992 7),Z5497,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z6746,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4292,(R Z7590 u28 28),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5016,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2221 108),(R Z5619 u96 96),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3380,Z6833,Z3380,Z3380⟩⟩,⟨⟨Z652,Z4515,(R Z7761 u28 28),Z652⟩,⟨Z1554,Z5266,Z1554,Z1554⟩,⟨(R u112 (R u108 Z2498 108) 112),Z5802,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3591,Z6962,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7199 u16 16),(R u1 Z40 1)⟩,⟨Z909,(R Z4807 u76 76),Z909,Z909⟩,⟨Z1822,(R Z5407 u127 127),Z1822,Z1822⟩,⟨(R u117 Z2757 117),(R Z6550 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4099,(R (R Z7445 u16 16) u28 28),(R u7 Z315 7)⟩,⟨Z1110,(R Z4936 u127 127),Z1110,Z1110⟩,⟨Z2031,(R (R Z5524 u93 93) u100 100),Z2031,Z2031⟩,⟨(R u57 Z3034 57),Z6766,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z483,Z4352,Z7624,Z483⟩,⟨Z1336,(R Z5194 u93 93),Z1336,Z1336⟩,⟨Z2308,(R Z5661 u100 100),Z2308,Z2308⟩,⟨Z3428,Z6854,Z3428,Z3428⟩⟩,⟨⟨Z691,Z4590,Z7809,Z691⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5302 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z5962,Z2560,Z2560⟩,⟨Z3641,Z7017,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,(R Z3976 u76 76),(R Z7248 u28 28),Z88⟩,⟨(R u84 Z997 84),(R (R Z4829 u76 76) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1903 117),(R Z5433 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2850 u56 56),Z6678,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4206 u100 100),(R Z7474 u16 16),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z4960,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),(R Z5554 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3119 u128 128),(R Z6785 u16 16),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z514,(R Z4400 u93 93),(R Z7688 u28 28),Z514⟩,⟨Z1370,Z5220,Z1370,Z1370⟩,⟨(R u126 Z2382 126),(R (R Z5697 u100 100) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,Z6883,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),Z4688,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z5329 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6062 u28 28),Z2613,Z2613⟩,⟨Z3691,(R Z7075 u16 16),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4012 u76 76),(R Z7298 u16 16),(R Z166 u20 20)⟩,⟨(R u84 Z1013 84),(R Z4851 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1959,Z5458,Z1959,Z1959⟩,⟨(R u57 Z2939 57),Z6725,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4263 u96 96),Z7539,(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),(R Z4985 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2164 108),(R (R Z5592 u96 96) u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3326,Z6810,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4452 u96 96),(R Z7739 u28 28),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u84 Z1422 84),(R Z5239 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2426 u48 48),Z5745,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3545,Z6900,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),(R Z4745 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R (R Z5351 u96 96) u127 127),Z1744,Z1744⟩,⟨Z2645,(R Z6306 u16 16),Z2645,Z2645⟩,⟨Z3752,(R Z7129 u28 28),Z3752,Z3752⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32279 ok32279)
