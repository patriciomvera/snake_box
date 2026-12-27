import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14630871166) (lf 57349) (lf 57349)) (node (lf 15369281699) (lf 1053947873035026490) (lf 15369281699) (lf 15369281699)) (node (lf 14027399365) (lf 137998105378828) (lf 14027399365) (lf 14027399365)) (node (lf 1859763) (lf 101166479114282) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 119856969007128) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 1026940574693621824) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5570600981) (lf 1103473178908606496) (lf 5570600981) (lf 5570600981)) (lf 3293449)) (node (node (lf 3556974613) (lf 1053936879261270060) (lf 3556974613) (lf 3556974613)) (node (lf 12282405043) (lf 15705260138) (lf 12282405043) (lf 12282405043)) (node (lf 15772442819) (lf 1103489672657010736) (lf 15772442819) (lf 15772442819)) (lf 3473723)) (node (node (lf 12684894363) (lf 12214288438) (lf 12684894363) (lf 12684894363)) (node (lf 8523276319) (lf 9150621013826612281444) (lf 8523276319) (lf 8523276319)) (node (lf 69826572574827) (lf 936823495189987336) (lf 69826572574827) (lf 69826572574827)) (lf 3416479))) (node (node (node (lf 1204363) (lf 8855247886883911794712) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 16643981370) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173196812426) (lf 1130514567077117972) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130791) (lf 12348883032) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 1080947481909264408) (lf 385055) (lf 385055)) (node (lf 401455) (lf 1053947874377547840) (lf 401455) (lf 401455)) (node (lf 1108007568553951382) (lf 1130534359092019232) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227927)) (node (node (lf 84023517546408279848181766) (lf 1026919677798334516) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424645268) (lf 131956831289446) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1099008066820014244) (lf 16443179096) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3244369)) (node (node (lf 253975) (lf 8486367065097252634678) (lf 253975) (lf 253975)) (node (lf 1614019) (lf 1117024657439916144) (lf 1614019) (lf 1614019)) (node (lf 132507192090799) (lf 666609717644263436) (lf 132507192090799) (lf 132507192090799)) (lf 1080958476085461003))) (node (node (node (lf 9463472261) (lf 1026904284635545624) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 1080989262411497530) (lf 12416508041) (lf 12416508041)) (node (lf 1827023) (lf 1103475377260806166) (lf 1827023) (lf 1827023)) (lf 2056427)) (node (node (lf 2214731785) (lf 11543199788) (lf 2214731785) (lf 2214731785)) (node (lf 62125695688749) (lf 1035947774485250120) (lf 62125695688749) (lf 62125695688749)) (node (lf 1126020317460381850) (lf 1103475378334548006) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195173)) (node (node (lf 48929945346057) (lf 8855337974269622157364) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 1026938371241181270) (lf 101717107974297) (lf 101717107974297)) (node (lf 66527500755017) (lf 1130534361910591562) (lf 66527500755017) (lf 66527500755017)) (lf 3539301)) (node (node (lf 123708011454617) (lf 8855401025763917086774) (lf 123708011454617) (lf 123708011454617)) (node (lf 125357748953282) (lf 1130500272620437512) (lf 125357748953282) (lf 125357748953282)) (node (lf 1657386792662138960) (lf 720657310145576980) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 100064887291958))) (node (node (node (lf 9740205138888510980100) (lf 900803496814116888) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 900825487046672448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322158224) (lf 1130493676758532122) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17249018049)) (node (node (lf 7674638256168252833928) (lf 11543756844) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460909) (lf 1035937873914544200) (lf 12953460909) (lf 12953460909)) (node (lf 140752589668560) (lf 1103478677137915946) (lf 140752589668560) (lf 140752589668560)) (lf 3457325)) (node (node (lf 101715094446217) (lf 1026943872423198772) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959775259) (lf 126458467958886) (lf 3959775259) (lf 3959775259)) (node (lf 131407411962027) (lf 5460866824533992112136) (lf 131407411962027) (lf 131407411962027)) (lf 3408241)) (node (node (lf 12013854883) (lf 1026920779055136822) (lf 12013854883) (lf 12013854883)) (node (lf 126457663258818) (lf 1130485979237498892) (lf 126457663258818) (lf 126457663258818)) (node (lf 811059) (lf 1071944679627227168) (lf 811059) (lf 811059)) (lf 1053947873035026443)))) (node (node (node (node (lf 548869) (lf 125352782102539) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 13422362682) (lf 12148121765) (lf 12148121765)) (node (lf 114362699776136) (lf 1130488178797658132) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007269) (lf 93465468403754) (lf 2007269) (lf 2007269))) (node (node (lf 9887652990688889487364) (lf 1117015863091724312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 1026943873228505152) (lf 95119232770189) (lf 95119232770189)) (node (lf 565269) (lf 1130500274231050272) (lf 565269) (lf 565269)) (lf 3244301)) (node (node (lf 10268876933) (lf 7084369478396991160372) (lf 10268876933) (lf 10268876933)) (node (lf 12282388627) (lf 15302656100) (lf 12282388627) (lf 12282388627)) (node (lf 57731139264549) (lf 1103496269726875696) (lf 57731139264549) (lf 57731139264549)) (lf 3309887)) (node (node (lf 87971266199692) (lf 1026920777309962294) (lf 87971266199692) (lf 87971266199692)) (node (lf 4362477601) (lf 1053967665586847844) (lf 4362477601) (lf 4362477601)) (node (lf 69826572574799) (lf 5682263784414951669772) (lf 69826572574799) (lf 69826572574799)) (lf 774702701744422923))) (node (node (node (lf 1597587) (lf 7896026202248525037592) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 1080981565829988410) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 1130525562193559572) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 999906875724726340) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187979) (lf 8855247897879028072492) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 14631370824) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 1103478676735262756) (lf 66526426882121) (lf 66526426882121)) (lf 3490073)) (node (node (lf 118209782145171) (lf 7379562419573154644020) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 15704506474) (lf 101717107957911) (lf 101717107957911)) (node (lf 13208400242012188368994) (lf 134706147819630) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3359063)) (node (node (lf 35736342700049) (lf 864791192469504054) (lf 35736342700049) (lf 35736342700049)) (node (lf 1663171) (lf 1130484879457419272) (lf 1663171) (lf 1663171)) (node (lf 131407411994799) (lf 828753600296828940) (lf 131407411994799) (lf 131407411994799)) (lf 12080734260))) (node (node (node (lf 10000375941) (lf 7896071238244798824472) (lf 10000375941) (lf 10000375941)) (node (lf 12416589961) (lf 1080990361923141690) (lf 12416589961) (lf 12416589961)) (node (lf 1513254010252492816) (lf 134702523662358) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2056381)) (node (node (lf 5436088337) (lf 1080958476085575724) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 1035951073020133448) (lf 62125695672337) (lf 62125695672337)) (node (lf 1576329145188204574) (lf 134702523793446) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3227943)) (node (node (lf 48930482233353) (lf 14631206964) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416639129) (lf 8855491115348650704982) (lf 12416639129) (lf 12416639129)) (node (lf 66528037642313) (lf 138002668781648) (lf 66528037642313) (lf 66528037642313)) (lf 3309929)) (node (node (lf 2617548835) (lf 1026940574022533174) (lf 2617548835) (lf 2617548835)) (node (lf 125357547602052) (lf 1103492968507588616) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507192107217) (lf 828750302432985110) (lf 132507192107217) (lf 132507192107217)) (lf 1138746))) (node (node (node (lf 10268778629) (lf 126454038577176) (lf 10268778629) (lf 10268778629)) (node (lf 783720904639398026) (lf 125357211287616) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1080987069898621072) (lf 134702523695130) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1157561459784024256)) (node (node (lf 1812127763) (lf 1080983768879988780) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 1080973870188331080) (lf 132504104607917) (lf 132504104607917)) (node (lf 140752589553824) (lf 1130514568553513002) (lf 140752589553824) (lf 140752589553824)) (lf 3260721)) (node (node (lf 828746454143238280) (lf 8486529193584326639668) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581245) (lf 1035953273654001764) (lf 1581245) (lf 1581245)) (node (lf 9224444023324234301610) (lf 675614716802023432) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359091)) (node (node (lf 8338730055520019054755) (lf 8855491097756464660534) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1130493675819008012) (lf 1646665) (lf 1646665)) (node (lf 2056437) (lf 90166933520420) (lf 2056437) (lf 2056437)) (lf 109959619084299)))) (node (node (node (node (lf 286739) (lf 131949851967495) (lf 286739) (lf 286739)) (node (lf 15369412773) (lf 1080973869248479290) (lf 15369412773) (lf 15369412773)) (node (lf 12175328513094792527882) (lf 1130494775867523092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147495) (lf 999895880608448560) (lf 8121147495) (lf 8121147495))) (node (node (lf 11610988677) (lf 9150611964845915668504) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486564) (lf 8855464081656258527296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104422856315822162) (lf 1130514567882424352) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3162383)) (node (node (lf 810731505810817156) (lf 8633895980591412068404) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347742228) (lf 16644833400) (lf 169328347742228) (lf 169328347742228)) (node (lf 1603336999258325028) (lf 1130525564072607792) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3547567)) (node (node (lf 103364831641740) (lf 1116992771199549494) (lf 103364831641740) (lf 103364831641740)) (node (lf 1153027620096901296) (lf 9150639029324633423974) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 69826438291503) (lf 6272559594774731063308) (lf 69826438291503) (lf 69826438291503)) (lf 119856969113624))) (node (node (node (lf 872488965) (lf 8855256894083166552088) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 128657491050554) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1130534358286712852) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264484952) (lf 114356189331536) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695883) (lf 100067101294636) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 131954818023496) (lf 11879702699) (lf 11879702699)) (node (lf 8120901657) (lf 1103489671851704356) (lf 8120901657) (lf 8120901657)) (lf 3244315)) (node (node (lf 117659959230615) (lf 8486367063997741006900) (lf 117659959230615) (lf 117659959230615)) (node (lf 828762948696850582) (lf 119861129756758) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16040911015) (lf 134703328591940) (lf 16040911015) (lf 16040911015)) (lf 3293535)) (node (node (lf 10625612834976808763408) (lf 117659958689846) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235375299) (lf 1103469878763061256) (lf 15235375299) (lf 15235375299)) (node (lf 1080995317913600174) (lf 7453277316283856453644) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 12214951990))) (node (node (node (lf 13221666949) (lf 9150449835259330035736) (lf 13221666949) (lf 13221666949)) (node (lf 101166211170440) (lf 128651317035066) (lf 101166211170440) (lf 101166211170440)) (node (lf 123709085573321) (lf 1130517865746268182) (lf 123709085573321) (lf 123709085573321)) (lf 2007277)) (node (node (lf 11879456909) (lf 8633941012189639344172) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 123158725115976) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123710025195727) (lf 1130517866820010022) (lf 123710025195727) (lf 123710025195727)) (lf 3162411)) (node (node (lf 88520954929301) (lf 128654940913716) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184565) (lf 126458871365734) (lf 136902151184565) (lf 136902151184565)) (node (lf 13282196226605860028488) (lf 138003608223832) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3441003)) (node (node (lf 2886000675) (lf 119858982273078) (lf 2886000675) (lf 2886000675)) (node (lf 15503794371) (lf 134699301928968) (lf 15503794371) (lf 15503794371)) (node (lf 1153054011731837136) (lf 82470352125974) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 131948912001035))) (node (node (node (lf 110511187435657) (lf 10201579544) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053937981793255562) (lf 136352327729216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 679955) (lf 1130517866014703642) (lf 679955) (lf 679955)) (lf 3318163)) (node (node (lf 14161191059) (lf 8634103141776224976940) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 126458199326806) (lf 16174686353) (lf 16174686353)) (node (lf 7181492323) (lf 138000118513706) (lf 7181492323) (lf 7181492323)) (lf 3391797)) (node (node (lf 10404224882845061103626) (lf 8855473082258443518004) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4362559543) (lf 1080990369439416422) (lf 4362559543) (lf 4362559543)) (node (lf 15906726117) (lf 7453250292487068925960) (lf 15906726117) (lf 15906726117)) (lf 3408249)) (node (node (lf 55528894341157) (lf 1080963974583681078) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 1103478675124649996) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056439) (lf 909828290939273254) (lf 2056439) (lf 2056439)) (lf 1835147)))) (node (node (node (node (lf 1138821) (lf 9150359763266782461976) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 15301640250) (lf 125906229436549) (lf 125906229436549)) (node (lf 129207314768067) (lf 1130500273425743892) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800663) (lf 107764488405060) (lf 8523800663) (lf 8523800663))) (node (node (lf 385041) (lf 1035911485635477528) (lf 385041) (lf 385041)) (node (lf 8707709976289488437388) (lf 8855473088855513284672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134423) (lf 137999447425056) (lf 14430134423) (lf 14430134423)) (lf 3293455)) (node (node (lf 47832447000599) (lf 864790088797077556) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 131956697071716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1099008066820260036) (lf 1130534360165761072) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162443)) (node (node (lf 6375612447) (lf 7896071254737473241142) (lf 6375612447) (lf 6375612447)) (node (lf 9445602263833815416992) (lf 1117019159881777254) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 110621361578709332299202606) (lf 7453151215494289850380) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 94561892663303))) (node (node (node (lf 1409392645) (lf 10201022488) (lf 1409392645) (lf 1409392645)) (node (lf 12416508069) (lf 128657893703738) (lf 12416508069) (lf 12416508069)) (node (lf 16040730831) (lf 1103472078725873686) (lf 16040730831) (lf 16040730831)) (lf 140754200477940)) (node (node (lf 1140957193) (lf 9150404810258172526636) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 8634040106774604464200) (lf 16040452267) (lf 16040452267)) (node (lf 122610245001371) (lf 1130525563267301412) (lf 122610245001371) (lf 122610245001371)) (lf 3211553)) (node (node (lf 13745439023113) (lf 981894682009731124) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107986675685179542) (lf 123159664640086) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66527500755045) (lf 134703731114058) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)) (node (node (lf 12953329809) (lf 126456051843126) (lf 12953329809) (lf 12953329809)) (node (lf 6778593349) (lf 1103473177297993736) (lf 6778593349) (lf 6778593349)) (node (lf 62129856913489) (lf 8781559983183671934988) (lf 62129856913489) (lf 62129856913489)) (lf 1053942375476805643))) (node (node (node (lf 319495) (lf 1008916277894905880) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 7896107289032050409536) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085524113) (lf 134700241584150) (lf 123709085524113) (lf 123709085524113)) (lf 8523735135)) (node (node (lf 14026940553) (lf 14631141420) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 1026930674659786824) (lf 132503030849709) (lf 132503030849709)) (node (lf 123160269340878) (lf 134701315325990) (lf 123160269340878) (lf 123160269340878)) (lf 3309867)) (node (node (lf 101715631349911) (lf 8855401024664405458996) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711688377) (lf 15034171518) (lf 16711688377) (lf 16711688377)) (node (lf 1630363545429098538) (lf 138003608305758) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3285391)) (node (node (lf 11476967587) (lf 8486529194683838267446) (lf 11476967587) (lf 11476967587)) (node (lf 15503843523) (lf 1103512759717183496) (lf 15503843523) (lf 15503843523)) (node (lf 1153054011731607728) (lf 828753601639006240) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 12885426187))) (node (node (node (lf 106507) (lf 8855401009271242670104) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 8855401031261475225664) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 137999044902938) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 12013756563) (lf 8855473077860397006892) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 14362329174) (lf 3691421747) (lf 3691421747)) (node (lf 15369789603) (lf 1103512761998884906) (lf 15369789603) (lf 15369789603)) (lf 3522869)) (node (node (lf 14698111123) (lf 9150666023434607001652) (lf 14698111123) (lf 14698111123)) (node (lf 8523358255) (lf 1117024664016584816) (lf 8523358255) (lf 8523358255)) (node (lf 15906676909) (lf 101164197412872) (lf 15906676909) (lf 15906676909)) (lf 3506553)) (node (node (lf 10773348923200854310916) (lf 963875879145439290) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852041) (lf 1130514566540247052) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056419) (lf 101166210678822) (lf 2056419) (lf 2056419)) (lf 119861129429003))))) (node (node (node (node (node (lf 90117) (lf 125359358771211) (lf 90117) (lf 90117)) (node (lf 99517413499043) (lf 1080969471201902650) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490495625) (lf 1130534357749841932) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 7453367404769078444074) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 1026943870544150552) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 1053962172457893952) (lf 97318390292645) (lf 97318390292645)) (node (lf 729157) (lf 1130494776672829472) (lf 729157) (lf 729157)) (lf 3326217)) (node (node (lf 10268876947) (lf 9150666019036560490540) (lf 10268876947) (lf 10268876947)) (node (lf 12148170915) (lf 16107913328) (lf 12148170915) (lf 12148170915)) (node (lf 15772442787) (lf 1130511270421233712) (lf 15772442787) (lf 15772442787)) (lf 3211583)) (node (node (lf 10403094669) (lf 963870381587251254) (lf 10403094669) (lf 10403094669)) (node (lf 11732417493144888000542) (lf 1035953267077333092) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 62129856929871) (lf 936823496263729160) (lf 62129856929871) (lf 62129856929871)) (lf 3359103))) (node (node (node (lf 1335435) (lf 819738698957897752) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 1032250) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8634058124478159274122) (lf 1103496267847827476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130775) (lf 130854232637528) (lf 16712130775) (lf 16712130775))) (node (node (lf 647199) (lf 1116976278928293912) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 9150666030031676768320) (lf 7449485359) (lf 7449485359)) (node (lf 5973401673) (lf 1103473179177041956) (lf 5973401673) (lf 5973401673)) (lf 3277079)) (node (node (lf 84023517546408279781031942) (lf 1035926877187293236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (node (lf 1892455) (lf 16845832280) (lf 1892455) (lf 1892455)) (lf 3342673)) (node (node (lf 6375596055) (lf 8633941017687197483062) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1103458883646619656) (lf 13624713411) (lf 13624713411)) (node (lf 132507192058063) (lf 8781316788803793485836) (lf 132507192058063) (lf 132507192058063)) (lf 819754091852234763))) (node (node (node (lf 10000343173) (lf 1080947480969297944) (lf 10000343173) (lf 10000343173)) (node (lf 12416589989) (lf 1117018059967332410) (lf 12416589989) (lf 12416589989)) (node (lf 1958095) (lf 1130496975025029142) (lf 1958095) (lf 1958095)) (lf 2056411)) (node (node (lf 3288473609) (lf 119858310627372) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 1080983770759037000) (lf 62126769446959) (lf 62126769446959)) (node (lf 1826911) (lf 1130496976098770982) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 18143619751945) (lf 9150485879449511854132) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526455) (lf 8634112172065223917654) (lf 12953526455) (lf 12953526455)) (node (lf 66528037642341) (lf 134704133767248) (lf 66528037642341) (lf 66528037642341)) (lf 3457383)) (node (node (lf 123708011454609) (lf 9150548930943806783542) (lf 123708011454609) (lf 123708011454609)) (node (lf 109964384813188) (lf 134702523547656) (lf 109964384813188) (lf 109964384813188)) (node (lf 1657386792662138928) (lf 828753600833699860) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 105557411708935))) (node (node (node (lf 9740205143286557491204) (lf 117657945423896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884532267569981440010) (lf 117660629778496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080978823360086160) (lf 1130494776270176282) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 17248952545)) (node (node (lf 1204243) (lf 1008923975818592300) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 8855491107652069310536) (lf 11879686289) (lf 11879686289)) (node (lf 123709957996704) (lf 1130500274902138922) (lf 123709957996704) (lf 123709957996704)) (lf 3178801)) (node (node (lf 101715631349897) (lf 1035951071677956148) (lf 101715631349897) (lf 101715631349897)) (node (lf 1414162721943142426) (lf 1080992568060018794) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407411765419) (lf 828743704423596040) (lf 131407411765419) (lf 131407411765419)) (lf 3457393)) (node (node (lf 15235080355) (lf 8634112154473037873206) (lf 15235080355) (lf 15235080355)) (node (lf 126458200129730) (lf 1130488178260787212) (lf 126458200129730) (lf 126458200129730)) (node (lf 679987) (lf 828753601907441700) (lf 679987) (lf 679987)) (lf 1053947875249963072)))) (node (node (node (node (lf 548871) (lf 128651317035019) (lf 548871) (lf 548871)) (node (lf 11611185285) (lf 123158724673594) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1103469879568367636) (lf 1663051) (lf 1663051)) (node (lf 2007221) (lf 936849889374634032) (lf 2007221) (lf 2007221))) (node (node (lf 1206973497100812292) (lf 123155503890456) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130303739125901) (lf 1080987068757049408) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257321074708) (lf 134702523744288) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3260685)) (node (node (lf 12147957909) (lf 100067638165556) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 15436873830) (lf 1482805) (lf 1482805)) (node (lf 57731139018789) (lf 1130517867491098672) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 103364831690900) (lf 1035927976698921014) (lf 103364831690900) (lf 103364831690900)) (node (lf 175926222913568) (lf 9150666049822886068324) (lf 175926222913568) (lf 175926222913568)) (node (lf 69826438324327) (lf 5903624713299868942348) (lf 69826438324327) (lf 69826438324327)) (lf 83566776221707))) (node (node (node (lf 1597603) (lf 8412535036313332006936) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 117656200593466) (lf 12282355879) (lf 12282355879)) (node (lf 7449747535) (lf 134700107366420) (lf 7449747535) (lf 7449747535)) (node (lf 16577650871) (lf 107759119564868) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433745) (lf 9150395803058917769260) (lf 1433745) (lf 1433745)) (node (lf 385063) (lf 15034024008) (lf 385063) (lf 385063)) (node (lf 66526426882073) (lf 1130500274499485732) (lf 66526426882073) (lf 66526426882073)) (lf 3522841)) (node (node (lf 100065759912082) (lf 105565196386356) (lf 100065759912082) (lf 100065759912082)) (node (lf 101717107859607) (lf 136355548954736) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040911075) (lf 138004682702958) (lf 16040911075) (lf 16040911075)) (lf 3408215)) (node (node (lf 10625612834976808763408) (lf 109963377180726) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1728707) (lf 1103464381204840456) (lf 1728707) (lf 1728707)) (node (lf 1080995317913796814) (lf 7453232280287582666764) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1080962874132037643))) (node (node (node (lf 11074117765) (lf 981890282084106264) (lf 11074117765) (lf 11074117765)) (node (lf 828759099600830600) (lf 126452293746746) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12396716465226540187664) (lf 138001058545686) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2105589)) (node (node (lf 5436219409) (lf 94566456180780) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 1053965471529648200) (lf 62126769446929) (lf 62126769446929)) (node (lf 12913288357382309134366) (lf 138001058676774) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3260711)) (node (node (lf 10330573011789929414664) (lf 15033860148) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711622839) (lf 9150666042126304673878) (lf 16711622839) (lf 16711622839)) (node (lf 13282160193960349040712) (lf 1103512764549021776) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342697)) (node (node (lf 2885984291) (lf 1035947773277290550) (lf 2885984291) (lf 2885984291)) (node (lf 125357748953220) (lf 1130514566271811592) (lf 125357748953220) (lf 125357748953220)) (node (lf 132507191877809) (lf 720658409657204758) (lf 132507191877809) (lf 132507191877809)) (lf 14630871098))) (node (node (node (lf 110511187370117) (lf 128653061865496) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 126456722931776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 138001058578458) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 10134659219) (lf 119858311184428) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 1117002667207360584) (lf 132503030833297) (lf 132503030833297)) (node (lf 6913040483) (lf 1103496269324222506) (lf 6913040483) (lf 6913040483)) (lf 3309873)) (node (node (lf 828750302635278472) (lf 8855464075059188760628) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058221) (lf 1080989269927788644) (lf 12685058221) (lf 12685058221)) (node (lf 9224435015574619766954) (lf 828750301493461000) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3391859)) (node (node (lf 1351717) (lf 9150639002936354357302) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1130494775330652172) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007267) (lf 828755801064947750) (lf 2007267) (lf 2007267)) (lf 109960491941960)))) (node (node (node (node (lf 548883) (lf 131949851967499) (lf 548883) (lf 548883)) (node (lf 15369281669) (lf 109959619084346) (lf 15369281669) (lf 15369281669)) (node (lf 120410416439491) (lf 1103475377126588436) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147479) (lf 96764003287088) (lf 8121147479) (lf 8121147479))) (node (node (lf 774698310208405636) (lf 1026904286380720152) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 9150611986836148224064) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151126) (lf 1103496268653133856) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535)) (node (node (lf 1237015) (lf 8855256909476329340980) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 1835134) (lf 101716973740181) (lf 101716973740181)) (node (lf 1603338648727093284) (lf 134701986414640) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3195205)) (node (node (lf 2214846491) (lf 100064014319670) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620096901280) (lf 1053968765098475622) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 110621361578709332567834670) (lf 6493920523659648335884) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 1026904284635267083))) (node (node (node (lf 1409359877) (lf 9150404799263056248856) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 131956025983034) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448523) (lf 1130488178931875862) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161192) (lf 122052770775128) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695919) (lf 981884785868062764) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 136352864600136) (lf 11879702695) (lf 11879702695)) (node (lf 66526426767385) (lf 1130514568150859812) (lf 66526426767385) (lf 66526426767385)) (lf 3277083)) (node (node (lf 117659959222418) (lf 8633941016587685855284) (lf 117659959222418) (lf 117659959222418)) (node (lf 1107986675685277862) (lf 1026943874704900182) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16577781927) (lf 1103512763743715396) (lf 16577781927) (lf 16577781927)) (lf 3318163)) (node (node (lf 10805780625) (lf 14631223350) (lf 10805780625) (lf 10805780625)) (node (lf 1613893) (lf 1130491476527284232) (lf 1613893) (lf 1613893)) (node (lf 1080995317645164718) (lf 792710507210866700) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 119858981683211))) (node (node (node (lf 13221798021) (lf 864774699795087384) (lf 13221798021) (lf 13221798021)) (node (lf 101166882275464) (lf 131949851967546) (lf 101166882275464) (lf 101166882275464)) (node (lf 132505178595529) (lf 134700241453078) (lf 132505178595529) (lf 132505178595529)) (lf 2007229)) (node (node (lf 14026940557) (lf 864785694911365164) (lf 14026940557) (lf 14026940557)) (node (lf 11216124835161333678096) (lf 8486529204579442917448) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123710025162959) (lf 134701315194918) (lf 123710025162959) (lf 123710025162959)) (lf 3195179)) (node (node (lf 84122774184073) (lf 131953475846196) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 128657894621290) (lf 12416622745) (lf 12416622745)) (node (lf 1925227) (lf 16442523736) (lf 1925227) (lf 1925227)) (lf 3457387)) (node (node (lf 3422871587) (lf 1026943872557416502) (lf 3422871587) (lf 3422871587)) (node (lf 14430101705) (lf 137997836812296) (lf 14430101705) (lf 14430101705)) (node (lf 1153054011731837104) (lf 828753601236353050) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 8456192011))) (node (node (node (lf 13490069641) (lf 1008923974476415000) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 12885934144) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 137999044771866) (lf 14698602707) (lf 14698602707)) (lf 3482023)) (node (node (lf 10403111059) (lf 9150611975841031946284) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 128657222615126) (lf 132504104607889) (lf 132504104607889)) (node (lf 15504023779) (lf 1130525563669954602) (lf 15504023779) (lf 15504023779)) (lf 3424565)) (node (node (lf 1270031589404983306) (lf 9150620987438333214772) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 4362559519) (lf 126458870612070) (lf 4362559519) (lf 4362559519)) (node (lf 15906726061) (lf 882806691161735176) (lf 15906726061) (lf 15906726061)) (lf 3424633)) (node (node (lf 55528357404677) (lf 1116992771602710582) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933166948361) (lf 1130500272888872972) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 936849888703545382) (lf 2023651) (lf 2023651)) (lf 15435874315)))) (node (node (node (node (lf 1204357) (lf 774702707247513624) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 15435874362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981897982089117834) (lf 134702523645972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798679) (lf 111063023288394) (lf 7986798679) (lf 7986798679))) (node (node (lf 647185) (lf 8855491081263790243864) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 1035933475868033088) (lf 1433647) (lf 1433647)) (node (lf 16577716439) (lf 1130525562998865952) (lf 16577716439) (lf 16577716439)) (lf 3326223)) (node (node (lf 84022336846697872777953286) (lf 900818886352912436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759956) (lf 136354743648356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1099008066820260004) (lf 134703329247300) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195211)) (node (node (lf 2080595991) (lf 981890284097372214) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 9150666053121420951658) (lf 1597507) (lf 1597507)) (node (lf 110621361574202983892762670) (lf 7674512144379207122956) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 94561892663307))) (node (node (node (lf 2483134469) (lf 963853888912834584) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 131956428636218) (lf 11208532105) (lf 11208532105)) (node (lf 1695947) (lf 1130493676490096662) (lf 1695947) (lf 1695947)) (lf 1153058410315284664)) (node (node (lf 2214731789) (lf 819749698637578284) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 8855401035659521736776) (lf 16040452263) (lf 16040452263)) (node (lf 1126021967331868874) (lf 134701181108260) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244321)) (node (node (lf 48929945346069) (lf 1008916279773954100) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107986125593821334) (lf 8486529212276024311894) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 57731273498697) (lf 1130525565817438282) (lf 57731273498697) (lf 57731273498697)) (lf 3424613)) (node (node (lf 15100813457) (lf 128655075131446) (lf 15100813457) (lf 15100813457)) (node (lf 11953940559313576148996) (lf 1130494775062216712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856913457) (lf 76972793987084) (lf 62129856913457) (lf 62129856913457)) (lf 1080963973643681803))) (node (node (node (lf 1122313) (lf 8412616101106624823320) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 981894682815037504) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178546321) (lf 137998776467478) (lf 132505178546321) (lf 132505178546321)) (lf 1720444884563640414)) (node (node (lf 11879587985) (lf 15033794604) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 8634112164368642523208) (lf 12953460911) (lf 12953460911)) (node (lf 122610177982670) (lf 137999850209318) (lf 122610177982670) (lf 122610177982670)) (lf 3375405)) (node (node (lf 101715094462601) (lf 1026940573888315444) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 1080989269525135460) (lf 16711622809) (lf 16711622809)) (node (lf 1630361895557480490) (lf 1130534363252768862) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309935)) (node (node (lf 12013838499) (lf 8634103147273783115830) (lf 12013838499) (lf 12013838499)) (node (lf 15503909059) (lf 1130534357481406472) (lf 15503909059) (lf 15503909059)) (node (lf 1153054011597390000) (lf 7453250305681208459296) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 12886040640))) (node (node (node (lf 221195) (lf 9150548914451132366872) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 9150548936441364922432) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1130534358689366042) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 14161240211) (lf 9150620983040286703660) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 1835226) (lf 3959857203) (lf 3959857203)) (node (lf 15772475619) (lf 1130534359763107882) (lf 15772475619) (lf 15772475619)) (lf 3359035)) (node (node (lf 119857170497674) (lf 1080962875072053300) (lf 119857170497674) (lf 119857170497674)) (node (lf 8523358239) (lf 131956428750960) (lf 8523358239) (lf 8523358239)) (node (lf 1080994218402152620) (lf 7674728314962298044424) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3539321)) (node (node (lf 10773348927598900822020) (lf 119859652853818) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874249) (lf 1130517865075179532) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056403) (lf 1071957877524906022) (lf 2056403) (lf 2056403)) (lf 123159664746582))))) (node (node (node (node (node (lf 155653) (lf 136354475368568) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 1116998268757737530) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399305) (lf 1103464382010146836) (lf 14027399305) (lf 14027399305)) (node (lf 9224480056518695862450) (lf 882798991359115306) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1400971) (lf 1035951069798907928) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 1080983770222166080) (lf 97318390292621) (lf 97318390292621)) (node (lf 729109) (lf 1130496975696117792) (lf 729109) (lf 729109)) (lf 3178765)) (node (node (lf 99516071190675) (lf 1080958477025542188) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 16644784248) (lf 12148170899) (lf 12148170899)) (node (lf 8634112179769926238370) (lf 1103492971191943216) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244351)) (node (node (lf 10805747853) (lf 119858981716022) (lf 10805747853) (lf 10805747853)) (node (lf 11732696716321784971294) (lf 8855491123045232099428) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 62129856929839) (lf 74773770731528) (lf 62129856929839) (lf 62129856929839)) (lf 3383707))) (node (node (node (lf 1597579) (lf 7084369463003828371480) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 123159664312378) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1130517865612050452) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 936856480538820676) (lf 16712130743) (lf 16712130743))) (node (node (lf 647215) (lf 7084360466799689891884) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 1080969472141819968) (lf 3154468903) (lf 3154468903)) (node (lf 8120901719) (lf 1103475378200330276) (lf 8120901719) (lf 8120901719)) (lf 3293463)) (node (node (lf 100615582834835) (lf 1080962874132086836) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691307031) (lf 15436071014) (lf 3691307031) (lf 3691307031)) (node (lf 61029942616103) (lf 16443179112) (lf 61029942616103) (lf 61029942616103)) (lf 3391829)) (node (node (lf 778271) (lf 8855301946572114755638) (lf 778271) (lf 778271)) (node (lf 14161584323) (lf 1130480481410842632) (lf 14161584323) (lf 14161584323)) (node (lf 132507192058031) (lf 7453205258689818394636) (lf 132507192058031) (lf 132507192058031)) (lf 98959939239947))) (node (node (node (lf 11074084997) (lf 83571339903000) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 125352782102586) (lf 11879620745) (lf 11879620745)) (node (lf 16040845519) (lf 1103478675795738646) (lf 16040845519) (lf 16040845519)) (lf 2105595)) (node (node (lf 5435957257) (lf 1035922479140782124) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 119860190232648) (lf 35737416605713) (lf 35737416605713)) (node (lf 69825364418639) (lf 1103478676869480486) (lf 69825364418639) (lf 69825364418639)) (lf 3162407)) (node (node (lf 48930482233365) (lf 900818889976905780) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288719513) (lf 8855473100950141190230) (lf 106115288719513) (lf 106115288719513)) (node (lf 62129454227529) (lf 1130525566220091472) (lf 62129454227529) (lf 62129454227529)) (lf 3178857)) (node (node (lf 1008911880453030032) (lf 963870384271835190) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1026930679425286276) (lf 138001058430984) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1657386792661942320) (lf 7453250299084138692628) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 475143))) (node (node (node (lf 9740205143287027277830) (lf 15033630744) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129204361732267) (lf 14631305280) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080987069898670224) (lf 1130496975293464602) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17248952513)) (node (node (lf 1543675923) (lf 9150548925446248644652) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 1053952272424058952) (lf 16174686381) (lf 16174686381)) (node (lf 140752589668512) (lf 138001058709546) (lf 140752589668512) (lf 140752589668512)) (lf 3211569)) (node (node (lf 720660063086346376) (lf 1080987067951743028) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559221) (lf 128657491214442) (lf 12953559221) (lf 12953559221)) (node (lf 9224444023324234498250) (lf 666607517547266056) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3482023)) (node (node (lf 12013887651) (lf 8855473083357955145782) (lf 12013887651) (lf 12013887651)) (node (lf 126458200178888) (lf 1130491476795719692) (lf 126458200178888) (lf 126458200178888)) (node (lf 1666396739890462770) (lf 765702103586127908) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 105562445430848)))) (node (node (node (node (lf 155659) (lf 128652189614186) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 1026930672914726970) (lf 15369347237) (lf 15369347237)) (node (lf 1486230763019452426) (lf 1103472078591655956) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023543) (lf 101166881636400) (lf 2023543) (lf 2023543))) (node (node (lf 9887652990688889487364) (lf 8486529178191163850776) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 8486529200181396406336) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 1103489671583268896) (lf 1761367) (lf 1761367)) (lf 3293453)) (node (node (lf 99516071190661) (lf 7896026217641687826484) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347856932) (lf 15705309290) (lf 169328347856932) (lf 169328347856932)) (node (lf 1603338648727339076) (lf 134701986283568) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3440961)) (node (node (lf 103364831690892) (lf 1053942375476838454) (lf 103364831690892) (lf 103364831690892)) (node (lf 106115288670369) (lf 1080989263351119972) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826438324303) (lf 6051198665889813790732) (lf 69826438324303) (lf 69826438324303)) (lf 864774695634010119))) (node (node (node (lf 873787397950750852) (lf 8486322012608304431128) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15503581351) (lf 15034171450) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 137998642249748) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 1071964470836396100) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 819749694074175532) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 125357748158536) (lf 7449468967) (lf 7449468967)) (node (lf 8120901705) (lf 134702523777060) (lf 8120901705) (lf 8120901705)) (lf 3162395)) (node (node (lf 117657945956498) (lf 1008911881727377460) (lf 117657945956498) (lf 117657945956498)) (node (lf 135802102669479) (lf 16107159664) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007335) (lf 1103496271069052996) (lf 15504007335) (lf 15504007335)) (lf 3162463)) (node (node (lf 1297054836638023696) (lf 8486403093894271664182) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1859779) (lf 1130485978969063432) (lf 1859779) (lf 1859779)) (node (lf 1080995317913796782) (lf 7453250294686092181516) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 98964502642699))) (node (node (node (lf 13221601413) (lf 8412580072309605793816) (lf 13221601413) (lf 13221601413)) (node (lf 101166882275492) (lf 1080992560946430010) (lf 101166882275492) (lf 101166882275492)) (node (lf 12396716465226540187664) (lf 1103489670912180246) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2105581)) (node (node (lf 9731940489) (lf 105564659515436) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 1080987069293920328) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12913288357382309134366) (lf 1130514568285077542) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3309863)) (node (node (lf 10330573015638421454856) (lf 125356405981236) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953526453) (lf 1080981566769725526) (lf 12953526453) (lf 12953526453)) (node (lf 13282196222757368004680) (lf 1130534362313244752) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359083)) (node (node (lf 3422855203) (lf 1053962171786805302) (lf 3422855203) (lf 3422855203)) (node (lf 13893181635) (lf 1103496267042521096) (lf 13893181635) (lf 13893181635)) (node (lf 132507057660081) (lf 828753600967917590) (lf 132507057660081) (lf 132507057660081)) (lf 125351036928011))) (node (node (node (lf 13490004101) (lf 131951596797976) (lf 13490004101) (lf 13490004101)) (node (lf 1053937981860438154) (lf 128655746220096) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 712787) (lf 1130511268944838682) (lf 712787) (lf 712787)) (lf 3187075)) (node (node (lf 10403094675) (lf 1053965469650599980) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 15034138710) (lf 12953460881) (lf 12953460881)) (node (lf 7181475939) (lf 1130517867088445482) (lf 7181475939) (lf 7181475939)) (lf 3326257)) (node (node (lf 828750302635262088) (lf 9150611980239078457396) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1548469) (lf 1117018066946818148) (lf 1548469) (lf 1548469)) (node (lf 9224444022773874507946) (lf 720650713075810312) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3252619)) (node (node (lf 55528357404707) (lf 1053942376819408950) (lf 55528357404707) (lf 55528357404707)) (node (lf 57729796874309) (lf 1103475376589717516) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007251) (lf 828759099599880230) (lf 2007251) (lf 2007251)) (lf 14362435670)))) (node (node (node (node (lf 548899) (lf 7895981166252251250712) (lf 548899) (lf 548899)) (node (lf 99517413499013) (lf 1785914) (lf 99517413499013) (lf 99517413499013)) (node (lf 129206509461699) (lf 1130496974890811412) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147447) (lf 1071953475720118320) (lf 8121147447) (lf 8121147447))) (node (node (lf 139275) (lf 8855473066865280729112) (lf 139275) (lf 139275)) (node (lf 8707709976289488486540) (lf 1026926276613275712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104419557713788950) (lf 1130517866417356832) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3244303)) (node (node (lf 47830433718291) (lf 9150404814656219037748) (lf 47830433718291) (lf 47830433718291)) (node (lf 99517816152213) (lf 126459138850916) (lf 99517816152213) (lf 99517816152213)) (node (lf 130307497681093) (lf 138000521297968) (lf 130307497681093) (lf 130307497681093)) (lf 3227973)) (node (node (lf 2214846487) (lf 7379562420672666271798) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620096835744) (lf 9150666050922397696102) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 110620845065368920025317422) (lf 828743704692031500) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080947480969019403))) (node (node (node (lf 2483101701) (lf 819738703521300504) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652258) (lf 14630764602) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1712335) (lf 1103469879702585366) (lf 1712335) (lf 1712335)) (node (lf 206716307161176) (lf 130849266532440) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 113261375783050) (lf 8412535047308448284716) (lf 113261375783050) (lf 113261375783050)) (node (lf 16040468655) (lf 13422805064) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066955) (lf 1103496268921569316) (lf 122610245066955) (lf 122610245066955)) (lf 3293467)) (node (node (lf 1253401) (lf 864790092957876276) (lf 1253401) (lf 1253401)) (node (lf 1107986675685277846) (lf 1080987070233444438) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1108016365720846502) (lf 1130534361507938372) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342687)) (node (node (lf 12953329817) (lf 15033876534) (lf 12953329817) (lf 12953329817)) (node (lf 55530236715075) (lf 1103472077786349576) (lf 55530236715075) (lf 55530236715075)) (node (lf 1076488969238724782) (lf 101164465848332) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 119858982379574))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (node (lf 101166882259080) (lf 136347898544186) (lf 101166882259080) (lf 101166882259080)) (node (lf 132506252353743) (lf 137998776336406) (lf 132506252353743) (lf 132506252353743)) (lf 1941693)) (node (node (lf 10805715081) (lf 8486403088396713525292) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 8855464086054305038408) (lf 11879702701) (lf 11879702701)) (node (lf 122610245099727) (lf 137999850078246) (lf 122610245099727) (lf 122610245099727)) (lf 3244331)) (node (node (lf 101715094462613) (lf 12080627764) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 131956429504624) (lf 16711622837) (lf 16711622837)) (node (lf 61030076604459) (lf 134706147213400) (lf 61030076604459) (lf 61030076604459)) (lf 3162479)) (node (node (lf 6644097059) (lf 1053965470321688630) (lf 6644097059) (lf 6644097059)) (node (lf 15503843529) (lf 1130525561388253192) (lf 15503843529) (lf 15503843529)) (node (lf 1085498367919390896) (lf 7453250302382673575962) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 9329164346))) (node (node (node (lf 13490135177) (lf 8412679151501408124952) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131685) (lf 1008923977160769600) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 1130525562596212762) (lf 14430134467) (lf 14430134467)) (lf 3514795)) (node (node (lf 12013723795) (lf 1026915281496997932) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 131955757547606) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15772459235) (lf 134701583761450) (lf 15772459235) (lf 15772459235)) (lf 3473717)) (node (node (lf 1270046982769172490) (lf 1035926878798266420) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 8523358267) (lf 1117021365481701482) (lf 8523358267) (lf 8523358267)) (node (lf 16175177957) (lf 936849886690279432) (lf 16175177957) (lf 16175177957)) (lf 3449251)) (node (node (lf 55528894275589) (lf 900825483422728250) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259970569) (lf 134702523580428) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 101166210547750) (lf 2023635) (lf 2023635)) (lf 16643981323)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 15704342586) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 138001058529300) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986798647) (lf 114361558171728) (lf 7986798647) (lf 7986798647))) (node (node (lf 253963) (lf 1053925884144992280) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 8855491103254022799424) (lf 3288719403) (lf 3288719403)) (node (lf 14967038103) (lf 134700912672800) (lf 14967038103) (lf 14967038103)) (lf 3162391)) (node (node (lf 84023517438318590189256710) (lf 12080070708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 15301853284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1099004218327990436) (lf 138002266783818) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178833)) (node (node (lf 253979) (lf 1008911881861595190) (lf 253979) (lf 253979)) (node (lf 5033730115) (lf 1080992561886003306) (lf 5033730115) (lf 5033730115)) (node (lf 132507192090855) (lf 666609716570521612) (lf 132507192090855) (lf 132507192090855)) (lf 900814488306286603))) (node (node (node (lf 4630618117) (lf 119856968450072) (lf 4630618117) (lf 4630618117)) (node (lf 12416589991) (lf 1035953265466703930) (lf 12416589991) (lf 12416589991)) (node (lf 14966972619) (lf 1103473178237517846) (lf 14966972619) (lf 14966972619)) (lf 136905708437688)) (node (node (lf 3288473613) (lf 864785690750566444) (lf 3288473613) (lf 3288473613)) (node (lf 1071953480082866342) (lf 9150548940839411433544) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1126021967331868826) (lf 1103512761596231716) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3277089)) (node (node (lf 18143619768329) (lf 8412616116499787612212) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719541) (lf 8855464093750886432854) (lf 106115288719541) (lf 106115288719541)) (node (lf 66528037642343) (lf 134703731245130) (lf 66528037642343) (lf 66528037642343)) (lf 3457381)) (node (node (lf 15101075617) (lf 131953610063926) (lf 15101075617) (lf 15101075617)) (node (lf 125907571876035) (lf 1130496974085505032) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856716849) (lf 828744804740546580) (lf 62129856716849) (lf 62129856716849)) (lf 100064014286855))) (node (node (node (lf 9739988966106397196292) (lf 8855337958876459368472) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 1008916280579260480) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353681) (lf 1130534358420930582) (lf 132506252353681) (lf 132506252353681)) (lf 17249018097)) (node (node (lf 14027071633) (lf 125355869110316) (lf 14027071633) (lf 14027071633)) (node (lf 16174686383) (lf 8855473093253559795784) (lf 16174686383) (lf 16174686383)) (node (lf 123710025113761) (lf 1103512761730449446) (lf 123710025113761) (lf 123710025113761)) (lf 3391789)) (node (node (lf 88520954912905) (lf 1080983769416859700) (lf 88520954912905) (lf 88520954912905)) (node (lf 9150449853405433594008) (lf 125358956331108) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 131407546245347) (lf 134706147213416) (lf 131407546245347) (lf 131407546245347)) (lf 3342703)) (node (node (lf 15235063971) (lf 8855464076158700388406) (lf 15235063971) (lf 15235063971)) (node (lf 15503909071) (lf 1103463281961631756) (lf 15503909071) (lf 15503909071)) (node (lf 974947) (lf 101165807894560) (lf 974947) (lf 974947)) (lf 119859652853767))) (node (node (node (lf 352267) (lf 963853891597418520) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 963875881829974080) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 680005) (lf 1103472079396962336) (lf 680005) (lf 680005)) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 8855491092258906521644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 15302606948) (lf 3557187603) (lf 3557187603)) (node (lf 15504007363) (lf 134702523875376) (lf 15504007363) (lf 15504007363)) (lf 3391803)) (node (node (lf 10805797013) (lf 864791188308705334) (lf 10805797013) (lf 10805797013)) (node (lf 8523309111) (lf 136354475262072) (lf 8523309111) (lf 8523309111)) (node (lf 1957999) (lf 882780299661443080) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 11611185315) (lf 1026926274868150330) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745161) (lf 134699570364428) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056371) (lf 91266445148198) (lf 2056371) (lf 2056371)) (lf 117656200593419))))) (node (node (node (node (node (lf 286725) (lf 1080989262411497483) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 105561572507706) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912455598217) (lf 1130485979774369812) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040053) (lf 909820589123387434) (lf 2040053) (lf 2040053))) (node (node (lf 1663115) (lf 1080987066072694808) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 119859653361728) (lf 130304007577771) (lf 130304007577771)) (node (lf 5973254165) (lf 1103478676466827296) (lf 5973254165) (lf 5973254165)) (lf 3195149)) (node (node (lf 12147925139) (lf 819754092120686644) (lf 12147925139) (lf 12147925139)) (node (lf 12282388643) (lf 1785982) (lf 12282388643) (lf 12282388643)) (node (lf 1876069) (lf 1130514568956166192) (lf 1876069) (lf 1876069)) (lf 3277119)) (node (node (lf 12684894349) (lf 123157516599350) (lf 12684894349) (lf 12684894349)) (node (lf 1581121) (lf 9150639028225121796196) (lf 1581121) (lf 1581121)) (node (lf 69826572574823) (lf 5534689831825006821388) (lf 69826572574823) (lf 69826572574823)) (lf 3441023))) (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 1026938369496236090) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 134700107235348) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 936856481612562500) (lf 16577781975) (lf 16577781975))) (node (node (lf 81605370723245044590002182) (lf 98967589650476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 385067) (lf 1116998269160849472) (lf 385067) (lf 385067)) (node (lf 5973401625) (lf 1130496975964553252) (lf 5973401625) (lf 5973401625)) (lf 3408153)) (node (node (lf 118209782161559) (lf 98964502691892) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957927) (lf 131957099724906) (lf 101717107957927) (lf 101717107957927)) (node (lf 61029808365607) (lf 16845832296) (lf 61029808365607) (lf 61029808365607)) (lf 3490133)) (node (node (lf 1318945) (lf 9150449851752004452406) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1103463281693196296) (lf 15235326147) (lf 15235326147)) (node (lf 131407411994831) (lf 738667311682322444) (lf 131407411994831) (lf 131407411994831)) (lf 12080021515))) (node (node (node (lf 13221568645) (lf 105563317338136) (lf 13221568645) (lf 13221568645)) (node (lf 12416491657) (lf 1053968763756265530) (lf 12416491657) (lf 12416491657)) (node (lf 1712209) (lf 1130500273559961622) (lf 1712209) (lf 1712209)) (lf 2056429)) (node (node (lf 3288604689) (lf 1053936877918699564) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 1026943873765376072) (lf 62126769446957) (lf 62126769446957)) (node (lf 1576312102153994270) (lf 1130500274633703462) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3211559)) (node (node (lf 48929945329673) (lf 117659824472116) (lf 48929945329673) (lf 48929945329673)) (node (lf 136902151184567) (lf 1035945570495938646) (lf 136902151184567) (lf 136902151184567)) (node (lf 66527500738633) (lf 134704133898320) (lf 66527500738633) (lf 66527500738633)) (lf 3228009)) (node (node (lf 1335331) (lf 123159933534262) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 1103489669972656136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1657386792259289136) (lf 101165002588180) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 475147))) (node (node (node (lf 9731907717) (lf 125354526933016) (lf 9731907717) (lf 9731907717)) (node (lf 129204227498147) (lf 15033958464) (lf 129204227498147) (lf 129204227498147)) (node (lf 8855446076609906933904) (lf 1130500273828397082) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 17248821441)) (node (node (lf 1812111379) (lf 123159933452332) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 9150666034429723279432) (lf 106114751766673) (lf 106114751766673)) (node (lf 1153045214564843680) (lf 1103489672254357546) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244337)) (node (node (lf 828750302635278484) (lf 123157382938676) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953559213) (lf 131956026097776) (lf 12953559213) (lf 12953559213)) (node (lf 9224444023324234498218) (lf 828744803935240200) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3539313)) (node (node (lf 15235113123) (lf 1035927978309894198) (lf 15235113123) (lf 15235113123)) (node (lf 126458200178882) (lf 1103472078054785036) (lf 126458200178882) (lf 126458200178882)) (node (lf 2023669) (lf 792723701350400036) (lf 2023669) (lf 2023669)) (lf 123158724673543)))) (node (node (node (node (lf 286731) (lf 1117024657037197319) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 1035937872303685690) (lf 12148056197) (lf 12148056197)) (node (lf 12175328513094792527882) (lf 1103473178103300116) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523817079) (lf 1071957878195994672) (lf 8523817079) (lf 8523817079))) (node (node (lf 11611021453) (lf 8855464059666025971736) (lf 11611021453) (lf 11611021453)) (node (lf 6936768500368374268044) (lf 8634103152771341254720) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775720983) (lf 1130511269347491872) (lf 52232775720983) (lf 52232775720983)) (lf 3326221)) (node (node (lf 12147925125) (lf 8412535051706494795828) (lf 12147925125) (lf 12147925125)) (node (lf 169328347856916) (lf 16107962480) (lf 169328347856916) (lf 169328347856916)) (node (lf 1603338648727339044) (lf 138000521166896) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3522881)) (node (node (lf 103364428988556) (lf 1080963973643714614) (lf 103364428988556) (lf 103364428988556)) (node (lf 869298094524989600) (lf 1117018060370149476) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 69826438291535) (lf 6124985642184786214924) (lf 69826438291535) (lf 69826438291535)) (lf 864774695634010123))) (node (node (node (lf 1089541) (lf 8633895965198249279512) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 125358956118074) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 1103512760522489876) (lf 7449731147) (lf 7449731147)) (node (lf 66528440295513) (lf 111057654448202) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1433739) (lf 7084369473998944649260) (lf 1433739) (lf 1433739)) (node (lf 909359) (lf 126457259802696) (lf 909359) (lf 909359)) (node (lf 5973286937) (lf 138001058660388) (lf 5973286937) (lf 5973286937)) (lf 3195163)) (node (node (lf 963870386017198226) (lf 8412580087702768582708) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802102669463) (lf 16644030584) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577847527) (lf 134703328460868) (lf 16577847527) (lf 16577847527)) (lf 3277151)) (node (node (lf 1297071879269629968) (lf 900819989488533558) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14161633475) (lf 1130488177992351752) (lf 14161633475) (lf 14161633475)) (node (lf 8855513644349823500462) (lf 765688909446594572) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 100059450884107))) (node (node (node (lf 11074183301) (lf 8855301930079440338968) (lf 11074183301) (lf 11074183301)) (node (lf 96768164659336) (lf 1117021358502264890) (lf 96768164659336) (lf 96768164659336)) (node (lf 1513271052884049936) (lf 1130514567211335702) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 2105533)) (node (node (lf 10805715085) (lf 8412580083304722071596) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 1117015866312949832) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123710025195735) (lf 1103496269055787046) (lf 123710025195735) (lf 123710025195735)) (lf 3326247)) (node (node (lf 10330573015638421438472) (lf 126455917625396) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115288703129) (lf 125359359737956) (lf 106115288703129) (lf 106115288703129)) (node (lf 13282196226605860044872) (lf 134705073340504) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3391851)) (node (node (lf 6644080675) (lf 1080983769551077430) (lf 6644080675) (lf 6644080675)) (node (lf 14430052547) (lf 1130517864806744072) (lf 14430052547) (lf 14430052547)) (node (lf 141303419117745) (lf 101165136805910) (lf 141303419117745) (lf 141303419117745)) (lf 131948912001031))) (node (node (node (lf 10268844169) (lf 136349643374616) (lf 10268844169) (lf 10268844169)) (node (lf 1053936882281627786) (lf 131954281152576) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 680003) (lf 1130514567479771162) (lf 680003) (lf 680003)) (lf 3195139)) (node (node (lf 12013707411) (lf 1117015864433901612) (lf 12013707411) (lf 12013707411)) (node (lf 16174817457) (lf 125358687682646) (lf 16174817457) (lf 16174817457)) (node (lf 6778806339) (lf 134701583630378) (lf 6778806339) (lf 6778806339)) (lf 3375413)) (node (node (lf 1269787) (lf 1026919679543509044) (lf 1269787) (lf 1269787)) (node (lf 1548461) (lf 125359358984292) (lf 1548461) (lf 1548461)) (node (lf 16175177963) (lf 828753600028393480) (lf 16175177963) (lf 16175177963)) (lf 3375481)) (node (node (lf 55528894275619) (lf 9150666024534118629430) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120437257) (lf 1130496974353940492) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007219) (lf 882806693175001126) (lf 2007219) (lf 2007219)) (lf 1785995)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900884731887640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1835066) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314800843) (lf 1103478675661520916) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523800679) (lf 936856486981271620) (lf 8523800679) (lf 8523800679))) (node (node (lf 253969) (lf 9150620972045170425880) (lf 253969) (lf 253969)) (node (lf 8707709974640019669132) (lf 8634112159970596012096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14967038163) (lf 134700912541728) (lf 14967038163) (lf 14967038163)) (lf 3260687)) (node (node (lf 47830836387863) (lf 819754096684089396) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 128658162139236) (lf 101716973625493) (lf 101716973625493)) (node (lf 125909316706469) (lf 1103512762401538096) (lf 125909316706469) (lf 125909316706469)) (lf 3490121)) (node (node (lf 270367) (lf 105565330604086) (lf 270367) (lf 270367)) (node (lf 1153027619828400288) (lf 1080990362862747750) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 110621361578709332567638062) (lf 7231790286609372577804) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 83571339624459))) (node (node (node (lf 4630585349) (lf 864774695634288664) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 125359358771258) (lf 11879637157) (lf 11879637157)) (node (lf 14966989007) (lf 1130491477466808342) (lf 14966989007) (lf 14966989007)) (lf 206716307046488)) (node (node (lf 1187857) (lf 8633895976193365557292) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 1008923977697640520) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066907) (lf 134701180977188) (lf 122610245066907) (lf 122610245066907)) (lf 3178785)) (node (node (lf 18143619768341) (lf 109963242962996) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 1117015867252473942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62129454243941) (lf 1130517869235929162) (lf 62129454243941) (lf 62129454243941)) (lf 3514795)) (node (node (lf 15100813465) (lf 125356540198966) (lf 15100813465) (lf 15100813465)) (node (lf 6778560579) (lf 1130493675550572552) (lf 6778560579) (lf 6778560579)) (node (lf 1974385) (lf 909804097522712588) (lf 1974385) (lf 1974385)) (lf 1026920777309929483))) (node (node (node (lf 188423) (lf 7896107267041817853976) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 109964048269376) (lf 1400875) (lf 1400875)) (node (lf 132506252353737) (lf 1130525562327777302) (lf 132506252353737) (lf 132506252353737)) (lf 1153058959936815292)) (node (node (lf 11879456905) (lf 900814491930394668) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 9150611991234194735176) (lf 106114751783085) (lf 106114751783085)) (node (lf 123160269373646) (lf 1130525563401519142) (lf 123160269373646) (lf 123160269373646)) (lf 3260715)) (node (node (lf 88520954929289) (lf 1008923976355463220) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 136354476015736) (lf 12953526425) (lf 12953526425)) (node (lf 1630363545429098570) (lf 138004682096728) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3260783)) (node (node (lf 11208532131) (lf 1080987068085960758) (lf 11208532131) (lf 11208532131)) (node (lf 15503909065) (lf 134699302060040) (lf 15503909065) (lf 15503909065)) (node (lf 9445818464107209818288) (lf 84669375381530) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 900825483422728199))) (node (node (node (lf 900803498022609028) (lf 8634040080386325397528) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055131661) (lf 8412679173491640680512) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 134700510019610) (lf 14430134419) (lf 14430134419)) (lf 3383707)) (node (node (lf 14161207443) (lf 8634112148975479734316) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 136353804124246) (lf 1466419) (lf 1466419)) (node (lf 15369789635) (lf 138000118644778) (lf 15369789635) (lf 15369789635)) (lf 3506485)) (node (node (lf 10404224882845061103626) (lf 1053941277307781172) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8523358263) (lf 128657893867626) (lf 8523358263) (lf 8523358263)) (node (lf 16175177901) (lf 101164197281800) (lf 16175177901) (lf 16175177901)) (lf 3473785)) (node (node (lf 10773132750418740527108) (lf 12885426234) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333810761) (lf 1130511268005314572) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023603) (lf 999900283486847014) (lf 2023603) (lf 2023603)) (lf 16644137080)))) (node (node (node (node (lf 1597573) (lf 7896017195049270280216) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 16107044922) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053962173398212746) (lf 1103489670777962516) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7986667575) (lf 1071971072872398928) (lf 7986667575) (lf 7986667575))) (node (node (lf 647179) (lf 9150666008041444212760) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 9150639008433912496192) (lf 3288719399) (lf 3288719399)) (node (lf 16577650839) (lf 137999447556128) (lf 16577650839) (lf 16577650839)) (lf 3211543)) (node (node (lf 84023517546404981246148614) (lf 123157382381620) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 128658296356966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003074083391570215076) (lf 134704134553680) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211601)) (node (node (lf 6375596059) (lf 8412580088802280210486) (lf 6375596059) (lf 6375596059)) (node (lf 6644342851) (lf 1117021358905032810) (lf 6644342851) (lf 6644342851)) (node (lf 132507192090831) (lf 8191020978444014092300) (lf 132507192090831) (lf 132507192090831)) (lf 1053936880133685292))) (node (node (node (lf 4630814725) (lf 123155503333400) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 1053967664244621370) (lf 11879637129) (lf 11879637129)) (node (lf 16040714443) (lf 1130494776001740822) (lf 16040714443) (lf 16040714443)) (lf 140754200461496)) (node (node (lf 5435957261) (lf 900814488306401324) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 963880279876485192) (lf 1450033) (lf 1450033)) (node (lf 1126021967331803290) (lf 1130534359360454692) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326241)) (node (node (lf 48930482233367) (lf 8486403092794760036404) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416639157) (lf 9150611998930776129622) (lf 12416639157) (lf 12416639157)) (node (lf 62129454243913) (lf 138002266128458) (lf 62129454243913) (lf 62129454243913)) (lf 3506533)) (node (node (lf 123705863905425) (lf 12214845494) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907571875973) (lf 1103478674856214536) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454063665) (lf 675621313871790100) (lf 62129454063665) (lf 62129454063665)) (lf 100064014286859))) (node (node (node (lf 79791760533807327459983364) (lf 9150485864056349065240) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 8412616123096857378880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080987069898670280) (lf 1130491477735243802) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17249018081)) (node (node (lf 14027202705) (lf 131952938975276) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607919) (lf 9150620998433449492552) (lf 132504104607919) (lf 132504104607919)) (node (lf 141302345490593) (lf 1130534359494672422) (lf 141302345490593) (lf 141302345490593)) (lf 3440941)) (node (node (lf 101715631349909) (lf 119858848055348) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840811) (lf 1080990369036763238) (lf 3959840811) (lf 3959840811)) (node (lf 131407411962059) (lf 138004682096744) (lf 131407411962059) (lf 131407411962059)) (lf 3375473)) (node (node (lf 11476983971) (lf 9150611981338590085174) (lf 11476983971) (lf 11476983971)) (node (lf 117661570236610) (lf 1130484879725854732) (lf 117661570236610) (lf 117661570236610)) (node (lf 974899) (lf 999887084515426336) (lf 974899) (lf 974899)) (lf 123158187737095))) (node (node (node (lf 614411) (lf 1080983767537811480) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 123159933616192) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 679957) (lf 1130493677161185312) (lf 679957) (lf 679957)) (lf 3260681)) (node (node (lf 1220629) (lf 9150638997438796218412) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 15436824678) (lf 3959873587) (lf 3959873587)) (node (lf 15504007331) (lf 138001058758704) (lf 15504007331) (lf 15504007331)) (lf 3440955)) (node (node (lf 10805797005) (lf 900819985864540214) (lf 10805797005) (lf 10805797005)) (node (lf 8523309087) (lf 8855473108646722584676) (lf 8523309087) (lf 8523309087)) (node (lf 62129856929895) (lf 882780300735184904) (lf 62129856929895) (lf 62129856929895)) (lf 3219847)) (node (node (lf 12148056227) (lf 1035933474257109050) (lf 12148056227) (lf 12148056227)) (node (lf 12101532535098123517960) (lf 134699570495500) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1859795) (lf 792726999885283370) (lf 1859795) (lf 1859795)) (lf 125358956118027))))))
set_option maxRecDepth 524288 in
private def p31115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x318463585e90bf2191c320851b1f36268c4ed81f11f293e6e1a1833f126607c45474f3b8bd217e4323864113da3cec6308fa3067e3e6a7d1c6490bd217f42fc86470c820c647cd4f3b98d61904406827304860d0c6338aa104ee0e245f18f3b18bd3e8641782730c921914320837d06e220345508fa118d6090c633839504ee2f8c79dc0cf1e753e862f485fd0bf2191c3208c611d123e6e4bb81f10a362e22417c82f153f0df4321864116c927ae32486450c82090c1ca81bd16ed20be763835f0c9217f42f886450c823e741ba882f13d608e4121833b13460e540de89d493d73b1c32185fd0be219044f5482f9d8e190c2fe85f10c8220bc4f5c335139920be2fe8641105e0cfc74489a2905f3b1c7ce85e90bf2191c3208a9f1222268c1ac835713d620bc3078f9b1f3f07c428d89da9f370c3437c87110ef612c431a4a9f8bd217f42fc85f10c8e190419d8343069608bc4998a9f0a362a5c3078f9b151d3e762f485fd0bf217c4323864113da0cd419d834b067e08e41178b9f12ee146c5c9861117123e6e0f884eb1f3314e47244f978492091c633827518c13e561a1834d12213e4e632855518dd3e462ed85b09f1f10e405a4f8d857e094a7c5c42d1ee13e260768ea09efb1df43684f5d9efa3d745f74f878c8619047478ce89f0b1db43644f83988630545de8f818272046a7bfc0c3017a2e927bec27b04ee329a7bdc6bb0cfb1db433e4f5b80b23d6a7bcc55519993dde09e81aa9eeb190c320842f1ee13dce02b80a71e12048a7b8ce8f19993dbe06580a69edb19047474f6b880601da7b4c6430c82107a7b3c0c701862eca7b2c641152e2a642c38aa09ec70c347b0cead0c653d7e3698f11059d3d7613a8be882bb010c0ae49e38c8227b44f4858713c53d6e019805c9eb31dfc3434ec39d860b3a7abc3231d913d560408f3e9ea7190c06380cb190639646684f519e3235127a7c5870afe2d927a6c4051e693d2e03e805903a23cb47a4c2610d8e3d1e3bf86d29e8b010476e4f079e0e1b227a1c1bd07313d06040804b1e7f034c0494f3d80b23cb279dc04b0125107e043841e9e731a443be86849e6f19045258581148d3cd63248f3300ee055c0a9818a9e6719240208043031d3cc634a80a69e5f071c1384f2d83a20882795c27301253ca6123829101253c9e01382709e4b05fc6444f238a4a3452790c6430c8210bc78fce8f1a0d3c76021840502b93b1e0418ec69e331104321849d09b535262de85bb1a9123e632088f91e3223f278dc5bd112a22842c5889a9e33162c4824f179d1e31ba78ac05d000a046a168c0cb08560b42789c089059a1a1c788c77f0dc93c3e043843301693c1678280a69e1b1db43504a998c822a9454e858b15313c2e32386450ba53c263508f078eda1a52782c6971cf2046a168c0a70b7a1a6416886718ce21baa781c07b00fa3192780c0cb01862f3a77fc08101253bf63be869c9d7f01740538ebf0cf13bee3ac86b29df319040ef8270878b10041e24e819d020b3276fcedf0d893bde0cd811a9deb1df43624ef38efe1aba778c29903b209c2777c0a70d5e3bb63bf86929da33b4434c4eeb9d7e1ada336c66d0cf20172774c0eb02553b9e10f8ee58d461d643654ee382360174770c69d1dbf1df433c4edd880a01da76dc43501693b66040808303193b5e02080929dab05fc6014ed38d4a0744768c21f1d9f19c436647638c8619043b1474f8f021d3a766c6cd014e19c434c4ec78c863b1a765c0831d8d3b260e8821e9d8f03cc0bd4ec5859a3b0e0538ec18dc63afe3be86909d7b190c32080cb059a1b8c3368691014e109c3b14ebb8c86190421687639d1e3502339c6730ec53ae626184e69c8339043184eb78bf217c411785349d6b08447444ea18c861e0e041817a83c73a8437d41e183c2078c30246758cea1de233bc6770f053ace09383369d630bec757c635061e3ab63b886f18f021bc2754c60b1d513aae22d80b48e531ca433bc6770ede18d2754c30106350d1e31286070cc20d1c31d4ea78c0e197431c4ea58c1e18d2751c1dd00593a863c286ee9d3f0be418746a98cea1aa274ec6070c713a6e0de84e89d331e1439446f38eea1bca16fc2f305be02d274bc0270052141274ac2cb03520e2a3afc2b704d511a632d85c10f061e143af445f88be02b42344e93803600a41e14e91893a125c07e4e5f8752397a747c08708760ea42114e898c160d341b283189d0f3a1c7448e8d8a6e3a2e2a18b229d132cac29c8b209d0f2c6c58c853d16293a1650c8a210a86287a31fc65f0c7d3a0e1678e818d8a39fe3be86e29cfb0d9c32b4e7b87c2189c1ef415d81aa057403b4e798eb21a8a73bc0b1005907760ed81dd0c0939d621d83de9ce717442ed82b51ce3111405a4e6f8be617fc2504e6d8cc218fa735c6210c791cb63be872c9cd310dc2334e678c822942732c0db05e9398e3be871c9cc30ad42d94e5f810e10ec20d4e53810e0e8c7294e5d886a100472dc3a107c1393e21a8e4e9cb3137421b84d69caf10d420283e09cab036420380769ca710cc20d4e51886a10141ef4e4f880a119a103c219040e00b2726c3690cad392e0ef82689c9318cc2878e478ee21ce63c087389c8b14c471b4e4388a2116405a4e418ede38fe3c287829c7b129459a4e3b8c2a18d271cc2c70b8d38de0ef82b70469) (ReplayFast.packedGroup 6 0x3c5602a86810d4a3c5275dc4311d753c1e78382229f3f190c4e8837513093e767478c908e0f1d643834eeb814e3bac0d8466d8cda1a427cdc42d014d3e561928c469ddb005c0538eed0cdd3d9639986d89e970ad42da4f499e9231ea5c4c1d917113d261b08cfa8e2b1db438a4f3b81021904142826c9e5f3ce40534ef98d26029a731c0a7089a398c3484e7f856a1742733c36119c5326604287e28e1b1c341c54b898c820214141826e952f3dec0d5479f8f721e7a547c9e506fa2e5a527c5f90be219047ce4a3f80aa02e4044805f13d719f4344497786c2097a47fc07d04bd23f60a38141180d1f8e32087e28dfb1e0437e48f780aa03040ca81ab02363c3435d48f18e461c2c34748b78db21ccc346480d838213a2386c6fb0e191f8e0ef82b704e11f863ac86968f731ee461b814917591ee60a0813f17651e7e62a8c99027a2f4a3b9c5cb0b6119d633a87268e4b183c31946fb8eea1dca368c699014d0dfe3c0872484b30bec187421d84b222dc10e8ec70c921914323837f0da21f8c3f08391072a05fc14c89eb1f2a190c320837d13991b463cf86490bfa17c4323833b066a08ac77c823906860a4451f437f8f3e19242fe85f10c8e0e1c51f837f06760cd41158ef911e10dfe1c3864106fd087632086fb043a0e1c1bfca8f1e76399a10ec2590df61f8c45b8c670542192432286470fc20e4410e8c651e0623fc1488c63048e07445d7826101860b463688e7f059908763228649116e1bec3f0839507220d5c1a6821d18ce096432082b70572318c63d8059149e0b444bb889d13da0c94619812b01d6040460442d18542190c320837d06fe19643dc8c7505a2396463847e18c82203237dc21d116e319c15082590bfa17c432083230456318c199833b00b20d0c19f834911ee095c15c8c7b0df6317c1c48aa10cb223f237dcc7b18ce0a843218641149e1bec550837f0cb231d472c8c710fc20b42527cc7b18ce190c32286470c82399c32c8c751cb231c42eb85bd14991bee320837512ee227417d83630df61e143778101061d28fe32088c712020dd446848f780b2319478181d11e923b2210ec8b704b223dc10e8c6291ef1e7c32486450c823be447f88f7118e24041ba88d106860e4247bc6490c8e23da47fc6490c8e1f8c47bc291047231aa406ca8f14011f8e3208fa3118d087612c88b70f3e1924322821d0fc60e441a1835906ae20323cfc6490c8e19040428081052a1e7a406c6430c82273440688b718ce0a8412c86490c8e19041be832512022e7c619812b004e09c463282911e96083463c85391711203645b8c670542096432486470c82231c4c68a4f064a30cc095802704e231941488f4b041a31e429c8a3e8fc7190c3208a3111fe317c47b8c63116e319c12c85fd0be22a3c19983490fc602dc06180cb017a07145d78c7117c63cd40408e428fc72a3c1918059054219043f1837506e6203454b86cd0d8a1ccc3be86990dc60b3c2db8f2f1016029a797c641084a02d42d880dd18f610ac6384a9780b2190454b47e380b219043f182cd0dce1db43648a979d92087c7978c6491ff22dc63386430c820e2454148fd9e3231d247bcc630bfa17c43208c3306760c94547898c91e308e414848b784b23e6c2f485fd0bf217c43238641152e22dc17282e1151e23c41ba8b9d11ee0ccc11b822f18f2146c5c98537171123de2f485f90c8e1904121834b18f2146c5cf8543171123c67cd8a97116e0b8454782d505ca17f42f888f1045e0ccc47f8c7891e319042d68f6518f522de54b8f9b0bd217f42fc85f10c8e1904480837506fa234445b82ef068623f41998237045e31e428d88f70a6e23c254bcf9b0bfa17c43208ec71f3e08f419d8fa5151f190454783711f412a3e32089ed13470dd44d148ff8c8217e42f482430c8e146c47f823d0be2234454782e505aa2a7429b8f9d152d23fe170835905de23f4478854311fd3e7e7638f9b0bfa17c432083351f3e3e961708fa392020df445b4f9f8bfa17c419a8f9b0c823e7c4d18fa186fa2a827cfc5fd0be20cd47cd864106ea0dc44f64f9b8bfa17c43208e67118e0b941708a4d14023e6c7638f9f066a3cea7cfc6411cce17f42f8823d06763cea7cec535088616c27cdce670bd217e4323864106ee26346358243069631e428d8a4f0a8628fa12cc2591f293e5e1bb8a009f2b19043218a309e7f3ab41864f3b86ee263254fc1bd0729276e16985b70b5524ce17d830c9223020c320891084b32a7c12c491184de20be0138ea084b309644ed86fb0f0a1bbc13986490bfa17c4322864112223cec1ba8933105e020c763833513460e4416d826d19c93cee12c8f9d1d8e20ba499c5e90bf2191c3208f3b06860cfc499830d03d6146c7cd4f3b8bd217e4323864113463e5418681eb1f3d244612c85fd0be2190448849db8bfa17c4320825906c60bfc488c2fb105e3b1c7ce837513b6244411c8f950676268a488cec7010619242f486430bfa17c4320833512220c6c076817a93b717f42f8864113b63e5474483351221276e32485e90bfa190449989a3067e0c62417c2730c823194042826f04da00740ec80ab05623184633827b01262f8a12cc27304b220bc7d08f3b06ea276c6358f970472090c5d78c6318f2319c02a80c31d9209dc3628be30efa020402586e305a616fc79f8c7093b7)) (q (ReplayFast.packedGroup 6 0x33ca3dccf07014d1e7e1528ec88ee7190415a87728013002432185fd0be219040ce879f1f563fd47478f1906763fac7cf87b91eea0c944e8858d13991ee602d86431a9a406c6ab8e590d3a1ee4650877d20653eae32186411f563aec6ad842f1f993eae21286430c820ad42d88e8f0b9635142168d368f3f067403d80551f563fd47e780a70d2a1db43508cd51f560024220819d00f601547fa8fcf014e1a443be86b70c86136c24684c300b617f42f89003203e396478c833b186e1e7c7cf81b09fe305240d64fab833a01ec02a800920723fe47e780a70d2e1d6439786430c823a3c7f8904106c228c47d58a34a0834104822cd4519e6410e06f903ea083067481e4ff98c820ad42d885cb05d6334467682ab03a23fe281cc19d001201ec02a86430c8202c405984431f9e029c348877d0d0a10d46a28d4d0cb228d41b08ced204e09b4018827301113fc60ce807b00aa029c349877f0d5e40e266dc77f0e3500260048cdb0856109c7fa876299b70674004844700f6015432186450c82336c26d84d7091a3fd47e780a70d261a543bf876d0d5e1c6c350901b19aa3a3c78c90031fe213a480880db207f021415880b49feb190c32082b51d1e40547fa8ff786c21f2a66dc4410013002465cc6430c8210a42138fcc8013067465c807b00aa336c7e780a70d2e1d643978009207d3ece06d80b4801319043218e8f00f6067402a80a70d261dfc38d800907f23fdc7d98361146a410c6ab4ff787d201ec0ce8055073600547fb83e080131a4c3bf86af033a01ec00490372081410e2089042a08319043218e8f1f671a5c3ac872f0d261dfc38d819d00f641047d94cdb833a01ec02a86430c820ad42d885b51d1e16dc29182eb208a412c66d8cc307f60a9c731504b833a01ec02a82ab014e1a4c3bf871b20920fec2068d3ea093015405386910efa19e403080071d9941160ce807b00aa004c8228cc3208f411c15380a685d71904042826d05d602d2823c07b0d261dfc3578172a08b00540ce807b00aa0aac7664cb9884a01ec02a86430c8206742218fcf014e1a4c34b877f0eb21c6c3978e8f207632e482050438cb234ea820d03d081a34ea65cc0550886109403d819d1f9e029c81d86970eb21cbc8208cb907f20fa434a876d0d920e6c00a9043091a0f8c2918220a087067421284cd1aa141060ce8425207f335c66f903d8cb2132265cc6410c863a3c349877f0e36111c3228647001240ec65c865916ca2b141ea8b610afe17445b34cb9833a109405980b100f632e281dc6930efe1abc0ce807b20733ecc81bc36102e932e665c8d3b082233ca266c65909990026348877d0cf200227e8c4470c8a139c3218fd11f6540d621b80b4a0671adc0d85031814e3c2408e502f8c861904211c08708453cde79b8a48a05b2874511858b143540ae15980b4a053190c6448e591a152f9632190271cb2321479d8be4a04f2fec79d8ceca04b33ec79d8c02a04719143238641088e10ac3b18f9185763e42810c3891401019654b8064a037190c22084db091a015480d80e9023a05046ab501f9ea2314280ec0551fed406e78c8c5ca007067403d90029ff301543208ff8801301540048060a03310dc2228d4c99ab01543218f19088230fc26d80e9091a04740a08cd4a02f01547ca8d0f188e050409050158c86191422084d7016a037c809c0db09d14046157807b033a190c6618f190882310c26d80e9064a12347b94fb38d2a1db436486910efa19e467d80850fc6337c7e780550c823ecc15881c91f6e09c410f8135004e0c8c192812b18b94036222900d201f0aec7d6500d888a06747fa90071e3240146618cf11886402e0a09009864a3b8a803c2a10556331a802c6450c8e190415c85b11ff6176a7fac643088a136c24684d7033a01ec3228641057e0ad42d885cb1e3213a406d80b5010a33a46618ff518860aac213900381d20c947b950018b16293279dc2b11e753ffe043843301be02d27efc67d0da932e602a86410fc609c466b81d905563f7c65c4ffd818602e45f94ffb8c92191c320808504da09c405a81d91ff53f5602a8fd49da33b440534ffb81a60a627fcc5b51fef148c7664fdf814e00d47ef4ff599c6172c6764ff398ba03a41b081769fe3313c7f7cfd908213eae32c8faa9fdb1a6c0534feb98ba10bc6274fe999323eb47f24fe799323eb47d24fe59f0e10bc67d4fe38cb20e127f0c0a71fbf1a443be867900c13f7602a813d02393f6e10e8f9318f510462aa84109f4b0a9c7d24fad8c823eb27ecc361002605da2c4c6410b06162455048f7827a23da7ebc691014d3f5600380609e073c0c63281d11d993f4e3218641085a3c5a760cec105a53f461b08a2c9f9f0abc1558cde9f9b3a3c69d4fcb87122a1a7e4c6430cb20d8451a4fc78aaa28c27e2c4a107cd3b3676682209f3b190c320842f1f391dae3c0876b0bc93e7e3218f9f1f870dc41bb8a349337190c4cd8a8706fa27ea7dbc0551f6d3f061b083829f7f19f43734fbd87420f7a7ddc0c11f7301540324fb7806a01727dac13d01820a7c7714fb399f62e2465f4fb180fa01fc7c34faf80aa3afa336c0550cd93eb629885b49f57155469d4fa9806200cc5f5818318213e9e02a803707ea017a7c5c6430c823e2a7d2c2af19f53e8e1c482d29dc7015478a87330d9a087c00880071dc5) (ReplayFast.packedGroup 6 0x28b47c580090c9219147c88a9f13353e4605180a502eb01ec02a83231d921b3439986b502e93d4613b88c280273d3c38d84250026002432185fd0be219047c8836119a23a3c69b842d203e3d44192833b13093fbe72c8f19072a3f9619d899b9f3e266a7a7c71b0012192432185fd0be219147a78ebb1e423da46ab842f1fca02143f18fcb1cb20e547ce8fe99e320cec7e6c38913353f2e32186411f99355e32486430bfa17c43228cfb1ab602143f18e59072a32846ab83890292266c4258fab86920cca7b4c71b0026190c3208d4d085e3a3c69b4f219e4234627a7c71b001233c47c3840b085a40346794cf1884a401266acd0b19c60ae47fd471b8e3601ec02a819d0542029c349877f0d5e33540ce8f4e99ab33c4009819d00f6015438d800919aa326415080a70d2e1d6439786950eda1a8432186450c8e33ec8198f6909b63d2432c85d319ee3de62dd8b669ed333ec2468fab099a3d22678c013033a01ec02a871b19aa0a8405386930efe1abc6788f4f80f640da678cc9919da10e48074cd5833a1c6c03d805519e23f3c05386910d261a543be877f0eda19e437186af0d923354009825720663f3c321864106c228c47b48f4f1ef2337a7a7c19d00f60d840bb800501c6190c51a80551d923cb402e83231fde04d40958ff29a6b17e42f8853499ab067403d805519e23f3c05386950eda1a8400486450c8e34d466f8cd52082335a69ac013033a01ec02a8cf11f9e029c348877d0dc61c6c00486430c8a191c3208f4f1f963fa42918d351fde2d942bf85d316cd3fbe32186410b16161c81e8a309a6b01ec02a80a70d221df433c90171cba018469a83f31aad3f2e678871b0026002432486430c8a0af467d903320223d2432c8801016a03741ca8fcb19093d3e32186450c8e190467685d71a9a3fa42918f4f1f593fa604280a70d221df437186410f723b3419181c71f3e09bc13982cc9fb309bc1398ec299e3067467882a700f6015405386930efe3c7e357903693b7015405386950eda1b24348877d0dc61904764901d06ee276a678c19d08861c6c00482a1200a3fa467b83fd19e11c6e00980091a1601ec02a819d1fb2346415780a70d261a543bf876d0d5e1c6c3508f1f1fea32647f78ce29feb10d468c819d0c8a191c6638ff51a22410632c85d30c8619045b285f90be240ee5b3857f1fd714d45b04fd98012004c6858439201e004c0048d0b0872067403d8055200e029c349877f0d5e401473381748027002432185fd0be2190400984250856109c65c876320463a3c78c8ccd201a0cec6278f7186c20c944c24f1f8c86190478f4013888e002432286470026175c03d80550c863dc47f5903b19323e940ce80a70d2a1db43508fd90b7a3f445198f4906c23eac26d4fd9802640ec64c8fa500f601540ce80a70d261dfc38d86af1fb140ee0ce80131f9e01ec02a80a70d221df43718f71088e002432286470bae190c81d85bd16ce28cc81ec37505a540ee0098fcf00f6015405386910efa19e480b806107f2355a80bc07b00aa029c349877f0d5e00140b94feb80263fac64c8fa5033a01ec02a80a70d2e1d6439786930efe1c6c3578c99002611047a4903d1fb13fae0ce80131ee23f3c00984470012191432385d7088202cc05886411fd609c413681c704e6405c66f8fd119ad405e03d8055014e1a543b686c91d8a087c1918f9e9fd701ec02a80a70d261dfc38d86af088e002432286470026175c7a48fd11fb31d8c67d8fd908193f4632185bd0cb22d9a7b8c4470012191432380130bae01ec02a8d191fa2067415780850fc6029c66386950eda1a847b88ff51fd634427fac64309b6127424690169fd7067403d8055055e029c34b87590e5e40f27b8c009010a1f8c66382af033a01ec02a86430c8202cc22082711a22071c32c8ecd16ca15fc5b34013888e002400984431f21004e0ce84470012191432385db00f601542238feb0542029c349877f0e361abc22186430c8216ac7fa836102ee004c008901d081a3dc27fac4471fd6110c32085b105723fa41fd8cf69fd7002403d86450c8e19040ce8443200a403c6718cc7200e074480e85db0b553e4632286470c823e427f4c07b00aa029c34a876d0d921a4c3bf86af0d221df437186790c82330c82480610a46001400385ab02ee087c2db837105a53f4632186411cce34645188a350b0228ca7d6c6430c822d9c5b1858b16bd27367e48d188013002464c82b3139a10947f48fad1d76190c7e88f489fcf3da469b49cd833a273400482b3193201ec02a90331f5a3f9c05386950eda1a847f590390c863fd281cc64319f633b432c80df100202d2819c44108863fe480d8fc91e91406e22184351a993fe621a8cec9feb0d8451a87cb0cb202d406f8d4c939b06744e64f0789d2135a4e6c9cd00120acc03d80551fce029c34a876d0d423c1c8078feb856632643218f4909b63eac7e8c3610f9640527d5c48d00aa12746218cf101d2050408e4f498c8619046798d5b1d1e0d847e38d3a9e0f01ec02a89cd00120acc7f380a71e0e273480780089e0f273400482b3193205bc3218f0701b602d43e588010cb23d22783c6970eb21cbc261903d1fa127360ce80091932110c7d2807b00aa029c34b87590e5e111c32186450c8e190481d903d139a0d845188a350b02174451949cd8882))) (q (q (ReplayFast.packedGroup 6 0x276c0418ec702f603b451a82b905b202740d081a5032e02646238c07188630dc019817f1cb231545f0901f11fa09dc1fc8a3e85b305d422189db01063b1c38d864302f603b451a82b901c6401c02a85fb09b612343b98cc3187e3044666807d0272047434e86a30efa1d6433c869705b2029a3b9c4430c8617ec26b817513b6020c0bd80290c8a191c32087730b560f843f1c4570bb51dce22186430bf6136c246817513b6020c763871b02f603b451a82b901c6401c02a85230ee63cb403e81d10d9a407439986810d4a0b64627832502450b662fe85f1067605d432486430c8a109c16c899b1cb20e522fdc1750886276c0418ec70e36190c0bd80ed146a0ae480380550bf6330c7d48c3f1822335c03e81391f163afa2fdc1750886276c0418ec70e36190c0bd80ed146a0ae401490070ee617ec61487e28bf717c42fd8fc49853074403e80550a464074796842d0d9a315c6148733064a04e478a4a358c8a191c32085b1016a176c3248cf68ee730543b98c4293b7401c004864318ce31bc63180c313b6136c24e8c3318e6068480549db8012401463281d1043a01fc63380c300aa190c320809918ea3f4c80e89db0b5616dc761825b146933de06e80d30321309666687e3989e30843b9c32502723b8a38dc0c101863c947fe42d98ee633446288c2502723d6a0bac7e30c8619040ba82d919320acc38d841f13990b6632186411d1e1f8c7e781750012087402a86430bfa17c467b80831d8e05ec38d833b01c603b415882d909b612345f28ed30aaa33346278c2103a20c9409c811f0d461d6436582250a4a34fa769cec719d2310c0d08ed497cb015462e8cfb19be06841928ed31e110b661588643010605ec07680e31d8e002410e805501322f9476a8f871f9633346278c2103a2196419281391326046c12d86a311761d6416c86cb13e215fc1124ed58c86020c0bd80ed01c63b1c004821d00aa01fc2178555198630546218139064a046c35187590d2e029c06080b9190a05fc5f74be580120264321808302f603b40718ec700aa33ec6ad8f0900fa3aec35187590d2e2f940534cf78c82273404282b104da33b617180b497cb030405c8be48e371924321871a939b00247ed4175801208743218641139a05d464c901b1ff2155474784351a6d05d600489cd19da026405980b10fc6190c3208fcf19ee3b1c0bd802701c603b41388e8f02ea10d43b94cf7886a31c2676c0b30162002410e86430c8210dc80c843d18e234dc0bd8555004e09c467649cd816602c43f180090c86190422080991e4e32647d28ed51d8e05ec01380ed139a3a3c2918c991f4a002404c80c5084a087402a83d519ee01f405386910d321df439986790eb63ce42aa8fcb1a7e19642dc85989e73031402a8c5d1862357c019813907f6017a67bc6450c8e111c2e88cfb19e633dc32c85b907f62ba2793c009088202643f18fcf018a02cc05886430c823b54763817b004e038c07682711d1e05d62128009043a01540ba807d014e1a543b686a11e1215546668c4f19723082784c05518ba30c465c8cde82eb109405980b100aa016c0ba8cc3188601fc19280a71e123e0a76ac0c5084a02cc0588009043a0154321864118f63a3c7c98c6f17123cec136807f18c22f8c13980a7006a3ce40464d35834231746278d0f8aaa310a65cc3251f012f9676a8ca08fc7171415a80090c92190c22187e308860ad466a8be51a1e405465c4be58c820ad45f285b09a1f190415a84430b6216d429185c50ee6002402a85fd0be2405417582df0132266c19d8ec718c60aac7814cd58c861fba5f2c2f1205527362fe85f1046a08f419a483d8556330a3f1cc710e37020c0bd80ed0e3602d23b9c009018202e40628c9517f605fc6384767806604e402e471b81a2036c0c845c588721dca0bac0090c8619046378ce91e4e05ea04cc1a1034a315c7638c748013002406280c30182026438d81752052273468841758e36095c00480c30172031404c81750182190c320836114623a3c2e28fc90aaa3d2472c8c908b8b190c00480b70e360d843e580c1018a026406180b902ea10d405a82dd05b628cc4fd85c50ece1c44387838a8e37002406180c501320304321871b1ffa40a468c8ce3010234443f18659198e20f47918b60907b0024061871b01323ff40408ce30fc634d238dc009018602e4062809902ea03045f2871b19320acc679843520711c6e00480b9018203145f28099204a02dc32185f90be2190438d90450cb22d9440080b505ba40ea38dc009018602e40628099086a05d632186411a16353481383611f9228c46a285551a6e10f47f340998012031406180b70c92190c322871b08721dcc66a8ffd01020d8405a82bb198e02644cd898507223e541ab883d025603ac68781471831026638d84390ee6002406280c319aa0d8405b8ffd010202d415d8cc7012e02640ba471b8012031405c80c3016e342c5fd82b50102004e22180b480131c6c00486490c8619143208f4f00263aec7908f6906c228c451a858d1ab639641ca8ca1153f0e244fd40138e36109480780130012192432185fd0be219147f78a9e9f23266c6a8cf1906752a7e54f86431e9e0d8438d80090c92191466b8f91130a266c192839118ae0d5c41e812b01d635440a38c289f230d847c88cd6953f3d3c1b086430e36) (ReplayFast.packedGroup 6 0x1c0c12f8f571335097e0408361033a01ec1c38fc1064604ac00d80e302ee1acc3ac86d71e56097a5c4c361011a19243218647052a2fbc7a88b8897df00243218f5117491f2e1b080dd0c86002432486471782276c3e58247052232ac46182791dae2fca357c0dd0c863964803819d001219243238bbd19c6330c6798059085a276c357808100823ca2357c009177a01ec5f780bd014e1a44349877d0efe1a1435780bd00f605cc12380051eba0222618ca9f05b130a62fe85f11f21309634b80a6953f1914324808d072a0bac34e8a9f06c2309460cc0410c8a19241ca85e90c8617f42fc85f10c8e276c4cd89fb06760e240ad8e55048e147c6478c7f1832327a612c0410bd2190c2fe85f90be2191c4ed899b0676056c72a82471a06147c6558d151833142c5174a9f808203643228649072a17f42f88ce3190a3f344ed833b02b63b72175c0090c862ef45e08bb306c22a7a16cc08d0c92191c16c82eb19860d8460c8c2501260a441238cca984b331c66186490c8e0a545f58277118130661758cc306c2023466386490c8619141ca8a9f19050bae04682d90f6a0baa604c4271edd024e020808101aa024a3dac7b50082020406a86490c8e26ce79489da8f6b1ed41b089b29713192432382950c862fcc4618f5d048e276e32485fd0be2191419989cd8722266a4d9c64314291ed63248647052a190c2fe85f119c6236450a8b071eba0df4123833313650bae04682d9200e19243218645072a1a741758059033a01ec351836103a21ed4349877f0da6097c13987668f6b1ed46858c951a8a031c7cd47b5884e029c06580c919111d9e02080cd1dfd1a8e32284e70c86338c642838914fd1a76324818c85b3401c0ce807b00122eec5e78bbd17820164065842706c2074405386930efe1abc369825f04ee2e9416c81851752039c0b842d986c2190c32282d905d7111478342d98c8a139c3b3408d811a002416c408d80f60bac34e8641010a0ac413682731e762e242fe85f1033a261404687b506761a8a47ec8fd13c6162c2bf89f0811b00240468bca930b037c76d47b58d3a021432082b104e2009c79d86490bfa17c43da408d80122f6c2178bbb00b2023247ec64313951ed612483330256054c0c7471b81be40d2175c69d0886190415882eb0b611a8e3218a15160e0df44d9408d80122eec5e78bb7174a0aac01d80bf1e5e023234ec69d033a302234ec71b0f6a3f6c35185fd0be20cec33686430c820d8434e8ccd189e350402c81d101d20c944c9898d0cb2162c69d82250882136c366848d0e661a94091469d86c217f42f8833b0c86190447e8a310d3a15541928cde91fb0d8432189848d471ed47ed85fd0be21c6c19d866d0012190c5de8cc3188633ec02c80e9064a23f422084db091a048c35187590d96091465381c9043d23f63218cf30cb227423dac009056a23f438d87b508860ad442580d713b602d2425c5fd0be20cec004864317763dc45d647b5856a17f42f8833b0012190c5de8cc31886035c19284430f6a02d238dc6450e36212c7ed8be5139a035c78c8c2502ae30640e28f4d09c1309638d884b1fb62f947ed8f1901ae3d3441e4c2180520f2260cc15701ae17f42f8838d066604ac0108c1585b602d2608c2dd01692736056884b0e362f9460889cd07a63cd2608c71b1e3210d441ec64510792f9600486430c822f2c5ed83611f8d212e38d80090c820ad442580db088616d405a801917ca276c5d74be581b6055c4e683d700ed276e3218ff6939b055c2fe85f102620924199484b856a002442588fd975e035c2218cd50169212e38d85c50c8a3c6441ec4e706c21d9e3218a2c8ec700245d980c9179d1c6e0048bbd04923392336c2a710790b665d7824918d505ee52785ac82eb16f422540098c82190c7478009043a0b6447e8c99139a3b1c69a82d911fa32644e68643010605ec07681750e363b1c004821d0bf63e9402a805b0c9219143b38763189e30846748033027201f433680a7084a408c75d858d1a6e34ec72c83951f3a0e240b288528ecf0b6447e8c99139a190c041817b01da05d438d8ec7001208742fd8fa500aa016c324864500fe1a743b380a7085a10bc2138c311ab6353409c8e59072a32840b2838910951d9e004821d19321a7402a86910efa19e44ed85550ece30524edc6910efa19e402a8767186123f616c81750012190c32286471f9e276c0418ec702f603b45f281a1032e02646238c5d186e110426b8e59036e175c6288c550b7a23f44364be582ea0b647e789db0c86020c0bd80ed0e363b1c61282d91f9e05d44ed8ec70bfa17c419d8be504ae3044790842d085e109c6ab8d4c9823244403f8643010605ec07680e30e363b1c02a80a70d2a1db43508c1100fe01541398f9f1d89304602a8c47183232e46634be58c86020c0bd80ed01c63b1c76a8be493b7002463d89cd18ce31bc631807f085e276c604c1a1013228d678c8c3293b7030c0428009043a015432080a70d221a5434b877d0eda1d6433c86c90e5e276c61983250f72087c2bf81c71fb1276e06180091e3231d432c89db01d630247ad814718e5276e042800900aa276c7db805d18c200bc01b81d9005a0e8463649db80123c6463a8135025a12342654773871206aa34ecd0f18b917ee6838ce30aaa346216cc443201e110c0ba80090c86)) (q (ReplayFast.packedGroup 6 0x319c21c8c751fa602640048baf200e17a42fc864702c6091c12f8c6118f2146c636850b0b121a6405e8be300821c0a34cc1c900b219047668ec30a4609d434c85b48b13319c21c86490c8e19042db85890b620b2c16482b90522233a34dcc6318ce31d47e9809900122ebc06a8059200e192432283870722058c1238c61107a3d145f1469198ea3f4c04c8c6300b2401c6338009175e31c406586b3058b1a443be871d18d6058c63c85bf05891a6615c8c6485d7024c0468c670c9219141ca8c5f05d617f42f88fe885d7023404986450c920e54631900718ce317c0638c6f00fe065c02c8c751fa6029c348877d0dc60e241758fa30b6e162463d85bb18f1162602c8641087216c42d582b90a463c0a175c6430c8a139c53f42d9803a01da12fc0471ca906a615c85b4812701ec04680090c86067480380930352162472c825f179633346838d411a6e016421580cb0b7a029c348877d0e3a1f2c162c0d51e661a6212fc08d13b6023404981a90b12190c72c825f0d461a7421786450c8e175c803819d00f6002437582c517763d4c66880d502c616f4799807707d21134391870b0d3630243e7837510210b160469007012606a432185891cb2191432385d704be1a8c21782d90d3a1bac32485e90bfa17e42f887b502c6091c29a8d490c720b140c2831f1aa20d72162c059010a067403d86490c86191c32082eb053202cc13788f909b6071c162848d1d9a400c29287dc8f6b190c72c80090bfa17c45e785bd1e320cec5d683250e63263c1ba89f08dd717e42f885351a922a6216cc08d012606a42c482d90c86396432286470bae1a8c2fc85f10a6a35247d646a3a00e067403d8d1919be353402c84270196029c348877d0e3a34ac065800917b603540b18d5f1e6616fc34cc07707d2113212fc6450c8e190c72c85d7200e067403d86490bf217c41c3839104be10bc34e87310a6a35243da8f5319a20b4c37587330d321a8c60447b58bf217a412386470a360d641a187b517422e345cb89f10a720c943eecf1918b51ed632087b506fa400479b47b593ca162c4f1473180122eec7808bcf00b21abe05385bd1d811a7632286470c8639642eb81a70bf217c481485351a2a16e47d6425f870e190c72c800917b6346466f8d4d048e109c0658cbf04be09d467d81bd0d3a135a2c4c5890352024c04687310d5e1ed466b85f90be2191432385d30a6a35642dd852515323cdc1ba8b968f6b17e42f886450c8e1f72398d007033a01ec00485fd0be22f6c66f8d5b00b23aec4ed899b02c6091c191833b197e072410f86cd0e661ad43988173098e038c246812c8b1319140468649072206a404985f90be2191c2c487b51096335c3eec5d30a6a1f72425c7b50d5e17e42f886450c8e0d0c2e985350fba35642dd8525151e3cda41ec27b017a3b123eec6430c8219647d68b650afe2d823dac6af070e401c0ce807b001217a432185f90be219143238bdb19be356c0b1824700b23aec3da8c0300820d0c2e985350a36357c3f083250fba31723f0c9cb139e14dc4e447dd80122f6c06a8077010a1904095802704de09cc75e84051a991ed665f80bd04f6097a357cd191a22196468c8cc70c8617e42f88f231fd516260d48093011a16243da8be48b1300243da8bbc899309d4461425f99be016476241a98c8a192404683950126401c0ce807b035233346838d41192201641c480c7035e1af43ac86970dd2029c2c48fa283531914324808d072a024c12f84c9185206a2351c0571e3230fa34ec059010a1904059901904da09cc75e41a98c8a192404683950126190c34e86af07121a8c66f8f7519ae1f740d446af8c8a190c3238ca1193619642e98f79193d1a8e3228649072a190c32083890d462a0c54385811e162a12351c0c700b2401c0ce807b1ab63aec05389db1f9a1a54191876d0d92091c10f81c9197d1a76004864317b62ecc5ea83890cb22a1a264c6450c920e54803819d0012190c5e08cc719123c8468c805903523444264844109b6123434e8f19188e3e540748ee702451a760428641038e07241378289195517ee02c82208993190c5f980bb05d602cc26d848d20063c6462342eb810a192432386411de209b20d4d007033a01ec32185fd0be219644ed899b150e0cec0ad88810352132405387e10e5d097e3228649011a0e5404982bd05b2097c175869d0102033422080b485d700243208bdb177a2ecc2aa83612041097e04680930c8a19241ca82d904be0bac34e8361183220f216cc6430c8217ec7338a308127023432486470c82024c04282b904da09c40ec829905b2033c00942d9811a024c32386490c82021415c826d04e2076414c8273200e067403d800919e20b6422280b5019a1a8c5e042d98c8a19241ca9007033a01ec16c86a3019a004a351c00917762ecc7b3805907123b1216cc0090c8619145e080cd016a10e42738a7f145a0dd45ac425f8c8a19240468395153e1a8a049c08d00121924323825f179633a41b082d90d5e024c14882471a391f2e0b18d1c8e07035476e46b3819610a405346af99d2341c32486430c8e0a547a88bf885b333a41b08d070c9219141ca8c910712190c4fd425f811a192432382d91862037435787cb1712020412f80411365097e06e808d200e067403d80091776212c02c81d113b63c7c0ac877f0d8e) (ReplayFast.packedGroup 6 0x266e21a83de931f10d423049778b6214ac2b548fd8fba17ea47cc3a10785233e33f86bd035922d61fe8fb891670a7c29285bb1d0617ea425c027043520f608381ff005920461d083e68fbb123429183e68f9f077410d47cb9dbe1aca3dcc67d00c11ed62218e5a8ecb030c1fc87648f3f182c303835c852715cc148428f852619541474785853a3d7c1304781819e3bfa3bfc3a1078d1df606984628eeb01f413a81cb05a11db67ef80608ed30e9c1d286048ecb16f4215844a8ec702f401d827b0eb11d7e06e84608ebb0ce4096475b862e013c08843398c560cca198c3310bee0ce2053c059014d019602a806485a30a74168475980f23c4a3aac0591d991d4e02c87b88e9b010c088474b80fa25da3a4c42908991d1e1508fa2882301fc20847438862133239ec079147d1cee0ca8fdc8e6f06547da406180aa018202ec05500b9018e02a806280bf015402f421f80b2087a130c07d04c105ce03d817282ef01ec0bb408980f20222207c07f081d089602c822484470164111412380ae048a08ec0570239047e02b811e8243015c090411b80ae046a206c07f0819022e03c808a84c701f413145c58c0e171239ac15905d51cce3ba873a8dbb1e0436e472f8eda1d1a361c76d0d851c9e3be8fd68cd71df433547198efa1d52388c77d0e311c3e388870e8df31c4437c46ab8e221aaa391c7370e4d1c5e39b87168e271d943a9470b8eca1d0a384c7650e7917963c285e48e071e143a646eb8e161d72370c70b0e951b6638587348da71c2c39146cd8e661d6a364c7330e911b163ac872e8d7b1d6435e40178efe005a360c77f0e2519be3bf86c08bcb1da42f240178cde005a335c66b002d1a1e06080550d0d1ace02c879e8d5b03a402b8ef68d4702143af463f8c0e18fa350c6071cd51a763038e6c8d370364727441b810e106a28dc6090a350c76305831c863f182c18f441d810e1072210c0870841159e320856684e302141384269810a09a2135c08504d509b6042826c8d330214725426f810a09ba25ec643097915ae320856a897f190c25f44c18c86130225dc6430975146630485188a431824290451d8c12147228fc6090a3d15a632085688adb19042b645658c82159218dc60b06350c8630583208633182c18c463d8c0e18f231dc6070c751a5e3108ea68d270ea473a400980122f4a168c2d104c11a360ac812a8d0f2a5c02e466d82a23ba2032c3f900c91916280802c8c730a0437a85f18eca1b822f4c36705211716311863889930a84264458982b604aa264c0c707120b321cbcf110da505c603d819d06c203a415581d104c61b6439986b502e10e3e26b84d908e6130212fc7330e1108761cb864f071d05ee3be86ac814f3b2412d8e80811b02340bd80a70bfa17c476383350c8a19244e640a782f602347638009014e2f2c6838c4f0482091c8038057199a32cc19281c9043e1b34399868d043a05fc5fc822180f202f413d803b01110876046817b014e00245e58241199a091c65981c9200e3b1c6278057064a087c362877d0dc617f42f8833b1a0e05bc10e86490c8a0e5464880c7071225f4166825b04e6244467440a79d8e19242f485fd0be2191c03f80a70482091c19d84c90b1205fc0b1829902fa244418f866d044217147ae8687070e06f403f86430342097c7628425085a135c66b83251165097e2fc85e90c8e146c06580bd17d62fec6008be9064a097c45a850b17ed1a1e2f485f10c8a18e41ae45c58c8e192414c85fd0be20cec3218cc717e632ac6718f9504f222ca110c4c9187e311c62d8c3b17c2301c7ae81c9017a00e404486890d0e1db43bf86c30d921b940fc82210a6e0b3a2c4c6450c920e542e240a780122f0405382a10b11029e03f817d02fe3b1c004864317822eb47bf8ba517520a8402b81a100721a5c04486870efe1a4c60480a7179e10b472c8bd48d2f0024139827712222ef22c4cec700122f047b38bad176606841c48f891752039409b80091d8e2eb402b807f0c8606ac35d86bd0eda1d643508697023a029c2468425085a136c5ea417b801205ec11e823f17890b16041871a82f7023476385fd0be20cec162899b1d8e1a642c482db05de05ec52788fd1a551a661c6899a8d2b0ad400945898b12312a348c00917890b1604682c5049219243228393011a171676385fd0be23f920bdc64102f516261928cca8993015c02c8c3e858b05bc10e8ec7010600243208bbb17962ecc5d682ab032e0c941628bdb0aaa2ef4158882f04e10b1603f80590012190415a85c5179e1d8c21380a70d2a1db436482c5044a071c0e8827117790b1615a86410a46026622185b4811b00240468099175e09046354099811a3264324864701320b14264824104760a441b0864319fe230c13a8cae89930b141b08099011a326400484c904722f12264c009178219243218647176e0a4426442eb865604aa162c08d193200245de824119c90266046823f001208f45e24093824a03f2046c08d012631bc175809918ce190c72c8c7118c6016403f9007058a30240d08a34858b190c72c8c710196109c00482c5175d0266175809318de01fc0468c75013231ec32c858918d631ec6338009175e17a42fc86450c8e058c123825f18c2174c63c851b18da16ec2858b8c8b1331ec63386450c8e175c7e88c7081331a4434d8c6b18c6)))) (q (q (q (ReplayFast.packedGroup 6 0x3f260f882809f8f13d42b8851a9f8b171c67886369f8309d42644b81887e0ae42b185ae8bb307442ec4a3d8a8614f451e461b894a11b424a46198c36184c30c8b988a7f151429f854917012b7e56d8ae10afe2b9256dc5870b022b6a56ac5370a8a150c56f4ad395ae2b5456944b781f612da7dfcee502413ed60e482ab043d3eb630287691f5313fc0164e418c1e390432d4fa58742266a7d1c5631a391a8e0ef86a29f3f00fc1f6850b07753da61b786631ed13e7600f8f19060204422d6c1d7046916ae2d580b30b593e6e33786c69f2b1a2436181f88cef19dc32d4f9391fe3d9469b4f91891a1cea7c5c4631a6a31821c5c2c70715061e0c386568e5306847a944918c261ca42484f898c560cea7c3c3250e6d3e0e33c805c9f0310b43aa4f7f86fe122a7bcc1c9043d3dd62c385288ceb19d431b4f718c2618d2467c0c1027a0654467805c9edf07443aa4f3d854a3cf2372c66f0dc93da62bb86569ecf3d8474f4f5f919e3eda7aec7710de23a7a7adc6651c993d5e279851a9ea70aac8044f518de20c426dfc13d1b7d3c1e78386369e9f183c32d4f2d83923cb27a6c6f1061939d673a86369e9315bc20e4f458aea146279dc3bb0d8219ea79ccfbf059d11a630b858708d13cde6bb813f1acd3cd61128ee502453cce1b481c49e5f1bc41874be9832e2fa2796c29f0ea93cae0e482ad0bf53ca622487b98f721c82793c041019a01da792ce7707c13c8e22183e0916f02b405585b48e970e8c20d44b7896e1e0a35ac36104ee1ad40bb8005002222da35ac6b51df63d94345874b000e0222790c1a5055e3f8a45bc29d116d3c7e0cd80e902453c6623a83b10c0905460a8812c9e2712e472f45d9854a08922eac5d50c9a1762788c0f7093204ca785c1a10245393e72785949e13390c270482d905a14e44154f078ee21ce42864f038c56181273ec6671cf93c06312834b0c753bde1dc8ef189da1432773c62b09413b761a08c949daf183c3184ed589e61462639c51b0a32014c6394ed3877a0efc0164ed186a601d40b44c21803630824fdc087010a27ea766c2bf0b853b263108d3a98e313b4287874198e21d02763c209051d3b16104832097672ecc0304ec186ca0c6275ec087010612fa75dc1c107313a9e03a816a9d0735643f84e818ad615b42b785b29ceb1dc437882589ce712c4736c1011d5d39ae3bd86349ccf1c2437a4e5b8102020c0c74d5986d202040418d589cab10bc2cc8e4f8d9a1b42725c6f31265357e3b886f11265356e276850e9ab306f40c64d5784b6156262bc60b18ad354604380831a9b11cc2604d49836a0e4a6a2c081010606dc0c64d418c4618ea69fc6231a77198431d41e79dc2046a0f2c1e503ce181269bc07d053a1b4269ac36f1ea934ae02c81c90cd5347663d84229a3301fc21687269a2b0aac0d28f309a23110c1f24d0f85620a0c685c1d904d1341e02280769a07151c2a18adc95ab14f42a0853915a9144e2a1851319ff391c3194cfb879e00b267bc4ed0a21300e601855899e7170c678c6730eed33a66ce81411b0d339620d856c99c703740678d9a99bf16f42aa878499af00c404548b784ee022445b88fe99ab14c411a4cd19eb2022a666c5550b2d331e07280e91b11330e07c8782997f005c33d4cb980ae40c2659c053005932be3118cab8cbe3a72653c6290c09328605680ab0b610e5e14e82cd072e23fa130c29d039609d41304c9f8b7a0b4a64dc0f30265326622083e48ea310ec3a84c9586020db418d4c9181a23bfa647c4451cc13226275850e990b0d6434e4c8382160c6a63fc209063131ee23984bc98f315bc32b475187520f82399c7330ea131d632e8656879715d42ed43c18782007c1e54c7387460f0a638c6f9061931be03c807d04fd31b615d85b498d718ac19a4c678cca0bbc2e94c6586ca08441904c638cce1382630c6630cad317e03a816c98bb198c22b84e898b717fc28d851900a60e941e14c5786ca195a62ac365063531460db84e28dff1bfc3798258989f18ac0938334989713d42b24c47837a0e4a621c6550c9e174261fc075081130ee33282ef073130de3b88634986713e427b802c9863139c614c1bb016909fe163827e983313d428d4c0985f60d8a603c1d904d52fde03f807d17ed300e37d875098030b841c84bfb886e2fe622e80b497ef13b42ad4bf380fe10bc3934bef8102033c05a4beb81ba40d25f4c2a107120e0a5f2c03701860fd40304be389f615925e9c0bd17a5135626a84730975276e04489db03591a1e1c481970d0d2f86096834902652f6e0d0832502352f5623984cf0975272e1d0849d13952f4e01e8088939f15c44e7478584ea072c3c24bcf8cf201825e5c04d1dfd2f1603d8059055606747684bc1806a0182322c5030c8914be01480ef01e20f9c295c52b0a5e18125dec0eb093a04b21d5c3ad075618125ddc07d208d2ede1b6831897673b7c2fd4baf809a2eb63b483c2975310d41f04ba59ce613825c4c32302552a7e0e48fb71dbe087a54cc30106312a5e22083e6951f10a43934a8789ba0712542c03107de2a0e02f89eb93d6022a53fc6830da61132527c4f50a3128fe2e785cd0cad28d6068804b051a3bfa4bbc9770b6527ee27d856a8b3f167c05a49e3805e018a4edcf590d71273e27a856a939b3b9411149cb88820f7a4d9c17b02e5) (ReplayFast.packedGroup 6 0xcc26efcddf07123842884cba91e461752883c47b02f2441484284c0a20b12ec25e841d02f239da877c5db21de174a103c20721e64412502c62921da18124c8c99114094416083831a92ff0dd44bf4a5186e22942881c3a121e5440619b90ff81ee181287ed0ed06653fe63158ff8a1f7146c3008318a1f315ac2d08268a1ef146c30084f709f20c7c87ac107005943ce1818305005943b618390eca1e304940b250ef88721182876c309005943ae21b8460969716d42ea46778c1e19da502ca0506fa269a428cb4b10a143a6315847706121812870c783031d2df68708b7c9d6718ac75950e7824e0cc2872c10b0641438e301833293070dd41bb8982a1c312b45684e0d9c1a0e246ee50df86e221125e2c1c9178926461bb83751321437607780f10c09436e1848332836706cc05a4fe789ea15cc7f350d99abe1c925a3c47b097924663088b46921324241be89188f0f1e1c7a74ea7836e31725a5c4a50962212255ec1b710ef049c1a48ea6895f129425888768947128c25784a7157929ee44f84a71695214653d84a710a14306307848319fd2ae601090c0902b1294258881490f712b42528ab890bf189c29a44a390be128c43d48e591ca129c40c50d78c1e184c5a650d58c1e18544f850d38a72150c4b850d18322034c5e550cf836e13a2866c3a107c5250e4bc85451285432e1298d07049914ee29d8b94a1930d3461d4f4d83e23d32863c6290a69431685a8318a18716046798ed6a18300640888e5aa17f240c0f889789957188465550bd815a136a85dc3b9156524a62a389288e831d042874fa98c4e181427ec4fd1f51399e0f88e66a173129459c50b78a861e1c82e503d8cca40f285ac1ff041e00b2859c357187542c638886849f270a747c94f01819616f41518ec2986f185461b4e679e02120c2428e66a15f0bc422d85d49c8f18c47238d5aa15b12c42528872a1570ee455844c7984a1b1426350a982de062a425c04f10953b261ac8ec886ab0d5431e50a786b618f2852c4ed0ab141c683884c0a1470be4850c1f118e1427e0aa8159031542761d583e6a13715ec32b509983160634024811099070d4c6415097869e320a84ac2110a39424e23a8604a123160482b508f821e086418f508d8f0201340c7508b9da614621a5c34b0c79422616385c2a10f0efc28e486582022192842c43d083941960ec9064a10713cc28e50818aea3d5a83fc57d09863d3a3c0c18b0f02063a7c4c1271f1141f62c085c0a0f7007401583c2a0f3011c1274ca78c1213cc65350778986185a83ac2130a412b3e567888890b312b425888589807300c3194acf895e2b3a33ac675091541c621e84d8956f2adc8385073836a062c64d8166956f12942568ab6a0e32b3c2518b36a0df183c30a861113cd41b60968330a0d713e4100851ea0d313c42bf85589c831604720506781a22f2a76cc0a9038a3b62255d067095612cc55b506790b212a44395065856209aa831c2130a3941861d1841ca0bf183c757505d8b023d3a82dc1b907294166314822f09e614d281ac6292069415e6798724a0ab14d4829c44307bd41460f885431e9b183c7a6504f874610827a6c7251c9339243b885e11e991d062ef8740a09b0be4757504b9c8e18c2823c4f90402146a822c5751da914a627885289ccf399c67b4fad8c523eb267fccff1de1185e2c586170cb530de17c876b186d14a62a084a90c6a1ddc38585289f3313ac3088f988c3b0be430e85e4a08313c42c58528a07b0bbc1c84e679cce0c4273fce7f0bb53d2e7a585daa07718a419b503983e23cfe79f8e3aa06f0bc405a4f018c6a1dc439c86f119ee1224188465d8cba3c02608c2f118213bde2a38ef6a06b08bc7d550218c224082819c2ef0fc540c617c830ca0531294599455789e2162c2ab502788ae1742812c43309c11416172901c87630ec4282502388661072810c5390c65407e1d4843b0839407610682909e7f0be479f501b84b20c3c17c898895c70d9c5714f519ea218d24a0c5430a8e250280cc2e50ba9405e1a18330a02b00a400f8110a023181c32f8656a01f11d4016470d8e1a18d2806c2e50531402e30a86329d5b09647568724a00f0ec41d18518a00b14f47f5d0010f0f3fac3c34acb895a2b2a801c5430b85400630b85870cb53ff62c0858b15b93fee2c0858b12e13d467a887709ff311dc3024ff189da3fc477b4ff78196398a63ac60718e93fd633184e69fe70b9c14c41e39812078c4994ff18e66156a514c37514513fbe1ba8a4295c70b8414c4adb95b62b8a7aecf5d1c753fae37d87249fd3083429045138772144a7f3c20d0a353f9603a81649fc7077c15b82709fbf100c1274fdd857216c2794c0c51e511ad615086b493b702ec4ed483d841e20f25ddc19d1775019606280648eb302f43ac42d180fa0b427d1c43f1f453dd630b8f74993f032c64f4d1580b234527edc0c11fe13f6621484ca8a5f110c297461b8c26186a7ebc19f02ed340e29c8d029fa702fc04547e38cc61f8a542c0bf15091d2606487488e8f031c3a34411885e10423a1c1a50e851cf6018873c99070db46414c898a6e322266ac2bb19a931961a68c649e2f01ec320864300fe3c5a625c5711895350632f8d409dbb042c76e4699856e1a62025c04b04353f4603d807d18113f3e32684e09f9b11147e5c2b90169)) (q (ReplayFast.packedGroup 6 0x220a442c4b11109478e2a1853923c547962588886a3c712c444a51e197420ddc55150638692418a8efc6530321477616e822b04a5460632586512301476e7a585d090eb12c443a51d988b6176a8ebc5a521f547563258459037e13a2357c0cb0d5d474e314833aa3a30bec1b1c25b06c5300e2b984fb0acd3006278857f0a7a300a1acc3591801473e15f8712875f0ebc25a8422a39b437401651cb8eee18ca8e4c1f10e81471e10691c58af2146a892d12500593d2e2228f4aa3870934127807506b94706222843d17c546fe239910e830f18240c3857917951d8e1508762a37b190c32b51bb9dee12b482551b98b02156288ec4fb22392a6619f8a9888d314dc23451b7810a0ae487d4d35831234d40c551b58ca6062a871c2ab044527fe2fa90e293432a6c4ff837d13413cee01b839d1e7646ce05c8060a3630ae413843e5886a0f928d7c343235b08bc1264a7989c203742724a2994f228a45a65147a28e171a7cac03b04f63e5411046e9835e1af43744f379e6e052409e8dcea35703a408e51a981d205ca8d3c369031946960f28268a34710047d251a18062017a830c43320c1467e20584baa33b19c43a346af85461aba1cbc1cb04ea0e5a3bacd931b1a1dd46c8519b8af214621a5c625069546661b785732021465e32f84e8a32b03cc096519381aa07128c8c43b07520f9a8c7c5251e561b3c370854aa31b15d4633514f8ae2453a8c5c4310b3517a62bb85e8a31319542ed518786ae40f28c2c0eb025d460e0808f2ea04b134481284ba9c93049c0b547419c9217743a04e499c9218ca79cc0c31e720182755c4531d5542ce0da83692165460622b87e31cfe17441788012a06f198c22b87e31cfe40da8bfc427089545f6311863ca2f7193428d5179845a02d28bbc3a1079145d61b2834d207945ce19f9171860218a48b7c22f066545b610884f30632195428d48e58c0617dc25048178962205a40ac81511c945ae51b837d13a545068a09056a2d318a48b3c4fb0a6945161b29144a2cb0d941089144a2c7106425d5161868a457e0da821c9d530cf47545145867a2a62389c4ed0e121c4c8a2850ea2bb16041ca82bf20ad456e1b382e90cca0e528acc0531ac905d606581749fc301547f05157810a0adc05a51558802272a541c3f31505454e0cc8fdaa2a3158c7ee514f89ea159a8a6c3251be9452e0618060a293184c7584f7b8cfe017a0d5c0c103563dec02f514799e218ca695c2fb0bc92f3e01a8d2b179d32fe65f8060a28b42940f582570521450e2bb866505d2174a8a0c2bf0721327e1518c9ea23b15bc88e50e586da4392864c3652191423e1b6908ea24715e47f44f058af2448a0a8c0eb02a1395603f8e5484bb015c78240a784ba029a7afc0c11ebd44fe1f7803700bd44f6365867f00ba001c2fd4ea38b3a1072173c0451d450b5e17382d7016944ee021807698ff0dac63f5139845a14d289bc519208e3b4a89ac0d900ea118a899c051078544c6182831aa1f703747c74f4b856a3eca565cf4b0ba121ee43d84cf1595418e03a812702d1371e184830709e60f44769906321d935de6e38d770272373a7f9c08f1fe50b163048575058a0db410890fb0a360d341a985f90c0231848478ed921ed44be2c58e22a25b020c04384c0a25704a419b5129866a08e419d5125a1da3fe2884c083010e0e3c75e4ff5824a0cda5d7c2dd0b4a1752162c5750c120b141b7820d05ca148428d82990bf218042f98bae98b713cc61dc629045e415235ac369037a30ea05ec0bd0d69310e290851b09ee0f0a5d4c6010be60cd24f9c22703d10b162ba82c5208a146427b91090aea0b1428c85f90c12316c60c906b20ea411427b89f318c20b741f18ba90cc6310c27084d30b6927ce57d9107220a27cc73b84d8858b44942ba82c50cc6176c8958e5c974b0da40de81908c93130c27242c5a24a3a4c1788bcb225e3fd4324909305ba0bc433185750c120b14894851b0c0217cc5d6801917493fd616e82f11d263fd41e1802522593fd60db801900a206247fa8782a25f198c2ba86090cae17e4639808c974b30a422a8ba4858b13a427282c5031144b633181b709d22fec272482386ea208a7fac0b508aa13447fa512b8aea44a47ab5125a24a44a610988f8a24f135405a51258aea316c7ab851b09ee2bec3a88a550975448e27c82050a3544862ce85a504e1424e0288110954f0c243c149f39aa2441c016491993e62a9a30cc62b2125024e08180928433186448c42078432081a88dc36d03220634083911a84fb096c13e4181899e447c0c084e494b312942568a58a23f133c63d511d8b3a159a88dc083005944663278190a22f15d428d4d65810e3592716c64f0ba522b61bb8375115938a671486591c59245e1b88916968f05e45a3426d856209b2781c4731e05445642f83de9b7f0ac415a8566983336fc60c5113856209a2888c0530a313f4e01e8fd29b9707641374dc181e604aa6dfc57509ea31cc87c4d65874600b2210c42109ee0e8c28f4c198aea306209bc1371b8236fc6b24d6d823a00343934d6981ca047209bc1371ad2050c6e54137826e04e46b6502fa05e0232887c3af083544360968336840f0db41034a5588820f824f9ca5506e227ca87cc4f50aea312c2b581d921f11d7676e83010eb9442e1808f029c231064625475d8eba) (ReplayFast.packedGroup 6 0xf9a372c2bb088616ba152c2a50cdf09046ca45958b7e45fa152c2a51b36101433742a59e6a39a41aa80d5088616546c880b51cd2363c6d082b51b26032c2df910903a20a946cb8d8d224200fc13a92010dca07e2337cd8f1cd216546c881d11b423cd406a92291a0e01dc6c69121003e00bc79185231e7a1b1c3378d9503f209249114e699cd23cd6914804701aa3daa734cda11b1e368c6cb8e691b3a0fc48848cc69cd336842dd9224998f3634890918e939b27340904b7587d20fd41f083a11b2d1bae1ce8f9e8b2b110c06a80851f95136e15b8d9100fa0acc6c982bb1b46015c14d80b3019610ac2de8fed1df21bac77985950b32155432c8d991b3e136c25c8d89198e0d840bb47579b4616f421580cb0a460a6c059848d07ae1d5c6c380570342393c6c782b71b2234dc36685950b32155432c8d991b3e2dd472f4e4f8342015c1928ce51e623dcc7c2801104493396006800f1e691d5e1ed875696eb0f6c12b86971b461234291807d053602ac24e84cf0972361c6c4805703362dd46c990eb210a366c2a985bd0196393a5bac29b0566363c0e88325044a3b9478f487b8b7a3fda34bcda3016602ac2158431085e366c6cf8d9907b60f5c6ce869709f6447467284cf08cd1a5e1eb8e8f099e39a434b8b7d0b1a21ec5ba50ff81ea43fa927c48d213949365ef8bdd084e10a46cc8d9f09364642925c135027a04ac6c344cb891a362c0b2849d1b3e10a40cc84caa4930ff406186790e3a3ee40a48d8b19c610a490e5247893a367a731c4291cc549161f480b71b36338c06c8d8b1ac23674921c1491f7149066ca82391b1948fe2928da0a47b44246c6523b808e0f0a91cc0110bf535b6390871d1e1a35b291bc0d7016948ce0359233246b05646ca4edf9dbe088a821c29f054a364c8218d9080d7055c03592351b3501ae0ad8127084e10ac6cc8da3010e0ea48c886930c5214c403590fca46705b41958d8f1ac2049c09a8323013610946ce8bdf17ba05b41978329246a366c1fc8fb9213a19e42919232a46b049c09a8323013610945ef8bdd1c7635840b6832b065e0ca46c7909d0756148c4cd84011b2e36847d3867924673bd48714cb3875239423b4c769196548c601a922aa45f10ac6d1522d8022087a915c0c500c148a60b18d94a44b364c1248d94a43b032c2df844ca40309d41675167865636527b7c07d1edd3e0e11187531dea000c7c1513b89723a3a311c5251766188a88dc5950aa6407a884c2471b29437e0d2819d1b3e12e46c450a7832e362a5d9c003001e2eca804cd8719d240227f7c2391b293b267648d8b0d1a3dde079819d1b113b260c981991b12367c24e8c9a8eaf0abc21583df07c2123424e85231b3e19640d285991fb21b143ab4e3b82b636526eec4c90dd30e240cb86e89b930dbc0478190959f21645674d6b80da10226a6c57705ca48724fecfef152526864f0898b952a0dc452248cb9196267c1be89fc91970ddc1ba8988915f26841bb8375131522b645688af117a0df446948ad915a22ec1b888ca8937125c24d81e098f731ec72f4ccd8fe2437c42947f18fe220d2655cddd1ad605046e4491993222462635ce3b13c1261e0608f7691df0e245df4817902e23ba416c82d106525fe24f8604904b43b463547b9818a1ee48bf482390ce04044a64805809a18249004623855a412214bc623052d0aa61548ccc8ff716748b347f1904620923f6c37506ee261a3f2c0d922751f561bb897e8f9328ac4e2837114f91ec663983c08f53100428c463d845e094a1aac3550c7a0db40858e5a86ab021c04187b101fe1fbc6a683550f5212943f647a98f521f241aa47b18f621f543f847db894a1fea3eac1b70c791ec60408083031118f63d88081010618f40c447c98f9245243f646238032008c31147c181960e5a3d8c7ef0162021c012802101063544260812d0bea180c2e281bd0f620cec11783e68f631ec43f287d506e21f023d8c7b106ee1f6a31ec081004a008400c802322360442311c2e504350d5665583551009171632180b122110d56012835501620f9c2e28cab0cc2188c31e864f1db118f674e863d0c9e48a472d43559d92429c3108354a14f18848539224a4530204041815f0319489665580a90102008400c8083038a4892655c0b1004a1fdc6578cab07cd489e1088bb6851f0204042820918fe08f4147497792ee15a2912c1110311488e13a8d92a24336342858d969d0302c40578087010a3a0216cc22f05ca15dc126824f06923c9c14c828f0c9e176c2e980d905b24482910c20921c931d62bb8c74a097412c778521f810a021c4e7521d86d60824148521b8c9613a290cc0d51a0d485e26784e0a42b192c32885daa42718243058969a1a625a429e896aa42303140618d08a41f40ac29a41d38392074c186520d887a11142b24f618c2a3d8481845e18bc20c32905c43308c5482606582cca3db47b40dd9204a40f06f42724f758eee1c2c7ba52058c9647be8f780b4a4070f04698520187460f228ffc3f307f234b28fec3f31a6147ee14f85fa9e53109c79451f9880234c26b4c1a11ad144fe062913ea3ef192c32885d2a3eb18241e040138c9619442e88e7f002547ce023877ea3e30f045e351ef89a63c228f6c64b23d7390c27451e38c1212c48f3918123c622348f4c53d111d479e25888850a72))) (q (q (ReplayFast.packedGroup 6 0x12341f4859b064633546ca8da3047210c46d08d8d1b3e16ec89d85530f09166e0798d8703420abc0718f0b0d3e1a9473c8f4704be19fc1c28be91b160a946b0859b1faa098a2cdc5530b1a31b46d141b1887605dc6c480f31b0e068403e8057055e038c01481d1064a048c36a87051e62098c1c2855322761acc6cf86cb098a39e478541239e1a3e1409187dd0bb105de0798d870342038c0d881768a6703cc6c381a100ae0abc798867d00520f841f48d95048208e46b08bc11b1906c60798d870342095c03e8057055e00a43588efb0cfa3c3461281b11b1e14cc15d8da30856366c2cd8e5d1cae365c6b08be51b41166e15d8da30856366c21280f300521a5c72883df1ac20fa46748fb88a6710940798d8701c600a40108027016a0d842988da30856366c67192451db6362c1ef8f911ac10d8611a83e70646123478f41b18d623e140e880f5864a087a079c2af01c600a45ef8bdd01e603d407b8d8900f606c47bb859b1b460ad415c82bb1b2636446c7925b06c2016429987431b3e25fc6cc8fd7085a3bba299c59b0a66368a2cdc1b10b36364c15882b31b22363c5dd86c71966148c79e4cb38362166c6c982b31b1e03cc6c482b11b220d8407a80b300520f9c7488d9f1b4219642928a4a977703cc6c481b10b36364c1588d9106c23ddc0718ef302ed166e6598d8f1e5a358402a80f31b1206c415b8d9124b6038c116859b17753cb60798d89036232cc6c782b71b220d841528d8b0712496c1cb823b1b1932ce92d8f7701e6362403d8cb31b3e10c47fc8d61247e496c796923c9ff33ddc6638d1da4ae3682663d2611b4132ce92d82af0052006c0138d1d085610bc2cd8d9b1b32148c24e899b22aa32cc1f48d971ac236842dd8be5198e19e43408ef50ce21b2411182cf0a960c8c1398507026236541a9821a9a3b016492d8f7701e6362403d82af0da219c468e8d61054a362c734c7470b76368268ecf7701e6362403d82af036202cc014849d07ce0f7c29183e9209114ce5ee8bdf01ea03dc29541b1836203dc07a8bdf17ba14ac01481b10e8606c40798d89005203d407b85331df6038c0138bdf17ba367c7eb83611b2209c42b08605093e39a24bfce691a3a25fa3a1c49d1cd114ce0d8874301e636240ce85331b1e016403d80f701ea0abc014802117be2f7433f8c25084a02d48218d9f1ff2109c6cc849d0a5646427fcc02901ea03dc0d8867f01e636240ce807b055e14cc6c780590e8630940108425016a2f7c5ee8ff8a0872f7c5ee84291ff314ac9228f228e87008405b9259016a10e46cd41b1804206c4313c0b724b202d421a8d9a8363368c0798d89033a14cc6c7805900f60abc0d8859b184a1b1431386d7891a12743a18d9e8c4f03cc6c4807b055e06742998d8f00b2166c36886cd0c4e367c91f8659055e462c2a986d68c4f00a454b459b81ea03cc218842f1b3e366474891908363368c2998d8f00b203cc01480210a463fe42f986270c5204c436b81b1084a10c42158d9f1b361364721899a8363154c2918da31b12067403d82af004e1b4461286cd1df61af42cd86591b3e06c421e91c10ada15cc13441b1826a06740718021016a13640df81771b160dd40d846d781e636240ce85331b1e0abc01386d69ff3148c6d180f31b1206742998d8f01ee03d4157802717be2f7430284fb0daf09c46c881d106c21b5c13185551b323dbc014842508391b5e07186d71df605da299d16701ee03d40138bdf17ba08d4296c52d0a6618122afc029004e3354298855f06123fe2157d27b061249e4821802917be2f7415782a71b46364429885611ff33fe47344edb8042036476d527ba086009c66a82af1b4549e682192791b460a8c92852798886410c14d8021004e02d41388d91053a364c29885af85e216ba821c2ab1b1d3fde1568da30872410a68ec43f0abe3472367c525055a17ec36786d31fed3c4627f857d0056009c5ef8bdd24f2361c0998f1107ba189c1eb81e1222949e629192790452363a93cc1a124b2071c01182ad24f201f403f8d911b320ac40ec843b1b1a48dc05a8d6101b6362c2fd813d1dea19e47db5279855a10ac92c81c70ea949de215842f1b363ffc6cc527588560abc7985273885248746d0527180e602d2936c427089149ae6d083e90b7e49643a386ed0da6113a890c443056a0d5491b4f8f856a3e3a71dc0c10292017a1d6cda124d60ea46cc83a11b2e0e6c1d68d9b084e366c1f69259054a2aac22487210e2a3e7c6c682451b2616fc558866309d10eb6935801f01b201dc1d68e3b1b0d0eb693583a11b2e36741f880d9003e01dc1d682a51b16044c0b3824704920d5c890851d1b260e2452f526b88820a946c58a5507be123424e8d9d1b0e49ac6c785311b4636841aa926d24de366c06c9178a4df10ac937526d85360a8c936526f832a015c92c85b907ee35b4226526da46e364a935c2a51b1611041ef849d1b0e06542468a550a4649a61928fbf21c5499615292651b15499e1fc8d9ca4cb04fc6ce5259818a032492c52639dc23ee2930c2ad0c45497e27d85630a6949766748d60a4ab0fec92a525b818e030c92ccd8b054a3582911c2a32445495e1fe8d9ca4ab10a47f052538cde3582928cd93245308f46ca52238b760b4a88ec48f1b393fde21284351b360fec062844c9e6b03147f04e698886) (ReplayFast.packedGroup 6 0x496c02a8021032e09748048d9f093a2f8212ec1991a31075604d8d991b1e3fdc6b084011b2e0d541f48435088e10bc0ea80b5016e338c8538cc683ab36846c78525085e0e746b081d51b220ac46c9825324b62f94663867903423bd46c3822306463b220eacf3d0d8e336c208409b9b1e3fdc6b084011b2e00dc6ce8da107d20084205825d1b46149415780ab03aa364c15882db1b223cf43658ef50d8a19e471d806100c6362c04b809b026a33a4543812d1b3e123426641d59b42363c2928d61057e496c5f285bb049e19e434081eb1dea1c643388f3d0bf6088c91182cf03aa0a0436d83770e06156c2c942af8802365c01b8da106aa0fa421a8447016a261405b8ce31b2601846c585bb233a1a0212ec3a91b420d542008d971ac210d40918d9317ca19e477a825d016a116c80f85631b223cf429185b284bb35846d084011b2e0d540918d9317ca19e477a867d24b60ae46c8807d1e7a1acc29183251b0e1d0c6cf8d1502ef358404d84011b2e00dc1f480610cfe1af433c8ef5014602941aa80210862368c0918d9302ee3fbc6c7825304ba0ae46c890090d660c8c346812b1b1604d43b9425d86aa10c46d181231b26026c2008d97006e0fa4030867f0d7a028c6ce90fb1b1605243b94177824610d412782bb0a6202d422d85b28247037c7c7411f9ea6363a079c35501e60ad438d40f39b1635846c980f3084a02d47c38d8f023e2fec29885b2823f362c6b080f3022610945ef8bdd09b214c424d82350b6636740b2845b0cba2b3a079c2bb1f0e363a071c43d0972106a010c0f31b0e015c1578bdf17ba047c091852301c60e146c785311b4636840bb8d8900f6066c01086d10ce21b349148d930b76488c1bb85988043048c1c28d8f045a0084313417781f203ec29640e381c6358408f80f31b0e0c9408ec66f1b1d038e0798ce901c6026c68e8fb881c7109408f80f31b0e038c6cd84271b320ebc2c640e38052109407180a301e6361c33c8efd023a12341ef811f1b3a36842478d9f04ba364c0bb845909b105de340867101361094091811f070a363c29891571b463644911837102ed0e1608f80f3064a361a12ec0f31b0e00842cd412381e6361c071802902460f9c1f0848d070a366c2028d6119d20974051809b023a3b842af425d870a366c091811f01e6361c010825d1b26166e06f902b0b1b0c946c7425d8052048c1f083851b3610146b080f31b0e496c0d0825c870b03cc6c381a10052048c1f380f3070a3584674925907c20fa42468d8701c611de931811c870b00a409183e71b3a0f8424680f31b0e0abc15292651b1636849378da3224249ac6c9425d8052048c1f083e907ce12340798d87055e038c12e811d197239e40018f7a84bb03cc674412381e6361c15780e3084a110421d84351b3e36646cd81a300fe49640918cb9044b09746c3412381e6361c220911d1b3d047e0798d87055e038c08f8425088210ec21a8d9f1b32366c0d1807f24b244747b9411f81e6361c1578029003616341ef83e1091a148c1128d9b023e35841528edb01b2362c03b8195045a04d44e68d8e823f048c6c9925b005216341ef80f31b3a33a408f8e790cfe22d46d04123844a366c014858d07c20f7c010812301be26147c7903f0d2d0896014858d07c2148c1ef80f31b0e0abc92c84771b3e36741d68d610b36047c67483f91b261a9473c83851d9e19fc6c7805f000e08921d6c2a5075a04fc6c5459b805216341ef8d9d01e6047c73c8ce907f219fc3584477a4b200a42c683e10a460f7c23b848d01e6361c15780e317be2f740d184291ee601ec6728d891b1e03e4296458d81e60fa42c68e790cfe17646b0859b1b1e0e146c98ce90d63496c7dc455f880233a46d08fa71b2d0ebe079802717be2f7421584291b46367c66a855f061244ec1d780fc870b00845ef8bdd02460acc815898524ee0e146cd459b8bb235842c68e790cfe1a9476783e9055e16bc2cd8d930136048a2ecc2a5080a362c6cd926b1b26048c890922e8b370fa4157859b00c116be8a5859b800e087a08fc0f31b0e038c2468ce9023d16360798d8701c6068408d825da4ca49720d8cbb30ea5048e0798d8700ae0abc071802903620ad415982b11b46363c6c881a100fa048c79892591b3609746d085250bb23b3c20286a51ac233a45ed425d87be0f8424685231e163b942ec41b181e6361c15780e3004202d44c29237016e036c6cd8d611b1604f40ca811b04ba39e4001867f24ce017a0bbc1771b2606c4299d2291b1d0e162138da31b3214c42af85ae836303cc6c381a100fa015c1578325036210942208443184a367c6d187071e4106c60798d87064a07440bb8d93034201f402b82af01c600a401081230daa1c147988263070a16346d182b5224202d46b080db1b1604f4771417781e6361c0d0807d00ae0abc071802902ee36240d88d990a66363c192859b02461c147988be9084e10b46c58d9b1b3e05e472c459b884a11042218d371b3e166c6d1453382ee362407d80f901e6361c0d08057004e2f7c5ee852d0a6602cc2128441088608d469b8d9f1b460c8c2cdc25f1e4114ce5ee8bdf02ee362407c80fb0a5a06c46cc807d0052009c1f383e10a6612341f4842f0b36368c1918cd4836305dc6c480fb01f201f4014802717be2f7421d81b11b1e14b41f383e10a66)) (q (ReplayFast.packedGroup 6 0x69404f41d183aa366c0ac809700d6363c14f80591ac2496c01081d11b2202141318d97006e0fbc1b98fe1176619e4340807f001e148c77a872d0ce236648c8821f08760c8c05a82b9064a368c6ca8d87193e04ac34683770995098e0e88d91010a07546cd8159012e01ac6c7829f00b2358492d80550742098c798807f1b3210ec05a82b91b460e14291875717660fa4349438580d6363c91f87f284c707446c8808503aa366c04b83ad04c60f8405a83df05721d5a131c3ad0876366403f826307c6148c1c24263891a025c0358d8f053e496c02c8d6100aa056421d8d9900fe3fb436c84411b3e07546cd84431b4619647ec41d183aa366c0ac809700d6363c14f80591ac2496c02a807d03a23dbc69b8f310a463d94366867d06e6365c1d083ad0ea23c8c6cc8da30aaa16f4357826306ea165a1d6c0591ac2025c0358d8f07d20ac21b9c03707de48aa0eac159012e01ac6c7829f00b2358492d8055086a07546d08355016a0ae46c8807d06e63cc47b7867d0a462f9472e8d9683ab07546d0438582b2025c0358d8f053e01646b0925b00aa00843aa8753000e0c8c1928ebf075a361a0eac1d51b3201fc6d18159012e01ac6c7829f00b2358492d80550b7614941b98e5517e61d4c1bb86e324450dce21a81a1034a065c6c38d9f1b16127426e84d883ab368c0ac809700d6363c14f80591ac2496c0ea91910ea20fa46d082af0c461274154c1a51b3d07560358f0f012e0afc6d182bd02b2363c14f80591ac2496c010852303aa0fa41eb82af0266331c31490df24be3a3a0eac06b012e368c0ac8d8f053e01646b0925b0d2612347278d87093a36746cf81a51b420ff43114159812e01ac6c7829f00b2358492d82af00b2358404b806b1b1e00845ef8bdd02b204ac0968323093212746ce8d9f085210c42168d9b1b4636646d0835507523c3c1fe82b91b221acc77a867922962f940178d9721da3eb472e4159814601646b0809700d6363c92d81351b3a36841fe82b10d7636540ac87731b1501ae03582a90576368c04b83851b360adc6c8829b24b601646b08da107f60dcc1168d8d0ea20752035c2a90576368c04b83851b3616f421582b71b2201f414d80af24b601646b0802107d20dcc6c681d71b4201ac6cf825d0a460f5c11981331b0e068426d406b80b2358402a8021034a4954393802f0e3a01aa1b9c07d00aa00d413a81cb00c219e43408f7d0ce2098447f82a5059a0dcc2c18726870b0aa415b8d910576368c04b925b00b235846d085bb1fde36343c282a50aa615543738d990cfa41845f28d9683ab075c04b80591ac20aa414d80b3015e00846cc81d517ca365c02982eb874200b2154c2a91b3610d41aa80b48553025c15f8da106aa0bac05a42a5853a480204bcd93012e368208ec3ef0f720e74915857f0cf21c4420740a7a496362a04bc533012e0d5429286951b45025e0538da306aa01646b082a91b1e047481f80b51b22025c79e86cb1dea1b1433c82a500b2495c6b042a98552029c6d18355070a40aa1d6c13502550e1621282b306aa00844c283d91b360e140178e7704623c421c2c0591ac20acc1aa89851b360fec2dc925906c329fc91542a98a66029c6d1835500b2047481f80b51b22025c79e86cb1dea1b1433c80591ac22dd402c8d61054b3ee409a82a919d104761aa80591ac202cc4c28d9b0b721b3c0e88d911a1e07246c640a786aa1a5204fd2471b0d01ae01683a10752365c6cc83ed22fd0166912910900d6368c1aa80591b36036421a80b51b1a04746d085bb05360a946c58525039217ec7c286e70e8d01ae1aa80591b36036421a80b524b60afc1528d8b00420aec15c8d8f1b220e248848d8d049a1dd41cb80a706460c942c48d8680b304746d085bf054a362c01080591b0e027c37686d31b3a0fdc90e87491b3e1274099806b0259027e15287471b1501666ce809f054a362c0ca829f00b236842df925b07ee398c6cf926b0759027e1528d8b032a0a7c02c925b1b4201fc04f800f1b320ea421d8d9d07ee04fc90e87211ada3e1447e42eb9b2610ec6cc84411b3e110c6d181a524a60fec02a807f0546109443d425da45236741fc844100aa2f7c5ee8d9305d60f9c24e849b1b0e33a435886790cfa3bf41c283611b12020c12e80b4870b496415b82bb1b22368c0d0807d24e90bae1d08d97006e0ea46cc8d9d07f21ee42df8da084bb0e140108d931b2a097409a82eb19d1097611c8d8d0d0219c401083af1b0e0cac39a90a704b90ebe33c82391b1a1a043388efd015a2f7c5ee81a104ba0c8c1968327249e048212ec0b70156097411a8e37249a36446718fc11b150e169208035016e0182158c29f24b6008433e8f851f7216bc09a8b8919d10abe6c381a12011025e6b0925b1b260acc6c782b51b4614941588d911e7a1b2c36280c11b16025c91a82a980421b5c09640979b0e33a492d8d930566363c19282b51b4614941588d911e7a3bd433c86cb1cf249646cd809724d2046c246800500c60fa41fa8fa51b2d097602a8e370b5a36446c6807d054e00d475f41d5a2ae364434086710cf21c6402a8355016a40ac15d8d931b46496c2dd842f17e6488c1bd82a8813736841aa84011b2e35840108d8f1fee026c6cc81d51b46048c6c9825317ca19e477a825d1b1646dc6c886b306460c943468d8684bb) (ReplayFast.packedGroup 6 0xee4783421f8c1e18544e8861120b22d820f3c6130c221854307860d16b22cc44e88b611002079c111859d16ca087c840904500a608041ed802d21da04a4894421f8c1e257c5ae860f0c222d843098b31044a151c10f42258c1e18445b0861513a2177c85088eb05ca15dc3f18c7103d60b62111c60f16ce079c4af861513a2177c111822506922204258863723061dc2112c60f16ce15f4307861116c218544e8822f0c262cc4111822516ba17741eb8ac5095a0ee4286873f0e721c5c3b083ff2006016c7c642258c1e18445b0861513a208bc4008613166213cc1ed822521da084c12880470a3908963078613166218445b083d7158a18544e88eb3110212cc71042238c1e18445b086131662152410fc3d71589079e30a860f13a20c043088b610c1a45bc30a860f067e27420f0c36b04122a620e8c4b103a1077e043843d016900be0178db31b4e09d46d741d58c9a19541c841d1894e2cda0d8d0ad111105de6bb81771b7a051c6b34177828204ec6b141598cce0da462341218aee118a08fcf37195504762bc851e823741c425e40f38ae6300c148857d1d99029e2768c36813f18042f98332813715e41068f56812f10a40d2872680d71fc4666837706fa20da02ec369072901661d09132805f00bc6ff82791bcd00be13d82771bc900860648a8e80230d94754400d95a6340c56a8ae6800f16ac2d9843f0ad5001604b8d8f2452364c150806b000e02dc02c8d61001a00146718021023500160068059013e001c07080111b32362c0358d871ac203cc6c780050cf23bf477a809b0d261d44246852324721cea008c06b1b0e0164217842d002100166c580f31b1e01ac6c380591ac204f404f800701c200bc05b805d014e157c0028d971cba3e94291848d227a39e439d40f3a48201ac6c380591ac204f404f8d93000e02dc7db86810ce203cc7e08d9081e71a04338809f1b2600bc7228e691b45027e00680a300d6361c00380b700b2358406f80db1b36362c010813d023d00be0068323005e363c051806b1b0e001c05b80591ac233a4771402f8646028c0358d87000e02dc02c8d611fde36340108d9b19c6362c09e8fb71e2a19e43388efd024212346d0802f1b4614c40798d1102ee367a017c0070042366c06f8d9319c6362c2dd8746804301646b084290856367c6d1853104b900466d180f31b3d00360358d87000e02dc02c8d61034200346c980db1b1604f408f9251001b001c05b80591ac201540358d870342027c7988f851e1a1c9c33c800d015a029c6cb80211b1e0c943a980f50a460044785848d10210086006806b1b0e068402c8d6100aa001c05b809f0e4e19e40538d97023a00bc01a8d8d03ae001c054802105d50476006806b1b0e068402c8d6100aa001c05b809f0e4e19e40108ebf2496362c0ac8ce2814f01646b08037000e02dc02c8d6100420dcc02e8ce3014d027e0358007016e01646b0809f02370abc6c7409f800e003404f8d8b19c6037402c8d6100fa364400182bf016e38dc2918da10b7e0fec03086790d021c64338853105a6368c2ea859906ee1eea04fc0591ac2000c0358d87027a1a1a006c0971b1e027c08e8d97004201f46c881df00fe366400391591b1a0034191806b1b0e068405b80591ac233a408d415980b2358400380b724ce018208dc11b1dc23eda08ec09f001a000c191806b1b0e068400380b700b2358408e8d9301be036c6cd8d8b07de04f40f3805e823b027c03e8d91001a0c8c0358d87000e01646b0811d19c6362c1c488f6823b001c05b811d0d0219c46d085bf059e09cc34c411d80b20dcc6b0409f80d6361c0d08007016e01646b080550e4e19e435b811d013e0dcc6cb411d80d6361c0d0800700b235846cd8ce301be362c6c98389130d027e0358d87034201646b08007016e02a40108bdf17ba3654193832d013e363401a92671fc1027e0eb8768812f01ac6c381a1000e02dc02c8d611ea60894035c00700b2358404b80db1b1601ac0a48d9c80d704746c7809f1dea01ac19186b31b22025c6878fb51b1904768b3806b812e14cc010812b013e1cb4003809701b6362c06f8d9b00d6123405b80591ac212746ce816d1b3e06647ec824300ca36341bc8377153d027e33c8007012e036c6c580df1b3602dc02c8d611b3a0fe492140979b3a01646b0809707fa368204bc06b093a367c02c8d611b26025c6c782b10d761c8404f92731b35027e035849d1b3e36746c980591ac2001c05b80dd1b1605240cc8772812f008404b91670255025e6c9806b000e02ac02c8d6117be2f740938499093e12746ce81e11b3e08d466a85231b46368421882a3249216ec38c86590b3101ae0108133025a48cc09a8323000e02dc05680591ac22f7c5ee806b1b36338c06f8d8b02da364c195832f0652363c84e829f032e148c7c1406b9b3a0084099812d24660c8c00380b7015a01646b08bdf17ba0fe40358d9301b6362c0b6823d065e0ca46c7909d0556065c29181b080d701642238021025a001c15f923501c1001e0e8800708820aa2003c1d1000e06846c34007813e07546cd8159012e01ac6c7829f00b235840108133025a0c8c09a82630cf23bd4359821f044636440038523010a464440880b51b32365c15c811d1b45098e04f81d51b3601646b0809724b60dcc7dc8d9707d23ef204fc1d10342))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2435988408827134425d8c630826105c81148418a922c244208a5f02122132420cb5b11260dd44204b5b8a922c2431681090aaa0dd45064109869206dc117862906aa0f4403a816d021243b47d547cf88ea184430586350ede2d6c71f864317e63c645c29077097503f60bc80fc8b4f08bc3148369036a0d1403a863d04a20b842d385ff0bf217ac27f87cf009604240c845a7868a01d431e82db045e169c67d43378602004467980eb066d33ee314853507aa16c25b5c7172219169e314822f0c7a14d416d85a706aa094c17680b4958f2b1c2a48b6a99e742d48a24ced8a862ac229fc4751f51070e0e1853e8f831f042e04ce986ae0562672c35719551d7e177875f0ba9338e2ce8c6697d307045f44881899e220266dc40b17a933561778cb2998f10642b24b8f89622e3a65cc25b099532ce33381bd00b929fe1a68a7e9957199c75d4c4794122ad41be89aa932b1604623455595b2155457447d58b4e16a405a449b8faa26543ea849b13e9245e2d3843b17c51f5648b83710faa26ba64fc3570cdd325616a8cec98f302ac15d8077049d12de25b8c6298eb1e0c8d34c71826605a2636c2ed18290bae305836d05d5317e30583010999313e0f5832e988f19cc8e785c2984b26bc81c88d6980736fc06882f495af42ec56b4c01953e458c0164bf383fe42d42808ac497d30d5c10e4be18ae6195a5efc10f21e92f76331902697b708c48634bbb81be40aa5d9c0eb02592e8687f812c973f199c74d4b9b869e0d9433381c107252e6633283ca972b199c1b48f42971f04047584b8989861d5a2cdc46d0b352dd62b9856696cf15fc8444b65836e05aa5b0d14d1b9d2d762b2856b0572469207dc0fb0f01238e25288e296b300a44bf883d15312cde7f182908107020c05a4b318c961382573c43b237e1a4a25ac403008e23e221ec4b5087a443a3c2c6130f0923c6213844911e2022256ac07d00f201fc6d646198aee1f8a0e8c619224906c60e881b095a719342744ac58c86181454fc47b08f200b24f7d1e113dd23de27a88f70c4d06fe3088c0081c306fc0704a8f9c7a2de236dc32509920a8436d86e6950f15cc28182670acd11de0a08476950338dc2b34a7f86d63b1207ec47b01f9165606583ed0b2903d60d083251f7e03d252dc0851f99123e24786e8949f2abc1dc8b1493e7295473749c3808647320c4c1030311266e20b899a9067270c41984a51051270e25384b1138521ee215887a939b2e645d08537171d23ee47d89030a6e23ca4cdc4d1097d266606f8466930f193486746a58d5e1a924bfc33f19291ad61a686b492bf17dc3008534928707ac499494184ce140c4f9492780ea39222efc5df1e5d245e3ea8a1291ff193c8c448fd94b6151c54048f78b522f8a412c0af104923ae0068e20919701ec21684c6841707f4105802c87c314c41f084570b6522d61bb8375120d222648b8926910311cc2504857834249a2408c94112852006300830921151fc6120833a854f0aac1538dea8fbb38dc11a82bb229d1ee646589a083cb18042fb85fd0c0607947f191b10a691e1630a860f138903d615580f48eeb0da482d435986ce0d623b9c0c31f7105d621581748e07009c381476986d23fca05ec19d01791d861fd9230875f17ac1d747578cce481a372c5310dc91d561a992208e9319048cc4747817246822f4c2e90bd11d0e01891b28e77055c8c9443f887e454210cc62d04311cd62b88a4e8e5b190c7b6808c8e4f18ac7ce471b86da43da38bc30922011c1e2158f008e0b168c75147038036441a0c0c64f030101960a480648deb182c88545dd8c863c0a10cc60f0431128e2ee84a28a0b15e428246ed8aca15ac2218fca8dd3066c8d546e382c21f9236dcf0d1f0a48b45ed46d986de444a2f9c2b90ac6301a1d7c5f30c0217e41d743c587420f12179c66505e615d48ec46d79022102236ac36f18e9127e1b4849e8d9f08c40f446cb8cbe18ea362ccf30c651ade07f90a88d670d0c0ac411786b618fa08ac117022a3bb22afc0c70abd1ac62bc836705c24072357c6af172a162c5cd46af8b02161c5c846a597322e842bf8b9e8d2f449c20b80b48d1b007c4cd466f86ce40f232ec4b110f9189e2b585650c470ae42d945e18cce315a2eec4ad0962129442b45d9a3b6176a2d7c0db0389167e0858c5e8b370bfc3b545998ce61bd22c9c1f10e721bc42f0850e8b1b357c7524589813e14d22c1c2df0cca01722afc6e90e8d156e258885a8aab15142a18aea8a7f0bb41cc453b832a06b2299c60106120c1c7698f448a5b14e43088f6289b73b9c0948cfa878f014480a83c6899b0eac1ef44cb8b02429224fc3451a91126e1b8837d14c1106e219841a881b10b4206442f831a01240c54411844e3aca1ffc25b20d10f8e078900e87b30d2411590e6875f0eac1f143ad8cc60baa1c2c98313310d0621f874a801b003429f83410a8e15045bf43418a7e2e2c283853f0a750cbe1a990e4865b30cc28e43278aee082c80642eb8c8231e216cd137208e30cc7699074856319942bb82e90bb50abe2d0859e85530dac879831e84c713cc843425d86ca45140278ea8844b0c041a08c4e843f0dbc0c541e783ce184c30886150c1e2cc44e88b61043e2204111c127045e0d24198421f8962183c3088b610c262cc41eb860f043e2d742ee8ac50a8e) (ReplayFast.packedGroup 6 0x114262c5391615117674b90e8836701d41a483551c920f4c0d9445580363bfa033c45709c2134c03341c183823172211c10906860da481e4379836a0e62194c54117050b7e2178eff234d079e33281d50ba5074e33285a30b4a0b7c3ba80b4829b424c3a6840882530d5422a914280df195471640678cc60d545fd80b520261752022c62902120d54117806f07b6019c1a182ef049a18f402290fc80cf079c8b980670e8a01bc0848629045e1fec1ed83dd083a2f540f3917300ce131449c4067821201bc0f381290c5208bc3fd83db07ba10745ea8067095a2aa2094c06703ce01bc111885880cf042403781e7045e0f6c31487fb00ce04a41ee841d17aa23f2094c1e7106d019e03381290c5208bc037810912be05341ee885f09fe198c3fd8355182213842e9845d0aee02d413782bc82530424033806f07b615f42d185a5025219dc261866306aa139a094c70517aa2c1a033c06f03ce18a4117806712be1c34094814d893a0cea094c10906aa01bc11783dd10be17fc1118c110c52128409484fd0cde044c71483291d4a1de435481d3029a0fd4555432986ea282c2a3888283a7069c1c48ddf0cb23852033c10900de08bc1ed83550afa168c2d2870d0cee3a941bd83790ee240bc378806723a602d46088499016e130c2d183db0c521fec291852b0652108c6698d3903a601fc7c0432988e614ac328864b0bb6408c25d4067821201bc2be867709860f6c1aa860321da019c1948ee68e1b079c42e466f80a641e2033c5a50b460d5405a8c1100ce18f20f3c3d700df0424037866f03ce45cc3868929125d1c360f3866f22e621cc1ba86499236151c49044c58a8e256a0f3c66f021201bc0f38a59021201bc33781e7107e13141178649099b130c33b857d08821332324c6290c9214d42ff8693097623f2324c1090cc60d542d185a509cf2fe461841e78cde18b40f38811094511562d280b483cf19bc08484c50cc618a411786490b46115429a85d50bfe1a4c22082bf0976139c0d381e70e19192608484c50cde1f3c266857d06aa169461481090cc6222c3248676899b08bc3148eb712be14d42f584cc9117214c58e8547109a2afa3e7c7cf0211207e25284b1103d186617286188cbb129432e466f821213141aa85a788ae2ebc1ea833798523172037c22f0c520d541a182ef0cde46bc31e8045066e01bc2d392192192086a19bc045068608bc31483d100ea0cdc2d3821a90e725142a3896e90bb2dbc2a38ad090a7224c2a3886090930dd4513483f94c2151c54a44c5845e18a40848811098a0d0c177866f235e18f402285a722e6086a2d3c027060e4432262c5a7098a20de544854714b9169e2d38837067e217241bc4c5045e18a43a2830106651d1649d854712c1169e40887450c1e169c4418b8f146d1d1641f8b6e898b21cc2628745067e24b2262c873098a204485688530c1e3a943b8883713f22e3c424483788da213449e883690a7214c4268a7c90e713144088745067e169c42ec96706ea247a41fd0ad1116213459c4811821201be1a4822f0c520d547d5895f0886169405a8c1100de18f23e7c349045e18a41aa8fab12be110c2d281b3182238322d3d0ad0b4e21cc59c860f12c9169e309884d0b4e20fa3a2c1090e8a08bc31490db20d91d161a4807523ba18f417883550e4f0f5405a44c5a2e613144b0810120522ccc8a48a36898b220c29181090b6e0fa42a586e10d061d1477a835500ea0d241e883e9045e18a4291832321c63eac6b789e321d9042631684c502121f3c00688110a8614e41aa8abd112a2e5c258860f12ca434c9098301067e0db44bf8bb716b2348c41e872717aa2d7a408c4c50f9e14e42a18b708f9f18b408484c50a8e088c2a183d70aaa2174307862d096225948b98810821318b40848e868b4f11b42528f71127a1dc2084c5a7098a150c2a387cf1576042443c84b10a8621e48b9895921ae2596080885b8c6a3d4475787710a16178c7bf47cf90b61f3c26291730a86254a3e7c4c5094a1f3a49ec6f105f624cc284876a909b11b408086131ee21dc41bf884c8f9f3dc43b8837f0de21dbc309854308da1f3c4268101108521364268f5090b7169c08484c50a8e33b23e7c9330a1234aa2d3c4c50a72150c5b884c50a86151c56685a722e613142a187ce909b142c24547cf92ca2cd451d88870c262e3a2d3c4c50a86169c3e7862d151e3a943b78e99069208bc19881130c3628a22d3c629045e0d2451e835507a201d412890b50b4d1f3e262854316f513162628b090c5a24f4006884d16fe0d545c68abd111e12c4308862b10b625ac180836d12fe0cfc0838a99021e1f3c862493d909a13148b9896b0446223c5c6860f10b72e3c520484d96121acc42d853d151a14f44268b8290b718b458484c50a922d94679855510b6183c8b9893d171e2832679c3d709892d960938223001a0d2403a8b64970b0d241aa8a3d075600b2119c2330b1208725adc96f11262e3c5224a5f8bfe14d22c4c629056a162251ec3091fe913162628b09163214f45c186b30a7a2a34426c375147913162628b1890830d140ac44c5961221043598a6922e608bc3148b1d09620dd4752877b0e1e1de4354876f1d321dc41bf860f0a921f344908a270202460c2368e951ea2122c17b837906f600fc19d81130926052c2628fe09083)) (q (ReplayFast.packedGroup 6 0x145e02e84d70a2e45d42f14517808a311c2a485168c5f0dc454a405d80ba21cc41f862f095a2b645728e6711ad20fe4398b1d008a151c612455b89ae12b42ad44d7808a151c623405d808a311c26b8547095a01742f1c0450f71017602285470a92183c02e833792d6277419b888e80bb19941778355196601740e985d50ebe10cc26a8afa8b63040480d44d7808a311c2a380450b1a1ee41ab84d68b1b15242a38533808a145e4ee837d1481135e1aa918705de23fc03784cda3ae087219bc2f91cd90bae553833a826f1d9c0c8411389e60e8482a40fd8a2e2c3a034c16f23a1011602285e301fa044c29e806912ea04dc4988375124504de089853d01fa01a4359896280d3044c07e8549008a01a426b8936822701142f180fd066e254a07ec069008a03f40898fc703d604dc10c858c826f01142d8811381fa044c29e8069026e08645c78a1a826f03f409a81130a920c2c0348337008a1824316862909e608bc82c84d70e5a328461d84a308862e8400f83a1202a01dc28c9017026e118c32681c509c2133455a40fd82260bac41f80450ae2411c29e83550a660b64400886901fa2bfa41fc0450b633f1c109857109ea1cd4320860906aa18a411783a1107e43b450280f706750bae089853d05d62c94089853d05d60cdc2d580690b6212944348b1f0692160471145b18a7a2bc2299c53d0a922aba07ec125020603f2175c069008a0bac26bc629045e1cb41aa8dc71f5614ca175c04520b2110c19b8ca106aa02d415a854915560bac42a411380d20cdc02290d702263f1c0f584d70b1b04042588f5089af0114089857100d20cdc1aa84d70b1a12942568abb10f2210c16c458d89ae044c19b85b10a822cb40228571066e0d542c682d910da210e03a81b709cd16360228fc703d60cdc2c68a108b63135c0898843008a3f1c0f5857100d20cdc86b830b06aa22541a48f5101fe06dc2d88167024a0b622d8c3370b622b72421c0450e6a3f1c1098571208e13d432083370c120d54314822f074243b45628b8510fd044e0898069066e435c119cb8f143d044e119806909ae0cdc86b8843169a22845cb84a508da0d242a08ae900ea3dc43b78e99036e1254089816a90870cdc421885d894a2bd2427c65505b1210e42183370b5621b45938349225d210e19b8b20904b199c72647fb953e12ea119c069066e011430483550c5213cc11790590e5a328422180b5056a08cc17588a11742405c4218375109d0bae82c8629045e110c279835506923eac51e824d066218f46e3885f02ae0e8428c846315a508ce0229059056a01a419b8e3d110e08bc1a483310c7a055c1198e0d151501a602282eb0ff601a446e89490bc70cfc1809226883b084454c422385c22e52034c069096201a4412853d0ff60114175833704462c94080860f1d4a417c7a887710bc607ac1bf848b0766148428e864d0bfe13dc20e8afe80d3011419b8223104a14f40348868904b01a419b8825096221b2412c337008a088c03487fb10ba184444581eb104a04047a84825914220941ba884291171fec02282eb00d20cdc111885d10da12c444548dda03e2f52445c6110c6a1dc41bf81011d5e178c24583b30a42147432685ff09ee21d620e8b0290bb2e5c44a81010c1e12c47588a48904b1acc42747fb866e011411184d70a2f14f458544d7866e2c3a175c62b0c120d5432084f50ae23f1c39a8705238e411c42f9159074a2d72034c127069218ac022860906aa01a4109820105d62af403a906302d60f8c25083d3079e43b441284d70bba2fac28b840885d70114034821103d6049c19b82230c56217444082eb158616c62a08971172e2924256858c85d714f42a48ac0836715045584069869201a403a8251045606ca034c1270692011419b82230c5618241aa85b10c8e2174175851d0ff601a443a8bac90bb011419b822310ba14f42a48ac890bb21745664875874243b242ec54116e116c609380450a360cdc17582238c120d54279822f20b20f5c1ed872d07ba43a4111883f10be15c442e85b090bf084c100802c90bb0ad4841866f18f120fe1aa88379eae411c109802c9023130c8cf441d97aa409420e453389e6182429940f181e2424a3fdc1b71c911f3e05580b308c914ce3148ba123a50cde02285750a660cdc3f182f108ae2f741aa86631cfe1f3c157870d8cc61c3456547cf85e21c9a3bac36d18c11c3622284e08a670cdc022857506aa0b6401485331fce1c323a2c07506920952299c7450a6601143ba8fc7232243e23bac045066e0d542ba875d85b200a43864745808a0cdc2ba835505b200a4382870d8e062bea382c6090c8213d48744559894a2bb2299c337008a15d41aa82d90036411c29986090c5213cc5628afa89fb12941ba8a2489cf040c8784423894a29d219bc2c500890bae27b89f282130bbc5cc40458212139c02284fd08463a9c19b821908ba2c7408484e71d4e186427381090cc6011438282eb1d4a1dc43a78b1511ba2c5c2c584f10ab2096c50c470590ce25345c78a1888bb129443a4423808a14e42118b2506ea286a211c0450a72108c53543379d4e115c30c866306aa31748c084e1099e134c2ec83370c8e19542b7822b08ba1e0c382814d067e1d72382d08d1ad61e0227ec4fd0e0a15045564705808a2c5427ec547008a14e455744e79612) (ReplayFast.packedGroup 6 0x3cfc3b8847f0ed6142458c40a7814e0174022806706320d544a9816d01fe21747ae416d80ea06dc7f2816d1936427c32a864f05b213a400d8d34863301740538045021606dc1b6818b19363b42082c211101a0d4c18e8319020a213a119cb8d0a722e5a053c853014e08cc033805d0c5a0f5c74340a78466019c02285050bc21ad4418889b111e21e405388208d6b178403382330d6a1414022891313ba21344e046b58bc2019c35a45e186aa019c119857b0bc2019c02289bc8bc3019c3168a6f06e23a122bdc36d069a06f45ca883f05c20bb4014801f0af63bfc2f08ea1031908ce0338233161d214e0338b0e88d705e488f423380ce11ac02290d500ce21b403380450d6a08cc48946b58aaa254a235c35500ba203484786b50c9a08441b6831f020e0cb41de83b301fe214c23584b100ce21b2235c067008a435431a877106fe122c235887490a7011403390d50a0a18d43b8837f0e3520363008303060a3b4c84a428d851a324238dc48b08da2bd2346cb3d0a722d12324c34d06ca182c10482e118fe079414845f589e60d541a985a3212a45b41de90f28b4b199c40645a38426098a282c4a5096221e227ec4a51685131602289dd0a72279222dc4a512ad0d9e1b382e119c90c9e2528b3c8353184c30a89c082d705b4075816a8253142c8c7406780ce06a4158845b025215dc02e804505ca18641938d4d0baa1ad42d282570afa41bc31a87710e9e1a3427e898b0a7242945c9445b80ce017422d84530b46406222dc067035204a41b7857700ba0d541728209175e49c444141a98252019c1b7805d0aee0b941048405110504a6033836f00ba01143168327035204a422d8073215e224c45b41a985ca15dc04d820d1fd214142fa8e370562101c127412980ce0c9c02e861905ca0dbc2bb80450c5a04a415881a90bea07ac2d2868d098a25d429c896e8b4b479c8bb8c3e8353019c17281290baa0d545d786488253019c02e8619008a114c2d29143193e04a48f3906f035218d42f4877103d61bc442989330e3504a62d2805d08a604a403345a580ce017430c80450b4a2c2c4da853911332a241bb8b6e898b011426288990df21dec31a86150c22276244cc933206226222fad1c31c6e0a422d2c05d07ae0174033861908a60d5405a84d90b4a08b42fa8afa864f0dbc048832691271024445c3d10791220e59b824e8ebb1b242a5471b92c214e44b146b586aa1c6a033c6b50aea019c02e875d0e1b115c3868bdc8e37084438d475d8d6a15d402e83550eb91ad603388830d6a335427e8045134214e454d83711495220e441805d08ae222c033868c9117198c74d488380ce220c1be8852910701144da4853961614e451b46b580ce2c2c29c8b088d1b01143dc8539115d16b625888928b4f12c444c44fd808a278429c89e683cf12c444141d385de095412985ad0576079a033c05d06aa019c2ba83d5206e074a211c5750c123d6a033c05d06aa169c02e80670d1a2c4c1eb84fd08451a36316868c80cf01140e980670d6a214c443c9bf14e60dc45114853808a074c03386b500d701ac1bb87ed86ea2602035c337132d019e02e81d308ae2ebc0338ea710e601ac022878516b601143e48ccd109a2552035c05d03a6115c5d7887306aa01ac331857d0b4619dc2618c3080d701740228457175e019c753806b0f721fb4532837713060dd442689068fdb115c2ea8baf0cc60d543f684d118211fb61aa83d51861019e331835518ba019c2d18c2883a72c4c02281d30fd920fe42d820f03fe214a3f6c87f0fda26720e9c05d06aa074c1eb883e8beb407c2fa487f86ee0cda439c1bd18b9216e1b68bb70642043c879485597be0c7a429c36d17be43cc18d484387a22f7a41fc2ef06aa175475583d11ca208b41278dcb05791a3685983d7036117d625d85f514bd160e05681b90b050cde1be89f680bb017419b868d155e14f4558468d80ba0cdc2a4854116410cde3468336904726e4535837114351a3616285410a8e017458a46498b4602d22f1c9dd14820dc454840699d6218d407f877103161bf4034458d84220cba2adc92506fa25ea299c34d02b1145e32a81b721a2261a26bc44718a1017602e8337808a311a02ec05d0a9201144de8b2d06fa287a02ec2c500ba011462385490a8e16345c6405d808a01742568c46814f11b4053405d89ae178c8ba805c821b1a3403b405d808a017426b87b880bb135c02e90b3104601143c28b5b0c6a1dc4378901b121e0df4324405d866e01741b7810d0a66082426b8ad90a922e342bb85168a67011462384d70a9214cc086833700ba0dbc2bb82090a2f0b946a682991e4e3f8c127408381ba020a086c05d06de0cdc1aa820906a60c8418c810d07b643ca19bc517066e21cc429855b008a15544f0455b808a151c4d785558c2a0be473943378a2e156c307851700ba011426b8555188e152419b4555907e15541bb8a68907f0114307890f10562e3c4c4455586aa074c8a1451780ba18b41aa851710e6210c5be84ad0aaa15dc172883e90872c74022854715ca26bc276861510b611fc61b483f8cc6174c2ed85a30b4a2fe228bc4d70c5e0ddc02e84d70a2e29a2317c045136d145e1b7835705c2145c6558ac68a2f0d548a182b105d219942d290fb07290176022805d0a2e135c56c8549171a278452291750c5d))) (q (q (ReplayFast.packedGroup 6 0x19c08a820906d609cc305830b0a46017431681e50626396c154814b03d90aa61898209047a3b1c04883d1055103ee614818a80cf00bc0f0809b184204bc1d981150c5a1e140338d4d0c323f8c0d880fa80cf00bc04d811504120dac033831f00a2222a033c1e10f0a18b404d8c21025e0ecc1b5860b03ca0c4c72d80670dca052c07d41f78e4a26543bb41ed9bfa37a471581c9055600fc0fb8f9b0bf50456017809b03c2045207dc05d1ba237f419287b9209607b2033c6010bee14d411e910301223b1a017c0fb0b1a03ec2799095005e319475a8e8300a2440a017c0fb04223d5c32a841d0c5a13cc84a805d005e41ec1378067094637a470488ad04ea09e470990671b75019e7ab8655074241ec1378e9300ba44cc1e1804d21c2237442c8de91c1236ec13c88ac805f03ec10890811eae195420e805d00ce021404080a9015e0bd401788ac80cf13cc84a83bd04223d5c32a880d063e019c5ef42ffa25a1fba07dd17301f645d40d4c06b110d0676316814b90a219741bb8832822b311c02e8115137e183c3dc91bb1375045643f888681f703ec76e811481f704540a58b9b01f62c3a0a5c11501f601740a581a9033a18c43b8873900ba178c19781eb1ab627a452683711539067619381a900ba12942418cff1691052e1c58115a2e603ec0ce814b1d0615ec08a414ba1aa14142f1814b0e6226920a5c05d065a052c318876f066e0bfc1bb8a02866f13b467f847d0bc90cb6552837114a5067619b80fb21aa01742f183d7188e46ec4f48b9d02970df4526411593ae2dec1be8a3a81f745cc07d41058c8635442398fa881f70454623819d01f604141b28353021641ca082c785092503ee0ce8115020a311c07d853300ba0cb41cb814b00ba0cb41cb847e81f70cb429980fa865b12a4259887d10760df44144105833a045462384ab00ba1e1431887710e720edc1968387020a275477b89d2820b0174082837d14710416082916a876f01743c286310ee21ce45b78ef716ed0cb602e839708fe052a0cec115188e06741db8b9b095a142419643979dae1dc43a7860f0b02430c3dc88ad214a0b2472382c704b60e5a284c60f09271ee46278512865b2e6c02e89a1065a124c4f643b7833a045462384ad0a660eda249c9931176096c4e88cdb1fe10ede02e80fb1dae1dc439c83b70f723bdc0a543b780ba03ec76b87710f720edc23fc37d1f2d03ee02e89a1065a27b441a83b901f50cb602e86150c621dc41db832d15410ede39c8ef6833b06741c5c36d1906042c19783051cb60f6c85a419d833a0cde1a68e8307b620fa0cec36d022a18b45678c470c1619a40ce833686c7083c0288320866f01744e386150c621dc439c88991dee2d4a08ad17302290c6627481b0822b04541a68e8303e70f4441f4115822a01d4085835319060c141eb8c70822b0fa41eb8319115a017408a81ed93da052e4d1898c822b1e1431688330c621dc43a78115135225f465c899e822b1e14318877b0e1e1de435487770ce61dc436e82c718de38e484490c30856161441a89930f7a27844e2827d20960e2c74a81f303da12241db81971e6a04540a5431986320cb47d08a00865b0ddc52843198f0a017418c86310ee20cb43dc810514fa13b42cd8a06865b0174318876f1d320dc41bb8a2b108a046430d43198c5a17820cec643213505b64738b5304b628b2082c6150c621ddc33987710e9e391c2768581218646e41be87c081f73bc43848777096218da033c22900ce07a2053c1bd174a03b48d340698c8e181486e80fa80cf09b47ef405d808a029c29e8067137201740ce8319020a0f5c02285f5036e019c1aa809b02da040c16c86550f0a26c44dd890b1162260425280688633029c29e8067008a26e418c804500ba0cb403383d71216209c4d881012292260218cc05d00ce011418c432d808a019c053853d13720d54022805d00ce041418c84f3042220341eb90951eae0ecc32a831f01fe1e1431a877106fe122c23689b0863318b41eb8832833b011403389b4820b019c05385430c5d019e08280a70a86019c5844173833a05ca033c105014e019c67485430631019e03380a70a86041443380a7020a150c2aa894c80cf019c08280a70a862c22033c0a7020a150c1aa80670af60c6653483771639041602e832d063204141eb8558820b041402e832d0632252c04d85a30c2a18d47ae8f3f0ee203fc0f586fd1eae19543c0816f161a236c8e88a16865b019c07e831980ba041418c83d7014e01141aa832d036e33a40b680ff02060b6432684e509860cdc252847e866f18547ae863512a21dbc71f905d12a90cb6196805d06320f5c053855510c621ac25288710b020ddc33b8b89066d0cb602e810506320f5c2d1809b0c2a0d544a8881f0c6a1dc43b786fd1d322524453881d128e0464236849309862d1c16c81110caa1e0448e816f05fe0d8a18cc31919d20cb446e8fc314c90cb6053853d020a01744a7804506aa05b407f8f5d094a2bc218cc105014e14f44a7855510d1041602e821106aa20341b6831f020e423c19680ff1d6a0414316831907ae14242f0c85106ee1972284c6150c6a1dc41bf83b3091611b423fca63063b0ddc57c4319814e14f40228822814f214c0228067137a029c033901f17aa2c0a053c067008a4354053831912a6217417c8635209a) (ReplayFast.packedGroup 6 0x13a20b3c50302cd0c86521825b11e5059e3228167010a155a18dc3ab1cee427218ac40509d10c168558b188607299450a82bd86ea2c1a146c0110351092e05580ad0b65059e2d586450ac215740578166846b0ad417a42338f920e141be898313f108265708aeb0a722b620dcc3b9163504ce09989cc829714dc44f4133846614f42a18b828237052c5aa4011802200241a681b50b3d0456134855880230d340ac8010804b10ec2b6401186ca0d3481e834d02360044012811500120d9418d85f71a760c1409982091d06083c879821103fe0f44146821d03aa06e4125826f0b5608d405982bd04761f3c36b4235836208d45b089b48497092c20c8eff21c10a3611b824502ee06c45b0882d1c4100961b2834d02360c6c0998e83041e00920e8ce8103a109760228b1082cf14042ab8e770b65046e12e81331d0607fc0b3820f069a2bec54f811b02fa0872125c501049509760998e8303fe2f7c1e78008849715942b582b9095505c60f38f99110905b620b84d482cf3a0c099883d00120bb416d83cd0169052e5a88537169d04de8378634826745d40b3860b069a0d941908ec10bfa17dc3008303228a3a0c09b89c3001201cc099824d03aa0a447f184151c6d04ce0b3860b069a0d941908ec10bfa17dc3008303228a3a0c09b89c30012180c099824d02960f4411a80b3043a13640be84bc82970d340b3824d0d32002476085f71a7604cc8a2813700da0c0c182816d046a052c15d81d50aad05b61a6860b06ca0c8476085fd0bee18041818e8313860f44004416780120d3476081370c160d9419085fd0bee18041818e8313860f4469d8167026606c4710805d065d052e0a581b102da38220b3c009069a3b0409b860b06ca0c842fe85f70c020c0c8a28e8313860f4416d82e104d208fc0368d3b101a180c2a985590c9a009408a81b123220e4c5b0816702fa13020b3c1b119861f846fe8e091ba205c46eb414b80ba2d5a09bc34d04aa00241a6914505b63a0c42d83d1095104ce1a6836500120c847608e83021e0cb2085d06f0c6500961968009869a00241b28025036a042c3aa8136804b3a0c41f801f00120d940b3834e80130d340ac814b1dba00941a38008804b0d340a58011020e04cc315825d0496008c012852d1e49092e0a5834d060204cc315860b0496004441f90c908ea3c640be84c115f5092e0a591650296097412580a90162119c19e8aaa8497052c18081330c560d3430583ab107d052e1a6815902660d340a585fd212e34fc004414b9d060d34146814b00560d940998315036a117c1ed836304223ad4632824b11ca05f43ee8441203e0e3a1b1c133069a0a347418365036a117c0dc82db1d6a02d422088e4862b0d3410e8e83069a0a340a5834d02660f6c16d821109510a361a68365051a0c541a8c66507210cf63bf8350862b0a341a6915f069a04cc69f8acf06790a361778e83051a0d941a6831b021e041c84b81330c1620fc29f8d3f159e23aa146ce8309ae0c542fb834d06ca083c69d8363036a0a340c844d785de0d345db85f706ca3a0c8728d3b06c7311c56784d706c614a2299c8f30a8a240a296c30122dd12a67608251060608d21b1c3632205117e336913102550026567800887e710dc231435186a214a41fe83f107ee35ea19ec45f07820cf21ccc56f0bb50d46294835107e60fac6c143519afe0fe4713433d8a52311a0b3d2190a5904ce1a8834d067a0d9400883210636091418284a90732446409981671e4d12a60da921886a30d3419e810b021e05741a7c07705da087219ec351067a0d941a6836311f10cf61a78667156e0cf21a7c533069e128c19ec4a908be14a45598c47008a0cf471045298a5216141f683ef1b0916166c083f51c6112a616283c10cca0d3c1a8834d09460024254858505de45c468885d48b0b0f9421a862918bd12a6332834f06a20d34251800918ae0d943058159188e12a43328a3f086a17243af8398869f06d41a744ab9a1607542b544938956124a2bdcdf5028237322b4c57315c510560ea87d5045a2f8c20a80b48ab3001c2b345578ace15a404386448a5b057419045299c5638941fd8d7c869f0d3c1b283928a2702ec77545099bc636a413c8dea89df0a0c83244d7886a2662255cadf095512ce21b84e4895312a425983fb07da35ca259cd7907de38620e1c66703850d461a8869c89573ff457440dd81ba1192197c6a5065d12a670e8d7507ea385a249cadb15c911fe3158127110111ce5e58f55217a138a217c4a514ed0ede614842e876b18443078b72872f155c40886168717184c29442978b020e2c82e42958aee0214040829705290e2e26184d70b810dae2528b4086b3040473a435383d614b2197c5ab1c450cb61e790f2863f3aac2ed43138c161dd20f6c0b903d90aae1598588833b03240ce42a989fe2f6a147c66106b100a60148702840f015465f41f3854621ea0f6c03d150500860cc8020818f031c6ee4187819e061a0f2c35523c506760cc81ae8297081c42d412f876a13bc2864115a30a04bc1828c5480cf1294258883a805f00bc3aa802f04120dac30580670c920d3453f8e8905c219340f28ec7030a0e62033c02f00ce045463f860305fe07ca033c11507ae019c08a814b005e08241b5831f03c209cc185852300ba06740f6828f0452210a0a5c02f03c2)) (q (ReplayFast.packedGroup 6 0xdbc18a811d1f8e00441df81e915724714619802900d216ac0e88e3514ca2c1c1ba902c83d30744036816e81e33f1c034831503a218dc3bb867301e2089c28e81e9057a2992113c31b143d07a62ff86370ede38fc3bb86730ee21d3c1cb8a1f165a0dd453740f183a20c547e386370ee21d3c08e83bf044e00a407886550a36061e2ff82ff186503c67e3831500d2074431b87710e9e00440b783b5044e190c10c811d06da0d1455c80f10c9a14540c381e8844f23645818aff16020ffc50a41e9877e0ef487685071bd236ec0f4826f1da63824014827911b107a66f481c7044e3e540f4826d1c250d160e8801100d23f1c18a811d076a08641b680f1077e0ef42d58e350a3610742ff84f909be44147198659160d03c631b87770ce61dc43a785ab068a0c6c19080f10b0e0dd43628de1018e0ffc536436d823a0efc1de81d102de01a47e38315076a18246a290ed075e30cc1dc81b70766193428b84e501fe130c1b643b9823a0efc6a28fc700d20ed41d7837f9866146a1b6c37f06d90ebe0db8029020611cc0c8438b817e23c208ec38b077210541d7811c882b0ee4866438b80d20c540e883b9043218cc3bb86730e163f1c20a8321063603c41ba858714c629b41c58a56882b2cb4593904116410ee67e38069076b2374181439786420c6c078839706ea29b218acfc70aea1c34162416b896613a2082c4a5145103c650d837514d501b61a48e2080d305bc00883b900da13cc84182631eae47143268647077a18a427983690c12127c55c8a0521da03c4034908d0f063b4c0828ba104620cea036cfc702de0d0c03684210d6101b67e3816f0686056400883b902d601b415f8369207a074418a846680db0d0c1b4825503aa01b428d8ab905b22ea401480eb1d961e0218ac3b5110a479418a86c4868b2cb450f8345171e21b21a2c951129e22a42788ffb1aad0bae76582ea82d70ee47e3816f03a221041a281b5216601d44938745057e119c3ed816b093e193416c43158b0e15fc18a43b988d2105416283f302de18b45678ab707720d1411f90e687e72e7c1f98756814f1e0c22a80a688d30b147e38415057e05bc0e886b308cd0b7e0de836905bd119e5878b0d21862c4a1f9c0df07e5117e18386ce88433f8c04f91c4883b182428d85f90cad105620e81d5082a10761a1816e882b095462180470a41029e0de80a718e9055e1a2821d02ae405a1dccacf156e06d41a28e4885af12c4252886282df05bc4da816f1f8e06a41b48667037a0b5c0e889bd137e45744dd428da0f641aa0b7c16f03c32c4c1be8a1682df0b5c0b7861503a206a45cf84471606451c15f8cb282df05bc16b81d11f8e06a41b48667037a1d5c2678ce9095e0a34282416f8c1205bc2bc81e11f8e06a4210808d1cf907860b7836f0af218240f081a882df3f1c0d481bd0cce0b5c0e8816f07722c0a1e6c37d160d0ee61b48b0722ba2c020b7c1d100220b5c30a86311f8e06a41b48667037a1dc40b783b91ab21bc474f80ff174a32cc15f80d11f8a111c63184d1182905be2ad86fd0de23a7c07f818b02de287c1be8c09173a096c48243b992a245744aa42d787720da40d4416d8ed20dbc0b6869705ae099414843b98aea182463085f9222d0ec6023840707850eb62238eb886ff18dc3b8837f0cea1c6c236900515e10db633a8b0708da177457c408f811e024419fc7d5041d0cbe32b8191036e19a2190c8e114e62c945b38b28863727dc460902d21110c56258889c851b457432e42258cc646f20ffc4ad096221820f0c667237907467e3805c823f453c625826901661d2a087c73500b900460089173051900be395849480230a341a58011005e043c58888dd1609043e0178b110c1600bc008833f051a0784180836d083a3b744bf80ff153207ac0ff8dcb021e047c331845718ba13840a8817104760cc20b8c4410dad047e4378af7094e0cba087c10f160a0ec4588410f87820f942518e0506420ee439f8723091611b457b4107815201da008c36d0022182c320811f02e20a34112830112fe2a64087810703fe074476c864482e3047c1b6833f005e3504146822512fe2a64315810f020e0f34582411f86da00bc305811f051a0c044bf8a99021e041c0ff86411622189418d411f86da0cfc017860b075a0a3420e8edd12fe2a64087810703fe05c441f8645082a2c1454f8c0108322ecc2688c990982189c0be864d062a130c274811f088e228c44b889108d2227a20ac6250d950f960dc8ad687c7089c115811486430c845c343b98a2233dc2758b90842300b41f180eb094100be017821108bd0ec62ee83b117a9083e2ab80850c8a331c01641719d0204b45d4402f851a0c0419f860b02e218a4117903b005e190427d86051dba12645b54171851a004419f83b9082a11141078301176e07ac0b888dd15fa3e6457f420f8c820ee41468301067e00443058415088a117c0ff820f03a214041f2845f041e0a3400883b9082a1114315897f020e0f3222fc28d06020cfc5db44458c5a019e32e806706ea214220acedd05190f963f7883e879b0c043058bf31aa204b489443b9851a0cfc0228e208757111431343938b0e42221c7c9dd0a7a276219fc33f05190e165298aa506e227c21b2c22d1c850d8e2828a7a869f3254127434d9a220f942e8433d83721504527432d9776) (ReplayFast.packedGroup 6 0x154c6f18c071bd50a3e02a8d6f00e61a4a13ec20f01fa37cc05b871d089106666fb819900f203f46f98429016e131c0d3820f01fa01546b7807309c61f9a107c0fd1be637d40dac3f71bf103f606c80df04a503c60a48df480d330b4615865680cf03c40338273036a18b4008894b01fa01141d58a1723921dc458486f1128601a207ec0111296083c5878afb00ce09cc0da80e1136a2c240348201042607ac7b0805d0a9203f42b88227155647041eb84d8841f06d457d864300ce108c58480e1008a47241f941f7868634920f0c343076906d6588834703c226d20b6c27d1c961b7a033c0f111b60a3c0088b11071e0da41a1903d16220e3c02283ab0ee21bc450b894b126607ac1a182e1023a2c2412c80ff15f617145898369161e07dc586857302da15a43b4825d0122019c0da820e83ef07540fb438f81c20e3a1d5cb110e4a2c4a1c7c42116110de629a84431fb90a4e2b9836f05320a4c0488378867307ac0e842f3a1da0ce215ec60907950a362d582bb1c6e1562125c39d081a42c4045422b849625b20abc62d008a03841ae412593f61f5208ac35518d9044e2dc844a80cf019c35981130022045447190291c7a116c82890b8822b2c3c58583b91625044e170916080cf3f9c2b884f5243e1acc1a1806707860b6412e82f3061204941d5815680cf044c12e870500cd044e08985710519044e1158343243e044c1da857109ea04546df9160845715c427a921f068608ac1ec838f076a0452033d21f068e1acc1a183b500ce217c15e825c80cf019c58842bd8c5611d42b884f50c12401c8e382bc888b3cec6da44378c4218ea210c20d023910760f5811c882b017484841078032041a209c9451266284a10bc6330e4a18445704205842e081401641dd84022b1207cc60503ba03e48ac418d83220634076874c87330e645a5441188063b521ffc0e103510ece22983b287e700444a54219939e086468543e383e2004448a43e1887216ca179c34305e509761a1815906860d1c0d8825d1c410f6e20b84ba875f18ac1d743cb8c8215c4412431f9d560eca179c57505e60bbc81e821d1e661994177807523ba0c7a1e1c7351f8e1c141de885e82af0f8c19841138226055a115c575208e3f1c38290f922b21cd20abc2ef0cca46341e58439183216d445b822b23ba055c86541138c52411411781128773011476b8cf1008a161c2e182bf22c10ed682c844318da08bc27986290c121cb438b91ad10be0e840ea851886db15cc20c836d044d0ece2b782af0ba1009627d87d5004a02d21d7c309225507f618381fc849725e429b8972846b092c11a41fd83fa25021d5c22f20750e5e027821a871f0c1c208437984ce089a10fc64117c1083e2b9821f0faa05e4107436d87561592070c01101c1089e5a3822681c303841a9c1bd0cce0d541b484e5173e10dc1a940e181c201741aa837906da0e3a1bcc0e100ba14e42a38355071e1994859856f05de319c19083990b4222147558378871f03842a18b0e86f323544d69039127d0d4e636839485d303ac84c420f950e083a158c36906ae0de2070c0e116260ba415882e101c20d4c1ab915e86a71c943b886f1136a219474f42e981c2252a158c0e11296472446d40e181c20a561708cb281c3038465982ed05b6029c16f81879ab2061c72184b681c303841f98cb281c30e3c1b480e10aee0ba415891430afa0a544df861516521c4c8e542958afa141c1b482950aee0ba439287770e26456c4a889bb236e475c1be82f90bd20d4c523438f8a0e0da4070829506db0ba4332836d071e0e641d99142871f160c33282e90aee43ba1b6c2e9196503861d780e112aa23841c790a306d903861d780e110e60ed44da839712950ed64a88f4d11d903861d78cd501c2311c4da837d0c1e46ec50e43af8ade199417783af18ce176c1d9c5a107650386070895487673a0c75543af85de32cc3328e830b0615bc87743978c2a3d9c2448cfe871f4724480436da39222ea17dc2fb066d0d162b79032865301141c743218ade338a18dc2ef235d082631682090a8e0ca2136c2bb04d908662b88218824f198c093431589fe117a15ec64116b909be48891a4833f067c465426d88860f82113cebd1801086605988f683d30c1c40041879ab2104c05a40e1a3922382053c0a705bd01c622c807101c105be1b491bc824f115c90b411d80ce026c034c16f00ce42040348fc7023a420c11790591942100c11a824e823b3f1c0b780670c524204034822f2106416408983db19420f0c11a866e820b35943fd406780ce01a4078cb1314ce0dd450b40679f8e01a40b780110c5a0474078810506de049c55c8067224615e41df91c51e0a17fc26d84d3080632544414127820a448c18a8fc702de0474082836f1a8a06dc0e883bf024e30cc01484e7080e31442618226824f4714082c0f100d20c547e381d1020a111446e8a65160e2bfc581860f0b0e1b141638375118504160348fc7062a03c408e816f03a206dc09382190c661ddc33981050986314427284470c9a061c28f85ff09ee408c25d8b07160619642e0418798a206dc1df81e9080e139c0c34105843218cc3b78e3f0eee19cc08283212002417427e41e9836e07a2093c1b711ba049c11384c318a21394737864d0f51089e5838aff1fd62c0a0f4d17b09c903c6078912301e2)))) (q (q (q (ReplayFast.packedGroup 6 0x3446f6801b1ade15ec6fa81471b860544246866d000636a405c805513fe0a8403840cd800204d40108dd9002a37cc06880cd08ae0714799835081a300846ec80151be604d40008cc91996034422b85cd0b9e39340e240d1802a37cc00080d108a240fc00a8df30042376426e8df7003635bc2bd8df5028e370c0a8848d0cda000c6d480b900aa27fc153807180e212f472f8dd3033e37c2068c0211bb200546f980cd886a037200dc0211bb200546f980cd1bea04d400080d11b8604ec6e680ef020e01dc00d801f0256395c21a8c290556432a077c015080a37ca068c0151be604d406840cd802a37cc09a80cd1b86034620287e4819b00546f9813501fe00846ec8df5027637340008f330e76000c0c78dc1068e10145674003804237640c28dc3000600546f98135080a3c9a00ac0150042376409a80cd1e4e100c6f78df5030a121c6e140cd802a00846ec8003030a370a00ac0cd1b9a00546f780211bb237d42bd813b1ade370c201815c819b03340108dd901a205446e18003026a00846ec812d004e04c48ca8151048a37d41a5818f06de1b64284881481a300546f78135000203440958ee90036370c6fa81471ed635ba068c355002a37bc0688dc307420bcc6fa8047028e35ba001c0031add034600a8def075e04d4665835501a20e941d386f52125034602882f2819b00546f78253000204d420190ca817b47945bc40a99ade02861fc8df4802b00541f68df8802b36a400a8d6f06e6028433d4015802a010c051cdc3090e37d200acda9017e37e405182451bc6142c00a8dfb0b72044c390872f0aa212c46fa4015804237646fc8355026a000403b80a31b5209146f180a90a16004401e84471992332c7a580bd0d861c547cf86eb073600546f881f903f614240808fa31b8614bc0a640bd8d123f4a054c0211bb237e4285803d1fa61a24361871502fa3e7c6e18015020207ea051cdf91b5202fc6f685bf0152374c05e80a3089502f621384291be23c4c6fb40a98b7e02fc00080a30b2a05d42258df11bf610a46fb81df057202f46f540a38e3e02867ac8fd28043028c0108dc3028a37d2010c0f11ade04d407580110e99002e00881108007051c6fa4001801636a4001802101420002010c0fd1be6000c6fb8429001636a40108dd901aa036c6f682a1034d00860018df701fa37cc054819d071237b406b80211add02a60018df701fa37cc214820f016e1afc032c6d30891000e0018def04d237640cb80fd1be602dc03280d7019a37b46d48fd30d161af41c481ae80cb000c6f782691bb2065c10780fd1be635bc13e8037150a06ac6d480d1071237b2001cdf5033235bc03283a10005019603282691bb2065c0cc8d6f019a36a406b8ded03b6276a001c0cd1b52000c2fb860301523324665803b0072378c6e180ef05cd01961348dd900ca000c30085f71992332c09a813f174237320ccc26903323762134c065000618042fb8cc9199603546b7826f015202b40558fb31bda2fbc6d480d51ade083c39e81db800602ac139827b04ee378c6f581db04d109f66b78065000618042fb8cc9199609be09a8ba10af501c61478df480cb03f46f9848d00ca37bc038826f1ade44fc33c867f1dfa1af424e8df51b9a1ba46e98d690342370c7ed817d1bb109be03880651bde02dc06680d51b52376424e8dcd07161a2c35e853a80e301c406a8dd9093a028e6fa813f1b9901c66b7849d0af501962468071014a028c24e8df51b9a0cc41378d6f0af60192137c20f01ae0354201821d093501966fc80030bee180c10780fd1be602dc05680ab015233246b780651bb22fbc7d98da91bda00c42df84771e7203a413982771ba609bc6f540659ade01946b7820f1f7501c605680ab0152002c6d480711bb203547d98ded0542069c0d0827c851f051c0be8dc2834f35bc0188079041e02dc7f04071834e06646b780d7043a37d40cc8d6f01ae37b41c482a1032e002c6d4820f00e204fc13ec49d1b9901c603c85130fbe1f5c038878c8333065c0058da9041e00c46fa80cf9c76019633f86bd1fb5002e07e8df3019a03440678d6f1bda37641c4819700ca37d2001c003001636a2001c0a9015a02ac1478dd91f6637b413e8d6f1bea083c07e8df300061d1c39e868304e609ec13b86d31bc637ac3b28c071bf6158c0cc84271be1000e001827d1ade37d409a857b028e2ef46e1428f84fa35bc0188df5041e38ec33d8f59051d0e2e07e8fd31be509f60668da901fa37cc1c58def01ae37b410780b71fa61a3c369827d089d0e2e06b8ded0006083c07e8df3015a332466583a1080629541ef84971bf214ac2df85d515610a3e05b808a822710ac089427d8b7e37e2005c0d1019a094a001cdf70016000a0ccc20f03321c8433e87428043454c6fa400b81fa37cc214820f00161c8433e82a11bda034406d80d71b5237646b780311c7637d2005c20f01fa37cc05b8448800703f46f98df70852083c0008da9019a03440678ded001635bc6ec80fd1be6083c05b80f100aa1c8438e867d0042000c02f4199841e03f40058df2800303f46f98df70852083c05b80ad015602a40008dd901aa3ecc6b78ded0062018434186d3001748746fc400180f203f46f98df70852083c0558199091a09f4388802100aa00040058d6f01ae37b41478df10716103c139827b04ee) (ReplayFast.packedGroup 6 0x1e520accc850fe9052e37f8fd0810f308c60b85bd185d01be03782ef0cca3a0c0ea8c67099a176a037c08703a64774177903d043a0d5447f90fb00dd021e04382ef0cca10140ea85da810f0bbc3328135010e341c05580ad01b20e62043c2ef02960932042c085010e02bc05889768033487c00c41539836307432b414b8482052a0a6c4430c45052e0ac8066828b01740a2814b094a2bcc8608aee828b05140a5c4a515f1051608e81eb00ce0b5c2c6807100ba1c943b886f1029605144a98933143d052e4a8848506210516033805d0e4a1dbc71f87770ce60a5c16b413b898a150c194412d8276150c09684c4827704ec1948119167504ee29c853d065204b608c868c8257005400881010099005600a88951d162232090c36f043d047e008835c8227086408e4105808a18ca07ec6f30df640c419c863281f3154c20a40f18a861702049c309012503be0cd91a8811f15cc04740e987d20cf2073cebd020903762588b6c819b13ec0b340bb93562ab41a58067156601141628ab10616108406680dd20b204742be81eb01ce032486c87770ce602ea073ca6111ae104c2cc908881bb01141628ab101ba085a066c421008a2ac41b48667057a0d0c6ac80cd03c2124c8a040dd8ee21ddc378867301a202ee0228a1313ea22fc1639089017615f482c8a0e81a3107449940cf883a4362066cab10fd6284c46b8ae503c2096c0df8ae08193011439240bb8b0e14f482b40a3808a01340518b228153206408088aa8147040400a40a18a7a06ca032c0651171027e7b0881c8103444428d4071858a31742ba866300e213741aa85d880370c8c70e8d791c4236d4700800107f2006a038c66309c2115c162406587c6277a02fc06b137d008e793818c8033008c0428019010e086c2b9856a809b25a411540398186098401a876c804306c46a9401b8f961d0a001c0ab056a483a000c003010235bc00083e90036370c01980a31bde10046f980c500be1a0c369802124da37c2000c0a90036370c0408d6f0066000c1d08001091a468c1ef8df3084a03146fa83f900be00c60328682800302046b780011992332c6fc80311be6027c6e6804d1b5200e400d8dc3010235bc00187470cf23bf46b4404d809a01c204fce5d234610d46fc83550742006c6e180811ade00cc0108df100fe000c00089cb007202d46fb917d053610b40d2809f024637b40618fae813f37dc6fd91150cb213cc04f8aeb07fe2b62018cdf90036370c0408d6f006600846f88003084e03141fd805f0d061b4c0184081896a02a2038c43500e23e2c4c7407182423d5202cc033019d00860548021014236a2010c40b004201646fb8d6f1bea0ea400d8dc3090e02040388dee804300046648021080a02ea02ccd6f0172016205dc3a908761a4c72f846308c23d240c0822480b337c402c8d6f1bea37cc1fc801b1b86000c019805f0d061b4c21480311bf1016600d8dc31ade00cc00180010866016423083e900be19e438c84330002119480f85530b6e021c00080b5053616846fd84310cb2165a02ccdf50036370c02c84330746418405d84571e921ec427a83c081770004200920a80730ff46fa40218152000c00d8dc3007237cc6fa8021096a35ba010c3f9004102a66f780a38036028a040c0030e8e038c0408dd28143000402683a30792021c5e580a9014215e45a3820506fd02a60008bcb009a0e8c1e48fe7210902867f3904e81170d0408f40718142022c6fa8d6f00e206d46f940a187d202841f483a3087639ec3a880011992332c80f8ae709f603e40548df3241642041e040a9888e0fa491d80a8814331ec349408b87d21a4c0008df507f237cc72984b9223e43aa040c01b1b86039c33c817b02e501c61d183b080b3121c6f7403186aa0004226921d0b7237b434a8dfa8037000c0188def00b237cc00d8da9030a37640c18dd3032603240d686bb0cfa44fc6b786b91de646a40454059806237bc00d8da9030a37640c18dd30326000c02c8d6f018206b435d867d1f4e37e202cc01b1b52012403380011992332c21a84051dfe3da42314031803636a402480010176006c6d48185009202040338001074200c46b7840309d2138c03b864d14aa040c41b877e8063006c6d481851bb2060c6e98193000637cc06481ad0d7619f47dd80a11be5006e02c8d6f006237640388df30142006a038c0711bde014400080bb880210d41e282c508c500c602c8d6f006201c46f78067000605f46e980bb1b9a0544246911f019a0084054c0a91be503360db80b900aa000c26e8e531bee37c40cf829b0f2210d461440bb8006066c05d84dd1bee37d4247869f1de646a205dcd6f1be637e4018800307f6008202cc07100b237ba045c00b1b990166201805880e301c405f80b9017637cc6b78f1d1bb101c66fa80711b9a022c00181ec8117002c6b74071807a000c038817d1bb214ec66886b880e3374c074819b007a022c4d9868480431d1c05c89ea8037032400187470cf63d6466b400b81d6010c0a9800a802b00548f48890802b14e40a54003800204d40108dd9003635bc6fa857b028e370c3368071000607141a38ace800700440108dd9002a37cc00d8d6f0af637d40a38dc302a204d4075817d223e13746fb80031b5200c405c9015212637bc125841b1be101c600a8df30042376406684dd1bee)) (q (ReplayFast.packedGroup 6 0x2142f58dbf0c12194c32586070c1600940dd8c29122e1564142818f02ce08f40a980a31a49059e2f385ef06760bac34b9194804b0b942b980850bd636fc32981911b920a14012855882170b942b98085036e179c2f7864b06920ccc0b5832c81ef019c62386b3156a28241ba8a5681cf084c08e404b80960e5c00240c9a06224cc4c04063986e0e7c01b80630cf203dc0e78f3e8137041408540958852069404a4097819610a40644095812e0e0a040c53709d63dd40824029845e40d48ca91d2803300a408287710de204740f58933003213cc3048629061a285417b86430c0a11e462d40198136059c2798571010218a420889170e6a487c08287710de204740f58029061a0bdc18880190c1201141008349158a0b5c04a80e682cf00a408287710de204740f583110032141c0228145203e168c12380e707d238bc6c28e2b08123cec7aa8dba81cf0fa48d18e2f1b0a38c40198f288053019c008895500e2026c08e84f30c1218a44a480290ae2487c10c8419010243b40ee4029820a01c408e894912a61ddc3398045028a254483e8e41088e130c7e7802909e61464040820101cd0416022872502ce04143098af882cf041430880450e4a05a40b38b7282d301143928169008a18dc392862d07ae2df20b4cb07008a18dc392847f07ae07fa0b3c1050c22011431b87250b4e11fc583409784be0322007c00f012d05660078f348297003c0f94127801e081a08bc00f1fc104260078bce81fb003c3834017801e005a07bc00f0cd503360078ef88193003c368409d801e1d4a03fc00f1d85006e03f8d20803313cc304862906aa006c00c85190c8e08bc38b83d110bd0066314801b08061a441de801906aa0efc8768ca7008a13cc30486a10192217a00dc019008a0d5427986090c52445c04e90831eae098c7e383bd0c8e281420180c91da608c41bc83148033416469384f30c1218a41e885310e2e00642b8921f106d0066693862909e6182482c85310e2e0f4400c901f1c36033407b840304a218f451a84ef003503de27985192106193442f84370fed03361f484f30a0e10142008d792106466c70c8f410889032607b90dd02ee05a4437401980320f5c064401989e6047469386090c520f441eb85310e2e004442f8e2100320512064c4f3023a18a429a82a9047603247108609028a10242b8921f18960efc0f48ac51cbd03262008e210e6a051205dcdbf0d49027621b864d1ead02563a58734811b023413c827b19c102366528277195101fe2428c1a80fb192c32983950f3d01ee3ad8317109501e600a80bd23ce037429b8b2280df01bc70785bf1c3d01be2dc85bb1c15016622e8b3e801f003c0ac877100b2041430887f30c26011431b80c90ffa12b41eb87e880b301bc3e9805906e21efa037c06f06ea0162037c05906ee1eba02cc00f02ce01e4037805d00b2025480587b680b3003c037805d00b2059c3ec80e1013a0324405406f80b21f640b3800f00f601f403780e101921f4c0f1808c80df01bc03c81670fb2003c404872506421fcc2a0817f155901663ec807900b201fc00780e10ffd01fe03f8095801e059c0648079101101fe0f587d9001e059c037831b024d01be037800f02ce1f6403c880701c20324409407980de01e4007816700fe1c94409407f80221eac007804503a21eec0f5820d012a1e8203cc7d9001e042403c805d021e0c8472e40798fb204240078421022e463403f807900fa3d046d785f31b6d01be00787d902ce01bc08280e100b202ec3ff409580f201f404a40bb8fb2003c0b3806f020a038431985490a7a1fcc00887a700ba01e403e8fc703d6026c06680bb01fa1e72066c167001e01bc319853d0fe60f5c02c87f900de059c00784a50c6901be007860f011a01bc007860f0fa501be037814b001e059c02284850c6d01be00786150f660166066801100b21e8c3d2837d0f59016600787d9019a03840378167001e01ec03e816f0fe641bc319853d100e01643e8416f801e05bc30781730f9a0df43db4173801e01ec03c807d013604740f581e30f5e1e6c07ec0fd0dbe0a020b7c00f00f601f440480590fa5049e81087f280df003c0b3812701921f64332834305de01bc1588796824f1f640b7800f0fb203840938167155a1edc30a817300ba15042b78ce30fe5049e3ec818100ce049c0e0825c8303059c3ec800f01c205bc3db861502e601740bfc345100505ce319800e82df1994304857502dd059e3b8815980221bf43d38fd10f8d045e08e800e819b1f64063c6b300cd016602c811c813b356c3998bf6812b18e4818408d80221eb202cc1eb03c5003e3fa800f00cd00ae2b98179019a00ac19f836c801f027403d807f00fa197c08b874906de023436a9011001e0a2c0ac8dd5030605fc6e28ddb02ce381c27483e900b235c420384871c05003e3a4800f203e2b52007c15900fe01e41b78749011a40441438db10cbe09cc06384e509c229e48db8db9012a003c03f8079086a455c0b940c780f201fc0ac836f0e92023480882871b6209cc04a800f0882031c6d281bb14b6455c6dc81739b5622cc6db41598e92407a046cf17105e190c7d88271011a02cc20f411782b2004408b41678cbe05fc8cb816b0ef9045e08b87a702ce04040a587c682cf01e403e878f0f121e2c7e887010be23f2413f879300e2) (ReplayFast.packedGroup 6 0xec0328031186a050464b40658ca6302c0c58139232a30d201dc0af0042000c01280130ca604f40a1803b03164654602403b815e00840018025029204f40098c530063194c305919505d100961248013004a059c64e8bd7006a233c7af8c590326465463b40258c0e21bc11e86090bd6179c328804500ba1e7c17782ed002a049429a40038c0e02bc69280210026000c018802501ae08fc00080651646026401d4065802602bc0108d25000600c401286090bd6192c328804500ba04c46df8c49246e02b40964031815e1824325860710de005402e82dd05e20c7a001c0210c0e02bc6458d2507d2004c0018bc3004a03044378fb9008a19fc09886bd0a763122001c00307aa48da012cc8b0ca6192c3288bc300ca050c5d981528043036c0108d25004a017401d83d501b6008405786071a4a009402e803b084a02cc1f48b230132000411b823f195a2f0c0588eab1a3e1d8406280308163004c30486530c96181c328812b02a606140be815117ea31a462487430cf205ec07740998a4a110c694403b98da40ac01d40258bd619446df8607015e008469280db00261824329864b016a02b448b80b9016204ac00a815302a231240968b048043036c05785eb0c96181c328838d023e16bc0108dbf00490086010800307aa30a2010c60700422c8c057823d071a047c191824904860fa405b80bf01ea026406f8bb90a4a05a45ec8c111cc102666518525013232f206fc0c50ec219e43418ef50da6037a07acccf0a4a352c04cc2b5013102fe304860708a2115c0918c95017e04ca06fc449084a02942158c111cc23de466e40b787d2059c5eb80bb006a16dc60882dd1d5610946a380c506c1008600980b70bd619446df8013015e181c1c6811f008a008406d864b004b30a4056802505e900863038020817317ac328920c815b02b41d940b18bda0f6a057c01300ea02bc0588066816f051402e8d52816302b405984510e4e05c459840af815e179c2f7806723aa40ac7d581a8815f31b416d80af1c861692057c3571a4a0bbc00983d50c1217b48c884410976046a032c0b91891004e032801307ba045204dc3ed1a35000e2f585e7000501960d480130bd6179c03280af000702cc001406580ca004c2f786530c1608bc1ee8f8915723042032c0130bde194c305806501b608bc7c48ab907ba02d2032c01307ae019490d806680cb037c4c280b108c500ee2f385ef0c0e0ccc48c4013802600ec04d82db06aa02da01dc09b00761824329864b0c0e19443058d25071a3274170834302ce08f4124835700ca33645eb886f064a050c62c806901d6370484c40bb8c0e16ac3528d5c81732f0c09e8c8a8137019c01d801306aa1824303809b001a04cc05c80bb01ea08d405f40f585c60b5490240bf8c161824303804d001a17ac2f385ef0ca223ec05f8dbf05660ccc3578243197a07c44fe40bf8c9639948f540bb8076004c1aa85eb0c0e194408f83d323da39846df86af1a5102e6303803b0026182404d8133001a2af44c8409b891a194c32586511a4a059c11e8cd90392026c09a8d53090a01a407a815518b1026e692824917ae090c11e803b00260d542f586070ca221bc04d8d5307a60524730834f193a357405d8e64813700ec329864b0ca2026c03480a1890a354a04dc6090c0e182c1e383e51a6100ee00980a11642004c1aa816b014202e404d87770ce617ac3288dbf0ab204240b78bff02fe336415f90030b8e02fc0b3803b1e5633443634109814218245b4835502d602e42f586511b7e47b407b84ad1aa502e62f586511b7e004c05bc6090c0e05cc00640a18bd6004c0b586511b7e15641aa86090c0e02e408480a10276011409985411c6e05dc2b2812719ba00042c8858f048609246518bb9006a0e040ac8117199e02dc78741278a7a004c292812682ef004c2f586511b7e192c6478f0900cd049e30586090c0e04cc09d89691a5215541bb801506ae2a42084c0b90bd6004c0b586511b7e15640bb817f19b21d447ff8d4707d210fc6ae82ad0c12184469286330ede06040c181670a4e182430581c9024e161c4b5861d049211bc2388bd7018a0422093c6090c1625bc124861d17ae11bc23880c5006a049a0c1c9e10b0e27720c0cd4707d20c8c692816704923de45eb8ef5006a19e4915417f847a34920bbc0130bd619440b586270886159205cc5eb002605ac3288dbf0a7202e46ae84430b6505be142816e8173004c05c816a82e747b403340b98a7202e43b8809a817314e469286510bd615f42b28dbf0ab205cc142828317fe02e465d41738e7214e469286510bd615f42b2860b02de2ffc0b989530b26237a0b9cc89017300ec29c824917ae02e43a883e913d601820b7c5eb0ca2300c0fb80e082d7004c02e85ab1aba0afc0b58b1f164a03e4590416b82d6162c2bf8b2c82d72c9c2c38b2880270d5417882dd130a004a0b4c44317b1059e65d82431a49042e6a38bd701ee1ed41f78d30804b0b942b980850bd636fc085802502d6059c171822f02d1059e2f785eb0ae636fc2f386530c160cec075909905c6059a0b5c085064617ac6df86090bce17bc3258607030a06ec614817d084a245c2ac8d0f02d20cec5d9800b23de00345eb8cbb19b22ffc63b80b9178905a630485e70bde192c303823d066a34945d991ef0019009608582e50ae6))) (q (q (ReplayFast.packedGroup 6 0x182400f80f700ca47c200fc013179a16fc5e883550c0e0f5c1ea8363151e47548bc4013800618243038013007a026404d801f177e2f44046824f004214c41eb8bd90b760c9c5c540218026000c01e809b003e2efc046824f0c12181c0578b8b0b7601ec5ec401f807a026404d80130006182430380371a1a32a4680850b04aa093c01c80af1716007c1e780670c0e02bc59180030c1204cc13685871a2d007e0018ca90a1610d41f486090ca6181c328919107ce0084682801f08b23cec5f8803f05223bfa01cc3550c12181c1eb822d1c86008201bc0130006093c01c809907d2004c04d8037018600f403086810d920d5430485eb0c96181c328804f0a4614c41eb809f0b7632f4699850b0a9a008402e845d0ace0adc0db91ea813f0f5c29183e906aa153c1b28e3c809f00e404c83e90026026c01b803d0c12181c305804d015e013c2dd82a317163ce40f8809e809f00f4057804f0163181c59540af8bd61944022805d051a2a02027c03d0026181c01c809b1d1a013c04fc4831961013e01e80130006095401c809901360fa401f84831a66339c02786e4807f181c304835500060adc71b80450e8a01e405f91ed094e2cfa01cc09907d2004c04d8037018600f403086810d9219c465b8d2f0a16027c69c803f015e02c42dd8d550dca2e042a9803919dd02c6304860717160a940228e3719dd02be1f485230a62152c2dd8d54813f004c65b803d013634bc285809907d200dc06180610cf61b041ce83ba8137100404cc03d0026000c3038609049e003407b85eb0ca6194421a853108c6034c14c80990d32159a04cc6510006194c14c86090c0e017435180890a6502365da850b178d0226001808d17e22f9c13a8bec81071a9468b8cbd04ea33e203dc2bb07c100fe009803e80a30f04697403d80262f5c6a9803b197600d40018d1301860fa4030867b1eb232ec01a80031a26194c3258651090a01a40288185007a3272028ccbb0006344c1108bfe8077194c325865101ee02c401d805100bf1214034404f8aa600e201fc003049d00f60a48686806f02645e3803f1769004e04d8012804b0fa41e04013802600941ab834900be027c027805d004a004c1a4803d006e03fc1aa80af03d617ac2f38653086a01ec1eb85350b52020c07d80668107326c041816480f7181c304860b009a121479f404f804a004c1a483570c0e246201ec239002500de01b8607013e18247434037804a04d404f8013000608e401b815502be00f45df8c45190e33140608728807b0094009809f047200dc0af81550a4604d401e8bd117622ee45d580030bce17bc329864b0c0e0cec1ca88ef064a215c25289a6807b009400980af07d2027c1e88239006e057c0aa804f0a4604d41aa80c30ee619e433f86811dea1af4338803d00f602240ec81030059018e32580628113030c6608729188101ee139829d1e7a0b341c48c8080c71394033403d8186057c0aa804f026a1824305821b038e47ec61e853b190100de2918135000618243058ba7184e305c60f8c0f17ca0a7c33c867b1dea3d6479e85fb1826071c01b81ed009500de0018c1704e60a245e98004804b00f404f80af0026000c304860717a2343469780c3006e2f9433d86811eb219c40128c2704721d6c03d8cd301d609cc14f8c53059a02241c38bfd023e06141918737192d009601b805507d21824303860b0256148c1eb802518a604e4072886f103a01140ab848100c620aa012c0031a1a08e40988cd30646009201ec09f015e004c05f80b9178e00f42438ba6807b000c5df86090bce17bc30382390eb601ec5dc80eb04e60a7c5d5813f176206145d1803d01661d6205cc0bf07d2000c3048141018a08e43ad807b01d609cc6228c3d053e02e2062c0bf028e120c60f40bf8c12181c305801510de0f5c0ab845c817302e4373867d0ee62f940a08c4c8173030c2f385ef0c0e0b34059c3870676047a04fc0af07d2004c0f580030ca6192c30386510c1647e45eb8d131aa600dc0508069229619e477e80b30eb603ac0768c5918ee0504356809f10dd02ce0018d1302aa316411c8cd9018604d439440af81ee02cc0578bd6816702cc07b80b787ea0fc45e840b381ee2f1c0588d2e8027004c68d809b80a600ee30483c4804b0a7c76f914a8027004c00186090ca6192c328860b19fa2f0c69482a3006e094c69281d70b760fd479c8273072e054c2438d208027000c12982bb0a620f82001c013000603dc01280b3016e0ad401d84431f7a026c5e3898500c9026e00980b70006414c00f844301ae01dc04d85cb2269026e1248d1f0006004c05b824908863ef401d809b01ed00ee059803a816f02e400180130c12192c3038651016e09241a6800d1a4902de2f58651016e02fc2b2801300061a4a05fc0b300ba2f5a05cc5eb0bce02e429a40b78166000c3048607016d02e632885eb0026000c349856501661824303823f17ae017405bc3c107ca2f1a059c60900060f0407b80af815e02c61fe91fc815f34bc056c3f51aa5026601b8035196101060208f5480cb0fd41f68bcc80772f5c1248d2480630f0469640258bda0bfa001c355000500868148b6c800702bc010800304920094009803b176200c48ca80648063000c124803b00422ec40578025002646d40188065975604fc5e8403b815e008400180250026) (ReplayFast.packedGroup 6 0x140c68073004606c440a8089236e296c5984023803a001c329860b00e6004c120874d01d6009c55c90150086194400182990bce17bc303821114b60cec044879f1966205a002c6510006194c0108299003e007401286090c96181c0348005102e20543f183d711f500863038025003e21bc00e8007000618243298651004600c40198021181a305c28580dd094e1f8c02c8b8b07ae16fc0a68c2305220102010c007030a002c0104033800e194c325865100d206140058c9d027e3162018c007183e06140058c8d027e3132011c0070806007200fc01f003b004c00386530c96194407b802302c20074613806907e247d460f401d8046004c003800300620904139815b026a00742428c971a1a314c36d8cd28063001c3b380070026008c0b0801d23bd00160018c0d182e09ec0024023804600760128013000e000c2f586530c0e194430580d502c6091c0ae8077020e3c9c00e8047053200c40548089057209ac2b186ec80631944001865305321824325860700d2303460b8c1f000a142c13d88f2804b00c46a980130062001c012816301aa1824303865106aa0174022879f006600d40c28c27055e04940954035870e000c686876317f900ce0038247196d00c60188013000e00940b186530c9619440198067166200d4371805e806b001c2028b308067001c304860b008a055c3cf81e7095a318c20280f68063004c003802502c603542be80030c12192c3038651098600c433b878700ce017426e85db024a079400640318006194c3288013000e009412380d514b60a440b186090c1600c42d68157006a12c440d40318006194c3288013000e009412380d514b60a440b186090c16343465b8cef04ea23d40ab8d52804b009405080310026001c001804500ea01f2018c02500c6130c2be860901ee121401886770a9201742a382090b3a2e32018c0a1004b004c003802501ee008c0b084ad184d008e00386530c16008a012c013000e00940ad81611fc9009600380130006194c3258651004201f4022800b00d1008600980070006179c2f787f100f9004e0098066803f01d40034013800e182400f8d1f002603dc69283ed23e6346a009cd25000633f400f8d1f0b7e0d5400980070bce17bc329864b0c0e19442748d2109c20354738839105760ccc4f7805d00ea04940f2401f800e101421c800701b2118c009c6090c0e008422b80f71a4a0f0468d80e90372167402e4007800e007c0098024803f007c07b803107fa001c01d8020806303dc8fa8bc7016e2f5a012c0070043000c90a401f97a2182402880ad01ed004e22b8066800f000c003824f0026007c07b86090812014c8bb401f8c120fa400f91f10026007c5e683eb17a1007e0098021003e47fc6a1402187f20fbc1f491f51a5d007e3048024800f007c00980030c12181c30580071a12351c02680af006200dc01081f104ea2e2c67582c71c6e0d0c54940218006004c0109211003e182430380071a8e00341f48031006e2f0434086710472342432986510c1600fc14c82911c6e0d240518c230992061464940318026347c003c021003e00c401e803304e61a640448035015e001c02483490071012630486070c1600540958c0d030a01240888c7d01d604f461c4007815e182c3048607009a000c2f5865103e22e2c2df85b9000e345a01ac0031a2632ec13a8cf4806700f4018800300260084908801f0ca619440198387068638dc148803f1a2632ec67a8035053a072c16892090aa61b9c36181f901c202ea019c03d0062000c010801f0c12194c30386510c1600cc71b83490656012c057803f0146005414c80550b7e013c5518c0d0712061463e40558006305c6228185027a321a027c7610d061b4c01a83fb0b7e3ce4052921c8097000c009921100aa344c65d8c59006a0a840d080fd1aba2e040858d3d07d2109c08b40338062000c00980212422007c3298651052200fc6898cbb19ea00cc1f4810b0ea2357466f8d3c8067000c00f86530ca200c4148803f0066008201fc6090c0e02bc47d4033800617ac3288d13197600cc6ae80078576001a01ec0310006095201cce37000617ac3038651051a159c0414031803e000c11c8cfd0472349405785bf0161008601082391785008600f8bd7015e181c3048003177e004c5e685bf1716203c305804d0196194c3288255176a023485f81f105320a444028e3717920cac2138bab0542068403f401f8042007c00980310a62351c6ae8039197608e469240398c1200cc1f483ef240500ce01a914b0d061b4c0ba4031803e2f5a010c01f0006344a00fc0210006007c11c8cfc80430084001801f177e004c68483fb0a4632a43b0868104aa1b2401e40218006007c0098d090b7214c468b401f8026007c2dd85bf0a62352a00fc01f0a46004c01083e900620a8c0198239007a000c90886e10d062f042988cbc806700c415185311a5100c6291801f002600841f48229045e08b43058953000648443048031006e00e412a803f0e5e1b843738683059e48ac3a182730066012a01fc3e906aa148c328854f00ba019c48b8c290abe322a01cc3e9000648443038039007b153c2a5864b0c16019c867815680731cbc37086e70d060b4c3b98387026a047a01bccb50472347a018c03522963ce434081f10eb9008630480f700ca0fec018401f8026)) (q (ReplayFast.packedGroup 6 0x1e1c33b8045094a24341bb8a62803b154c2c08030802f00444a9801b002e254200dc0e7044e080408e4017802203e415f8cb30059004e00880011299003e000806700e2004a006c0011639000e392876f1c7e1ddc339905d075a41f2000c3ff001a009c0008573010a1904316800f000604143b886f1002e287c0408a1b06de006c17b8301060e0c2448e830f0202001c07f8839011e009200dc0070c82287c0408a1b09f618a400d800106de15cc04281050ede38fc022862d08f6008c23c8669003a266c00f843d004215f45438b75153e09941db40218002415c15f820b0525007e5f1907f097d007627d801f0051005e0018a22801b04143b88739004e0114001800f001a143423e80010a1e1dbc3bb86730e9e09cc511860f0bca073450e8a1f0f8a00f44fb400d89da2872001c001002e19042b98003003a019a001c017004e04143b886f1008a00040068b0700ce000c43884b106b200d2001c36f000615cc0428edd036e255412c80ff1b92062c88c81fd012200aa006c027002e00042b98085020a1dbc71f87770ce61dc437e86f1008a019c003837514de0dbc0408a6b0c5213ec01080f3001a095c13282671e9e15f45f18419082e30a401c892b04b21adc604403986022152010c1eb126624ac1808203042a0082006c4c3000200341494017804e003c01c8017008a04143b8860f0ede1d3c19b837514de0d7c26540399652011408287710e721bc4778848904b200d60088954801b04143bb8673057e00348014027800e00041b78577004e019a00bca1d14da0dd459440018002003e06380e0800300e4466803511c200ec1ff80450e8207bc08287770ce61dc43a7837511921e6404088c5007a231c000800d20ad000601d83ff008a04143b8876f1c7e1d041ba874f0eee19cc0f788c90f3200f44638081118a183c000800d0cb5000601d83ff008a04143b886f10e820dd446482c305960204462822f0f3207bc0fa87770ce61ce4191837b0cb203c400784290e3a02740668001069220e4080830f05fa005c0978448807b424485b907d09960b2c0d284291f2500ee01c88c107fe0114082876f007a00e4008803b11a622f445288d10c1e0bea01cc3ff008a00e42c98034807b019c320856f06260ffc0228039005a164c46688c100770dd447040398ee204141ff4037820a04da01ac011005b24ac48e837512a900ae0bc802b005900ce43b81b700cd00c602e87868007000c090402780060892012c003065d008e00191bc8043000c562401f8006177200ec0031cf9006e0018604802b3d844df4009801206a2009c0111299002607b80090026038443384ad01c200543b886f10b6100567528c6a802733a4033400980120384487800912de0df44904007800e32141814007800e0c0a006c22f0afa45a2003c007001a2d3c006800700261acc4e44013800e00341e68a2e801b2c141b480e10686019c11181c3014d001e00382bd00cd001e0098b0500ba10842838011160e0da40068071037a25744748b63000e1c943b886fd1d5a1adc8e8401380ce2c1402e8b0700220da433381bd22ba25440678a30801b2c1402e8b07023a07ac1f990d91459002e08e81130e6a08040454007946601c4517400583a2043c123840700dd000e003800d080a003400380750026194c32586070c162ae400183d707aa008c18c8c290361000e0068007000a000c32586510bae01d400a80130c12181c0058d171a66352c6ae8d290b7e07941238b8b0a1632f2005c00d000e0014001864b0ca2175c03a80130c12181c00580bd00f20072005c0130bce0034003801b001617b400f84a100ea0014001864b0ca2175c2f58607099e397c2b286a503ca12c46898f1b1a8d007e009800d000e006c03a860b202a181c0d88a971661007668985bd1a8d006e003800d002a0fa400980050006194c3258651090a006c6178c1f010e091c1208c0d181e04a40344015800e100c006c015003e001400386090bd6179c303801d0042003200ec01f000e007437180130ca6192c328805e803b007c00280070bd6179c00e8021848214d200fc0f7002647d468d83f11a49004e00280030ca2192c2e98013000a001c30485eb0bce181c00f8d5300ea002c6908c27048214d4095401f800a001c30485eb0bce181c00f4013800a001c30485eb0bce181c0098015003f354c00685350482348200ac005000647da009c0050006192c32885d30026008464b800701aa181c30580051aaa000c6868d530b76254c1aa805b0c12100c2208405016a008c03a812b002a34840a782470d4e1aac00f85df1cd5008e00285eb0bce44e2010c0051aaa000c68683e918a6015c0038195080a052c6a140138042001c00980d90bce17b425084050219008669080050006194432585d30026001c0b184e50d3500768fa80050006192c32885d70c12181c0068d5d1a26351c69885bd0609004e00280030c9619442eb85e70bda35546868c53094213846a78d43054610c402b81a3012e16f43668b5509764644291911a800b001c0098247000a12146a98005003a009400384050806121400fc0030c9619442ed86090c0e343400f8cb6800b007401280070006182432586070ca200146868cb71aa6101420185db003f350c69785bf0a162e2a002c01d000e000c32986070ca2182c00f80210532) (ReplayFast.packedGroup 5 0x100060014007887106ee209a001c011000e04040014007800e0014485400786460022001c0110006004c001800512160ddc4aa8003800a002c00380028017001400580070fd9002e0038005137d001e17c80070016005408c861f08da129c8c1802e800f0ddc00384a70019001e74f86f70e46019c0038017091611b418e401788fa019c00b8e9f0dde3a641bb80190c1a003408c8494801b019c0038af88017001c03340018016000403340098012222400640018c7e000200cce9d0001005e32f80008007000c4cb40158006298a009c0031255003e0018846801b000c49a400b86b60002004c003116a2422003ccaf000100161a580018002000e1a98066800300040018375000900060008a70800b0004597400394420006000842100050006003800110ce000458e80050c1e2e3c0094007800610840038009008a01b2004c003000212b425280f700662ccc1b58295109210ba003c00700021ee2003c00306ce019a001c0670012000c15e80070012000c00584c30035002e007800b001a1c943b886f10012000c90f80050f0e15f4708811d10be07ac86c8311020211ec23581790466024c41c400f801211b42528003000e006c2618490801b0114035800a8007002c02e87250ee21bc40048005000604740f580c88007002c02e800900e2003c0068a1d143e199c0de8002801f0c8c005800900e2003400788c1143e017439287770ce60e4c163908901f215f482c8a46801f017439287770ce622f43e18a01140603e400e907d05820b2404a400d8016017439287710de20034004400b80120014007811d03d6005c00589931e7e3d8425684a50a7a03dc51583d71495002e00b8009001e04740f5800512661be43bd800b0c6a00dc31b87850a920f5c07b400b8012005490f857100e212b425280f705b2002c2358af8802b0024007811d03d6001402e8014802f0024007811d03d601c400290d513e2241452990310df21dec00b805d03522e74318816d09620afc5f488a0802f002415e8009001e01c41c2400f9446002408287710de2003606880048013003400087b900ce32cc033800d0012000417682db05be061c57e400d80ce1acc007800d0027000450c400d86ea0032007c00114d100160088955000e019c0098011001e254c00b84c3099e401400e8951003e15f47088c4b01c6001400c894e800b0044007801309ea312c2b8895318e6487c708811d10be453c07382bd0842004431686991a16343c0558eff0042047c40f8253000a3882010c1b70311007e00980670022003c4a98017098600744a882bd099e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31115 : (runProg 6 (evenMask 217) (s31115,get4 s31115 0) p31115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h64 h78 h79 h84 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have good : Claims4 f s31115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4648 u45 45) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z894 84),(R Z5517 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1845 99),(R Z6096 u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u121 Z2962 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4882 u45 45) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5626 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u42 Z2145 42),Z6298,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3357⟩,⟨⟨(R u42 Z456 42),(R Z5309 u127 127),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u121 Z1265 121),(R (R (R Z5728 u38 38) u45 45) u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2550 121),Z6502,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3594⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u31 Z1572 31),Z5855,(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨Z2827,(R Z6874 u108 108),Z2827,Z2827⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4796,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5540 u38 38) u93 93) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1922 u102 102),Z6148,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z3046 121),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4902 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5649 u127 127),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2238 u108 108),Z6348,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3425⟩,⟨⟨Z518,(R Z5334 u93 93),Z518,Z518⟩,⟨Z1340,(R (R Z5744 u38 38) u102 102),Z1340,Z1340⟩,⟨(R Z2612 u116 116),(R (R Z6554 u28 28) u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3691⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5438,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5872 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2855,(R Z6899 u116 116),Z2855,Z2855⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4820 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R Z5574 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6186,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1186,(R Z5682 u45 45),Z1186,Z1186⟩,⟨(R Z2346 u110 110),Z6402,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3489⟩,⟨⟨Z555,Z5360,Z555,Z555⟩,⟨Z1423,(R Z5806 u127 127),Z1423,Z1423⟩,⟨Z2674,Z6672,Z2674,Z2674⟩,Z3783⟩,⟨⟨Z803,Z5478,Z803,Z803⟩,⟨(R (R Z1759 u102 102) u106 106),Z5988,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7078 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4848 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,(R Z5597 u127 127),Z1046,Z1046⟩,⟨(R Z2078 u102 102),Z6240,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u126 Z3303 126)⟩,⟨⟨Z386,(R (R (R Z5267 u38 38) u102 102) u127 127),Z386,Z386⟩,⟨(R u84 Z1219 84),(R Z5701 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6450,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3531⟩,⟨⟨Z586,(R Z5397 u48 48),Z586,Z586⟩,⟨(R u31 Z1461 31),(R (R Z5831 u45 45) u127 127),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2758,Z6713,Z2758,Z2758⟩,Z3827⟩,⟨⟨(R u65 Z851 65),(R Z5498 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6036,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u57 Z2946 57),(R Z7488 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4691 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6108,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7683 u108 108) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4887 u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1108,(R Z5632 u48 48),Z1108,Z1108⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6308,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3375⟩,⟨⟨(R u78 Z477 78),Z5314,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1277 121),(R (R (R Z5732 u38 38) u48 48) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2564,Z6514,Z2564,Z2564⟩,Z3611⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5425 u93 93),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u31 Z1614 31),(R Z5859 u127 127),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2833,Z6885,Z2833,Z2833⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4804,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),(R Z5556 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1986 7),Z6160,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),(R Z7812 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z318 71),Z5205,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5655 u38 38) u45 45) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,Z6358,Z2250,Z2250⟩,Z3437⟩,⟨⟨Z535,Z5340,Z535,Z535⟩,⟨Z1370,(R (R (R Z5749 u38 38) u102 102) u127 127),Z1370,Z1370⟩,⟨(R Z2634 u35 35),(R Z6566 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3716⟩,⟨⟨Z775,(R Z5442 u127 127),Z775,Z775⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5960,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2864,(R Z6961 u28 28),Z2864,Z2864⟩,(R (R Z4272 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),(R Z5578 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6194 u28 28),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z343 7),(R Z5232 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,(R Z5688 u48 48),Z1198,Z1198⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z6410 u28 28),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3501⟩,⟨⟨Z564,(R (R (R Z5365 u38 38) u45 45) u102 102),Z564,Z564⟩,⟨(R u84 Z1428 84),Z5811,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2683,(R Z6684 u116 116),Z2683,Z2683⟩,Z3799⟩,⟨⟨(R u1 Z814 1),(R Z5482 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6006,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2907,(R Z7192 u28 28),Z2907,Z2907⟩,(R (R (R Z4380 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4854 u38 38) u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1070 u93 93),(R (R Z5602 u38 38) u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2082 u102 102),(R Z6254 u28 28),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u1 Z398 1),(R Z5289 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,(R Z5706 u127 127),Z1223,Z1223⟩,⟨(R (R Z2506 u108 108) u110 110),Z6472,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3548⟩,⟨⟨(R Z596 u108 108),Z5403,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5838 u48 48),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2769,(R Z6760 u108 108),Z2769,Z2769⟩,Z3833⟩,⟨⟨Z859,Z5503,Z859,Z859⟩,⟨Z1818,Z6048,Z1818,Z1818⟩,⟨(R u121 Z2950 121),(R (R Z7562 u108 108) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4511 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4725 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z905 84),(R Z5529 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1897 u45 45),Z6120,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3020 57),(R Z7727 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z290 78),Z4892,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1124,Z5640,Z1124,Z1124⟩,⟨(R Z2210 u35 35),Z6328,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3382⟩,⟨⟨(R Z490 u106 106),Z5323,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5736 u38 38) u48 48) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6524,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3620⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5429 u93 93),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1654 u95 95),Z5864,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2843,Z6889,Z2843,Z2843⟩,(R Z4020 u45 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R (R Z5562 u45 45) u93 93),Z958,Z958⟩,⟨(R u7 Z1997 7),Z6168,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7844 u108 108) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5211 u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R Z5660 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u42 Z2258 42),Z6370,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3445⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5347,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R Z1388 u95 95),(R (R Z5795 u45 45) u127 127),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u99 Z2658 99),(R Z6622 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3755⟩,⟨⟨(R Z783 u48 48),(R (R Z5455 u38 38) u102 102),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1704 65),Z5970,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2875 u127 127),Z6986,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4328 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4836,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5583 u93 93) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2061,Z6216,Z2061,Z2061⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z363 71),Z5243,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1206,(R (R Z5692 u48 48) u127 127),Z1206,Z1206⟩,⟨Z2429,Z6432,Z2429,Z2429⟩,Z3517⟩,⟨⟨Z573,(R (R Z5369 u38 38) u102 102),Z573,Z573⟩,⟨Z1433,(R (R Z5818 u45 45) u48 48),Z1433,Z1433⟩,⟨(R Z2692 u20 20),(R Z6692 u108 108),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3805⟩,⟨⟨(R u1 Z823 1),(R (R Z5487 u45 45) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1794 99),(R Z6014 u108 108),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2925 u116 116),(R (R Z7288 u108 108) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨Z185,(R (R (R Z4858 u38 38) u102 102) u127 127),Z185,Z185⟩,⟨(R Z1075 u93 93),(R (R Z5606 u38 38) u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6276,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3326⟩,⟨⟨(R u65 Z422 65),Z5299,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),(R (R Z5720 u38 38) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2518 57),(R Z6480 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3564⟩,⟨⟨(R Z620 u14 14),Z5409,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u31 Z1554 31),(R Z5844 u48 48),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u126 Z2803 126),Z6823,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3859⟩,⟨⟨Z882,(R Z5507 u127 127),Z882,Z882⟩,⟨Z1832,Z6058,Z1832,Z1832⟩,⟨(R u121 Z2954 121),(R Z7591 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4528 u38 38) u48 48) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,(R (R (R Z5536 u38 38) u93 93) u102 102),Z910,Z910⟩,⟨Z1914,Z6128,Z1914,Z1914⟩,⟨(R u57 Z3030 57),(R (R Z7746 u28 28) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4897 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1128,Z5644,Z1128,Z1128⟩,⟨(R u99 Z2230 99),(R Z6336 u108 108),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3388⟩,⟨⟨Z503,(R Z5327 u93 93),Z503,Z503⟩,⟨Z1336,(R (R Z5740 u38 38) u102 102),Z1336,Z1336⟩,⟨(R Z2607 u116 116),Z6532,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3661⟩,⟨⟨(R u7 Z714 7),Z5434,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1658,(R Z5868 u127 127),Z1658,Z1658⟩,⟨Z2850,Z6895,Z2850,Z2850⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4815 u38 38) u93 93) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),(R (R Z5568 u48 48) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2013 71),Z6178,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u7 Z335 7),Z5220,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z5676,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2336,Z6392,Z2336,Z2336⟩,Z3470⟩,⟨⟨Z548,(R Z5355 u45 45),Z548,Z548⟩,⟨(R Z1392 u95 95),(R (R Z5801 u48 48) u127 127),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2668,(R Z6658 u108 108),Z2668,Z2668⟩,Z3776⟩,⟨⟨(R u78 Z798 78),(R (R Z5459 u38 38) u102 102),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u42 Z1726 42),Z5978,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2884,Z7026,Z2884,Z2884⟩,Z4355⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4842 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,Z5589,Z1025,Z1025⟩,⟨Z2074,(R Z6226 u116 116),Z2074,Z2074⟩,(R u31 Z3231 31)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5260 u38 38) u45 45) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,(R Z5697 u127 127),Z1212,Z1212⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6442 u116 116),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3524⟩,⟨⟨Z578,Z5387,Z578,Z578⟩,⟨(R u84 Z1438 84),(R (R (R Z5822 u45 45) u48 48) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6704 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3823⟩,⟨⟨(R u65 Z843 65),Z5494,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1803 99),Z6026,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2929 u116 116),(R Z7413 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R (R Z4427 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4873,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5622,Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R Z6288 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨(R u65 Z430 65),Z5304,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5724 u38 38) u102 102) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2542 121),Z6490,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3570⟩,⟨⟨(R u78 Z632 78),Z5415,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u31 Z1562 31),(R Z5850 u48 48),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R u126 Z2816 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩,⟨⟨(R Z887 u20 20),(R Z5512 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1836,Z6080,Z1836,Z1836⟩,⟨(R u121 Z2958 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4591 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4651 u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z895,(R Z5518 u93 93),Z895,Z895⟩,⟨(R u99 Z1848 99),Z6100,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2963 121),Z7661,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4883 u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5628 u45 45),Z1103,Z1103⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6300,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3359⟩,⟨⟨(R u78 Z467 78),Z5310,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1270 121),(R (R (R Z5729 u38 38) u45 45) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2551 121),Z6504,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3608⟩,⟨⟨(R u78 Z683 78),(R Z5422 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u31 Z1574 31),(R Z5856 u127 127),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2828,(R Z6876 u116 116),Z2828,Z2828⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4799 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1923,Z6150,Z1923,Z1923⟩,⟨(R u121 Z3047 121),(R (R Z7765 u28 28) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4903 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),Z5650,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u42 Z2244 42),Z6350,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3427⟩,⟨⟨Z519,(R Z5335 u93 93),Z519,Z519⟩,⟨Z1341,(R (R Z5745 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2613,(R (R Z6556 u28 28) u108 108),Z2613,Z2613⟩,Z3696⟩,⟨⟨(R u7 Z723 7),Z5439,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5954,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2857,Z6900,Z2857,Z2857⟩,Z4255⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4823 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),(R Z5575 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6188,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5227 u45 45) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,(R Z5684 u45 45),Z1191,Z1191⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,Z3491⟩,⟨⟨Z557,Z5361,Z557,Z557⟩,⟨(R u84 Z1425 84),Z5807,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2677,(R Z6674 u108 108),Z2677,Z2677⟩,Z3789⟩,⟨⟨Z804,Z5479,Z804,Z804⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5990 u28 28),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7097 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4369 u93 93)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4850 u38 38) u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1049,(R (R Z5599 u38 38) u102 102),Z1049,Z1049⟩,⟨(R Z2079 u102 102),Z6244,(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u126 Z3304 126)⟩,⟨⟨Z387,(R Z5278 u48 48),Z387,Z387⟩,⟨(R u84 Z1220 84),Z5702,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6452,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3545⟩,⟨⟨Z589,(R Z5398 u48 48),Z589,Z589⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5832 u45 45),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2761,(R Z6738 u28 28),Z2761,Z2761⟩,Z3829⟩,⟨⟨(R u65 Z853 65),Z5499,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6040,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u57 Z2947 57),(R Z7491 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4719 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z902 84),(R (R Z5525 u48 48) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,Z6110,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7692 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4888 u48 48) u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1112,(R Z5635 u48 48),Z1112,Z1112⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6310 u28 28),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3376⟩,⟨⟨(R u78 Z478 78),(R (R Z5316 u38 38) u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1288,(R (R (R Z5733 u38 38) u48 48) u102 102),Z1288,Z1288⟩,⟨Z2576,Z6516,Z2576,Z2576⟩,Z3613⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5426 u93 93),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5860,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2836,Z6886,Z2836,Z2836⟩,(R Z3995 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4807,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z948 84),(R (R Z5558 u93 93) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1987 7),(R Z6162 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3060 121),(R (R Z7813 u108 108) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z321 71),Z5206,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R (R Z5656 u38 38) u48 48) u102 102),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2252,Z6360,Z2252,Z2252⟩,Z3439⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5341 u38 38) u102 102),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1375,(R (R Z5750 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u99 Z2651 99),(R Z6568 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3718⟩,⟨⟨(R Z779 u14 14),(R (R Z5443 u38 38) u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5962,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2872 u127 127),Z6965,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4830 u45 45),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2053 u38 38),(R Z6196 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z5234 u93 93) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,(R Z5689 u48 48),Z1202,Z1202⟩,⟨(R Z2426 u48 48),(R Z6412 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3503⟩,⟨⟨(R Z570 u28 28),(R (R (R Z5366 u38 38) u48 48) u102 102),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1429 84),Z5814,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2689 u20 20),Z6686,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3800⟩,⟨⟨(R u1 Z817 1),(R Z5483 u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6008,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2914,(R Z7198 u108 108),Z2914,Z2914⟩,(R (R Z4392 u45 45) u93 93)⟩⟩,⟨⟨⟨Z182,(R (R Z4855 u38 38) u102 102),Z182,Z182⟩,⟨Z1072,(R (R Z5603 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2083,(R Z6256 u28 28),Z2083,Z2083⟩,Z3317⟩,⟨⟨(R u65 Z415 65),(R (R Z5291 u45 45) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,(R Z5707 u127 127),Z1224,Z1224⟩,⟨(R u57 Z2509 57),Z6474,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3550⟩,⟨⟨(R Z597 u108 108),Z5405,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1544 126),(R Z5840 u48 48),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2770,(R Z6783 u28 28),Z2770,Z2770⟩,Z3835⟩,⟨⟨Z864,Z5504,Z864,Z864⟩,⟨Z1829,Z6052,Z1829,Z1829⟩,⟨(R u121 Z2951 121),(R Z7568 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4512 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4727 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z906 84),(R (R Z5531 u93 93) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1908,Z6122,Z1908,Z1908⟩,⟨(R u57 Z3021 57),(R (R Z7728 u108 108) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4893 u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1125,Z5641,Z1125,Z1125⟩,⟨Z2212,Z6330,Z2212,Z2212⟩,Z3384⟩,⟨⟨Z493,Z5324,Z493,Z493⟩,⟨Z1317,(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),Z1317,Z1317⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6526 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3633⟩,⟨⟨(R u7 Z707 7),(R (R Z5430 u93 93) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1655 u95 95),(R Z5865 u127 127),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2847,Z6890,Z2847,Z2847⟩,Z4027⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R (R Z5563 u45 45) u93 93),Z961,Z961⟩,⟨(R u71 Z2007 71),Z6172,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7849 u108 108) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5214 u45 45),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z5661 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2262,Z6380,Z2262,Z2262⟩,Z3446⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5348,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1389 u95 95),(R Z5796 u48 48),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u99 Z2659 99),Z6626,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3756⟩,⟨⟨(R u78 Z795 78),(R (R (R Z5456 u38 38) u45 45) u102 102),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1712,Z5972,Z1712,Z1712⟩,⟨(R Z2876 u127 127),(R Z6990 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4339 u45 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4837 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5585 u93 93) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2062,(R Z6218 u108 108),Z2062,Z2062⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z364 71),(R Z5246 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1207 u20 20),Z5693,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2432,(R Z6434 u108 108),Z2432,Z2432⟩,Z3519⟩,⟨⟨Z574,(R (R Z5370 u38 38) u102 102),Z574,Z574⟩,⟨(R u84 Z1434 84),(R (R Z5819 u45 45) u48 48),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2719,(R (R Z6694 u108 108) u116 116),Z2719,Z2719⟩,Z3806⟩,⟨⟨(R u1 Z825 1),(R Z5488 u48 48),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 Z1796 99),(R Z6016 u108 108),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2926 u116 116),(R Z7322 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4869 u48 48),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1076,(R (R (R Z5607 u38 38) u102 102) u127 127),Z1076,Z1076⟩,⟨(R u121 Z2121 121),(R Z6280 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3335⟩,⟨⟨(R u65 Z424 65),Z5301,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1228,(R (R Z5721 u38 38) u102 102),Z1228,Z1228⟩,⟨(R u121 Z2535 121),Z6484,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3566⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z5410,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u31 Z1556 31),(R (R Z5846 u48 48) u127 127),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R u126 Z2807 126),(R Z6840 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3860⟩,⟨⟨Z883,(R Z5508 u127 127),Z883,Z883⟩,⟨Z1833,Z6060,Z1833,Z1833⟩,⟨(R u121 Z2955 121),(R Z7592 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4535 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4783 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,(R (R (R Z5537 u38 38) u93 93) u102 102),Z915,Z915⟩,⟨(R Z1919 u102 102),(R Z6130 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3032 57),(R (R Z7757 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4898,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R Z5646 u127 127),Z1129,Z1129⟩,⟨(R u99 Z2232 99),Z6340,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3390⟩,⟨⟨Z514,(R Z5328 u93 93),Z514,Z514⟩,⟨Z1337,(R (R Z5741 u38 38) u102 102),Z1337,Z1337⟩,⟨(R Z2608 u116 116),(R Z6538 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R Z5435 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z5869,Z1659,Z1659⟩,⟨Z2851,Z6896,Z2851,Z2851⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4817 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z999 84),(R (R Z5569 u48 48) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6180,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u7 Z336 7),(R Z5221 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5677,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2342 u110 110),(R Z6394 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3471⟩,⟨⟨Z550,(R Z5356 u48 48),Z550,Z550⟩,⟨(R Z1393 u95 95),Z5802,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2669,Z6664,Z2669,Z2669⟩,Z3778⟩,⟨⟨(R u78 Z799 78),(R (R Z5460 u38 38) u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1735 u38 38),Z5980,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2885,(R (R Z7032 u108 108) u116 116),Z2885,Z2885⟩,Z4359⟩⟩,⟨⟨⟨Z141,Z4843,Z141,Z141⟩,⟨Z1032,(R Z5590 u45 45),Z1032,Z1032⟩,⟨Z2075,(R Z6228 u116 116),Z2075,Z2075⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5261 u38 38) u48 48) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),Z5698,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6444 u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3527⟩,⟨⟨Z580,(R Z5391 u45 45),Z580,Z580⟩,⟨(R u84 Z1440 84),(R Z5825 u45 45),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6708,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3824⟩,⟨⟨(R u65 Z845 65),Z5495,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1805 99),Z6028,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2930 u116 116),Z7428,(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R (R Z4428 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4874,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5623,Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z6292,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨(R u65 Z431 65),Z5305,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2544 121),Z6492,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3589⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5416 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u31 Z1563 31),(R (R Z5851 u48 48) u127 127),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R Z2821 u102 102),Z6858,(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3864⟩,⟨⟨(R Z888 u20 20),(R (R Z5513 u45 45) u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1837,Z6084,Z1837,Z1837⟩,⟨(R u121 Z2959 121),(R Z7596 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4596 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4668 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R Z5519 u93 93),Z897,Z897⟩,⟨(R u99 Z1851 99),Z6102,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z2964 121),(R Z7663 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4884 u48 48),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5629 u45 45),Z1105,Z1105⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6304,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3372⟩,⟨⟨Z469,(R Z5311 u127 127),Z469,Z469⟩,⟨(R u121 Z1271 121),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2556,Z6510,Z2556,Z2556⟩,Z3609⟩,⟨⟨(R u78 Z689 78),(R (R Z5423 u45 45) u93 93),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u31 Z1579 31),Z5857,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨Z2829,(R (R Z6879 u108 108) u116 116),Z2829,Z2829⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R (R Z5552 u48 48) u93 93),Z943,Z943⟩,⟨Z1977,Z6152,Z1977,Z1977⟩,⟨(R u121 Z3048 121),(R Z7808 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z316 7),Z5195,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z5651 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u42 Z2245 42),Z6354,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3428⟩,⟨⟨Z522,(R Z5337 u93 93),Z522,Z522⟩,⟨(R u31 Z1358 31),(R (R (R Z5746 u38 38) u102 102) u127 127),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2620,(R (R Z6562 u28 28) u116 116),Z2620,Z2620⟩,Z3708⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5440,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u65 Z1694 65),Z5956,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2858,Z6940,Z2858,Z2858⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4825 u93 93) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R (R Z5576 u93 93) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2023 71),Z6190,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z341 7),(R Z5230 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,(R (R Z5686 u45 45) u127 127),Z1196,Z1196⟩,⟨Z2418,Z6406,Z2418,Z2418⟩,Z3498⟩,⟨⟨Z559,(R Z5362 u127 127),Z559,Z559⟩,⟨Z1426,Z5808,Z1426,Z1426⟩,⟨Z2678,Z6680,Z2678,Z2678⟩,Z3793⟩,⟨⟨(R Z809 u79 79),(R Z5480 u127 127),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1761 u102 102),(R Z5992 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7112,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R (R Z4377 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4852 u38 38) u48 48) u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1053,(R (R (R Z5600 u38 38) u45 45) u102 102),Z1053,Z1053⟩,⟨(R Z2080 u102 102),Z6248,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u1 Z389 1),Z5283,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),(R Z5704 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6456 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3546⟩,⟨⟨(R Z594 u108 108),(R Z5400 u48 48),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1539 126),(R (R Z5834 u45 45) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2766,(R Z6744 u108 108),Z2766,Z2766⟩,Z3830⟩,⟨⟨(R u65 Z854 65),Z5500,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6044,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7510 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4468 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4720 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),(R Z5526 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1893 u38 38) u45 45),Z6114,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z3018,(R (R Z7693 u28 28) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z270 u38 38),Z4889,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1114,Z5638,Z1114,Z1114⟩,⟨Z2189,Z6318,Z2189,Z2189⟩,Z3378⟩,⟨⟨Z480,Z5318,Z480,Z480⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5734 u38 38) u48 48) u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6518 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3616⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5427 u93 93),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1649,(R Z5861 u127 127),Z1649,Z1649⟩,⟨Z2839,Z6887,Z2839,Z2839⟩,Z3997⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4808,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z950 84),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),(R Z6164 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z7814 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),(R Z5208 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z5657 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u42 Z2256 42),(R Z6362 u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3441⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5345 u48 48),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1376,(R (R (R Z5751 u38 38) u102 102) u127 127),Z1376,Z1376⟩,⟨(R u99 Z2655 99),Z6610,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3750⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5449,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5964,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2873 u127 127),Z6976,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5581 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z2055 u48 48),Z6202,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z5236 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),(R Z5690 u48 48),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2427 u45 45),Z6428,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3505⟩,⟨⟨(R Z571 u28 28),(R (R Z5367 u38 38) u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1431 84),(R Z5815 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2690 u20 20),Z6688,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3801⟩,⟨⟨(R u1 Z819 1),(R Z5484 u45 45),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u99 Z1792 99),Z6010,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2920,(R Z7217 u28 28),Z2920,Z2920⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4856 u38 38) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1073 u93 93),(R (R Z5604 u38 38) u102 102),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6264,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3318⟩,⟨⟨(R u65 Z418 65),(R Z5294 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),(R (R (R Z5718 u38 38) u48 48) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2512 57),Z6476,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3551⟩,⟨⟨(R Z598 u108 108),Z5406,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5841 u48 48),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2771,(R Z6789 u108 108),Z2771,Z2771⟩,Z3854⟩,⟨⟨Z871,(R Z5505 u127 127),Z871,Z871⟩,⟨Z1830,Z6054,Z1830,Z1830⟩,⟨(R u121 Z2952 121),(R Z7578 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4520 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,(R (R (R (R Z5534 u38 38) u45 45) u93 93) u102 102),Z907,Z907⟩,⟨Z1909,Z6124,Z1909,Z1909⟩,⟨(R u57 Z3022 57),(R Z7729 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4895,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1126,(R Z5642 u127 127),Z1126,Z1126⟩,⟨(R Z2213 u35 35),Z6332,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3385⟩,⟨⟨Z497,Z5325,Z497,Z497⟩,⟨Z1322,(R (R Z5738 u38 38) u102 102),Z1322,Z1322⟩,⟨Z2592,(R Z6528 u116 116),Z2592,Z2592⟩,Z3635⟩,⟨⟨(R u7 Z710 7),Z5431,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1656 u95 95),Z5866,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2848,(R Z6891 u28 28),Z2848,Z2848⟩,Z4039⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4812 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u67 67),(R (R (R Z5565 u45 45) u93 93) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6174,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7851 u108 108) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z5216,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1165 71),(R (R (R Z5662 u38 38) u102 102) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2332,Z6382,Z2332,Z2332⟩,Z3447⟩,⟨⟨Z546,(R Z5351 u127 127),Z546,Z546⟩,⟨(R Z1390 u95 95),(R Z5799 u48 48),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2661 u116 116),Z6628,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3757⟩,⟨⟨(R u78 Z796 78),(R (R (R Z5457 u38 38) u48 48) u102 102),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1715,Z5974,Z1715,Z1715⟩,⟨(R Z2877 u127 127),(R (R Z6999 u28 28) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4340 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4838 u38 38) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5586 u93 93) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2064,(R Z6220 u108 108),Z2064,Z2064⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z365 71),Z5253,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),Z5695,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2438,(R Z6436 u108 108),Z2438,Z2438⟩,Z3521⟩,⟨⟨Z575,(R (R (R Z5372 u38 38) u102 102) u127 127),Z575,Z575⟩,⟨(R u84 Z1435 84),(R (R Z5820 u45 45) u48 48),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2735,(R Z6698 u108 108),Z2735,Z2735⟩,Z3818⟩,⟨⟨(R u1 Z827 1),(R Z5490 u48 48),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 Z1797 99),Z6020,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2927 u116 116),Z7337,(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4870,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1077,(R Z5618 u48 48),Z1077,Z1077⟩,⟨(R u121 Z2123 121),Z6284,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3337⟩,⟨⟨(R u65 Z427 65),(R Z5302 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1232,(R (R Z5722 u38 38) u102 102),Z1232,Z1232⟩,⟨(R u121 Z2538 121),(R Z6486 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3568⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z5411 u127 127),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R u31 Z1557 31),(R Z5848 u48 48),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R u126 Z2809 126),(R Z6843 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3861⟩,⟨⟨Z884,(R Z5509 u93 93),Z884,Z884⟩,⟨Z1834,(R Z6062 u28 28),Z1834,Z1834⟩,⟨(R u121 Z2956 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4547 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4788 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R (R Z5538 u38 38) u93 93) u102 102),Z917,Z917⟩,⟨(R Z1920 u102 102),(R Z6132 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z3033 57),(R (R Z7761 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4900 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),Z5647,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 Z2233 99),(R Z6342 u116 116),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3422⟩,⟨⟨Z515,(R (R (R Z5329 u38 38) u93 93) u102 102),Z515,Z515⟩,⟨Z1338,(R (R (R Z5742 u38 38) u102 102) u127 127),Z1338,Z1338⟩,⟨(R Z2610 u116 116),(R Z6548 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3689⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5436 u48 48),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u1 Z1666 1),(R Z5870 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2852,(R Z6897 u108 108),Z2852,Z2852⟩,Z4207⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4818 u45 45) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1001 84),(R Z5572 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2018 71),Z6182,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u7 Z337 7),(R Z5222 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1177 u95 95),Z5678,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2344 u110 110),Z6398,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3472⟩,⟨⟨Z551,Z5357,Z551,Z551⟩,⟨Z1421,Z5804,Z1421,Z1421⟩,⟨Z2671,(R Z6666 u116 116),Z2671,Z2671⟩,Z3780⟩,⟨⟨(R u78 Z800 78),(R (R Z5461 u38 38) u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1741,Z5984,Z1741,Z1741⟩,⟨Z2888,(R Z7043 u28 28),Z2888,Z2888⟩,(R Z4365 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4846,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1038,(R Z5591 u48 48),Z1038,Z1038⟩,⟨Z2076,Z6232,Z2076,Z2076⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z369 71),(R (R Z5262 u38 38) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1215 84),Z5699,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2489,Z6446,Z2489,Z2489⟩,Z3528⟩,⟨⟨Z583,(R Z5394 u45 45),Z583,Z583⟩,⟨Z1443,(R (R Z5827 u45 45) u127 127),Z1443,Z1443⟩,⟨Z2746,(R Z6710 u116 116),Z2746,Z2746⟩,Z3825⟩,⟨⟨(R u65 Z847 65),Z5496,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1808 99),Z6030,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u57 Z2939 57),(R (R Z7449 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4437 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4875 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5624 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6294,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3353⟩,⟨⟨Z436,Z5307,Z436,Z436⟩,⟨(R u57 Z1245 57),(R (R (R Z5726 u38 38) u45 45) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2547 121),(R Z6494 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3591⟩,⟨⟨(R u78 Z679 78),(R Z5418 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u31 Z1566 31),(R (R Z5852 u48 48) u127 127),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2825,(R Z6859 u108 108),Z2825,Z2825⟩,Z3866⟩,⟨⟨(R u84 Z891 84),(R Z5515 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1838,(R Z6086 u108 108),Z1838,Z1838⟩,⟨(R u121 Z2960 121),(R (R Z7628 u108 108) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4619 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4683,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,(R (R Z5520 u93 93) u127 127),Z899,Z899⟩,⟨Z1857,Z6104,Z1857,Z1857⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7674 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4886 u48 48),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R (R Z5631 u45 45) u127 127),Z1106,Z1106⟩,⟨(R u42 Z2151 42),Z6306,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3373⟩,⟨⟨(R u78 Z472 78),(R Z5313 u93 93),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2560,Z6512,Z2560,Z2560⟩,Z3610⟩,⟨⟨(R u78 Z692 78),(R (R Z5424 u48 48) u93 93),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1606,Z5858,Z1606,Z1606⟩,⟨Z2830,Z6884,Z2830,Z2830⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4802 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),(R Z5553 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),(R Z6154 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),(R Z7810 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5197 u38 38) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5652 u127 127),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u42 Z2246 42),Z6356,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3433⟩,⟨⟨Z529,(R (R Z5339 u93 93) u127 127),Z529,Z529⟩,⟨Z1369,(R (R Z5747 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2626,(R (R Z6564 u28 28) u116 116),Z2626,Z2626⟩,Z3713⟩,⟨⟨Z758,Z5441,Z758,Z758⟩,⟨(R u65 Z1695 65),Z5958,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2863,(R Z6957 u116 116),Z2863,Z2863⟩,(R (R Z4271 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4827 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),(R Z5577 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2030,Z6192,Z2030,Z2030⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z342 7),(R Z5231 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R Z5687 u48 48),Z1197,Z1197⟩,⟨(R (R Z2423 u45 45) u48 48),Z6408,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3500⟩,⟨⟨Z561,(R (R Z5364 u38 38) u102 102),Z561,Z561⟩,⟨Z1427,(R Z5810 u127 127),Z1427,Z1427⟩,⟨Z2680,(R Z6682 u116 116),Z2680,Z2680⟩,Z3795⟩,⟨⟨Z811,(R (R Z5481 u45 45) u48 48),Z811,Z811⟩,⟨(R Z1762 u106 106),Z5998,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7133 u28 28) u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R (R Z4379 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4853 u38 38) u102 102),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1056,(R (R (R Z5601 u38 38) u48 48) u102 102),Z1056,Z1056⟩,⟨Z2081,Z6252,Z2081,Z2081⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5285 u45 45) u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,Z5705,Z1222,Z1222⟩,⟨(R Z2504 u110 110),Z6462,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3547⟩,⟨⟨(R Z595 u108 108),(R (R Z5402 u48 48) u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u126 Z1541 126),(R (R Z5836 u45 45) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2767,(R Z6754 u28 28),Z2767,Z2767⟩,Z3832⟩,⟨⟨(R u65 Z856 65),(R Z5502 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6046,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2949 121),(R Z7520 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4485 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4721,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R Z5527 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1894 u38 38),Z6118,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3019 57),(R Z7696 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z287 78),Z4891,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1123,Z5639,Z1123,Z1123⟩,⟨Z2196,Z6320,Z2196,Z2196⟩,Z3380⟩,⟨⟨(R u78 Z483 78),Z5321,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5735 u38 38) u48 48) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6520 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3619⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5428 u93 93),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1653 u95 95),(R Z5862 u127 127),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2842,Z6888,Z2842,Z2842⟩,Z3999⟩⟩,⟨⟨⟨Z35,Z4809,Z35,Z35⟩,⟨(R u84 Z952 84),(R (R Z5560 u45 45) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),Z6166,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3079,(R (R Z7838 u108 108) u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z325 71),Z5209,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5658 u38 38) u102 102),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u42 Z2257 42),(R Z6364 u28 28),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3443⟩,⟨⟨(R Z543 u67 67),Z5346,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1377,(R (R (R Z5752 u38 38) u102 102) u127 127),Z1377,Z1377⟩,⟨(R u99 Z2656 99),(R Z6614 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3754⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z5453 u127 127),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u65 Z1703 65),Z5968,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2874,(R Z6980 u116 116),Z2874,Z2874⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5582 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z2056 u38 38) u48 48),Z6212,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z362 71),Z5241,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),(R Z5691 u48 48),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2428,Z6430,Z2428,Z2428⟩,Z3506⟩,⟨⟨(R Z572 u28 28),(R (R Z5368 u38 38) u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1432,(R (R Z5817 u45 45) u48 48),Z1432,Z1432⟩,⟨(R Z2691 u20 20),(R Z6690 u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3803⟩,⟨⟨(R u1 Z821 1),(R Z5485 u45 45),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u99 Z1793 99),Z6012,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2924,(R (R Z7253 u28 28) u108 108),Z2924,Z2924⟩,(R Z4409 u93 93)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4857 u38 38) u102 102),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1074 u93 93),(R (R Z5605 u38 38) u102 102),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6272,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,Z3319⟩,⟨⟨(R u65 Z421 65),(R Z5296 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1226 84),(R (R Z5719 u38 38) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2515 57),(R Z6478 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3563⟩,⟨⟨Z599,(R Z5407 u127 127),Z599,Z599⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5842 u48 48) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2800 126),(R Z6808 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3858⟩,⟨⟨Z873,Z5506,Z873,Z873⟩,⟨Z1831,Z6056,Z1831,Z1831⟩,⟨(R u121 Z2953 121),(R Z7589 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4524 u38 38) u45 45) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4777 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),Z909,Z909⟩,⟨Z1911,Z6126,Z1911,Z1911⟩,⟨(R u57 Z3029 57),(R Z7743 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4896,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1127,Z5643,Z1127,Z1127⟩,⟨(R u99 Z2226 99),(R Z6334 u108 108),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3386⟩,⟨⟨Z500,(R Z5326 u127 127),Z500,Z500⟩,⟨Z1328,(R (R Z5739 u38 38) u102 102),Z1328,Z1328⟩,⟨Z2596,Z6530,Z2596,Z2596⟩,Z3658⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z5432 u38 38) u102 102),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1657 u95 95),(R Z5867 u127 127),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2849,Z6893,Z2849,Z2849⟩,(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4813 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R (R Z5566 u48 48) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2012 71),Z6176,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z334,Z5218,Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5673 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2334,(R Z6386 u108 108),Z2334,Z2334⟩,Z3469⟩,⟨⟨Z547,(R (R Z5352 u38 38) u102 102),Z547,Z547⟩,⟨Z1391,(R Z5800 u48 48),Z1391,Z1391⟩,⟨Z2667,Z6656,Z2667,Z2667⟩,Z3763⟩,⟨⟨(R u78 Z797 78),(R (R Z5458 u38 38) u102 102),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u42 Z1720 42),Z5976,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2878,(R Z7025 u116 116),Z2878,Z2878⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R Z5587 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2073,Z6224,Z2073,Z2073⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R u71 Z366 71),(R Z5257 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,Z5696,Z1210,Z1210⟩,⟨(R (R Z2451 u79 79) u127 127),Z6440,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3522⟩,⟨⟨Z577,(R Z5383 u48 48),Z577,Z577⟩,⟨(R u84 Z1437 84),(R (R Z5821 u45 45) u48 48),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6700 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3822⟩,⟨⟨(R u65 Z840 65),(R Z5491 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1799 99),(R Z6022 u116 116),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2928,(R (R Z7393 u108 108) u116 116),Z2928,Z2928⟩,Z4421⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4872,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1079,Z5619,Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z6286 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3341⟩,⟨⟨(R u65 Z428 65),Z5303,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5723 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u121 Z2541 121),(R Z6488 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3569⟩,⟨⟨(R Z625 u45 45),(R Z5414 u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u31 Z1560 31),(R (R Z5849 u48 48) u127 127),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R u126 Z2813 126),(R (R Z6844 u28 28) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3862⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5510 u38 38) u93 93) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1835,Z6072,Z1835,Z1835⟩,⟨(R u121 Z2957 121),(R Z7594 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4548 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4790,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5539 u38 38) u93 93) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1921 u102 102),Z6138,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z3034 57),(R Z7762 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4901,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),Z5648,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 Z2235 99),(R Z6344 u116 116),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3424⟩,⟨⟨Z517,(R (R Z5333 u48 48) u93 93),Z517,Z517⟩,⟨Z1339,(R (R Z5743 u38 38) u102 102),Z1339,Z1339⟩,⟨Z2611,(R Z6550 u28 28),Z2611,Z2611⟩,Z3690⟩,⟨⟨(R u7 Z720 7),Z5437,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),(R Z5871 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2854,Z6898,Z2854,Z2854⟩,Z4240⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4819 u48 48) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R Z5573 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2019 71),Z6184,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u7 Z338 7),(R Z5223 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5679 u127 127),Z1182,Z1182⟩,⟨(R Z2345 u110 110),Z6400,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3475⟩,⟨⟨Z553,Z5358,Z553,Z553⟩,⟨(R u84 Z1422 84),Z5805,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2672,(R Z6668 u116 116),Z2672,Z2672⟩,Z3782⟩,⟨⟨Z802,(R (R (R Z5463 u38 38) u102 102) u127 127),Z802,Z802⟩,⟨Z1754,Z5986,Z1754,Z1754⟩,⟨Z2897,(R Z7049 u108 108),Z2897,Z2897⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨Z163,Z4847,Z163,Z163⟩,⟨Z1044,Z5592,Z1044,Z1044⟩,⟨(R Z2077 u102 102),Z6236,(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z5265 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1217,Z5700,Z1217,Z1217⟩,⟨Z2490,Z6448,Z2490,Z2490⟩,Z3530⟩,⟨⟨Z584,(R (R Z5396 u45 45) u127 127),Z584,Z584⟩,⟨(R u31 Z1458 31),(R Z5829 u45 45),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2757,(R Z6712 u116 116),Z2757,Z2757⟩,Z3826⟩,⟨⟨(R u65 Z849 65),Z5497,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6032,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u57 Z2941 57),(R Z7483 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4441 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4880 u45 45),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5625 u45 45) u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6296,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3355⟩,⟨⟨Z440,Z5308,Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R (R Z5727 u38 38) u45 45) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2548 121),(R Z6496 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3593⟩,⟨⟨(R u78 Z680 78),(R Z5419 u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u31 Z1569 31),Z5854,(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨Z2826,(R Z6861 u116 116),Z2826,Z2826⟩,Z3868⟩,⟨⟨(R u84 Z892 84),(R Z5516 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1842 u35 35),(R Z6094 u116 116),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u121 Z2961 121),(R Z7641 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4627 u45 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31115 ok31115)
