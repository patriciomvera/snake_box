import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s19750 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855419025868775440412) (lf 90117) (lf 90117)) (node (lf 99517413499013) (lf 101165405372442) (lf 99517413499013) (lf 99517413499013)) (lf 1728595) (lf 3522869)) (node (node (lf 1269899) (lf 981884780365316150) (lf 1269899) (lf 1269899)) (lf 7449485359) (lf 57731139264549) (lf 3219847)) (node (node (lf 14161191059) (lf 119855223881804) (lf 14161191059) (lf 14161191059)) (lf 1107986125593821334) (lf 16175194319) (lf 981884780365135883)) (node (node (lf 846764701413228684) (lf 7674566185375712411656) (lf 846764701413228684) (lf 846764701413228684)) (lf 1630279) (lf 3293443) (lf 126452897923174))) (node (node (node (lf 1335431) (lf 94563100737580) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 936849888703545382) (lf 11879637157) (lf 11879637157)) (lf 12618104422856248573974) (lf 3162439)) (node (node (lf 647199) (lf 105558217064506) (lf 647199) (lf 647199)) (lf 62125695672337) (lf 108203214782563847118798918) (lf 125353386082328)) (node (node (lf 12147990677) (lf 1026940568519524438) (lf 12147990677) (lf 12147990677)) (lf 8523358267) (lf 132507057660081) (lf 119856096297018)) (node (node (lf 14966595743) (lf 828743704692031500) (lf 14966595743) (lf 14966595743)) (lf 1712325) (lf 3244301) (lf 125351037075480))) (node (node (node (lf 4630814725) (lf 1080958476085887020) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1071971072872398928) (lf 1400875) (lf 1400875)) (lf 53332690034775) (lf 3342685)) (node (node (lf 1695919) (lf 119853210615866) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 66527500755045) (lf 810742494416699403)) (node (node (lf 13745439023113) (lf 119854821277786) (lf 13745439023113) (lf 13745439023113)) (lf 106115288670369) (lf 1859763) (lf 1080969472745799744)) (node (node (lf 88521290514576) (lf 675621314945531924) (lf 88521290514576) (lf 88521290514576)) (lf 5436448781) (lf 3293463) (lf 8043555121041219354652))) (node (node (node (lf 1368199) (lf 981883683269722164) (lf 1368199) (lf 1368199)) (lf 97318390292645) (lf 6510223393) (lf 3285391)) (node (node (lf 14026940557) (lf 105561169952832) (lf 14026940557) (lf 14026940557)) (lf 828761849185206420) (lf 1974509) (lf 98961147199499)) (node (node (lf 8043492070650799079562) (lf 1080989263351119972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 15235326147) (lf 25233924214) (lf 9060679766)) (node (node (lf 15235113123) (lf 828750302432985110) (lf 15235113123) (lf 15235113123)) (lf 16040730831) (lf 3309863) (lf 85770363158556)))) (node (node (node (node (lf 155659) (lf 1080949679992864796) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 891813892027105312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1794259) (lf 3391803)) (node (node (lf 80999653353768227677749252) (lf 1080963973643862070) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 385063) (lf 1603338648727339044) (lf 3408255)) (node (node (lf 12013756563) (lf 8053850188) (lf 12013756563) (lf 12013756563)) (lf 12953526453) (lf 1974385) (lf 1026920779659116598)) (node (node (lf 2214846491) (lf 8191102041038283653128) (lf 2214846491) (lf 2214846491)) (lf 12027736550504854511622) (lf 3482023) (lf 98961147199512))) (node (node (node (lf 1597603) (lf 864785691555921964) (lf 1597603) (lf 1597603)) (node (lf 11879637129) (lf 8191246172719034187814) (lf 11879637129) (lf 11879637129)) (lf 122060489244874) (lf 3293511)) (node (node (lf 1187975) (lf 119852807847994) (lf 1187975) (lf 1187975)) (lf 11216124835161333678096) (lf 127008828350631) (lf 9060728856)) (node (node (lf 47830433718291) (lf 125351037239382) (lf 47830433718291) (lf 47830433718291)) (lf 3959873583) (lf 1085498367919390896) (lf 9328918586)) (node (node (lf 1318945) (lf 7674512144379207122956) (lf 1318945) (lf 1318945)) (lf 114362498449544) (lf 3162383) (lf 6443155480))) (node (node (node (lf 10000375941) (lf 98961147248692) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 999907975907491910) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 69825498701855) (lf 3318163)) (node (node (lf 2214731789) (lf 8053850170) (lf 2214731789) (lf 2214731789)) (lf 12148170899) (lf 1621361844068098150) (lf 94567060308012)) (node (node (lf 1261021641035644936) (lf 1080983765792981082) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1153027620096901296) (lf 8523817079) (lf 9060401228)) (node (node (lf 1335331) (lf 8191075026037589147668) (lf 1335331) (lf 1335331)) (lf 5436465223) (lf 3195163) (lf 810733701276532764))) (node (node (node (lf 9739988966106397196292) (lf 98964503003188) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 97318390243469) (lf 6778806339) (lf 3482023)) (node (node (lf 11879587985) (lf 981890278326222912) (lf 11879587985) (lf 11879587985)) (lf 3691307031) (lf 16175177901) (lf 98962489376779)) (node (node (lf 18143888236565) (lf 131949852033136) (lf 18143888236565) (lf 18143888236565)) (lf 14161633475) (lf 1941693) (lf 119856096542810)) (node (node (lf 55528894341157) (lf 828753600967917590) (lf 55528894341157) (lf 55528894341157)) (lf 14966972615) (lf 3244331) (lf 8855301932278463594524)))) (node (node (node (node (lf 548883) (lf 1026906485403975708) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 8191246169420499304480) (lf 11745419427) (lf 11745419427)) (lf 14698569875) (lf 3350935)) (node (node (lf 6346382602072256233604) (lf 100064014549046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 11879702695) (lf 125909249589412) (lf 85770966892568)) (node (node (lf 29138736029715) (lf 125352379449420) (lf 29138736029715) (lf 29138736029715)) (lf 12953559221) (lf 62129454063665) (lf 100064618807350)) (node (node (lf 2080595991) (lf 101164197412872) (lf 2080595991) (lf 2080595991)) (lf 15503843527) (lf 3178761) (lf 100064014286872))) (node (node (node (lf 1409359877) (lf 94564443062316) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 999892582744703018) (lf 12416491657) (lf 12416491657)) (lf 794715) (lf 3244363)) (node (node (lf 1302667) (lf 131948912148538) (lf 1302667) (lf 1302667)) (lf 16174686381) (lf 135805189808295) (lf 85771235721244)) (node (node (lf 84023517438318590189256710) (lf 8456503382) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8523309087) (lf 974899) (lf 8456192011)) (node (node (lf 35736342700049) (lf 828744804203675660) (lf 35736342700049) (lf 35736342700049)) (lf 13893198019) (lf 3293455) (lf 8456421400))) (node (node (node (lf 13221798021) (lf 981883680853688372) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 105785658228184424664121374) (lf 3391845)) (node (node (lf 3288473609) (lf 125352782102586) (lf 3288473609) (lf 3288473609)) (lf 169328347856932) (lf 16040878251) (lf 94567060668460)) (node (node (lf 85231410240267290920763402) (lf 125352379449440) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1597507) (lf 8523800679) (lf 126450682920971)) (node (node (lf 11208532131) (lf 936849887495585812) (lf 11208532131) (lf 11208532131)) (lf 6375989323) (lf 3178785) (lf 8043600157037493141532))) (node (node (node (lf 1122437) (lf 100060658876470) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 15369789635) (lf 3375481)) (node (node (lf 1204243) (lf 1080969471202164800) (lf 1204243) (lf 1204243)) (lf 135802102669479) (lf 62129856897071) (lf 1080962875676033076)) (node (node (lf 2214830101) (lf 666607518621007880) (lf 2214830101) (lf 2214830101)) (lf 55530505150531) (lf 17248952513) (lf 9329115232)) (node (node (lf 11611185315) (lf 999900282413105174) (lf 11611185315) (lf 11611185315)) (lf 62128917192781) (lf 3178801) (lf 1026906483658948636)))) (node (node (node (node (lf 1138821) (lf 8486313016404165951532) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 828759099599880230) (lf 15503581351) (lf 15503581351)) (lf 52232641470535) (lf 3178821)) (node (node (lf 253969) (lf 1080963973644025910) (lf 253969) (lf 253969)) (lf 16040452263) (lf 61029942616103) (lf 105562176487448)) (node (node (lf 99516339626131) (lf 126452293746764) (lf 99516339626131) (lf 99516339626131)) (lf 12685058205) (lf 132507192107185) (lf 105562176487482)) (node (node (lf 6375596055) (lf 6051198665889813790732) (lf 6375596055) (lf 6375596055)) (lf 13356277897) (lf 3293449) (lf 8456192024))) (node (node (node (lf 2483134469) (lf 94566053675052) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 999907981276201030) (lf 96768164659336) (lf 96768164659336)) (lf 794653) (lf 3244369)) (node (node (lf 1433735) (lf 6443155514) (lf 1433735) (lf 1433735)) (lf 16174686353) (lf 1108012517094375590) (lf 1026906486007955484)) (node (node (lf 100065692762246) (lf 8456699990) (lf 100065692762246) (lf 100065692762246)) (lf 1581121) (lf 2023651) (lf 105562176667712)) (node (node (lf 87046200935750735069642768) (lf 999900281742016524) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 44535388921869) (lf 3162391) (lf 131948912312344))) (node (node (node (lf 319495) (lf 1080962874132234292) (lf 319495) (lf 319495)) (lf 26941055082509) (lf 122610177917086) (lf 3457383)) (node (node (lf 5436219409) (lf 105559559340096) (lf 5436219409) (lf 5436219409)) (lf 99517816152213) (lf 130857723248810) (lf 98965106671668)) (node (node (lf 87421711769747) (lf 126452293746784) (lf 87421711769747) (lf 87421711769747)) (lf 5033746499) (lf 16577781943) (lf 8456339463)) (node (node (lf 11476983971) (lf 8191246162823429537812) (lf 11476983971) (lf 11476983971)) (lf 7449862223) (lf 3162407) (lf 85767007715356))) (node (node (node (lf 221195) (lf 864791189114060854) (lf 221195) (lf 221195)) (lf 1433647) (lf 15504007331) (lf 3473785)) (node (node (lf 3422773267) (lf 1026940568519524428) (lf 3422773267) (lf 3422773267)) (lf 1107986675685277862) (lf 13503521126143398363182) (lf 864791188308672523)) (node (node (lf 86322065875085) (lf 675614717875765256) (lf 86322065875085) (lf 86322065875085)) (lf 1459221259950268420) (lf 3195139) (lf 125353386246244)) (node (node (lf 11611185285) (lf 828753601236353050) (lf 11611185285) (lf 11611185285)) (lf 12396716473473078771728) (lf 3326257) (lf 85770363306012))))) (node (node (node (node (node (lf 155653) (lf 981870488727535644) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 999883786651680794) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6107619411) (lf 3359031)) (node (node (lf 1400971) (lf 100062001201206) (lf 1400971) (lf 1400971)) (lf 3154468903) (lf 55531981545509) (lf 3416479)) (node (node (lf 10403111059) (lf 125351037239372) (lf 10403111059) (lf 10403111059)) (lf 106115288719541) (lf 16175194287) (lf 981884783653765174)) (node (node (lf 846763051944411276) (lf 8191075019440519381000) (lf 846763051944411276) (lf 846763051944411276)) (lf 56630687883331) (lf 3318163) (lf 131950456012912))) (node (node (node (lf 1204363) (lf 94564442914860) (lf 1204363) (lf 1204363)) (node (lf 12416508069) (lf 999900283486847014) (lf 12416508069) (lf 12416508069)) (lf 1794139) (lf 3211591)) (node (node (lf 647215) (lf 105558888153146) (lf 647215) (lf 647215)) (lf 62126769446929) (lf 108203214782563847118798886) (lf 126452897726488)) (node (node (lf 12147925125) (lf 1035947767908483158) (lf 12147925125) (lf 12147925125)) (lf 4362526767) (lf 141303419117745) (lf 6442926087)) (node (node (lf 10671579287) (lf 7231790286609372577804) (lf 10671579287) (lf 10671579287)) (lf 14027366537) (lf 3260685) (lf 126450682920984))) (node (node (node (lf 9463472261) (lf 94566456492076) (lf 9463472261) (lf 9463472261)) (node (lf 32438613270563) (lf 122058139566174) (lf 32438613270563) (lf 32438613270563)) (lf 69825498701915) (lf 3162463)) (node (node (lf 7600842271574581133446) (lf 125351037239354) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 3557187603) (lf 66528037642343) (lf 819749693805658123)) (node (node (lf 18143619768329) (lf 119855223930970) (lf 18143619768329) (lf 18143619768329)) (lf 141300197695649) (lf 1728691) (lf 105562176946240)) (node (node (lf 105563922088092) (lf 6125039689778361270292) (lf 105563922088092) (lf 105563922088092)) (lf 5167947789) (lf 3326231) (lf 774704904257503260))) (node (node (node (lf 1630343) (lf 1026919677798645812) (lf 1630343) (lf 1630343)) (lf 97318390292621) (lf 1585320401457250336) (lf 3309935)) (node (node (lf 10805715081) (lf 105561572606016) (lf 10805715081) (lf 10805715081)) (lf 846776247694688404) (lf 1941733) (lf 98965106901044)) (node (node (lf 981870491076804746) (lf 125352782266468) (lf 981870491076804746) (lf 981870491076804746)) (lf 13624729795) (lf 25233924200) (lf 9060728918)) (node (node (lf 8338730055520019054755) (lf 7305631311597431685142) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13893198023) (lf 3326247) (lf 864776895462899740)))) (node (node (node (node (lf 286731) (lf 85769960816668) (lf 286731) (lf 286731)) (node (lf 10847144912192639614982) (lf 999900283084193824) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1728707) (lf 3211583)) (node (node (lf 81000833945388945089052676) (lf 100063611813942) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 7449468967) (lf 1603338648727093284) (lf 3441023)) (node (node (lf 14161240211) (lf 8456503372) (lf 14161240211) (lf 14161240211)) (lf 105565532897460) (lf 62129856913489) (lf 1035927978913873974)) (node (node (lf 2214846487) (lf 891813890416492552) (lf 2214846487) (lf 2214846487)) (lf 98531217821735768159698950) (lf 3514795) (lf 100059450884120))) (node (node (node (lf 7158066364012550996100) (lf 864785692898099244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 999890383721447462) (lf 12416508041) (lf 12416508041)) (lf 122060489244826) (lf 3342663)) (node (node (lf 1302673) (lf 6443073594) (lf 1302673) (lf 1302673)) (lf 12953460911) (lf 135805726941383) (lf 810733703893778460)) (node (node (lf 47830836387863) (lf 126450683084886) (lf 47830836387863) (lf 47830836387863)) (lf 3959873567) (lf 1153054011731607728) (lf 125351036928011)) (node (node (lf 35736342749209) (lf 8191020978444014092300) (lf 35736342749209) (lf 35736342749209)) (lf 99739700883462732043010058) (lf 3211535) (lf 125351037157400))) (node (node (node (lf 11074117765) (lf 98962489425972) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 8781650087062056714310) (lf 11745468587) (lf 11745468587)) (lf 52232909938767) (lf 3490145)) (node (node (lf 3288473613) (lf 8456503354) (lf 3288473613) (lf 3288473613)) (lf 12282388643) (lf 16040960227) (lf 94563100622859)) (node (node (lf 1261025489527685128) (lf 119855224127578) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1153027620096901280) (lf 8121147495) (lf 119856096297036)) (node (node (lf 2617548835) (lf 720657311219318804) (lf 2617548835) (lf 2617548835)) (lf 6376005711) (lf 3244315) (lf 819740897981153308))) (node (node (node (lf 1188959098322862084) (lf 1035926878395613236) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 130304007577741) (lf 6778806307) (lf 3359091)) (node (node (lf 14027071633) (lf 981890280339488832) (lf 14027071633) (lf 14027071633)) (lf 11437512780695877238806) (lf 1957999) (lf 98965375418420)) (node (node (lf 18143888236557) (lf 5460866824533992112136) (lf 18143888236557) (lf 18143888236557)) (lf 15235375299) (lf 17181802684) (lf 125351037239307)) (node (node (lf 55528357404677) (lf 8191102048734865047574) (lf 55528357404677) (lf 55528357404677)) (lf 16040714439) (lf 3309867) (lf 864776898818342940)))) (node (node (node (node (lf 548899) (lf 1035913684256079900) (lf 548899) (lf 548899)) (node (lf 12282290339) (lf 828753601907441700) (lf 12282290339) (lf 12282290339)) (lf 1728661) (lf 3440961)) (node (node (lf 702640716170477700) (lf 981884780768084022) (lf 702640716170477700) (lf 702640716170477700)) (lf 16040468655) (lf 129757741613220) (lf 98965106622488)) (node (node (lf 29139004497941) (lf 125352782102604) (lf 29139004497941) (lf 29139004497941)) (lf 12953559213) (lf 1657386792662138960) (lf 100064618856502)) (node (node (lf 253979) (lf 5534689831825006821388) (lf 253979) (lf 253979)) (lf 1035941177349128326) (lf 3211529) (lf 105557411708952))) (node (node (node (lf 2483101701) (lf 1026915279751970860) (lf 2483101701) (lf 2483101701)) (node (lf 12416589961) (lf 999900284157935664) (lf 12416589961) (lf 12416589961)) (lf 745549) (lf 3342667)) (node (node (lf 1433739) (lf 8053686330) (lf 1433739) (lf 1433739)) (lf 132504104607917) (lf 1108016365720846534) (lf 981870490002604060)) (node (node (lf 84023517546408279781031942) (lf 125352782102614) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8523276335) (lf 811059) (lf 9329164346)) (node (node (lf 53328528744465) (lf 828753600296828940) (lf 53328528744465) (lf 53328528744465)) (lf 14698504387) (lf 3326223) (lf 119853210615832))) (node (node (node (lf 1105927) (lf 98962489573428) (lf 1105927) (lf 1105927)) (lf 26941055131685) (lf 14967062734) (lf 3457381)) (node (node (lf 5435957257) (lf 131949851967546) (lf 5435957257) (lf 5435957257)) (lf 169328347856916) (lf 16040681643) (lf 94566456066059)) (node (node (lf 85232590831888008332066826) (lf 125352782102624) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 4765294659) (lf 8523800663) (lf 131950724382796)) (node (node (lf 11476967587) (lf 999900282278887444) (lf 11476967587) (lf 11476967587)) (lf 7449731147) (lf 3244321) (lf 819740900531290140))) (node (node (node (lf 1187977) (lf 100061329965110) (lf 1187977) (lf 1187977)) (lf 8707655931444491223180) (lf 15369789603) (lf 3408249)) (node (node (lf 1543675923) (lf 105561170116672) (lf 1543675923) (lf 1543675923)) (lf 100617327796375) (lf 69826572574799) (lf 98965107179572)) (node (node (lf 2214830093) (lf 5903633718300100444168) (lf 2214830093) (lf 2214830093)) (lf 1459208065340948484) (lf 17248944320) (lf 9060728928)) (node (node (lf 12148056227) (lf 101165136936982) (lf 12148056227) (lf 12148056227)) (lf 62128917192721) (lf 3211569) (lf 1035913683047907356)))) (node (node (node (node (lf 1204357) (lf 810742499382820908) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 882806693175001126) (lf 15503646887) (lf 15503646887)) (lf 47834326425623) (lf 3195205)) (node (node (lf 385041) (lf 100063611977782) (lf 385041) (lf 385041)) (lf 1450033) (lf 57731273252903) (lf 9060319256)) (node (node (lf 10537312403) (lf 131949449314380) (lf 10537312403) (lf 10537312403)) (lf 12684992669) (lf 141303419363537) (lf 105557411708939)) (node (node (lf 778271) (lf 6124985642184786214924) (lf 778271) (lf 778271)) (lf 1712327) (lf 3326217) (lf 105561572507672))) (node (node (node (lf 4630618117) (lf 94566456328236) (lf 4630618117) (lf 4630618117)) (node (lf 101166211170440) (lf 108864000032838) (lf 101166211170440) (lf 101166211170440)) (lf 630813) (lf 3260753)) (node (node (lf 1695879) (lf 125351037157434) (lf 1695879) (lf 1695879)) (lf 8855301943827497320592) (lf 1108016365720617126) (lf 1035913685262712860)) (node (node (lf 100066162565254) (lf 1026940568519573594) (lf 100066162565254) (lf 100066162565254)) (lf 4362477601) (lf 2023635) (lf 981890280943468608)) (node (node (lf 106113677910173) (lf 101164465848332) (lf 106113677910173) (lf 106113677910173)) (lf 42336231399437) (lf 3211543) (lf 8456503320))) (node (node (node (lf 581639) (lf 98964502839348) (lf 581639) (lf 581639)) (lf 1351106279510458404) (lf 14966964382) (lf 3309929)) (node (node (lf 9731940489) (lf 1026926274868248640) (lf 9731940489) (lf 9731940489)) (lf 103915996881045) (lf 130857723052202) (lf 98959939239947)) (node (node (lf 120407194837147) (lf 131949851967584) (lf 120407194837147) (lf 120407194837147)) (lf 13356277955) (lf 16577773750) (lf 9060728908)) (node (node (lf 12013854883) (lf 6051252714582900473878) (lf 12013854883) (lf 12013854883)) (lf 14027448523) (lf 3211559) (lf 981870486714007580))) (node (node (node (lf 352267) (lf 864791189785149494) (lf 352267) (lf 352267)) (lf 3288719403) (lf 1859779) (lf 3506553)) (node (node (lf 10134659219) (lf 1035947767908483148) (lf 10134659219) (lf 10134659219)) (lf 1107986675685277846) (lf 110621361578709332299202606) (lf 864791193341919286)) (node (node (lf 88521223348365) (lf 6125039683181291503624) (lf 88521223348365) (lf 88521223348365)) (lf 1614019) (lf 3227907) (lf 125352782102539)) (node (node (lf 15369347237) (lf 828755800259641370) (lf 15369347237) (lf 15369347237)) (lf 16174948559) (lf 3375413) (lf 1080949679992782876))))) (node (node (node (node (node (lf 286725) (lf 1026906483659112476) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 828753601639006240) (lf 1368103) (lf 1368103)) (lf 5839151171) (lf 3522871)) (node (node (lf 1663115) (lf 1026920777310109750) (lf 1663115) (lf 1663115)) (lf 385067) (lf 57731139018789) (lf 3359103)) (node (node (lf 12013723795) (lf 126450683084876) (lf 12013723795) (lf 12013723795)) (lf 12416639157) (lf 16040911055) (lf 100064618610742)) (node (node (lf 846764701413179532) (lf 720650714149552136) (lf 846764701413179532) (lf 846764701413179532)) (lf 12027664488512300269574) (lf 3326211) (lf 9060728952))) (node (node (node (lf 1335443) (lf 1026915279751823404) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 101166210678822) (lf 11208532105) (lf 11208532105)) (lf 52232909840411) (lf 3227975)) (node (node (lf 81605370723245044590002182) (lf 105559559241786) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 11215908654132681342992) (lf 131407143526599) (lf 131950455947288)) (node (node (lf 810733704834072708) (lf 1080983764853276758) (lf 810733704834072708) (lf 810733704834072708)) (lf 8523358263) (lf 1153054011731837136) (lf 9060483130)) (node (node (lf 14966579355) (lf 7305577262904345001996) (lf 14966579355) (lf 14966579355)) (lf 1613961) (lf 3293453) (lf 8053686296))) (node (node (node (lf 10000343173) (lf 819754093328646196) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 1071978769453793374) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 69825498701911) (lf 3244383)) (node (node (lf 1187857) (lf 126450683084858) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 66528037642341) (lf 94561892663307)) (node (node (lf 18143619751945) (lf 1026940570264436826) (lf 18143619751945) (lf 18143619751945)) (lf 141300197630113) (lf 135255098540210) (lf 105562176995392)) (node (node (lf 105563922088080) (lf 828750302298767380) (lf 105563922088080) (lf 105563922088080)) (lf 1695823) (lf 3490073) (lf 810733699934355484))) (node (node (node (lf 1122313) (lf 1080962874132398132) (lf 1122313) (lf 1122313)) (lf 95119232770189) (lf 1859683) (lf 3342703)) (node (node (lf 11879456905) (lf 1080969471202082880) (lf 11879456905) (lf 11879456905)) (lf 846777897163456660) (lf 1941677) (lf 981883683873701940)) (node (node (lf 981871590588432522) (lf 1080990362862747750) (lf 981871590588432522) (lf 981871590588432522)) (lf 14161600707) (lf 2105581) (lf 8456421387)) (node (node (lf 1351717) (lf 8191075027137100775446) (lf 1351717) (lf 1351717)) (lf 14966972619) (lf 3162411) (lf 8043645193033766928412)))) (node (node (node (node (lf 548875) (lf 85770363469852) (lf 548875) (lf 548875)) (node (lf 10847144912193109417990) (lf 101165808025632) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1728659) (lf 3277119)) (node (node (lf 81000834017446539126980612) (lf 100064014467126) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 909359) (lf 129757741859012) (lf 9060679691)) (node (node (lf 7748434236364146507923) (lf 1035953265466703948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959775259) (lf 62129856913457) (lf 1080963975187660854)) (node (node (lf 270367) (lf 936849886690279432) (lf 270367) (lf 270367)) (lf 13893165251) (lf 3547567) (lf 864791188308672536))) (node (node (node (lf 1089541) (lf 94563771973676) (lf 1089541) (lf 1089541)) (node (lf 12416589989) (lf 999900283755282474) (lf 12416589989) (lf 12416589989)) (lf 122060489179290) (lf 3162443)) (node (node (lf 1433745) (lf 125351037075514) (lf 1433745) (lf 1433745)) (lf 16174686383) (lf 135805726941351) (lf 819740903148535836)) (node (node (lf 47832447000599) (lf 131948912312406) (lf 47832447000599) (lf 47832447000599)) (lf 8523309111) (lf 1153054011597390000) (lf 9060679738)) (node (node (lf 35736342732825) (lf 666609717644263436) (lf 35736342732825) (lf 35736342732825)) (lf 12175202411205714526218) (lf 3244303) (lf 126450683002904))) (node (node (node (lf 13221601413) (lf 864790089602433076) (lf 13221601413) (lf 13221601413)) (node (lf 11611234467) (lf 1071978764487688286) (lf 11611234467) (lf 11611234467)) (lf 69825364451415) (lf 3514795)) (node (node (lf 5435957261) (lf 1035953265466703930) (lf 5435957261) (lf 5435957261)) (lf 12282388627) (lf 16040960203) (lf 94567328743468)) (node (node (lf 1261025489527668744) (lf 1035953265466703968) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1153027619828400288) (lf 8121147479) (lf 9328918604)) (node (node (lf 2885984291) (lf 828753600833699860) (lf 2885984291) (lf 2885984291)) (lf 7449747535) (lf 3277083) (lf 7084369465202851627036))) (node (node (node (lf 1188963496369373188) (lf 1080962874669400116) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 130303739076749) (lf 15504023779) (lf 3391859)) (node (node (lf 14027202705) (lf 1026926274868412480) (lf 14027202705) (lf 14027202705)) (lf 101717107957927) (lf 69826572574823) (lf 1026919677798285323)) (node (node (lf 15944730714125) (lf 828743704423596040) (lf 15944730714125) (lf 15944730714125)) (lf 8338874188302428700867) (lf 8523735135) (lf 126450683084811)) (node (node (lf 55528894275589) (lf 891813891356016662) (lf 55528894275589) (lf 55528894275589)) (lf 16040845519) (lf 3391789) (lf 981870486714155036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949680529866780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 101166076461092) (lf 15503515811) (lf 15503515811)) (lf 1613973) (lf 3522881)) (node (node (lf 774698310208405636) (lf 1026920777310273590) (lf 774698310208405636) (lf 774698310208405636)) (lf 11745452199) (lf 1892455) (lf 100064618266648)) (node (node (lf 10182728842672787832836) (lf 1080990361923141708) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12953559197) (lf 1657386792662138928) (lf 100064014286859)) (node (node (lf 6375596059) (lf 5682263784414951669772) (lf 6375596059) (lf 6375596059)) (lf 14027382981) (lf 3227913) (lf 5100748824))) (node (node (node (lf 4630585349) (lf 1035922479140929580) (lf 4630585349) (lf 4630585349)) (node (lf 828759099600830600) (lf 101166881767472) (lf 828759099600830600) (lf 828759099600830600)) (lf 745501) (lf 3178833)) (node (node (lf 1695883) (lf 8456339514) (lf 1695883) (lf 1695883)) (lf 12953460881) (lf 1108016365720846502) (lf 85768349646855)) (node (node (lf 100615985488019) (lf 126452293746774) (lf 100615985488019) (lf 100615985488019)) (lf 11732417493144888000542) (lf 679987) (lf 105562176585792)) (node (node (lf 53330676293657) (lf 828755799320117260) (lf 53330676293657) (lf 53330676293657)) (lf 981897982089117834) (lf 3195157) (lf 119855223881752))) (node (node (node (lf 73735) (lf 1026919677798481972) (lf 73735) (lf 73735)) (lf 26941055131661) (lf 122610177917086) (lf 3359079)) (node (node (lf 3288604689) (lf 105558888251456) (lf 3288604689) (lf 3288604689)) (lf 1387137825643986964) (lf 15235375275) (lf 819754097288069172)) (node (node (lf 85232590957989897477251082) (lf 1080990361923141728) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 5033730115) (lf 7986798679) (lf 9060679756)) (node (node (lf 12013838499) (lf 101165002719252) (lf 12013838499) (lf 12013838499)) (lf 6375989319) (lf 3277089) (lf 819740902544556060))) (node (node (node (lf 1138699) (lf 981884780365168694) (lf 1138699) (lf 1138699)) (lf 8707709976289488486540) (lf 1892579) (lf 3424633)) (node (node (lf 1812111379) (lf 105561572769856) (lf 1812111379) (lf 1812111379)) (lf 135801968320663) (lf 69826572574767) (lf 98965107228724)) (node (node (lf 88521223397525) (lf 828744803935240200) (lf 88521223397525) (lf 88521223397525)) (lf 11953940561512599404548) (lf 3162371) (lf 1035953267681312868)) (node (node (lf 99517413499043) (lf 8191246163922941165590) (lf 99517413499043) (lf 99517413499043)) (lf 12396644407632502292496) (lf 3244337) (lf 1080949679992700956)))) (node (node (node (node (lf 1597573) (lf 819749695282135084) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 891813892429758502) (lf 127005875364007) (lf 127005875364007)) (lf 52232641372183) (lf 3227973)) (node (node (lf 647185) (lf 100064014630966) (lf 647185) (lf 647185)) (lf 62125695688749) (lf 61029808365639) (lf 119856096296984)) (node (node (lf 12147925139) (lf 131949851967564) (lf 12147925139) (lf 12147925139)) (lf 4362559543) (lf 141303419363505) (lf 5100748811)) (node (node (lf 10805829787) (lf 6272559594774731063308) (lf 10805829787) (lf 10805829787)) (lf 14027382921) (lf 3178765) (lf 5771984920))) (node (node (node (lf 2483200005) (lf 1026915279752134700) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275464) (lf 1071965575314260038) (lf 101166882275464) (lf 101166882275464)) (lf 1567305452923486236) (lf 3342673)) (node (node (lf 1433759) (lf 131948912230458) (lf 1433759) (lf 1433759)) (lf 1466419) (lf 9076870067985174806694) (lf 1080949681536499740)) (node (node (lf 819742003734659206) (lf 1035947767908532314) (lf 819742003734659206) (lf 819742003734659206)) (lf 175926222913568) (lf 2023603) (lf 105562176749632)) (node (node (lf 106113677893777) (lf 828744804740546580) (lf 106113677893777) (lf 106113677893777)) (lf 5436448837) (lf 3227927) (lf 131949449314328))) (node (node (node (lf 1122439) (lf 1026919677798563892) (lf 1122439) (lf 1122439)) (lf 1351106279510458380) (lf 122610177917086) (lf 3162479)) (node (node (lf 10805715085) (lf 1035933474257207360) (lf 10805715085) (lf 10805715085)) (lf 846777897163571364) (lf 129757540335786) (lf 864790093561856052)) (node (node (lf 120407060603027) (lf 8456700000) (lf 120407060603027) (lf 120407060603027)) (lf 13624713411) (lf 206716307161192) (lf 8456339467)) (node (node (lf 15235080355) (lf 6125039690877872898070) (lf 15235080355) (lf 15235080355)) (lf 14027448519) (lf 3227943) (lf 85768349892636))) (node (node (node (lf 614411) (lf 864791190456238134) (lf 614411) (lf 614411)) (lf 3288719399) (lf 1859747) (lf 3539321)) (node (node (lf 10403094675) (lf 1080983764853276748) (lf 10403094675) (lf 10403094675)) (lf 9076626847213796245654) (lf 13503584176538181550126) (lf 100064618446902)) (node (node (lf 103914654638229) (lf 828750301493461000) (lf 103914654638229) (lf 103914654638229)) (lf 1876165) (lf 3252619) (lf 1080990363466727526)) (node (node (lf 12148056197) (lf 909828290133966874) (lf 12148056197) (lf 12148056197)) (lf 16174948497) (lf 3391797) (lf 981870487116922908))))) (node (node (node (node (node (lf 548869) (lf 1035913683048071196) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 8191102054232423186464) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5839151123) (lf 3359035)) (node (node (lf 42334217805837) (lf 1035927976699068470) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 1603338648727339076) (lf 3383707)) (node (node (lf 14161207443) (lf 131948912312396) (lf 14161207443) (lf 14161207443)) (lf 12953526455) (lf 1080995317645164718) (lf 100064887046198)) (node (node (lf 1302559) (lf 828753600028393480) (lf 1302559) (lf 1302559)) (lf 12027736546106338197510) (lf 3350935) (lf 94563100622872))) (node (node (node (lf 1597587) (lf 94566456180780) (lf 1597587) (lf 1597587)) (node (lf 12416589991) (lf 1071957877524906022) (lf 12416589991) (lf 12416589991)) (lf 122610245001371) (lf 3260743)) (node (node (lf 1187979) (lf 5771984954) (lf 1187979) (lf 1187979)) (lf 11216124826914795126800) (lf 131407143526567) (lf 9060679704)) (node (node (lf 1237015) (lf 119854821228630) (lf 1237015) (lf 1237015)) (lf 8523358255) (lf 1153054011731837104) (lf 6442926091)) (node (node (lf 14966579351) (lf 7453151215494289850380) (lf 14966579351) (lf 14966579351)) (lf 1712265) (lf 3326221) (lf 119852807929880))) (node (node (node (lf 11074084997) (lf 819754094670823476) (lf 11074084997) (lf 11074084997)) (node (lf 10994466657705893576714) (lf 130854232637544) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 69825498701903) (lf 3277151)) (node (node (lf 1140957193) (lf 131948912312378) (lf 1140957193) (lf 1140957193)) (lf 12148170915) (lf 1621357445551800420) (lf 94563100622855)) (node (node (lf 1261025489527685140) (lf 1035947769519194202) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 869298094524989600) (lf 2023543) (lf 105562445430848)) (node (node (lf 105563922071696) (lf 7305631310497920057364) (lf 105563922071696) (lf 105563922071696)) (lf 5436465227) (lf 3162395) (lf 8043591149838238384156))) (node (node (node (lf 9739988966106397196292) (lf 98964100350004) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 130303739125901) (lf 6913040483) (lf 3457393)) (node (node (lf 14026940553) (lf 105561572687936) (lf 14026940553) (lf 14026940553)) (lf 1499191) (lf 16175177957) (lf 981883684142137396)) (node (node (lf 1286173) (lf 126452293894246) (lf 1286173) (lf 1286173)) (lf 15235342531) (lf 2105533) (lf 119856096346202)) (node (node (lf 55528894275619) (lf 720658410730946582) (lf 55528894275619) (lf 55528894275619)) (lf 16040714443) (lf 3195179) (lf 864776896805077020)))) (node (node (node (node (lf 286739) (lf 1026906485001322524) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 8191237162221244547104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14698569923) (lf 3309887)) (node (node (lf 95118293049477) (lf 100062001283126) (lf 95118293049477) (lf 95118293049477)) (lf 11879702699) (lf 129757741858980) (lf 9060728843)) (node (node (lf 1220629) (lf 1080989262411497548) (lf 1220629) (lf 1220629)) (lf 1414162721943142426) (lf 62129856716849) (lf 1080963973643681803)) (node (node (lf 6375612447) (lf 999900281473581064) (lf 6375612447) (lf 6375612447)) (lf 15503777987) (lf 3383707) (lf 100060658843672))) (node (node (node (lf 872488965) (lf 981879282807177260) (lf 872488965) (lf 872488965)) (node (lf 11879620745) (lf 101166479114282) (lf 11879620745) (lf 11879620745)) (lf 120410617757850) (lf 3195211)) (node (node (lf 1695889) (lf 126450682921018) (lf 1695889) (lf 1695889)) (lf 12953460909) (lf 131407143297191) (lf 85770967138332)) (node (node (lf 84022336846697872777953286) (lf 8053850198) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8523309103) (lf 974947) (lf 9060728890)) (node (node (lf 53328528777233) (lf 8781316788803793485836) (lf 53328528777233) (lf 53328528777233)) (lf 12175256455500754599946) (lf 3260687) (lf 8053768216))) (node (node (node (lf 11074183301) (lf 864790090944610356) (lf 11074183301) (lf 11074183301)) (lf 783720904639398026) (lf 69825364418639) (lf 3375461)) (node (node (lf 2214731785) (lf 1080989262411497530) (lf 2214731785) (lf 2214731785)) (lf 819754100241744018) (lf 16040878283) (lf 981879286095626284)) (node (node (lf 1269787) (lf 1080989262411497568) (lf 1269787) (lf 1269787)) (lf 9445602263833815416992) (lf 8121147447) (lf 125351037075467)) (node (node (lf 2886000675) (lf 8191102047635353419796) (lf 2886000675) (lf 2886000675)) (lf 5302214727) (lf 3293467) (lf 819740899189112860))) (node (node (node (lf 1188963496839159814) (lf 1080962875072053300) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 6936768500368374268044) (lf 1876195) (lf 3252619)) (node (node (lf 7674638256168252833928) (lf 1035933474257371200) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107859607) (lf 62129856897103) (lf 1035926879402246196)) (node (node (lf 18143888187405) (lf 8191020976244990836744) (lf 18143888187405) (lf 18143888187405)) (lf 1613893) (lf 1720444884563640414) (lf 8053850123)) (node (node (lf 10773348923200854310916) (lf 936849887629803542) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1712209) (lf 3457325) (lf 85768350040092)))) (node (node (node (node (lf 1106053) (lf 810742496027377708) (lf 1106053) (lf 1106053)) (node (lf 12282355879) (lf 828755801064947750) (lf 12282355879) (lf 12282355879)) (lf 14094467220) (lf 3547567)) (node (node (lf 774704907278172292) (lf 1035927976699232310) (lf 774704907278172292) (lf 774704907278172292)) (lf 16040452267) (lf 61029942616135) (lf 9060171800)) (node (node (lf 10182836931262867980292) (lf 126451891093580) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12685058221) (lf 1657386792259289136) (lf 100064887291958)) (node (node (lf 253975) (lf 5903624713299868942348) (lf 253975) (lf 253975)) (lf 1630405) (lf 3260681) (lf 6442926104))) (node (node (node (lf 1409392645) (lf 1080958476085723180) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275492) (lf 107764488405060) (lf 101166882275492) (lf 101166882275492)) (lf 794701) (lf 3211601)) (node (node (lf 1302663) (lf 119852807929914) (lf 1302663) (lf 1302663)) (lf 16174817457) (lf 1071983720075411622) (lf 85768349646859)) (node (node (lf 86871553228934) (lf 131949851967574) (lf 86871553228934) (lf 86871553228934)) (lf 11732696716321784971294) (lf 1666396739890462770) (lf 105562445021248)) (node (node (lf 87045020344130017658339344) (lf 909828289194442764) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 44535388921925) (lf 3227925) (lf 126450683084824))) (node (node (node (lf 188423) (lf 1035926877187440692) (lf 188423) (lf 188423)) (lf 24741897609229) (lf 14967062686) (lf 3408231)) (node (node (lf 5436088337) (lf 981890277923455040) (lf 5436088337) (lf 5436088337)) (lf 169328347742228) (lf 130857723248842) (lf 819754091852234763)) (node (node (lf 85232590957989897410068490) (lf 126451891093600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 5570601027) (lf 7986667575) (lf 8053686283)) (node (node (lf 15235063971) (lf 1071957876316946452) (lf 15235063971) (lf 15235063971)) (lf 7449731143) (lf 3227941) (lf 864776894657544220))) (node (node (node (lf 106507) (lf 100062001053750) (lf 106507) (lf 106507)) (lf 8707709976289488437388) (lf 15504007363) (lf 3449251)) (node (node (lf 1812127763) (lf 119853210615884) (lf 1812127763) (lf 1812127763)) (lf 828762948696850582) (lf 69826438291535) (lf 98964502642699)) (node (node (lf 88521223397517) (lf 8191029983444245594120) (lf 88521223397517) (lf 88521223397517)) (lf 1459221259480481796) (lf 3187075) (lf 1080989263955099748)) (node (node (lf 12148121765) (lf 999881587628425238) (lf 12148121765) (lf 12148121765)) (lf 12396716465226540220432) (lf 3309873) (lf 85769960652828)))) (node (node (node (node (lf 1204359) (lf 819749696624312364) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 909828290939273254) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12618104422856248672278) (lf 3342661)) (node (node (lf 385055) (lf 1080963974583681078) (lf 385055) (lf 385055)) (lf 62126769446957) (lf 61029808136231) (lf 9328918552)) (node (node (lf 10537312389) (lf 8456699980) (lf 10537312389) (lf 10537312389)) (lf 4362559535) (lf 132507191877809) (lf 9060401210)) (node (node (lf 10805829783) (lf 6493920523659648335884) (lf 10805829783) (lf 10805829783)) (lf 1630345) (lf 3195149) (lf 6443073560))) (node (node (node (lf 4630683653) (lf 1035922479141093420) (lf 4630683653) (lf 4630683653)) (node (lf 101166882259080) (lf 999913478834339920) (lf 101166882259080) (lf 101166882259080)) (lf 1826911) (lf 3359063)) (node (node (lf 1695903) (lf 8456421434) (lf 1695903) (lf 1695903)) (lf 3691421747) (lf 62129454243941) (lf 85770967646236)) (node (node (lf 18143619768341) (lf 1080983764853325914) (lf 18143619768341) (lf 18143619768341)) (lf 106115557105825) (lf 1859795) (lf 1035933476472012864)) (node (node (lf 864779649745649808) (lf 8191029990041315360788) (lf 864779649745649808) (lf 864779649745649808)) (lf 44535388872717) (lf 3277079) (lf 774704902915325980))) (node (node (node (lf 1237127) (lf 981883681256456244) (lf 1237127) (lf 1237127)) (lf 1351104630041640972) (lf 53332689952801) (lf 3260783)) (node (node (lf 11879456909) (lf 1080969471202000960) (lf 11879456909) (lf 11879456909)) (lf 846777897163571348) (lf 130857051963562) (lf 864790088797028363)) (node (node (lf 711654513434574986) (lf 1035953267077333092) (lf 711654513434574986) (lf 711654513434574986)) (lf 14161584323) (lf 206716307161192) (lf 126452897726550)) (node (node (lf 12013887651) (lf 6493974572352735019030) (lf 12013887651) (lf 12013887651)) (lf 14966989007) (lf 3260711) (lf 1080949679992553500))) (node (node (node (lf 1155211) (lf 100061330112566) (lf 1155211) (lf 1155211)) (lf 401455) (lf 1876069) (lf 3187075)) (node (node (lf 12013707411) (lf 119854821228620) (lf 12013707411) (lf 12013707411)) (lf 1107986675685179542) (lf 16175194343) (lf 100064618528822)) (node (node (lf 846764701413228692) (lf 7305631303900850290696) (lf 846764701413228692) (lf 846764701413228692)) (lf 1613957) (lf 3260675) (lf 126452897874022)) (node (node (lf 15369412773) (lf 999900282681540634) (lf 15369412773) (lf 15369412773)) (lf 131955422773392) (lf 3473717) (lf 8412697168098940895260))))))
set_option maxRecDepth 524288 in
private def p19750 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19bc2bd45d78cde175a2dbc66f0b6d193633f8afe8aeb19fc2ba462d8cfe197230bc67f0c59185630b86148c03185c300464b8c9a192a32ac6690cb1194e33486528a6f1a1c29b46118d0e195221ec6110879192630886648c7b184431e461f8c22187a323c6490cc51906324865a8c37198432345d58cc217522bcc6810af11616340861a8a6f19ac29b443d8c8210f200ac585002915fe2bf80148af715ec00a45798af200522bac5750029019e067805500cd2cb61868193050a0cd2546c05915192a8607b805715412ba60c48b2c876b02141da409780fe025a52ec06114b9087e030821e849f020c1274a658106299209dc05f027504f602f813c812301fc048413980be04e209bc05f026d0586040816082bf02040af41638102058a527c061149d024e0bd80928bcb1794123406795d2019a596c07901ea05a40a84b2b88f600aa2f7c6690bdd17ce13f80d506760a922f3c5f30bcd18ce02180db1545024e03f80dd01251836226844b0c1a0cda307c1a103810e4e0318392869b19243074347869a159c1a345e18c2218ca2e3c67f0b8d160600a85810bc12a6e0cf80c28b5f2a6c124420980b20822052c5af01492ca61288b278086036c04a4b2581da0f740614b2381da1f5e1ef80c28f971f2c19287d696430aac0614b1f8a1e0fda0dbc33b036d2c7631085908caf19b432b4b1b86b20eba556caad01492a361418a8c8c47188c317c6810c5d2c66041828f018516a602a80a50b5219fc2c8806b000a2a3a312c0e9038116b605285a90b5a19fc33785910c4a01a40038384962b02942d485ad0cfe19bc2c88625162a0e1258bc0610522030a589c19300f22c4a58ac00700d52a5e1748a96962703dc588c2e9155d2c3e017808c961b03441e7857c96170f1c02a8359070d2c2602a8386960f03441ea849b0af92c1631a83f68b6716cc0524b03814a16a433f859100d529c622f8a709603165431c457d80aa15f256fc14315bd2bfe2d480a491d715b419d842511d52a3e54782088c1b18340524afd8242105a336c6830cda14da57cc05515f12bee2ca85f480df01540374af98066019a57bc143019e09f454b4af580aa2a92579c055006a01a2578c33b05512bbe22f83f8952f015455a86490bc2081c0078005152d2ad602a85990b822ad2556caad041918362d786610c1917ae32485ea95db017c0d3813695d7064c03c8aea8c3b19bc30e462b8c2218aa575c33502a2183c32485ce8bb3176405245ab8b56029254ec30d014a2a740a84a71814a0fe453885a88c27184c19e4ae9959606da573c055018e02240348ae58b2a1682122c30d04892b8e03d824495c310541d446098d06182256fc055019e062c0db812f0b7a174a56ec63d0c22169a2d2c5eb0c921692309c6750c25160632485808cef15242af46758cee19d22d8c5b1014929ee16082d28bcb179453d82a495b72a141684ad985820b4256bc6010c2e19f452a4ad58c02185c33e856095a713045314aa781ba2a9a568c3e101852b3e1f684588b0f036c2c34667815602c43334a9b814a2a6c2f34acd839e127c10745dd8cde1772565c5d30b2b19bc2ca4ac9828606da557c057014a2abc0994ac7950a157a562c5e70be60a9a543ca870abd167e340859e922b24541534ac38bb62aee34085e6955b2ab42ee4aa980b22aea2ecc5a90cfe16722c3c07f008602422c1c62b014a161c2d945778bb217842bb85830b2218a45544ac18b5a02922bec0a50b5216b42bb857d0b221894554caa900d52afe3378624957b178432486289577073c1044ab986b210741c54ab781d6071255ac067000604ba2f9c6810be52ace0428ab187b6030a555caab014916f633785bc955f16f4556c66f0b592aae2d78a75025d17de2c185f69553001c1c3409580fe0252553c07f02f6199a2dcc67f0b712a960338685814a1a142c845cd8cc21732551c07f01252a4e54985d8954306440974a9f8cfe17622e4c6810b91188633f8620953b172454dc6810b552a662e881b88b7f16fc33085de952f04bc0338a958b722a4e33f85908b6b1a042da4a918b061782547c5e1014a160c2d8416581020592546c1cf040d0596081816494b70a9448ac0a50be21a1633f85a88ccf012404845898b12199a303ca5b0ab918160ff89148b8b02040b2458d8b1a18120eec5c50c0d076e0ed81dd0a89163e2c7868495170b04544c561150f0b4c542c6730bfb1a0c2fe458f8b1e19c42b04a83858a0b7a540c10f05a529fe2a4856094db075401546038d0e180a2e2c6870bf5162e2c585c48c7f1a1c31f45578aae04b420f42a3854606c419e491b86c629b248ac30912230c4416e490f81f60492486c90d121e12fc2628916921f246c2608914921b244448784c3121929f645688b3098a22c253dc67f0be129e605780bf038129de3138a758cc216fa0ebc0b5017600aa0eac1d503ae1512321c1a108a9071e33f86428387071c05581c294e70fd43108a718cfe18d2537c2930a0d29b604283e3076929ae0ff849288af02141ae8a6a88a7115c05f845294d70f6c1da4a69863615aa533c3150ad529960ec824e94c7157c2448a618ce61946341865094bf150c29d81a305f529762578a4e94b719c452cc6870d09295e2a6856094ab153c2b04a53881610340154a51853e145a527c1d9052a087a12dc29f04b5) (ReplayFast.packedGroup 6 0x7125fcc02f15492fde006838a97eb148411e49c78282271a5f9c5490add2fb60e58bec97e317f41684bef88ce121a5e8cbd10ac52dbe0f4848a96c7004c0028b6e949b139c24649c58b0a164a1a7c31305660d3a4b6c05f00ba25b24dec35316c525f657d82a692eb16141b9496d937a25f44b6805f00ba04fc4ba497d80be26f402e897c937b27140a18145137927164e2814113c1292e10785bf026529260a18a0a92df017c02e8977130604fc4b74a099412292424c8a4a9413126c24f8a4c93db018402f82f69317018c02f805d13da262c0a18a0889ab134c26a84b2866b063419a4bed84fa2a3a2bbc57704112fae08480ff02fd2fa60d1813697cf072c5f2c28b04112f8e1fa8be1963618e2571c61d0c61173e1ae83b48b470c3412a85a302a2000c0078ae28b47173c2e685eb0b460914002808895c709ec5714bdf832203dc0994bdd80ae06642d84bdb86d615125ecc427123514ae141820e8a5314a42b2852a97af041c09e4bcf82f22e4256bc05f026e008c06147718ce6194424345ff8a961572298c53305a914be26285310ca6122429785330abe2a1416a45318bfe19e416a85310abd1da6236848c8e2f0b2408e82e28e070a6c28a46b380fe020c38b46b18d621acc3944345868a01aa359c4310bd21c82358c6b10ee217a42188768885b0214040842c8d631c0c56b86b10bd22f3a358c5e90d6610cc3584ad78e0e153c18a807f0102060c087812115161baa381c4390e0617a456b84310d652b5e2f4807f01020c540c1810f024210c456b86e697ab137426f84e10a0d2f4e27f852697a319cc2fe8a7a979f10ec21a874a84eb0c4c03f8083056609d25e6c07f0102060a381c5e908621c0a56bcad714f51d1e33985fd15b117a604280810bd11c5e157826e84eb13a413a46fb8e8e1c5c19086fa8e8f0c74196874696e30f3c5b84bcb8162008c09e458d8ac2163433e4bc988861c822c1c58307092f1e54a812e83bf077c0f085448c47188c1d74bc581da0ffa5e1c059039615d25e0c07d07a219325dfc28903362b025dec0491777037c1318094977303a45dbc1a1018509861478261176b074c1274bb3898a29862458a610abd2ec61dc83b713452ebe28a8bad8b1219e25b0cb6107092eae1da84de975303ac06e89a8974f10941d54ae384aa02242d28ae2974b12bc10f4ba3832203dc0a84ba181e603dc4ca4b9f8af2164a5cec05100552e6e23b85590a89179e13d82a50bce2b8a5ccc27b039a094c1234b9787ae125c1c34b95858a0c6416f426b84d6037c04a4b9388ce1222327c4a30c22193a5c8c0fd02bd2e3e270856a971b19cc53f4b8b8812105a5c4c571056e149a5c3c31103fe0b925c2c3110ad50b8616282e097070c4416f45258ad2159c2924b818ce615825bfc36f090d11ce08f841688e311cc238802a8edb102421447518ea21db25bec12105c52dee237848e861f0b041874751886e1d425bcc2af06912dde02c8629157e2a44560800b0411195e32b84a296eb03845b9c04d15450cde186833696e30d645b7c38716db2c7403547d7834203ac3eb466580ae10743328a7702650cd613f833b06692dae01a8b6981a201aa5b3c47509ad2d9613f833b0b620d3419a4b63806a0e1c5b0cb1d00d12d7e0d1810302bd13e6285849709f12d76084815e96b70cec0c6806696b303f40ce817502bd2ce62718b38958b094c0e68ac496af16440354b55809a0252595c47d165512ae25284ab0a8917a6204842e8493073c141830d049217a42ee82e915190bfe17f8aa896a72d3c2ed436586ce0d942a24a9d80f60a1454e4b5186320b722d7c07b050a0c342d74b4f957609221a2ca9304110cfe1a2833f0ad52d365498206957b2af41054b4b858a0b725a4c3e907252d1e1e5864c968b00bc1df806915cb2b940454b4388de123254dc2af0b0d148e02f8a9a8a43148c290856a84d30a1c560404b81be012c134809496830c340c98150967f141c23a84dc967b0d4c1c24b3b8a02030a59cc46f09b92af655e8388966f138426e4b35959606e2599c3bf01152cc620e81329533193454c4b058c9a2c12597c35b07252c9624a839283ab07541014b1b8b2a01aa566c49b159a2aa21abc357090d2c4e24d8b0f86a60e1a586c46714c509ce1f580c284df09cc2b4826e958b09ec56282469613037404a4b07804a041416f820295ff165403745e580f6094c0e685e486c303ac0e0435f86c20d7c2a24af7832a1932136c04b04da0252578c069152a2a82577c1431541024e024809285ff176c55d830d04910bde17b853d05fd2b9e1068acd957a0e1a2f2c27b0bc92a3e02c8a8e955b01645564ab980fa2c32343c27d160d15de02d8576848b01ec122468381a60fd2340c3cb15dd19fe13f8af08cdf01f458d466b85122c4a334c05b159919961e88ab88cc701dc573466180c62c9232ec18b15ed196e1e48b088cb301dc587406b80aa01aa036c05500d901a602a806882a301e40a8420780b2081a046c0770119091e03d824682a701e40a9415780f2055a1c3c05b070d022603b8088875b01f41d6438580b60e121c5c05b07150e2602d838882ab01e40aa420b80b2082a107c059041d083602c820c8267015c099413180ae04c2097c057025d0eae03e83aa811701dc045424980f609221d7c07d075d17b634185ec8af7)) (q (ReplayFast.packedGroup 6 0x15c415985268ed30cb439244b980c6018402f855909721504180464f89ce0df43b445818396160460d45518aa2193a19bc193066d32ee2708cba9817032c6054ccd81f630d2555c05715552d960c68b6499970c5c2b54cc981d62b42663c1e5091533161608cc382262a222b3c293177114b62b3852c998314ec29e810c8b47032c2d14ca18a8214e417d49418426078a439c5c90b2512b625685448f170c843c544b98ab212e22e2c409081a171242fc85f10e625022aac555194132fe1628b9a997b32f44608433115532f62188437115132ee27f84d8905720a421b882a86bb02141ae4cb987be116a08cc319023205740c14ca382ba328a65bc28f0526136265ac28f049d2cce01d8b329967068c081813c86bb0d740154cb181e604c242ac0ab10a911de1428476990b32142174477861a11da0acc15902fe067c0864caf826e0bda656c15b085532ae2ac89270a8928fe08385448f6b1ed451f4ca989ba140c1274a41858e0b24015492785960b34015458f8a92163a439c445124d1ed62b68a408f67150c17c47a986420c944394799863a1e623d3c7a70f6611343d447b18f6a11043d845ad80b616b2080c55b0a8903fe07f81010a89329e16682f883f711bc27281fa994b1d1c33b45af839e16ba651c411085532862a5893494c707a45314c9f96aa105a093c553024d2fc60f48bf0988b07a4604cc450a66302264ecc9705b9326e1b7877095d718bc31b4855815e117223cc43710a911de07a8aea883f02540c0440388ee11e2093c63f0806113420f812706013026604848898b715c462d4c99853e2944230833c992f07cc0fe802a992b156410d8477071e12e256ecadd07e9167630b859c9813194c604466d8a9e19b2649c2b907fa14a2492c443088a2492648c43112911e9e22184450f4d323e1c6836c991b0f9422a427380c609ca645c36507253226057845a988f041c09c4b09961201340c14515853e14525d6cc77175a311a643c1b5067915fe2e6857e961305fc5848182990b0f9422d4c838236105a640c12103fe0b8a63fc43710b531f621b885890a7214c21b843110a131ee21b843111012a061b6802a923f10dc48f4401880214d45404601821e0b4c300867d14ad31e65d7867698ef13b4261851295032a0420b4893912610cc4414bf18a92298a542ca8505ad298e33b8a630ce614cc5f84c7580920242628c44318a1242621b843111f123fe47f84330862242247fc941086e23fa497c229096d217e2268443125d200e4018941086a202a401c4310872200a429c8530866217a430c861086221a2639cc730862240621b890098e7242c219894291d331cc46c843311d131ce218843711ad240e4818433127531c6226892898df10dc40347f798de1fdc21b880a98df10ec21c890898d731ac21b84390fe131b663688d908761f9a636c43708721f8a635c903087620123fcc7f9121610ec40647f9886e10e43fc4c6992a6244e21b891298cf319c429843b0f91319e21b84390f8931962048c6380a22e0602784168cdb0afc3368b8098c319043144c5f888a15ba308c6110ce131760f48ad388ce152c5694c5b856e0d2262cc1e915b72b6c52a4c5783d2315615f82d097ff07945ff45ff898217fa629c23f0c6609da56dc2bf15b530f61898c3c987f30fc2b04a85950a158a618c085005604946184c51888a2482131c30705ed08d613282630469313e0a7830e989b0afc16a4c4b8c261582624c2b104ed1a2e10d84b68ceb130c62086750d15311e26185fe988b2b6c2b14c43898a1452620c55109da15ba61fc4bb0ce524ae226892a960b036458241dd861e077456c4c3d855e09da4ebc9d70ada274a33ac6750ced30ee0ce80c2891f126c30341fb83f6123a61cc39b096d2f8e0698be28b4709fc2d14a9d83262a722d7c1930b5d2c1e07d8b068c9f12fc327477189821dc2250c55109412efe02c8bbe8ccb06643324337850a0cda27cc3d709f1302e01c8c0a966703345994c378342116a5a2c0cd1689091614282448d03035c340467f81aa19fa334c3cf0cdd0a1e14386688cc700bc33142f5878e0bd2064c03701910d3e2b8834e986b067c09b4be982062fa25d2c299174930ce2738b7a970f0c245c34659818e1962532c29514c930c61ae8416985f30ac3954c2d893e15da615c07900f60c3a374c3ed052e030a370c6e9086e1b825b0c54d0ab916b62d68001001a2d82614c5410971309e2378c2589c6123a611c143152d308628b8bad0ac5307e0688576983b094c2f9457796c615da295c1cf0a5515562aa854d0aa6259a60dc1cb0512081a5f2c40908552e460d28b9088f311e401546078a92181c2b742f586aa0edc1d542f3808212141ba41db810a017c17a82f303b615141b5802a8c9f119c5c984ed0c9d1dc62a584670ee2157a0bac0b7015205d40e045d7893e2f920f7c5a10bae07ba60cc2e90dfd163e2c7856e82e305c40dc4c178846115260ac4ff096d304e0cc841d0261304614f833c819305bc064808a981f04542db85ca981b0dbc5c5465d85d21972605c2590119302633c8562980f0b9c5564c058396081a601c1771545128627684a095530a0c5544c0189d215aa5c2c01f002e15c42b58b85062a04925ffc46d091d2ff631785da952f0a2454b44bb8bfa0b5a25bc4bb0a7212da5fdc0b70152) (ReplayFast.packedGroup 6 0x25c1e189ba8a03086c2ac846b88ea12d2227c44f01490cbe28084d885430c442fc429d8fba0a74402868d0ce617f45bd81e503fe1a8a14ec7e70daa202c2a4868d0ce2296433c85890ce6194435b86b50d56202419787c314c61f2418483110d52144c5f98c430796066c14d829d05420d1c2d5859f0fba0cb43e985f90bf60794553848917262ecc2358807151e2ccc10d89b28dbb0ecc21446a99016152436a86ab10121f0c53187c9061213ac276880708ea13643ee8a65065a1f4c16283318ab20be2197c7e70d56202436a880b0d1a19cc2fe8251055e1aa43ee87e70d6e1ad4196832f06621f4c18386dd09da201c10d82368dbb19c452c86790b12144c5f9855718851aa60f281f70d511aae15b85710daa202c2a486dd0f86298c3e483090d551b7615b857106260d2418386928dab202c36a88050982131440388090db315c415b8bd28dab1a3433985fd16f607940ff86a88d570c441a446a98fba1a8e56c87c88d271f4c19687dc8d1b29fc40545fb86062a0a2fcc3031695155e06c83cb14b514de028835c8a6b10944fc44bd84fa307a24ec19d010203ac558448f81b22c7a20dc05516050e0e06c82a707ee18f42fc4301806203d40b480cf02a621cc03441e1879e0d641c24175849e078426b412983322cc2070c0e107b62a8c00e83b480a71534545402180a61c14031806100be05d41c18a570ce2296401086f5088a163c27584390d5604a436a83010a8212f436c86ef0642310436e86f102970c5437e412980421c1405d80b708b605d41c186f50d26111452b86710c7e04a40a585350aad00860ba838300a617ec247849d0e0a295c3388a59017602dc22d86e5088a310420d858f0e1a0c2c2758020893b1c1405d80b708b612741838bfb0a6e12e43c045378a9a018c030805d088a163c27581b30e7e1aa4351449d930a1c4c385858f09d606ca20dca570ce21534031806100be11142c784eb06020af4504841a891f05d41c185fb057e052c346441b80c6018402f8a2913d6127420d8536829705d43828383088a163c27582e714ae19c452c80bb016e116c031805f00ba0c2c0a581b30d46310401086a48367018c03084b68297295c3388333088a163c33d864b0b16180c2a6812d05d625dc4fa848f07ae15dc0a581b308c51bce30e83748d1b1b9438245fb8e0a02ec05b845b0bf604a437245fb8e0a02ec05b845b0dca018c030805f088a163c51c8a2309d6123c17b84b70e1504a6030844502510e0e3a4870482eb1d843798bc307061a9c05d80b708b6014c382805f16ae1c442fd81750d1a0c1c4f8468d80ba0504183898e82eb1e142a9806300c2017c4ec89cf02ea0c02344c05f12de1a244e48143137d1a260a0814513c917ee38280b70152017c0e2874312de06d44e4814113c90e0e3828b57021e014c031806100be1e143798553148a1c443968a7b0bf629642b7832109d60c043a18541097a1dfc620878309c22e120bac06300c215043968a7b0bf629642b784eb093e12f43bf412999a2288a05cc4390e09014e02980b902ea1c6405d80b708b61d0c3828063025228440da86a6825302e45fd4053817205d438c80bb016e116c3a187050152018402986a7038a06d45034053817205d438c8725017602dc22d87850e861bcc34687050152017c02e80530d4e07140da898313ca282c0a08c1b025a04a418589c90d12156420a85fd0efe283c16b8383006a1602392c1750ec11c660ba8b570e0905d605c87190e7202e438c81750e0a11143a247198e0a10dc39287190ec51c963828175088a1d6a38fc4370e691c66190871e8d331ce419286fe82eb02e434c80a9016e071405d805f00ba116c0ba830b0d1f27c4524898e82eb02ec34780b708b6156434c80b90152071438285470a7214ec03187190dba05d40da8cd314211c6638285610ce618242c784eb017602dc22d806300c20174354873f086213b439d842b0e8213840a7871909b2090418746a98b1e0a340da8a071422260c62583d7091e307a34cc68f01721a6419086968d1f1d8c05c80a9016e071438285470176018c030805f00ba2e3c2ac87810e8a116c37a868f0d5206d44f28a071422260c625812909360e0c0a080d10e4a2a125c7c0b9015202dc0e2870501760c2c3a2845b0d5206d450546fd8ae22e3a05cc7050dca02e466186fd0b1e13ac030855b00c612da661c06100be098a4c4c2bf19851bf638286fd0e9310dc3a446fd8e0a1114372c4370eb51b8e38683f10df91ab621c86ac82eb1c1437186f5088a018402f80bb016e116c4f5805d13121a4c0a08143139e281c0ba843108561b92669c06300c2123c37784b709d6163a247c49f091d334602f82e913e12b2e5658068999f33443c14c1b8a8e15bc174849f0e2215643bf402180ba0adc0308239002e00845c48c1b09ce080a05cc0b9060e333a668c3f10ea9333e3888bc38f0a2916196872c81731d8438280bb017202dc02f8bc30f06116c3c28b5713e21a9c09687110ab21dfc28384ed14892f0e030805d056e08f25abc785088a1d824c2c6ff088a1c4a3b9c31905c51da60a0813f13091cf60f28a8485830b0429b44018bfa0b0420085368e4b00cc5e18b568297034c06b814a8e0b1c143b487728e0b1c143b989ed060e1cf41908724973f2e7c035458d857e16341754c1b89d2))) (q (q (ReplayFast.packedGroup 6 0x2ad41a685f7066a17cc15482510a122994283899d095e0c344d285e5132a16b40d289aa8deb25ac19d827f019e27ac4cc80330dea094c4ce8a5d149e269424a84d316e2269a5abc96b019e2d2c4cf850d0cfe17d44f5859515f226625a5c227134116b60678187083a0f542d6827f0442267a59fc227133e0cec571c50d05511d0e03c818715c62bd2224c28b078a0fa41ee83e309f626ac4d489a701a61d0c22483f89673034c20d4b3187d60e4a571c03315c52c7e0748522963b0f1c1aa83ac921f268c1a9890e941708a4505899e951f082c514c22b1341082e1058233873e2692105ca8f13560e944d18a29133626b43a580e300ba126c1a983d5070e18a455f8a910c722aa44ce82970416264c0cf852319920f9c4d489a70466267c582c0d90a221bc2105c99b135a126c1d289a306a62a3c4d583d5070e18a4548862714ea0ba4105800f025128a64d683a7073e26a451489a494973184264420f832e015c1748a4b15822abc2ee800f041d292e004800b14952c0e10785bf17bd2bee2878b04947f041451f4a93952601aa524c143149129c61e58a7095cf0e6c4d44ae39342088c4cc4acd84622662564c05d01ca030a0afc16702bd2ac603d8285158127961e483cb134a27944d5435f86be2e72553c9a105de264a547c05d01c60e940d089a3073e0e9c4d289a906a60f244d6874b14520fb40618279052e0a644ce8acd13352a1624d89ac94c700cc5b84a49827a264a522c0d300d5131e263838694530e944d18353135e13e4285899f045e243a508c99f046708cc4d04a0f81b214441fc4a0b89f226b2504c2ef1341243e24b890f172e131e63084c6940f06744cb49f580b216cc54785e100260eba3c6c49911f21e32118c231134112964d4849504fa23e42d483c9079a0f2c4d289af135627944cb865d1326069c25248f98002002c1a2474380fa0f1c2d444a5871e1d2c252849500c623e41738743153e1644035802d026e041c65549e587d230da47cc13d17ae041425544f98a1e0a0406c83c909f218b431a88f88e6b267c14080d90e6a266c4f289eb844626824f2c99f0a1e0f2406c8999006601ac2cd863d11f3123c21b83f89023175c4d2479b886a23e23ccc811086a25123c8c78b0f321e6a3c5c78b0f21276643e832d1149273e0678ac89393034c5f086f093830d4c5cb46f1876e1bc23c6c28b0b5111ae27f846a802300441c2478b8f161e32473c321064a21da45fc8bf11220c7447349bf89c232dc2818526930b303c0a94767843608f23a6c08501062cda3a5c5e90ece1d34218874a8ecf10cc21b876693070c640908bcc930300bc58e825892fb14f42a084b292ef1504248496f8a7a30a2487c999090a268a439c0b5016602140418bd490730c4c5bc46cb967e136a214c42f0d9610a23edc839118210e43ed4839886a10c43ee4833886e10ec3ee482d8106021459c4643884e190a414c1cb0415204e29982d0901b0abc10282389017025c4064807963a01b2402c6210c311f9e0cb8cb08fa3034c57947c987722f8a3ddc3c312a51ec640984bf10291e9e3d387b10f751f0e272847509b11f0651282e913e51ece07f802a8f0f10bc5c884288acf0fb42b3478581a2035406c89808deb1bd457c478186aa0eb457183748eb711d465d4749860a2d2a3a2c4ff16cd1d0e144820c8e8314ec3d9473f84fa1cee24d84fc8e73126c1448ae68e6b0f5c6164259818e01aa0f7c03904b207bc605472d88661f02392c31503011c660c5814300cd1c360a189c08deb2bec15246cd805e01a2365c1a502bd1b260d3813a8bcf073412985e68bcb267c4cc85e513391b1e3e884330f9d1a8e03d827b04a6296a346c61f0b4d19b6071819f038917e6022890e8adf0f8c1b1839289fb2ddc1c384f3801a004c547448187b213f2236c05700b20baa203c4f3088e15ba202c0fb0271049e41c8405106e13142618833106a11b4093849103ca1202202c831024e10142408839105a1e1c4148a570cfa185433d858b0a1206d419e827f080e105c087814d0066124e068897d00d5101e2048406890320e441685f9102e153461f810f082e10243464407886220ba202c5f9102e20e4093882d080a20cc273849303ca295c33985fd080d101615b85f9102e20e43c3882d098220d452b86730bfa101440e8307043608dc0f2840795b22082202c839098217e440b86a303da079c240882d025a17e440b82bf1072153436586c714ae19c430182eb051208242ed866d080a101c2bc46a38bf2205c56d8838824f20e4093883509820df44194127824e2074351883a824f0dec1bf86c90d9a156410d89270dea20bc41d882d1072049c3388a568deb0dec1bf86cd0d92249c2ac84090d511bc61e383f68d1b1a34417405180a2080a36ac81d0d470cb441045f990721a8c36a881d0bf220cc26288370dca20a4377c32510751b96188830918b517e60ff85f88dab20e435b86a38d4620d235bc3050d6b0b14355c55904360be2354c4750a891a8e26084c3106620dc0ff8c328d2704845ca468d886220c21e1c8c3065a225214ec0e30381025e14e84e30fce0a7404b880509c20f0c40445f988da30921e1c80b098a0f0c27287c28787202c2a48a630f920a8434940978fce079427188051016152427088091766131427287c30fde298c3e4830903fa) (ReplayFast.packedGroup 6 0x6bc0608027026212c44d2849f155a16be173813a89630e4c24a85a88957040c0c9899485ff0f141f583ed07ce26944d584ab134d06be258899b00b2040c4ca80790be2064c0d7848105fe0f141f583ed07ce16cc4d289ab134e1784255c4250cdd0bfe0d78481020626540c984b1133601e408381050be204c42d784950956269417f899d1412134c4d589a707aa10944fa42ff8be2073c17f4a0989a610bc22e45af835e120408189950962266c0138a0914ba16bc4d34a5d804e06bc52e8b31134a1204081899500f217c40c984b11336016450485b30bc20d640988c17075d29760d784810206265403c85f1032612c44cd8059004e28242d985e1135629744d38425075e0d6432f4a5d932a16be02c84d30b5e2672504c61b13560f5432fcb311349186e098845a8903007c0118131018a0a9406183e1135106be0818995032612c44cd85f101e2007c0118131135e282406282a5018626a41ee83df134a26ac24f856d035e197c24041af854a26a41ef89ab07b6269c212809d0b9a186c0a9845102ce06bc53c8996941326bc3548103132a01e42f881930962266c02c83d30b62191c50489ab14ba298e24c89ac94bb15b42f8848094130f4c0138b49134a1b24258899b093e040c4ca80790be2064c60343d387ae0f4c4d2856f134d1aa609886a90ab204ea354c107020a1aa2258ca090961281e1eb8a0b0c9325ac2be8623892e26b2258c107020a009410f8623134a12a625484b10a89188e0838105004a087c25389af092a040c4ca85f10702281c514896b0c4629740ca89ab07ca0f7c4d389a90c921cd2311c3d7054a26a41ed83df134e26ac1ac84250c460e1a52ec4a7145225ac4d783d7092a01e42be4a07820e0414012821f094e26bc00f80230262030c503896b1416039c4d44a078046007c09880c3018a041c0828025043e129c4d783d7092a040c4ca80790be215f4011801f0262030c0ca81891356265c5d48bb90e6924be098812908b626aa3c6c9a91752039c4cb896b028601ba2f8c5f1169609fc4cf4649934a087c1108495125e2664531896a895b009c2578b30826704cc53b81e0894f129c25645e3831e29c2224c499051608242f1863d0c92112219ac28b083a127c5814233879a0f5c1e989a9134a269c0428660844f1254257865b1349082e1498ad082630cd44d482a502620f2c4d5820b044e25aa105c20b046504c619a89a902620a9606980d7054904c610589a502620e7c4b5473987ea18dc225c62f075904c622581310be30a244cd444b84162694098899b030e0e5c4d689a3089600d44d7841b0bbf01ec03e899d09a6269a107c0350835082e098899b0416264c14483351352067c4cb80d7041e25ac1e48577093e26bc19a89a90416264c0cf899701ae068c4ca8079030e04c44cd80590512069c4d58a710a1202fc05e84950a0d083e19a89a90792082c4c981a3132a01e40c38131133601640cf899701ae0a245608abf0bbd082e19a89a9079204c44cd8059030e082c4cb80d7041e10744d581a5132a2e8414482e900f22b045558abf028625ac2efc3a5135a2c4c4d1420f866a26a410589970792035c098899b05122a14107420b866a26a41e481311336082c0ce81a112d626544d580d3083a19aa19ac335074e25aa27ec2090bba17d433f4335935a04c44cd833509fa033c4cb819f132606844d58b5705d2126c20e873900262af227ec3350262266c0c3839b134a126c14484fc8b5b09844ce444b85161e3219ac09d044e0cd44d542278262266c0c381a70342089c4c942ef85d2264a113cc23132d04c60c38131132e2a3c0ce81a112d626544d580791342089c111899f1332034413f8033167e0bba19ac3d516ad04c6098874285df26a41cd89a507aa106a098c1310286264c4d082ef0446266401981a3132a01e4113899f04fe069c4d585df135e033c0c38335183a26745278a5d092a26941ea857c866b2c6c2fa41318be604c4191c0d501a20a964cb8a8f12d504c65bc8187134208ac111896b135a266402a8b670be216644d585f704fe2f044d381311326067c4cb833b183a2b8c4ce84d3135d04c64d0822b04fe25ac5b385990bee26b42f889ab0b2a0154503822313322de42e385b90b5a0cd44d78997033a04c45d082a51826094c4d28a5d133904c60c3819f033a2bc44c9899517420c8c18e813100f2055c2258ac096f316445b3874295c70a045714b678be603440374a0793d6266450385f295e3067c0ce899315422652503ca2912d600cc17380d113420bbc4d6899315e20cd45038994967f0f2c20d45f1834e06844c98335132d177e55a89ad030e17c44cd828b09322cfc4c98143132e06740d08995174226ac03c82e9041a2ab42ef80d314ea26a40948b578736269259fc28b030e067c4cb80cf0f1917c602a81870b5a0a344c981a3033e26544cb8079019e19344d085f1167d2ad61eb83cd15ce26921c4c41d07111d0e514896a8b5b28a44b5874300f226540ce8997028616b23a1c96b051a061c3a181431342265c11382230342267c4cc89ab01a200cc1ec841a8e8725ac14685ad132e06740d0899513560f6455a8033133208843a180d1133d2ad60d089ab07b20a3402b8187154a03442f9cb4b133d16b64d6833596962d5c4d7896b019e061c05f80bd133e09fc19d86f505ce)) (q (ReplayFast.packedGroup 6 0x125432d4287844626ac1158157132a06bc4c980570be2007c011813113521f5c1ef89970186062c22a8427134e01f432685910f1908ae00f80230262031415280c307be26a2111c287133608cc4d2801f004604c4111822b018a0a9419189a9133e082c14889af0c4612a2115c233134a03c40d789930446066420e85f1155e177c4d7856d0ec9088e143899b035e264c0cc8233134a10742f882e71696267c4d083230456088c4b58999006601ac2cd85af083618ac24a8bf6850f0bbc4cf8233134a0bfc4d7849f066a06bc4c984ad050d0cd611989a5035e264c078828f133a0ba42df812885ff0bbc4cf81af1326066411989a5083a17c407882930902177c58842ef86460a1e0d78993033208cc4d2841d0be20a1c24f89af0bbe06bc4c985f1033208cc4d2841d01e22c42143cb7709e60e2a0abc287133e0bbc4cd81af13260ba40ab4287850e26bc177899b035e264c0c88079046626942f880f1003e008c098829309020bfc0618ac901d203b44b589971352050c1e482e915550bfe14389af035e264c0c880790466269402b85f1078a0f9c1f685b3134e26ac3158359083a0e120abc15706460a1c4d782ef133606bc4c9819100f208cc4d280570be2007c0118131066a16ac335834d0c5e10744ce89ab05fe030c26989a706b20ebc2118854866b08cc4d281af1326007c0118131078a0f2406189a901ce2ea44b5865d132d055e1918287135e0bbc4cd81af1326064411989a50be203c40988297133a0ba4186839d069a055c1ea8423159e26aa143c2ef133606bc4c98287133e0c8c17484aa850f0f4c0608233134a0bbc4cd81af132606440788131051e26740e7830d05d20cd414389ab0bb6172460b815687a708cc4d282ef1336127c0d7899307a612b617484a887a708cc4d283d705de266c24f81af1326064403c80570be216c42d98a910c5612ac256899f07a6175c4b58013000a0e2c0968aa4895b06bc4c982ef1336268411989a507ae06442f8807900ae16c4548849f045a2f9c4cc44ab846626941eb81af132606442f8807905de266c24f8aac895308cc4d281af132603c400f80230262031415280c313520f7c1ed89ab0cca269a177c233134a06bc4c980f1003e008c012813105de12a406282a5064626a44cf8291162e082c591821f07b626bc4d582e7134e26b424b86648953053c17784a9035e264c0c88079046626942f884ab135e26841158648895701e40d78993032217c402b814f05de12a40528a750466269407880250532087c173812913560fb449744a9846626940d7801f0046009409883c507ae0f544d789ab0532087c06182cd021a104442a434d835e264c03c819101e217c402b85b1069a16ac2e48b41061a2cb40b38b650672070c4cb42ef829e08cc4d281af1326007c011813105de0a6424084a9078a0f2406189a917521e3407680e7132e16444cf896b0b722bbc0a182e70de912a60d78233029e0bbc14c8481092a06bc4c9819100f208cc4d285f1134208ac2be896a85df33044be84b30a7e0432119c1af1326015c2f88233095a125425582ef133612bc4d789ad0952265403c81910cde16c42fb86471696267c2868ae3064a13ea337c4ad05de266c10c801f004604c406282a501860f744d444a98212042c25442ef846606bc17745a991f216a22f3ca29133512ae11982e7035e264c0128ab5135e2e9425545c1835e264c011813101da2c5c25544ad804e12b41c945af8be2293c4ce807b083512b611982e7035e264c01280c1043e12ae174899a846706bc4c980570be208cc1e283e907c60f741f589ab134e26a44d7819900fa0a942d9863d072e268c4d6850b0de108ce2d78a750b2e0e7c4b585c1133608cc4cf839716d6268a119c13109560a4411984ac8b830e7c4b585af14ea165c2e08a910be2197c2f3899f013a12aa2f3c5f10bce01aa32fcb690bcf001410345af835e264c2f880f1004e065c0978393092a0e7c4b58143072e0e6c4cb89a3135226b44f28035054a12ac2d7899f13361444257841b0a52086c38745af91f22ab2255c1af1326015c2f880270b5e0a44147899b133a065c03d84ab15820a9457345bf8b7e14aa2d7c1af132617c4078801f004604c40618ac9018a03a44b589970286062c0978aab14ea00042cb806889632d2c4cd44ad895a26ba255c5dd164a14aa1cec5cb0bba073c0dfc2e9040d06be01381bf135e1aa432f81af037e26bc14c899b073a0a5c4ce81cf0be22a14104439d835e06fc4d782991336040c4ca8297133a0c340e785f116a506fe0d781bf133e0a3c148899d13360e742ed84ab092a2aa2255c39d0bb606bc0df899f0522266c147899d039e20440d780c1004e0e4a1cec103132a06bc0df899f051e267418682911336073c2f88b4e837f06fc4d2839d133606bc060802704320e4a0dfc39d133612c44b58055020626540d78295133a0c8c25580ad00f217c4078813107ae16c454e85f702ce16bc19c833b037e265a2d7c32315c626b2258c103132a06bc1ce899b052a26741868a8f132e0cec19185e7044a26621e9c323093e2fb4566439d8be204c425883cd07ae0f4c4d489a5092a0e541ce89a312d62dac2c88a9f0b5e0832258c059064612ac081899500f217c42d885f7096225ac54789970cfe14344d644b18956040c4ca80790be2) (q (ReplayFast.packedGroup 6 0xb9c1118993000608c44b58007026204cc5d489970676057c56f41338006031409985990bee26b428882a704a22992099c231046625aa060c2e70446264c0cb8003018a08c44b580550c9a2b042c885d10b7a04cc0608233134504ce1118993032e000c118896b000e04c44d48ba901da265c4cf8aef067626540af89ce8183088c4c98197046225ac00180c50152029c00389a105da0bc406089990066106a060c1d106bd00161118993032e000c062823112d62a5c17382231326065c00180c5046225ac0a18997175203a44cf80c113460e5c4d280050002002c5a68b68818300d4119841b0b22002c54f82068007000c11181971325000e139899d010604f409989a500c60304001899b04fa08c44b5832300aa04c41158ac100fa269c1f180c3052e26bc145849511f10a2e001899b14c61d42139c13d0182000c4cd827d046225ac191805500f62b04115c23112d608ac4d485950466268c0998397134908ce01a8a44845704cc5ab413d82662694573823112d6028409989a50182000c4cd83c7134e08cc2b741338266028409e4133846225ac06083230006266c13e8132842b0f7c61b413d8182000c4cd827d046225ac191813d092a15dc00fc3d5003d04f60608003133608c44b589ad09361d4425e8687003f007c4d54133950a15da002c0550c9a2b0420d8b150b221774002806f025a081a001c003052a267414c89af01820c8c4d6850d13d62b144cc400380c204c400189a91566269c09e8133134904f600189a900c204c41ee813c8267000c4d48061026204cc4d583df027b1d2c0614133800626a403089ad018208c44b581310e96030c1f089af092e0a040cd8ab880070184060829b046225ac09889ad0e96030c09e82ef134a13e44d782ff07da0f9c10f89ab134e0b9c0cd8aa7083a04cc0f080030c56166c522413d846225ac4d680c10646001c0988273134a12bc1f483e3135e26ac4d3821b042a04f4115828e84e7030427c8505135d08ae0cc89928183267c06089ac8417164430b83ac835f29244cb40c1896203043a581310932126c4d789a5052609ca060c0c100be01844c9899b035e082c174870a84170304118896b00c2266c10582e70456266411689a0845720a40198a92835f0304118896b00c2266c03189a500be082c4c98007026212e414481970aee2a5c1e48a49134226a40d78996818312c415289af046225ac098828b01822c644ce822b15522a7c2c8838b134a0f5c2bb438b846225ac0358035072e268a060c28b0e9608c44b5813101820f141c58577134a19844d4850b0892073c4ce8261039626621c5c23104550a963a5823112d604c408482931352030c15283eb07ce26944d38b0b0c522a445b88033133208844cd8aa90b590d361408ac084632844118839d135e1d2c02e834d1352039c098838b07ba030c4cc85e7135a143413c8a8f132e12640e584fc873b1d2c02e834d1352039c098838b07ba030c191829b151e265c14b833b046217921c5c34d1352039c3a58a8f132e017409889a507160e744d783e101860a6414b899b133a2aa42ee85f5183a2b321cec9a5069a26a44d6850d04620e8c487438b81ce26b43a5805d0262126c24b899b135e0a64568434d8bce001c098834d026e264a1a6c27d064626b4547899703160e7c4d283c90e750d061e48b0e85ff26bc1f389a707da26ac03e805b054a0f140e881d91332267413d819b0b6217ac5cc42ef933e144419182ef03a207644cc8ac513390bbe1f189a707d226ac1f589af0646001c0cd8743051f015403e8281078a2bec20d8bb1005a0d6c0eb4287872e268c2b78035134e26b45a5899f0a222722119c3ef06461292115c20b12d5088e0038131026d082e06789970646267c15289a9026226840d7c341156d055e0c78bc0821303b410540a5952e266a00fc3c50c35001e0138233134a055c4ca8007078a0f541e789ab05de269a003c0071336088c4d58233134a04c400f82a5064608ac4d4899f01821704149828f08aa26bc4ce849f0a562ff4052401f835e264c0cb8233134a06bc4c9800713360ba400f89af0bbe2a142f88007155a266a00fc109000e266c11989a50be2127c55682231356055c4ca801f004604c403e89a707ca109c42a80c28213088c4d58157132a04c4060810900fa269c085c42708b90426003899b035e264c02b85f11582177408489af052e2a344ce4109846626942f8849f0419001e11189ab000e0a544ce807b0be20a444cf8323035e264c02b81970b66178405280c102621172052c157132a08cc4d28423084e19a44d34007844626ac0ab8995021604240d789930be203c4012822b000e02944d784a70bbe087c1738197155d029614382ff12d608cc4d28b4b0e69001e1438223135608ac0ab8995046626940d789930be2001c09580a5135e0bfc4b58143132e0cd44d3807d140d02960d78993000e04ac0968223135608ac11989a500ae17c407885df07da029453a892e800f0a1c11189ab0456055c4ca810b021206bc4c985f101e20094003896b151e265c0c582ff135e129c2ef821f05ce2aaa17fc23314162692003c233134a06bc4c98287044626ac11585f101e2009417f8197000d0cd61f2864285ff088c4d58157132a009c03e89a707ca0bbe21383b4800f015c55585b315ea0b9c3158007043e) (ReplayFast.packedGroup 6 0x1f822ebcc7112a5174602e80450f6517064b38969097e258a2dfc031019e051403445bd80f609ec56045b3860a2e52099c5430816103464b81328b63079456c45af849a11f44a045ad842608ea2d1c43508661fba2ccc7dd02261e5a2c6c3e7076909be03f826e8afb15f43f284330fc515f621a843b11ad15de29587ca8adb07c40fc802a8a5714ac3f5832d0f9915563b888c28aa720cc45584390fb108ae11587bc8a6310dc21d88088a570c8418e87d48a3b272c3b489e68a330a241428a168a1b212c427832110d114162a785491121140e42f894a852b07fc14a430183120c021c4c3d5071113f62a98c5e891f0f3424744fb8326168a171c57105c50c5e1e48b3c814b0c5c052400b81da002a27cc19f156d13ce06386cc84b300bc12c44e389c62d0a26ac4e10e8905960d181648963138465444af80362c1a256c5490aa912ae06e8b728953037460141af884e06ba252c04f14d912561e883b708be0bd457586828923047c08d8402890313a4534413d834204f222ecbaf0abd112610d826281df0c4c2b880ee8803152c3b8836f0bfe19cc200867087df01dc02a80c717f10fae26e84d7052e141a1e9ca0513d2050c4c343ad87920fda1cec03b06e61a3404542a983d20aa21c5c1e90ca217f4409848886bf07a41aec74714fd0d6e05084b4869b2cac59b4345823e1054540433b831606e2191c51d0a3215aa180c14506010bfe242806d138a0dda178c3db07690bbe1e88ba685db0604024817e85c70c4c60042d581fa0582168c7a910f50ace42f895c855319442fe853109110a9e27481f918910a9627087450eb6246c26a429d8a062cea14ac9770c090a3e18882a1009e17ea145c31b02fd0a1e18b81f70e9109ce013801d024908c604283e5176d08ae40a811310d9089e2b285690691088e4f789d102822632103c441126d080649184451279074649f8925129106fe0ce829c835f0694646413d94f2116a08cc53b0a860bea077c2b30691030607780c102320cb445c413386322df208cc0ef0182151c29d849502321e5c0968a570ce619ec2fe858b02660dbc1be88c3027a2ecc46384ff09c22e2419288a4827b079424a853b0a8e030407781190f2e04b452b86730bfa19ec2c5813306fa230c33886030a7a10541d2813d0ee6212a09ec2bf064a316417588a5101a208a099c417021e04840a381491096033c15f858d05aa0a240e5803306890466060832d01df03042ac81190cee19cc3288133112a03bc40f8c45108e0c6429e853b0242105c171836f198d03be2ac888f0a7603bc1b7813c81df1564447853b0266225406081190cee19e42c486730c121944077813d882e043c090884700a621da077c4e514d20c6c2ac837f06f6122c0f280ef0ae222640af813d10ed057e27287c304e213ac381413d86361c1c382853d0a760904126802b082a056438b813b108e313c66040ef8ab203ba099c5590a8e14e429d8132823315642a385390a76046444a813386fa105c248810f0242079461f884682630e8420b4119818215642628899029603be473887c818303bc4348319018214f464040ef8182138c2ac889d057e151c06085610ce617f45ff82d08183254c2a3853b0a7a156444e8c73018221a418c812105c6079420b836f1766256c632870509fe1d6c27087451926074c1ae81f716aa0462060c9310182105c1b78a570ce6194430480ef12b63164262884309160c6c0f284e50ad615cc15782710482232c187814f085605fc217812987ca30da077cc5910860c6c274856b0ae223d418e88ca81830afc3008930814b080409182e28143150429c82f8805b0f2c0cd864c803f03541a6400d8f161e44192832d0f25002e149851f0575002606b8b46800f0c442fd40058a0e0f9c26e40038be2000c002800713ca2ea2003c231000e000c0778005003e2d5a003c0050142088c4c98003018a08c44b580ed01d226a44cb800702860292003c01f134a08c44b583cd135e12bc14340058446264c00180c5046225ac0cb8005133e03a44cb8143014a17cc002c003018a08c44b580550446264c0cb8009158217743268591000a266c174865e800b00141118993032e08c44b5805500060314004864d0b22002c4d1800d005a00cc4cc81d1000602b405480a7046225ac003821f092a00ac1ae835b134e2ae44d2400d8446264c0cb823112d6015400180c5001219342c88206801708c44b580350019002600282231326000c054800700f601f4000800b133a269c004899903a614dc4d1800d0b222a7c0df89eb1335003600180c5046225ac0038131046601a45d481ae80130a6c11881e50472000c0028009132e2ea4075823112d601ec4ce800d00020a6c0628a4f092a26b4288806b0b221664310862d0bee089c15489af0a5213ec192870e801308c44b58079132a00041118993000e04c40a1815f16b500161118993032e000c06280a9046225ac00382e7000a266c060807b00fa00244ce89a703b204cc4d18537133204a45d48997028604f2094c07d134e000c03c8995001200041738223132608c41f78b4b01de081c2c885b9072e269409483351355081e118896b00060314035413d825e2a5457c41338182002400082e70446264c0cb8003018a08c44b58133133e03a44cb8143178e01a2099c0c100f2265403d899d0012))))) (q (q (q (ReplayFast.packedGroup 6 0xbf61d2800e84af11c447641e981fa058a029c33d09821314029849112a906b61f682930139014e19e84c500a615643a5821b192a095c49687b90a9a06b418382fd118e331443241ad8a9a13143dc88f114ae06b433d8c4b0b1609fc207830510ca044c61f814d03da07a424942578872014a050c3030d25014e19e84c50436014c12b83070142202424f87fa88930dfc23940a1862a1d2c183855904363254224874101422fa40da801703760bb212bc053067a131412b87e906421f7a12bc33d098a29fc3388a5904ae13ac29b88f109fa239212bc21b0ab21d2c34584b50a7e095c1cb84168a6f163c19088c7088a22f2029c33d098a1d2c35b895b126e21bc4698053021e118c648450f98fa219225ec321119d12e608e802a894b1ffc21987f086b71564149835a867b0cf4494894f0986253435b88630e96295c33985fd118629ec0878463120511e60ae85de88c7102420b837f06f611d40da433d98d60cf4248846304360c1c23c893310ba22ec2a48a8b06ba10c408781e5124208ec204849d874a105a23cc49d08f1127e2ac849e893b086c2ac8307093a234424fc4450b1e13ac1ad449d8a9a325410d85590e960c1c2b086730bfa2b640f2823b00e202e417c4491886e2432231c91308c611c621b88da88c70c8421b8a7c881f086c17b855905f2329c3a58c95017204dc03880bd01561d9c11d825b05750bf61628007081e03ec17e4455888a163a207c0b70541100e1d984d68267260c099440188ce10021a6c12d13e50d1613d8a16867b04842d94067805e019a0d8c2b50361003e007850e85d3003c2ed42d5801e172214ec00f05a90a56007840e8513003c2524133801e04ca12dc00f0ad9095e0078490848b003c1a64231801e0d12116c00f0461088e0078402841b003c14e4209801e2aca0e5c00f0a6d04260078108836b003c65541b3801e11c20d8c00f164106ae0078cc8822f003c24e40c3801e159a05dc00f148102e60078926816f003c64b40a9801e30c2051c00f1631027600780c28057003c0154091801e294a043c5ef0ca6096c244824108ca1362031c00f081e1b740154061801e2caa02fc00f19390176272856a807300e412b81cd01121694122402181f604da00bca3f026d003e00780170612008200bc021013a003c00b8315056e02ec031806100be0174090800705ca2e0c4b78705178a021c11186e3199e0274030805f01461f02043c6a7010e17dc34a40178042027400782b700c601841848017000e2e1c5c1896f01221e0c38887790c3617da048c09d001e0c24188801705ca01840318b8312de07945c380070be2028c2fb8709161a1c2a00bc00f00c2017c1318016810f027400782b70d4a0c24030805d098a08ec0ff86a0802f005c007830901520274157809100be02dc35386d10d7e1d84388812d1362021c3aa40b78be2158433c85890c0a003c18480a9016e018402f805d0e0a07041e9898b082a0a5421c809d001e0adc14d86bd0d72310c275849f03661aea051c1ff001e0adc05c80a30c4602e626084c50ef9028e00782b703fe1dda04ec021001e018402e83090479003e17485f3001e00841828600801f028c2f98705036a02dc05481c5001e02e405d8021013a04c40d581b10812045a051c5f30e0a06d405b80a9038a003c32380b9004202740d58a570cf6192c0d8841d0146118a0d8c06300ba271c4bf40a38c8e1c142f981b5004202e404e81ab14ae19f430a800f025602dc05481c5014601741e4833d0f0a1cfc3b489ca8357028c00782e9060a30620a3c3c90709045e22a841d0d11028e00780b90be602dc054806100ba1c140e281b512f605044e1809d82420082007c06100be003c05b80a9013a07144ee409d8cb617ca007c5f30cb606ac04e80a30cba192405c8167036219cc33d85fd0b16051c018806b0b22164c54f85b5041a082400781cb18aa045a0d8c4b90c8e295c3af41ab8cba192432382e9016e02a4031805f035607144f184bd13be08b44ed81cb0362295c52a8abc8363184c2f941ab8be606c40d582890b5119762f9865b016e02a402f805d038a25ca324c5f30c92196e0da87048c9302dc054806300be19240e289e28c93126c05b80a900be07144f3464789720ba42f980b70152018c030805f0efe1a9c0108705038a1d8418281b50e2204b44ee89e30936279a05cc02105d20c1438286ad017217cc18e86ae89731c1425c84370ea912e6323876309721a62323c06100c612dc2f98a570ce2296425c86490c8e1c4a324c4eb09fa1c12323c31d0e5d190e0da84628c5b0c6c138462389861dd230dc4c5097e1dfa305c09900d1181634d843b0d210ba617485f313da180634a831d0d2d0ba601080b7015207142f9896d0242017c38281b513c2017403083d305d20bdc35645ff82420c642fdc4170a860b7a2fbc06100be1f022fac37d09c517ce38f87048be315342a786fe8bcf14c42628c6a8bcb0a2c59345c9810230ea208c3bf00760d4c1a0880506e90b560408a5f08220b52282c54d0a09143e5298416866f064c19b830d0c1617240aa44118a8a103e208840f00550da61b48cbe87f30f3428783f8850710dc21d880a839f073c14182468bc3139423e824d09b10fbe0a083ee8a6314c43fa8439120d177e208810c8bb7020c374457780f22bda295c5770a56) (ReplayFast.packedGroup 6 0xbee438832110f10b961488416843f087c02f831905c902ee03080bb0106136a172c52b18da1fe421c88e685bf0d940eb8c8a85bb10b414a842a85b3255c21b8916843f160410f42d1919623d418e889c8177018426884cb016602ea163c8bf05a20cb43d488a285770ecc1b642ad86c60e341f540b78bd2088c05b429985f61702148c53f10e6024210fc21f03e6017c14882df08260b7c08e84590bd210a41d984908523017c1488613074a1032148c21f05b217ea10fc21f05220ac42748c528523017c2b9849e843f087c1d38521047e03b4148421f85ca0b7416381230e2e0ab410f830914ca08a4294829905750c2616e82c7046e32d419184e109b5087e156839f05ca017c20a82dd0a8615cc2b58349094e0b1c2a08543016202f4248821f06da1334184434985ba017c2a182370692129e5ae810108b10ab6172841505ba0b1c15680a7015a12441d4823b071e087a156c2dd058e0a4411d823f14ca0ab415dc75b043d0a4602f823b047e0a4415d449f89ca332a22cc7db0afa0c742eb440d8bd22f2c05a80b103861164206868f0df61ca45e48732881b1a7c218869c86d7138425884d68447009c1114349817a02ac15d4311876614b2184c38f12f90bee32384c3098a257a100c20103a10b26127868684470ecc214405f8612017c18882df000e1ac42a18613082d017e188830918b6048402f41f78a4e0d1a05dc47b09b6075c283405f823a0c2402f86b5059207fc18881f703ca088c17b820504420d1c05d85310ff231ac2a885f2844714e46668137068e0d2c05e82610aca1a1a0fbc2c90612017c16c8695199a0bea02fc3110612316c02f4163874a08f202fc5ff00bd0406642842a80bf017c2ad811d06221ac416481f3061202dc16c8697093e0dac296405f80be1fda05dcb59027a2f9202fc2c900be07fc2f3405f861202ec02f834716b204f45f2880280bf047418886b1059207cc18480b7071e017c1bd81fd04460db420680bb05b2043c0fb83b3069215940b185050aba19ec2c58453068e06a43378bb509b6129c11e810100ca12e21f0c9510872203a05dc5ff017509260a18688820327dc5158a03049228c205dc2c90d6207cc0fe83090622040405d4143932228340a189f284030f8410084bf18a2177a100c201128e110449a43e187c212fc2c743e184022562080c2c90d62017c16c83e1071e0d9c08043e186f6088415a822f07520f842ad8bdb0a5a1a5a1f0c4b707c20ffa159c85f0566140c2208938859317fc18489110a7a0a8435882c906220b943098541058e17442a1839f06da0ecc34b42c9861219fc184823f06120a84155869112220b1c16486b1062202dc309838f075225f434cc3e117891a5e31187f9065a1f6a34ac2f904420d1a348c91104760b1c10f468d82d600e228ec51d028a1c32345c5cf07d51486290823e889b1da44bc432f865e0ed205dc0bb08991a263d38a428937139461e44998d12126424d8a3c8d13287424b8a268d0f001426c44db89b2136c04280608cff0adc11f466f815a02f40e04003806200bc001420784fe0fba0e8c20703a1113624882de83a324b44ad844d03a1081e492820703a11846308855e8be717cc47d843112090bb617687f2886b194c30d8439086a23da335c66b08761cb2335c7bf086a20ba334cb9b044606d2332c1e504bd198656c88748cbf043c6064653887610cc21b87fc8bb7176c21d86528cbb1edc1f887a28367047c08d81b28c4731ec449455784fe155a099cc9b0265175e2eb86c6826704cc57e4159827204ec08281588c37188c3f645ff9306186a1adc29106b50fe606c83f88b03260c2ff4231882608c202cc0590b010bfe02a8b9e806700cc17f465b8a9e2622004c18f0011194e21a8850881b101409c82c9170502de24880b705c9017e18483110a861034205805e8c932424481415b8156056a323c961098225922f7c5ef11311296252843b0f35005600a861f06ed188e21887ee854f0c6c04782a6888713043d542018402110c495461b861217fe09083190bfe0b7c309c37f06f602ea302c83b086e210a300c8cb086e22d22e4c5c90f9e10dc3e943fb87f614a22fbc43b18dd17ce2198437127917c62f887f5086620022f8c43b086a23f22f7c4371111177e4a284411265176e3e284330f8d175e21d84351101172621c843b110516ce1f688c28b5310dc4424537909e10dc426447181f62bb2029c5f500a5115e0ff874885db10d421d88fa84c70c84466405380a6098c176895311da0c8446142ed84c631a4176826306420fb621b88ac85db098c029847084c7130402983ed04c62314477832112b1098e1f68263098203aa131c26307da13041908437115d098e02983ed098210dc46e40eb886e2462029c2ed00a615c43728307056e316c41c83470a6e0c5453c80eb038206740d0819f04c6328408c8213085612c422b85a5882e09cc1da458f8bae24ea293cccd05ed0bb6183852682b706ec18a815b05da0254392456d876a00a4127452780a60adc293456783760d2a293c571044e149a0bac17509b514de2b88493069114b6204878689fb02ac644421d8ab20be417d821d026a2b5a25cc14d0f4d127e2048544892715a429643fd90b610dc43443fb87f60ff404e4491824612e2239c45b081f069421743ed80a60cf62ac821b08d5)) (q (ReplayFast.packedGroup 6 0x80c0288b8082eb297c2e2401d817e02f40028507003a13941578347033e046465084d70d16169200ec0bf017a141c00281750aca15a41a5819f02320bdc650821314ca2eac00e84de82eb141c0ba83b5005211ec16441f1827a09220afc2cb03e1056e1d8837b191d018e5f4810080c30c542b3400b8fee23fc18a86fd0016083c204806309ca0abc111810102ba018417b821300560dec0af829480c723fc005840902b604040ae80610422084c015806306f60a541f4845a842323fc10782f68017047c005420f97d209140f142059716047c08d806100bd07f610d855900e20dfc17c823b0a862e020f9c86d097e21aa0f8c1f10b5d078e204810083b7247c4ae41cf97160dfc1bd83a50b5a00aa047c1cf062609dc0478091074a105c157849b02f60d1a0e7c08304dd054e165821305f101be580806e824f098411d4111800a0442031cca300c5044614e81270222052e2b8848082230444262814b086e07ca0a5c88904722472093c29d02960444262850f098a049c62c85ee824f054c0934143890a3132033ca0d1322050c4f989bb0316019a0afc38f0559054e21b884082230a7c0f181cf053a0c540b381db10b6247444688b50eba242c3ac85630cf2162433986090bfa19442008ad914f624640f281e703da043c63984311716057c1b78241090e087c1878469065604442bf815283b710dc14f81cf03c607f42b186730ca222742a781da83fb10dc4ad41e383c60ce40e782510cee07f410786710a9210dc31f860304220afc196846d0e3a1e5413888af114e1154096844509d60bac2108205070212da138c6770ce229642a484070cea13b45d6819b08ba0fcc1998a5a84230a742728a690cee19cc2fe82af10e21e3c1ae8a7b03ca043c3118b8b06120e941088343047d078e0fe843703c5083e14f820f111208e619688b0841f10dc0fec29f039e07cc33b86730ca215240edc6b1053a07f40f281f903e22ecc1b781da83fb0a742728a690d620abc18a849b04e2023c126809103b60dbc1bd83a5090e00ac232823f04720d0c5278beb018215120edc091082e046c03082cf0a8a03042ad41cf83b6073c63f8c450c09073e0e7886883b707f40ed8c45086e1b520edc20f086e076a0fec1fd188a208c196881e83fb07f4107429f82960a76002829103ca319c56d85c88523025c3fc8c6d0642154a141c3211091092e5c588c0812f309c04b8c6a839f31144214097812e130426281cf049614c402984e10db21e8c3f9865b110d092e0028859053e215a04bc7f901520ce433b86730c120a0c1488313055e025c21c829d0812139424d855304e20cb4120824b0b920c3c183814f085610bc1a380dd0459025e19c809685230a4432882b908720a7415487be8573194441888f705530aa432f8b6e812f152404b879f198a22aa054c00518cd0076013801d01510a7e27f84e117110a76329861a852310c42d142878a860a7210ec2cd043908c608d823083ab00140ea426381ae178a12ec5e908c5018e2168062849306745f241b58bd210240da41b38a7e06cc20b4245834e2f92111c1bb068d087e5e88ad9061e00f407a81931309083e4228437108d07f60fe886883ff10dc40b41fd865a212a0f9c899118e0cb44ad41e390b621140edc32d1091073e19c8282826b03441074123951a2b0c0e7411d914210dc452400586ca160400240bb865e0daa05bc213042e0b2202fc2950055001600287f680170dfc5c54005800a0a1c0f14005800a078c22b856914d600140ff81e3060a1054170400586ca0014005833d043d002e0f183650d26017c09181f303fa0a440ed800b047a02ec16d811d016e097205dc3a505c9002e002836503c6048c0ed81fd03e6138402f82b9045e098409a811d0176136c18c800a826b1a4c54182e50742149412e85e904c6083409a82f683b7048c0f1836500a600145328225044207f40f9829103b62a0c098849283b7017c34981c30522047405d82450446076c2298248852b0a5415d412383c60d94170811d00be0b145a8812304260974131ccaf05ee069c5af8be48247078c1b282e1023a048c02f80bb058a2d44015831104bb1f6c63983210af9088e01583b3048907ae26d808300c2100c01540bb816221cc09b8ca0800b078c16283650d560d940f1800500be02ec0f2869300a615f4256855d0cf216243398651044607ac3cc422389162e4c2f8866b06920bb20f5c26306ce12f205dc4090bd200140fe81f303c60d94349805304461244172836f03ca12b45308c6a810f0dbc5f7400583c61d242b4836505c20474091869300a6017c00284a5095a157433e86150cf216242f8857d0cd6145427584db010e09040f58c990b45001602f81e300a60b143a4836505c204742b48123017612b42ae88730d260c442968491000a136c120853118da31ac33986510cf209745c980870bee20d212ec42303d61fe41908833104107ae0f5867d0c2a19e42c486730bda0a7c5288c111932097406b81730782022c21e85a686cf0c84276851510490d9618281e286930ef452841e380be078c168c2d111ce27620f1c1e3064710dc17d431986f61242108c51d089a25c20f1c601086e238c18e888c8017002c1d4856f166200a41b3836a817711f405d400589a6001410881e2861332cc3648be485f70bec19683251141) (q (ReplayFast.packedGroup 6 0x40c4f4407380ee016c0738a21079603140c7809704c62b04039898701ca28642888a24812f00240738a210796025c4c380e5143209ec50b80a70c7218dc55f862f09a6287c1ac83b903c20bbc1d5841d13f2108c0b289e8812f039c51083cb018a01cc31c83c107e901ce03281a90156025a016c415143500260738a21079603140048a1f06b20ee439c4009944e00b450c80e5130e03a4502805b01ce2884055800900e61a0431c80978b2a05d2039c02d143203a4502818f01ca261c0738a210796031405784f109ea025c50d80730c8a114421185ce80e702ac55f8595071213cc0ae89e88013281403b80e7144202ac004859102fd00b603b805b01ce2884062828107f200b431a402181be036c11e4001944600040398a1f004226cc06f809e8043288c0008073143e00844c380e5013f2864140827b01da289a010c09f01ce28841e580c501ba28640748a05004227340a2816f166a13ca06ec0a70c7203262ca82588043039c51083cb018a00842cd863d0335008603280ab004213ca039c0e714420f2c05580730c7218dc2ca859f04fe286406f80e901ca26cc50289870772032427989cd004300841e9407381ce288406283f5077226cc06f81bf143100060738a2114460f2c03989b301b6037c06e8a19014e261c02a8a0501ce28841e580c50c6a00042bb83d3015b2fa44fc400180aa18e431a85950012000403440a781ce06fc510407381ce288451183cb018a01dc03989e900ae066432681ba80e7039c5108a230796031405780ad014e01cc50280e3163e261c50c802f00d6166c31e81bf941e28920dec987005e039c51083cb0f9101ce03b80e71442288c1e581bd00e600220dec0e7144203140ddc63503370fd41df8185872e286a039c05500e6261a076c4d3142d039e07680e70479060e1e9814508e227320bfc987140a05d6279817387a605760a280211399056e20a89cc82a7033c54c413d86aa0eec177859d011504d6274862c826301ec134412d8a162e5c24b84c70c52044432084c8824f142c1fb4121905a04660028024821b014c5f84003800601a2077c46f1499032e02d807d079e2b02060c27d180901863a584750eb6135427f806108d612cc0ec8363054a1024224802b072e320a030c00f09fe138402981110eb60184090811f02360c2c06081eb03b2032a060c547001e13fc029811100c20484185810f018213543ad891b096e29941588529074e08fc0f28111187e10dc17d886080c314ec20b84ff0eb60e5c03084b6801f0cf4088800509fe1d6c0078061096e30e41cc852904c20c2c11d406194ca0ac41d08528801f11d43a6800509fe1d6c1858a4705a20034163828d0862032c0ec821914ca0ac429483fb146a0a9c0c3839b146e13fc52384750e9a1384007811b080a07ac4f983a708a604b44c880610e0204d2065c4ff0eb612dc61c839f024e14a205dc4e7036502de0e980050405025e1df8a730681023e06585bc80e30f1c1db868280cf03645948914802316e4310841d07aa0044609406187b20f5c51c40518636017201ec841086e20da012c5f50015007656382d68017002c0388307003a325410d80b9066100760058307003a0094157822905ee2fa466685f9164e1c92012c025060e002c0fb801c804b0c1c005801d044a084c1838227068e33346508025062a023c62d80b6804b0c1c1a38ccd044e01c41098091044a09cc09e81bf085604341838ca10426299405d8307194202da00ec07105fa084c3a0849c80170c1c005855904361d9c0a982af047607f4101400b860e002c0778741003a0c1c15a82af05ee2fa4666820f01f6009418a811f083d00964018125009e025a00ec2b5055e0c1c00e831502ba06ec10f401d855e0c1c17b820f003a067c098401d826e105c01280510475002e01e80ef0442084c1578a650016047c08d82b7060e007405f806114de159426d401d823e105408d802b05560ad418381b100420e34650823104120ea2005c2b5055e31d41838339003a0464107800b00a6283403381731375002e183800a82330c1c40181e900a628344c88a2f142a26ec50080cf0d19007615b862503e2007201ec0ef055e299411082b5056e0c1c08c831502ba06ec0d8815b078a00f20aec17f030a05d464f403d853600f20adc1e302ba073a01ec45311fe014c4c88a43145e28544ea819b03a201ec142803d16723082098c30708a6200c0298a0d1322290c4ea81450f4d0466077822104810076183801c822731141fe40ef860e08f4183834701de088c0f88434821b024c61e40ef84220c1c0c18ca10232085c1098347047e07e4077810d037a046c04e815b03ad043653c827306c20e4c57040ef84220c1c1a382170306046411f81f901de04c420b837b072e096c05c810d0952044c0de8479013a114c1e282450402263c4f88a3313a626e40cb8206822729e409e8507048a014c14c83e10f6a275c0f987b10456044c25f865c848b28d44c88a3b148626ec4f989d504fe0f540cd83ee84230c1c0c181190426084411f424185221fda0c1c30717d20d1c0cf8137020e0404229801b199a084c19c82e7047e080c18980ef086a059c0c182650482080451689ff08ee274a120c2e7145e275423b8a00847328741ea8a22843f0bdc11d84af026d06ce1be81b3091902de05b82f68423) (ReplayFast.packedGroup 6 0x5ec4e68019130e0e6c50e83a114360d4c512814113d200bc11c817713f200ec0cf803100f203d403f8a1901a20bfc20d8b6304f206ac24c401980120e9c5104013802e281400081c10c66261c00b8a05033e00644f440098042002450e805b0026005c50280010382070c0c3819d03420ce44fc8a2300f2009c2c38a9b04a2155c50c4027802e281400080210382067c4f48013130e00660a080188043002450e83c900b6004c00b8a05000205ec0bb89cd13f200844c38141006227a40cf81c50076009c09d8741082d00be0cf802e8077005c502819f032a288c017caed020e018c22940278672261c0698079004e0cfc50c827f1671009e026800104da284c5aa826b04ce28643518a168043002450e805b0026005c502817b139a009c01089e9074a286c1a9804302ee27e40c88079079203d400a40278026010c00b8a050012008c135833e804728945028a1d0792016c50c817713f201e4288819304fe019a010c0170cda2812004c39f0026005c50280090033024c4e64009930e0e5c50d80d3002e28140a089e9186a2fa401389f9144a00645a4856f1662288c50f8a27084a0edc17a8aeb0011006600b8a05130e05044f4819f027630d400083910439004e0098a1b003227a41d2808e8033004c50d83a5130e00ec00b8a05136600840cf8137004604ec0008a2500a6006450f802f093212dc16c40198772006201dc013030900be14983e70a4500860098163143500660178a450b26167c06680450115004e4d983bf0076004c00c8021008e021450f835506e5011e4c383bf0076005c502804104662f8c2c9859f08722cca010c013130e26cc30f80de8033004c4c38a19136603241df85a10c6218e432c848f04aa289c50b84d3163a287a009c9b3077e00ec01080190036011c5098a25090a01ac50c8c0b03de168400986f280d7029c1df803b002e28141c0835308220dd424c8619018618845118317083a019661a89e88043005c5028a250e96008402089b3045e284c1df80650c3a0bcc1a980a680cb0efc06685a10c7201cc5994041879a0f2c51380c31445008651289b3077e033400b8a050002286411b8511004227e40ce804107ee18dc2cf8b33008b059c0e0404187920f1c1e58a1d143e2f6451140218a220efc0668017140a00040108b05091e0fdc50f8a270796288c116866f052e059c27d8a1680430efc01d80cd0c7218dc30e859f011a094412a8a17016e11fc1bc4017802e261c01089e9027e27341cf83a5008a0e9c50e8a1b14420d4c00280d700d627e402089b302d60192020c02113d204fc4e68017130e01141d28a1b074e28841cf8a1d06a6001406b806b13f203dc03c83c90316015c00aca250002025400a8a25143208dc288806704ca0d1200ac22f1776284c50b8041090a073400a406b81fa04940b38179136601961df839c80432fa400b898713f200844e6816901ea0e9450d83a7073e28845128a1d01ae0d4c0168039943a016c1e48001034e1b24029803905d22a7450b4039943a289c24c8b970a16292a016c39f143a0e9c51083c901ae0e9450d89f9139a05a40d48a2308be02bc4d985e50c65008607d8aed14462f9407d8139144a014c1594017835201940a283d3139a03ec0108a23002e00b409c813717d20cc405f89f9165e15bc50d8a1f0736109424a8a20805b005c03281a90042288c0a289cd07a603ec0678a1d005a27e40448039082a2f9450d803506a600140928273009226cc0b5813d073a0efc50f82f1144100e607d8415143604e4173874105f232b42a38a1d006a059c05f80bd13f208e4511818f019e01540d4803913660604072813d063602c42b68a1e8073059c05e8a1d031e033c02a80650072106405880db06a600d405f8079031e033c02a80e3070e02ac2c9806a8157074c50981c900520d4c03c81a90b0a15e41bb80f9090612141da8bbd0cae287c50c834711d500e650e8035019e00e2044c065035205ca01ccb6d167900b603281a917d20f4a00bc065035200845118145139a0f4c06785430a7a150405589b3005e039c17382cb082a286c01c8a1d0472005c056802f1446063c067816b027a00b450f4017817a005a016c02f1446015401680890163285c28c80dc811301dc12784d304a2289c044828d0bb100e607d813717d202c44fc816b027a287c1b1856f051212d450984d30072285a073c065035205144e6840507a500b601680e586a626041c240df8b360962055c065035200840a289cd07a6033c02a80ab01be1012071cabf158209fc5de8a1881bf068c4fc8079017a012403f8a23031e03ec17382cb058a02e4092835102ce0b7406d8a170a320c3406e88b7084a287c1b18a1d0472160a06ec30d00f21834186807902aa0cdc2e6844e81b708d412740c589a6289a057c3bf15ba2cca055c3d3020a04da053c39f1439027e1d28986812f0c044fc408f930e05040ad407388720fd2010ca050306261a004c3cd024d000627e800101ce2884511845f140a038c074823c8003288c0008a1d004226cc0398a0501c600240de8a1e8013038c4c3802f0012039c51083cb17c603a450c80e3130e01dc02d80e714420f2c06280ab077e134c50d8a1704f6023c55d85eb0b562f740ca89e913f2040c09b408f84aa09ec02d82471732072450981cb0192023c0ca819913f2)))) (q (q (ReplayFast.packedGroup 6 0xd641e7805b001a2734004800107420e945108987144a035c0188069002e16442e586210b720e1c24c818d1562285c17481a5034e27e44f480f502d22ba438c831d025d00860018a1f003628741e7805b00fa00344e680090002286c01083df074e261c0678af30e9616440c6864d04f202740d281a713f227a40b4802e8043006c50d8003143e28841db80d7143a28941d4802113f2069401383ad0c7218dc55f862f06820bd424c8423159d009e3a580010a22142c50c81ad144d00860018a1f14420edc00689cd007e0f3c00480270042284c2428780804f05a40c480d70c76175423081b88043000c50f8b05045e286200dc003143e00241cb8a1b06aa0e6c51083c7076e0e7c4c3820b0fa100562398452800700344e68015140a000c4d9816f004e00ca001c015140a000c50d800d139a002400080271442035c02080bf078a0f8c1f283e7143a288c01c8a27031e117c0dc816702d218cc55189f9130e006c3e889bd004205842c886810846071c27684508083010400a8a05001a27340218a1d12362f64211839f13f20c044c340438086261c59386330082005400681af0515010e0138a21002a28142308009004e28840018a1b0fa2165c2ea83c900b6010400a8a0501ae021400689cd0002011c04e82790086042c4fc404380f206240b481528083005450280271442035c00689cd0012288c0c7845f02e200e60018a1b0012174c2ca87d1130e029c00480031436174c2ca87d1130e2afc5118015140a003418b802d809600b2013c015140a000c006804f1716246a00ac00d139a000c50d803f000200541ed839b07fe28741d38a25004e02f40208a2700722702020c085041900e64c38009100d009e00a83db073628740018a1b010a00344e68009000208b408b8523144608e44fc89e9083a03d40358c12802b000c50d80090002288400a898700aa034c3e88591004e28741f18039045a0b5451189f9079615dc14680c50a3100e60008009010a288400a8027143a0f8c2b7803913d2000c50d89870fa2165405e8a21130e034c02a8001032e08f402080a31562285a01cc19f0276011429140278012000c50d8015130e1f442ca80d300aa009c4d9803913d230d4037819f003627e403c8043032a04a45114043879202140008ac104f202741f38a2702620a0450b8bbb143100e61e480390012000c50d8015130e1f442c885b90b2a034c02a80011826288c0d7822d13f209e403c8191158100e600689cd01e203cc03240158002009c4d98043073e28741e4800314360d4c02d8a25001a273455184a902ce27e403c80f5002a02640ca8191144600e44f44027801a000c4e6802713f205b401983a7130e0024331825100cd009e0018a1b001a2734004806f13d203cc19a8a23004e0e6c50e823900e1009e03789e9066a288c0cc800d139a03cc02b80770006286c01f8009000228840668073079628741f182d5073e09e4342802680e70f24038cc13083a01ae2e1862b1679000e00689cd001201ac4d98397143a0e845108033019a05bc0b68a0513f20e944c380030b2201bc4f48011066a288a037c103186901ae00689cd001200040268aa302ce0e944c380310742288406980690b2616d4035406d82ce2dca01bc00d139a067c0d18097140900ce0368987144200344e68037001200ca036c3a5144200344e680370012286c59985a10b6e01ae08a800d139a03cc07a80ad13d100ce1e0803280cf00344e689f902da261c018805501ea01e4004800114362d1451083db07360ffc50e83530cc613cc51285910c42171c2ba8b970392064c5138151099e146c12189bf049e285a027c04f00c70e9c4c3404f80c6287400689cd0012019c2c885970c421754027816702de26cc0708427144600445af89e8809f0f6c00480010742286c1ff8a251382289c28f818d009d019e00685bf1399018e00689cd00120e9c4c38031019e2b2c1d38987019e00344e689f9031205a400481b908620c02027ca1901aa06da025c41d17d227a2023c00d139a00240d381a1034a27a450289f902d20cea022c35b047900ee3e88b0100e100d60c880090b72171c3268aa106522e8a019c4f3018e2b92017c3df006a1d2c02b80090002033c0c5871915e616442e3864d04f2027418f81a5174627e2013c987001201b2010c0d7001201ba00bc98700122bfa006c017082a286c0068a2100120ef43ce4017801a288400480170f4a15342b086730bfa00243d284151436043c512800500a61e24271878f02861e8200bc415077a286a009c0350fa20edc1aa89750b25003600684130032005c3b6400d882a286c004800107b60ffc1d3839b130e03bc5128a1d06a600cc509802105e23054009804f0826002410789e9083a288c61b82f70ab607541a7800c80430ecc00cc00908a61e9c5114017881e32e2009c7ad08861eba004c013136600644c380091442005c502800100420704307819f144627a41cd83a1143a08e450d841d01c9008600b8a050012288400989b30032261c010817d082a286c5fa839b04b2289411e8a1d0b220d4c3108b970d32289a010c00914420e8400b8a050032261c4e6814113d2067c0048a2109f2004c4d98a1b07360964512823d143a16443a5810903620d4c3108499078a0e1a009c0190026012c11d40138012288400b8a050026) (ReplayFast.packedGroup 6 0x1b12024c04b000a0122025c6730bda01ec03b825f03ca1824615803f0222309c3954049807e044433985ed00ee01ec3768665184d001e01f8047009200cc33980470092182402586730c12001c021cc2b0085001e339865100921b8401f805300ea01e403e8077051e0c0c16282a1000e07d40f28b9309121d4423285590a8a01344fe89b702f20a1a026c55901fe0da4015404b88fe01e403b807b0d8a30ac360828f06060a8400380b7136a27ec5e781790ccd012633981210c12001461786ec808f011c0244045808a309a023c6730c1200140234049807e29542b180530df1011e36f8c2b0e3501160f281dc8087002421b871c80830c7438a403f8ede10dc3ab402d84ea00fa008c111002200b421b887d00120cb447a402d8222004443c88a1065a238a008c011008210dc18e829d022200cc40f84e514d200b42c0800d0802225c03085728083008c008c29d022200cc02084c1008601144388821063600b4008834d0f29011618e800508022112021c87f063a229a020c03300821bbc40e404182220a7400d829d00c222bc18e8886806701043fc8041008600cc075804100c2011452b856300c2131449b4045800a010433985fd008a014c262886f18ae227a022c0050082044a019c04300822564030895b098a311401940438266010462e83fc8083010c0888041014211fc3a5800a8087010c002811d00860d7c29b40438086014c19083230011010e0028bf1001a10dc1414041853a04340544035806a003201fc083010a02cc05a86ca805300a4272847d049a00ee26c858d09b900e621b8834806f0014287403594f60022019c005001900c656c8008805f10dc006402d800a0c2a009c0130011009e0298562804710dc004402189d61402006c00d10cd00761908008801b17d4431800d108e0444427832510d100362fa88630a1a11fc375800a80130034002884b001221dc2fa88c31192044414e8c591046006e18d857300b90036464800d1186002408882d0801b1ca427381b30aa50026002884b003e1ca44648053003600744618c45104613a401086730ca217f425d82d303ca14cc15880090a7614e42ac829106360a9c13b88ab0866121c460836f1716046c006842f02be15bc02f4009800a212c464801b003a230c0108673097617f416982bd0a66002400f88c9000a212c0298c4510460ac40f280210ce619443948291054e04d44558433090e23041b784091716077c08d82df04090026002884b003e232400d801d1186014c010867309760794004402180a619dc465401d803e232402980051096193c61988c503ca152c00e401b803e001442587290036230c05d85988037043c00f88c9115632f4606801a803f23244638021114a014c01180051096007c461873d184d007e0118005109614bc0f681e71156014c01385530f2e32f4204811b023e1c8c3938729117215345b08a890ce619e433d867d0a660af416186510b12162c30a84870cd20a8c1b883bd118a15ec17f85130a2e05240a684ef0256007a013c005109622e42a6855f150e19cc29986510bfa0b5c0f28cbd184e2e2c5bf88c2804722ac08784331182092c12e836f06fa15544624021800a1ca4012401b8ee210ec46280610fb9006627684c318f1005e0f28290802710dc3ca4011880a311c0ac400d809203f40bc81248013003c14840038a9618442514001801a261c0008003143e00241cd83971442004c50d400d873e00060088a050002067c61a806f020e040400c40018006287c50e8359079e0044502800113d2006c006841d1446068430781c502ce005c03f83a7000a00945108a25004604b40618a26802f26cc1d38032801b005c0018a1f143a0d641e7800d089616ea006c9e9001a273400487e6803727a450e8003143e00344e68009130e00c400d802103c1006e4c3801713d2287420e8a23001a27340188003143e28741ac83cf0012006c51080d3041601a200dc011042a281200bc00d139a27a40798003143e28741e78011140a002400b8a210036286c038821514450086313862b14ea166c3058cb0803727a400b83a11441005e0018a1f002228141dc83b71366286c02684ab0952059c4fc801701a6027a00bc00d139a000c50f8a1d079e016c03e8009074a261c0188069006a1642008c01b0022288422f8003143e00240108a1d002e286c01d839f130d00860108017143500860018a1f06b2006c0088a2108be035c1e88009076e00ec1fa89870c7200b455f8146802f004401089b30036288422f80d7031e002400083a5002e174c03681b88023006c0c78003143e00344e68009004e286c01f8011074e0e6c4c38a1d019e01a42ca80ca80230044031402d803610fc006802c8023026c00689cd004e286c01f8003143e006c1e8800900d216441cd8a1d137a00444f4827f005e289450c874b02121262017c003143e068c29a8036804f009c02089f9010200bc0d180390006287c00d83d1031e00344e680090002015401880cf00d216442cb86210c2e055c2ea8279037202741ee8a1d06b2078422083ae805f006c00689cd001227a41d189870062033c0348591002200ba020c01b0006287c00689cd084a0c0401cc3a3130d00be1ca8a1c804f00344e6816702de2dd44d9401b8036288a010c00d139a05bc019401b8042000c50f801b143a)) (q (ReplayFast.packedGroup 5 0x2c0038291000201440af800900061124219801d0ae601841078015040a0dec20a80b908f200aa004c0030bd2010a003c011000607940028053004e19cc328848b06de105c08784bb005d000e000800309ca00b4088847f0081000e00384c500120a440f2829d004e19cc328848908ca302400084e50006150c2058409007600a42ed80830089000e00384c500120a440f2829d004e19cc328848b06de12242328c0915a6318c20b8005004e19cc2fe829103ca000c2ed82730369002600080070a12006a003c0090002003c00980610296001c39b88e311aa237433b86730ca2236422a84eb0bc223a400a80870409004e004847f0ea6237c0208110801f003c4588017006d003e000800905c61f8c21c88d88013003c00488b4801f00240038013001e005e00b829c801f247400784011231004e004800510b500261908009000e22c400088a70cee19ec325844508721f6400788af007e0c9c33e861504a2004c64383830c85001e0298010800722bc56c885680030014019800103fe0032000c001009e0444013867309c200142b885fd00a6299c14885b100910006019803d0042013c08880050066009c338867300a6000c01c80570a92000400483f1008d000618386090bfa1944173847f15b229ec02a81ed00b220fc10d800102460c3c07a800680b30014218801d0bd2002a02bc84307e220ea001c04f006604440018401104d00e60278111004e19e42c480530a2613ac019847f00ae00e40254057809e14040884021809e04440028033004e19e42c480531036000c40c80570042144a02bc005001a0fc440b404f8066013c415405588d20d5c160404f8022009c3398053000a18141908049801210dc023c82107162122021c43300390056204856f0eda0fa400a401d8086011c00e8437064222a2023c8e9008e012449d80471212012602488ff0222011c020404991fe0444029800500861b9c3908033194a1b3c0f286b2808f012447f81210086152461381e515aa011a025c94d006620fa00bc0270ce617f400b8ad8806300c4006400389da12fc23382e7004e000c33a801915a619e406086550b1217742508c7707920364025404d92a600cc4214007800e0162025c007177d01260028852808f31543304045814a0242021c90112850106002800a807f111c27b8606800f00fc0218673004e01143988041000d011601f8b8d0087010c00380050db60c8437b40438c12010a003c049000a001c36b86db065a1bda003c049007e011c0888007007e29fc03c807b0ef601143984049807e009c003c047000e00fc08880490ed610dc3a7404983f6012436186d3065a) (q (ReplayFast.packedGroup 3 0xcb400340038046000a004c009086e0032000c00103b5003600088f280170004445400980022382003c00111350016000895c800722cc000c5f5000e17d4001800100160c8412b40038002000c004800f062a004437e8013003e253c02680270ce617f40028035021e000441e800d006218243248b8b1612053c187825300320974025401380120164008c1210011003e0048001024231aa004c5f50012000400183c30099002e0008c688013000400785b28007000400481fb0016000c007cc69065a16a2005c0010f75002600284e5005a0092003c0010b65000e1f68001800600042048042800311fc00280090022) (ReplayFast.packedGroup 0 0xc00083210012001c0008003000a10dc196800a800f1d2c08c4005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19750 : (runProg 6 (evenMask 217) (s19750,get4 s19750 0) p19750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h64 h76 h84 h93 h100 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s19750 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5033,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z907,(R (R Z7360 u28 28) u116 116),Z907,Z907⟩,Z2083,Z3570⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5456 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u7 Z1139 7),Z2564,Z3868⟩,⟨⟨(R u65 Z422 65),(R (R Z5731 u102 102) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1393 u95 95),(R u117 Z2854 117),Z4339⟩,⟨⟨(R Z702 u110 110),Z6788,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1765,Z3325,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5224 u93 93) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R Z7592 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z2214 u44 44),Z3642⟩,⟨⟨(R u7 Z315 7),(R (R Z5510 u93 93) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1198,Z2634,(R Z4026 u76 76)⟩,⟨⟨(R u106 Z485 106),(R Z5790 u107 107),(R u106 Z485 106),(R u106 Z485 106)⟩,(R u31 Z1557 31),Z2920,(R Z4392 u93 93)⟩,⟨⟨(R u71 Z740 71),(R Z6891 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u108 (R u100 Z1855 100) 108),Z3375,(R (R Z4853 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5295 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z7762 u28 28),Z1023,Z1023⟩,Z2402,Z3749⟩,⟨⟨(R u71 Z332 71),(R (R Z5559 u93 93) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1242 57),Z2668,Z4191⟩,⟨⟨Z548,(R (R Z5821 u112 112) u124 124),Z548,Z548⟩,Z1649,(R u121 Z2962 121),Z4458⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z7051 u116 116),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,(R u46 Z1939 46),Z3428,Z4929⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5396 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1103,(R u46 Z2469 46),Z3823⟩,⟨⟨(R u71 Z364 71),(R (R Z5606 u102 102) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1338 u122 122),(R u126 (R u117 Z2800 117) 126),(R Z4271 u102 102)⟩,⟨⟨Z647,(R Z5861 u127 127),Z647,Z647⟩,(R u65 Z1695 65),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z7192 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2013 71),Z3505,(R (R Z4978 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5039 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),(R Z7446 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u121 (R u106 Z2115 106) 121),Z3591⟩,⟨⟨Z268,(R Z5461 u102 102),Z268,Z268⟩,(R u31 (R u7 Z1146 7) 31),(R (R Z2582 u54 54) u58 58),Z3882⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5736 u102 102) u112 112) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u84 Z1431 84),Z2878,Z4346⟩,⟨⟨(R u7 Z707 7),Z6815,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1790 u36 36),Z3335,(R (R Z4788 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5236 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),Z7615,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z2342 u110 110) u125 125),Z3649⟩,⟨⟨(R u71 Z319 71),(R (R Z5534 u93 93) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1207 u20 20),Z2655,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨Z497,(R (R Z5796 u107 107) u112 112),Z497,Z497⟩,(R u31 Z1564 31),(R Z2927 u116 116),(R (R Z4396 u93 93) u112 112)⟩,⟨⟨Z758,Z6896,Z758,Z758⟩,(R (R u100 Z1867 100) u116 116),Z3382,(R (R (R Z4869 u76 76) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5329 u93 93) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u53 53),(R Z7830 u116 116),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2411,Z3756⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5570 u93 93) u112 112) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u121 Z1271 121),(R (R Z2691 u20 20) u36 36),(R Z4210 u102 102)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5836 u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R Z1654 u95 95),(R u57 Z3019 57),(R (R Z4518 u102 102) u107 107)⟩,⟨⟨Z811,Z7079,Z811,Z811⟩,(R u7 Z1984 7),Z3443,(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5402 u112 112) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1114,(R u57 Z2515 57),Z3830⟩,⟨⟨(R u71 Z368 71),(R Z5625 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u31 Z1358 31),(R u126 Z2813 126),(R Z4287 u112 112)⟩,⟨⟨Z653,(R (R Z5872 u124 124) u127 127),Z653,Z653⟩,(R u65 Z1703 65),(R u126 Z3208 126),(R Z4644 u124 124)⟩,⟨⟨Z882,(R Z7217 u28 28),Z882,Z882⟩,(R u71 Z2021 71),Z3521,Z4988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5046 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z944 84),Z7471,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u121 Z2128 121),Z3613⟩,⟨⟨Z294,(R (R Z5480 u107 107) u127 127),Z294,Z294⟩,(R u71 Z1161 71),(R (R Z2610 u116 116) u122 122),(R Z3974 u76 76)⟩,⟨⟨Z443,(R (R Z5741 u102 102) u124 124),Z443,Z443⟩,(R u126 Z1539 126),Z2897,(R Z4362 u124 124)⟩,⟨⟨(R u7 Z716 7),(R (R Z6846 u28 28) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1797 100),Z3351,(R (R Z4812 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5261 u102 102) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1010 84),(R Z7685 u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u62 (R u46 Z2351 46) 62),Z3665⟩,⟨⟨(R u71 Z324 71),(R (R Z5539 u93 93) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u84 Z1221 84),Z2659,(R Z4080 u102 102)⟩,⟨⟨Z515,(R (R (R Z5801 u107 107) u112 112) u127 127),Z515,Z515⟩,(R u31 Z1569 31),(R u57 Z2941 57),(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z775,(R Z6907 u28 28),Z775,Z775⟩,(R u117 Z1909 117),Z3388,(R (R (R Z4875 u76 76) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5365 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z2425,Z3776⟩,⟨⟨(R u7 Z340 7),(R (R Z5576 u93 93) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u117 Z2758 117),(R Z4246 u124 124)⟩,⟨⟨Z620,(R (R Z5841 u112 112) u124 124),Z620,Z620⟩,Z1659,(R u57 Z3029 57),(R Z4535 u102 102)⟩,⟨⟨(R u65 Z840 65),(R Z7132 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1992 7),Z3469,Z4958⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z5420 u93 93) u102 102),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z1124,(R u121 Z2541 121),Z3858⟩,⟨⟨Z387,(R Z5635 u112 112),Z387,Z387⟩,Z1376,Z2832,Z4302⟩,⟨⟨(R u46 Z665 46),(R Z6746 u116 116),(R u46 Z665 46),(R u46 Z665 46)⟩,Z1718,(R u126 Z3305 126),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R u84 Z891 84),(R Z7254 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2044,Z3545,(R Z5006 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5203,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R Z7578 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2200,Z3632⟩,⟨⟨(R u7 Z304 7),(R Z5491 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1174 71),Z2620,(R Z3998 u76 76)⟩,⟨⟨Z472,(R (R Z5746 u102 102) u127 127),Z472,Z472⟩,(R u126 Z1545 126),Z2908,(R Z4370 u93 93)⟩,⟨⟨(R u7 Z723 7),Z6887,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1848 100),Z3357,(R (R (R Z4825 u76 76) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5266 u102 102) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z7751 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u62 (R u46 Z2364 46) 62),Z3691⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5552 u93 93) u107 107) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1227 84),(R Z2663 u116 116),Z4098⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z5816 u107 107) u124 124) u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,Z1606,(R u121 Z2955 121),(R Z4434 u107 107)⟩,⟨⟨Z780,(R Z6998 u28 28),Z780,Z780⟩,Z1928,Z3422,(R (R Z4886 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5370 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1088,(R (R Z2451 u112 112) u127 127),Z3789⟩,⟨⟨(R u7 Z344 7),(R (R Z5601 u102 102) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1322,(R (R u117 Z2767 117) u125 125),(R Z4258 u93 93)⟩,⟨⟨Z626,(R (R Z5846 u112 112) u127 127),Z626,Z626⟩,(R u1 Z1672 1),(R u121 Z3059 121),(R (R Z4549 u102 102) u127 127)⟩,⟨⟨(R u65 Z849 65),Z7155,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1997 7),Z3498,(R (R Z4968 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5432 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1129,(R u121 Z2548 121),Z3862⟩,⟨⟨(R u1 Z404 1),(R Z5726 u102 102),(R u1 Z404 1),(R u1 Z404 1)⟩,(R Z1389 u95 95),(R Z2848 u53 53),Z4319⟩,⟨⟨Z683,(R Z6762 u116 116),Z683,Z683⟩,(R (R Z1738 u36 36) u42 42),Z3319,(R Z4686 u124 124)⟩,⟨⟨(R u84 Z902 84),(R Z7322 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z2055 u36 36),Z3551,(R (R Z5011 u102 102) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5034 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R Z7395 u116 116),Z915,Z915⟩,(R u57 Z2095 57),Z3572⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5457 u102 102) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u7 Z1141 7),Z2570,Z3875⟩,⟨⟨(R u65 Z424 65),(R (R Z5732 u102 102) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1421,(R u117 Z2855 117),Z4340⟩,⟨⟨(R Z703 u110 110),Z6790,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1779,Z3326,(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5228 u93 93) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z998 84),(R Z7594 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2295,Z3644⟩,⟨⟨(R u7 Z316 7),(R (R Z5512 u93 93) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1202,Z2635,(R Z4030 u76 76)⟩,⟨⟨(R u106 Z486 106),(R Z5791 u107 107),(R u106 Z486 106),(R u106 Z486 106)⟩,(R u31 Z1558 31),Z2924,(R (R Z4393 u93 93) u112 112)⟩,⟨⟨(R u71 Z742 71),Z6893,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1857 100),Z3376,(R (R Z4854 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5297 u112 112) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,(R (R Z7766 u28 28) u116 116),Z1028,Z1028⟩,Z2404,Z3750⟩,⟨⟨(R u71 Z333 71),(R (R Z5566 u93 93) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u57 Z1245 57),Z2671,Z4195⟩,⟨⟨Z551,(R (R Z5822 u112 112) u127 127),Z551,Z551⟩,Z1651,(R u121 Z2963 121),(R Z4462 u124 124)⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z7069,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,(R u46 Z1942 46),Z3430,(R Z4930 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5397 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1105,(R (R Z2479 u44 44) u64 64),Z3824⟩,⟨⟨(R u71 Z365 71),(R (R Z5607 u102 102) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1339 u122 122),(R u126 (R u117 Z2803 117) 126),(R Z4278 u107 107)⟩,⟨⟨(R Z650 u93 93),(R (R Z5862 u124 124) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,(R u65 Z1698 65),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4618 u107 107) u127 127)⟩,⟨⟨Z859,Z7195,Z859,Z859⟩,(R u71 Z2016 71),Z3506,(R Z4980 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5040 u112 112) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z941 u20 20),(R Z7450 u28 28),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u121 (R u106 Z2117 106) 121),Z3608⟩,⟨⟨Z269,(R (R Z5462 u102 102) u124 124),Z269,Z269⟩,(R u7 Z1148 7),(R (R Z2586 u54 54) u58 58),Z3883⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5737 u102 102) u112 112) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1443 u76 76) u124 124),Z2884,Z4350⟩,⟨⟨(R u7 Z710 7),(R Z6841 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1791,Z3337,(R (R Z4799 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5240 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),(R Z7630 u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R Z2344 u110 110) u125 125),Z3651⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5535 u93 93) u102 102) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1213 84),Z2656,Z4058⟩,⟨⟨Z500,(R (R Z5797 u107 107) u112 112),Z500,Z500⟩,(R u31 Z1565 31),(R Z2929 u116 116),(R Z4399 u93 93)⟩,⟨⟨Z764,Z6898,Z764,Z764⟩,Z1893,Z3384,(R (R Z4870 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5333 u93 93) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1053 117),Z7831,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2412,Z3762⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5571 u93 93) u112 112) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z1276 121),(R u117 Z2746 117),(R Z4211 u102 102)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5837 u124 124) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1655 u95 95),(R u57 Z3020 57),(R Z4524 u102 102)⟩,⟨⟨(R u1 Z814 1),(R Z7080 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1986 7),Z3445,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5410 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1118,(R u57 Z2516 57),Z3833⟩,⟨⟨(R u71 Z369 71),(R Z5631 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1365 u28 28),Z2825,(R Z4288 u112 112)⟩,⟨⟨Z654,Z6713,Z654,Z654⟩,(R u65 Z1704 65),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4651 u112 112)⟩,⟨⟨Z883,Z7224,Z883,Z883⟩,(R u71 Z2022 71),Z3524,(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5049 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),(R Z7491 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u108 (R u106 Z2166 106) 108),Z3616⟩,⟨⟨(R Z295 u102 102),(R Z5481 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u71 Z1165 71),(R (R Z2612 u116 116) u122 122),(R Z3986 u76 76)⟩,⟨⟨Z452,(R (R Z5742 u102 102) u127 127),Z452,Z452⟩,(R u126 Z1541 126),(R (R Z2899 u54 54) u64 64),(R Z4366 u127 127)⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z6884,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,(R Z1817 u107 107),Z3352,(R (R Z4813 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5262 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),(R Z7694 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u62 (R u46 Z2356 46) 62),Z3670⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5540 u93 93) u102 102) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1223,(R Z2660 u116 116),Z4092⟩,⟨⟨Z519,(R (R Z5806 u107 107) u127 127),Z519,Z519⟩,(R u31 Z1571 31),(R u57 Z2946 57),(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z776,(R Z6961 u28 28),Z776,Z776⟩,(R u117 Z1914 117),Z3390,(R (R Z4876 u76 76) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5366 u102 102) u112 112),Z88,Z88⟩,Z1077,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3780⟩,⟨⟨(R u7 Z341 7),(R (R Z5585 u93 93) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u117 Z2761 117),(R Z4251 u127 127)⟩,⟨⟨Z621,(R (R Z5842 u112 112) u127 127),Z621,Z621⟩,(R u1 Z1663 1),(R u57 Z3030 57),(R Z4544 u102 102)⟩,⟨⟨(R u65 Z843 65),(R Z7134 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1993 7),Z3471,(R Z4959 u112 112)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z5422 u93 93) u107 107),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,Z1125,(R u121 Z2542 121),Z3859⟩,⟨⟨(R u1 Z389 1),(R (R Z5636 u112 112) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1381,Z2833,(R Z4306 u124 124)⟩,⟨⟨(R u46 Z667 46),Z6749,(R u46 Z667 46),(R u46 Z667 46)⟩,(R (R Z1734 u36 36) u42 42),(R (R (R Z3315 u112 112) u124 124) u127 127),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u84 Z892 84),(R (R Z7255 u28 28) u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2050,Z3546,(R Z5007 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5207 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),(R Z7589 u28 28),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2204,Z3633⟩,⟨⟨(R u7 Z305 7),(R (R Z5492 u112 112) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1182,Z2623,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R u106 Z473 106),(R (R Z5750 u102 102) u124 124),(R u106 Z473 106),(R u106 Z473 106)⟩,(R u126 Z1546 126),Z2912,(R Z4371 u93 93)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z6888,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,(R u108 (R u100 Z1849 100) 108),Z3359,(R (R Z4837 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5267 u102 102) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z7752 u28 28) u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u62 (R u46 Z2368 46) 62),Z3692⟩,⟨⟨(R u71 Z329 71),(R (R Z5553 u93 93) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1232,(R Z2664 u116 116),Z4102⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5817 u112 112),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,(R u31 Z1614 31),(R u121 Z2956 121),Z4438⟩,⟨⟨Z787,(R (R Z6999 u28 28) u116 116),Z787,Z787⟩,Z1931,Z3424,(R (R (R Z4888 u76 76) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5372 u102 102) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1098 u30 30) u54 54),(R (R (R Z2452 u107 107) u112 112) u127 127),Z3799⟩,⟨⟨(R u71 Z361 71),(R Z5602 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1331,(R (R u117 Z2769 117) u125 125),(R Z4259 u93 93)⟩,⟨⟨Z629,(R (R Z5851 u112 112) u127 127),Z629,Z629⟩,(R u65 Z1689 65),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R Z4550 u102 102) u127 127)⟩,⟨⟨(R u65 Z851 65),Z7188,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2007 71),Z3500,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5434 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1132 7),(R u121 (R u117 Z2550 117) 121),Z3863⟩,⟨⟨(R u65 Z415 65),(R Z5727 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1390 u95 95),Z2850,Z4320⟩,⟨⟨Z689,Z6780,Z689,Z689⟩,(R u106 (R u100 Z1740 100) 106),Z3321,(R Z4691 u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z7333 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u100 Z2062 100),Z3563,(R Z5026 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5036 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R Z7413 u28 28),Z917,Z917⟩,(R u57 Z2097 57),Z3579⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5458 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u31 (R u7 Z1143 7) 31),Z2576,Z3880⟩,⟨⟨(R u65 Z427 65),(R (R Z5733 u102 102) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u84 Z1422 84),(R u117 Z2863 117),(R Z4342 u112 112)⟩,⟨⟨(R Z704 u110 110),(R Z6791 u116 116),(R Z704 u110 110),(R Z704 u110 110)⟩,(R Z1787 u36 36),Z3327,(R (R Z4730 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5229 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),(R (R Z7595 u28 28) u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2310,Z3645⟩,⟨⟨(R u7 Z317 7),(R (R Z5514 u93 93) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1203 u20 20),Z2651,(R Z4038 u76 76)⟩,⟨⟨(R Z487 u76 76),(R Z5793 u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,(R u31 Z1560 31),(R Z2925 u116 116),(R (R Z4394 u93 93) u112 112)⟩,⟨⟨(R u71 Z746 71),Z6894,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u108 (R u100 Z1859 100) 108),Z3378,(R (R (R Z4857 u76 76) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5316 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R Z7767 u28 28),Z1044,Z1044⟩,Z2407,Z3753⟩,⟨⟨Z334,(R (R Z5567 u93 93) u112 112),Z334,Z334⟩,(R u121 Z1265 121),Z2677,(R Z4199 u93 93)⟩,⟨⟨Z557,(R Z5827 u127 127),Z557,Z557⟩,Z1652,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4466 u127 127)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z7072 u28 28),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,Z1977,Z3437,(R Z4941 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z5400 u112 112),Z141,Z141⟩,Z1108,Z2507,Z3825⟩,⟨⟨(R u71 Z366 71),(R Z5622 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1340 u122 122),(R u126 (R u117 Z2807 117) 126),Z4282⟩,⟨⟨(R Z651 u93 93),(R Z5867 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u65 Z1700 65),(R u126 Z3201 126),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨Z864,Z7199,Z864,Z864⟩,(R u71 Z2018 71),Z3517,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5041 u112 112) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z942 u20 20),(R (R Z7451 u28 28) u116 116),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u121 (R u106 Z2119 106) 121),Z3610⟩,⟨⟨Z270,(R (R Z5463 u102 102) u127 127),Z270,Z270⟩,(R u31 (R u7 Z1149 7) 31),(R (R Z2607 u116 116) u122 122),(R Z3967 u124 124)⟩,⟨⟨Z436,(R Z5738 u102 102),Z436,Z436⟩,(R u31 Z1461 31),Z2885,Z4358⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z6843 u28 28),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,(R u100 Z1792 100),Z3339,(R Z4800 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5259 u102 102) u107 107),Z35,Z35⟩,⟨(R u84 Z1007 84),(R Z7649 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z2345 u110 110) u125 125),Z3661⟩,⟨⟨(R u71 Z321 71),(R (R Z5536 u93 93) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1215 84),Z2657,Z4062⟩,⟨⟨Z503,(R (R Z5799 u107 107) u112 112),Z503,Z503⟩,(R u31 Z1566 31),(R Z2930 u116 116),(R (R Z4414 u93 93) u124 124)⟩,⟨⟨Z770,(R Z6899 u116 116),Z770,Z770⟩,(R Z1894 u53 53),Z3385,(R (R Z4871 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5341 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1056 117),(R Z7852 u116 116),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2413,Z3763⟩,⟨⟨(R u7 Z338 7),(R Z5572 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z1277 121),(R u117 Z2748 117),(R Z4212 u102 102)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5838 u112 112),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1657 u95 95),(R u57 Z3021 57),(R (R Z4528 u102 102) u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z7097 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1987 7),Z3446,Z4953⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5415 u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1121,(R u121 Z2535 121),Z3835⟩,⟨⟨(R u71 Z370 71),(R Z5632 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1369,Z2830,Z4291⟩,⟨⟨Z657,(R Z6738 u28 28),Z657,Z657⟩,Z1706,(R u31 Z3231 31),(R Z4655 u112 112)⟩,⟨⟨Z884,(R Z7250 u28 28),Z884,Z884⟩,(R u71 Z2023 71),Z3528,(R Z5004 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5054 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),(R (R Z7529 u28 28) u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u108 (R u106 Z2177 106) 108),Z3619⟩,⟨⟨(R Z296 u102 102),(R Z5488 u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,(R u71 Z1167 71),Z2613,(R Z3990 u76 76)⟩,⟨⟨(R Z462 u42 42),(R Z5744 u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u126 Z1542 126),(R (R Z2900 u54 54) u64 64),(R Z4367 u127 127)⟩,⟨⟨(R u7 Z720 7),Z6885,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1845 100),Z3353,(R (R (R Z4815 u76 76) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5263 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1017 84),(R (R Z7695 u28 28) u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u62 (R u46 Z2358 46) 62),Z3689⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u84 Z1225 84),(R Z2661 u116 116),(R Z4093 u112 112)⟩,⟨⟨Z531,(R (R Z5810 u107 107) u127 127),Z531,Z531⟩,(R u31 Z1574 31),(R u57 Z2947 57),(R Z4426 u102 102)⟩,⟨⟨Z777,(R Z6972 u28 28),Z777,Z777⟩,(R Z1919 u102 102),Z3413,(R (R Z4882 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5367 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1079,(R (R Z2449 u107 107) u112 112),Z3784⟩,⟨⟨(R u7 Z342 7),(R (R Z5599 u102 102) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1312 u28 28) u58 58),(R u117 Z2764 117),Z4254⟩,⟨⟨Z623,(R Z5844 u112 112),Z623,Z623⟩,(R u1 Z1666 1),(R u57 Z3032 57),(R (R Z4546 u102 102) u124 124)⟩,⟨⟨(R u65 Z845 65),(R (R Z7135 u28 28) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1995 7),Z3472,(R Z4965 u127 127)⟩⟩,⟨⟨⟨Z194,(R Z5423 u93 93),Z194,Z194⟩,Z1126,(R u121 (R u117 Z2544 117) 121),Z3860⟩,⟨⟨(R u1 Z392 1),(R (R Z5637 u112 112) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1387,Z2834,(R Z4310 u127 127)⟩,⟨⟨Z679,(R Z6754 u28 28),Z679,Z679⟩,(R Z1735 u36 36),Z3317,Z4674⟩,⟨⟨Z895,Z7275,Z895,Z895⟩,(R Z2052 u36 36),Z3547,(R Z5009 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5211 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R Z7590 u28 28),Z961,Z961⟩,Z2207,Z3635⟩,⟨⟨(R u7 Z306 7),(R (R Z5493 u112 112) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1186,Z2625,(R Z4020 u76 76)⟩,⟨⟨(R u106 Z476 106),(R (R Z5751 u102 102) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,(R u31 Z1554 31),Z2913,(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R u71 Z733 71),Z6889,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z1851 100),Z3372,(R (R (R Z4850 u76 76) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5292 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z7753 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u46 (R Z2370 u42 42) 46),Z3696⟩,⟨⟨(R u71 Z330 71),(R (R Z5556 u93 93) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1235,Z2665,Z4110⟩,⟨⟨(R Z545 u107 107),(R Z5818 u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2957 121),(R Z4442 u112 112)⟩,⟨⟨Z798,(R Z7043 u28 28),Z798,Z798⟩,(R u46 Z1935 46),Z3425,(R (R Z4901 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5384 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1100 u30 30) u54 54),(R (R Z2453 u107 107) u127 127),Z3818⟩,⟨⟨(R u71 Z362 71),(R Z5603 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1336 u122 122),(R (R u117 Z2770 117) u125 125),Z4262⟩,⟨⟨Z632,(R (R (R Z5852 u112 112) u124 124) u127 127),Z632,Z632⟩,(R u65 Z1692 65),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4551 u102 102) u127 127)⟩,⟨⟨(R u65 Z853 65),Z7189,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2010 71),Z3501,(R (R Z4972 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5436 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1135 7),(R u121 (R u117 Z2551 117) 121),Z3864⟩,⟨⟨(R u65 Z418 65),(R Z5729 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1391,(R Z2851 u53 53),(R Z4326 u102 102)⟩,⟨⟨Z690,(R Z6783 u28 28),Z690,Z690⟩,(R u106 (R u100 Z1752 100) 106),Z3322,Z4698⟩,⟨⟨(R u84 Z904 84),(R Z7356 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u100 Z2075 100),Z3564,(R Z5029 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5037 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),Z7420,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u57 Z2099 57),Z3589⟩,⟨⟨Z267,(R Z5459 u102 102),Z267,Z267⟩,(R u7 Z1145 7),(R (R Z2581 u54 54) u58 58),Z3881⟩,⟨⟨(R u65 Z428 65),(R (R Z5735 u102 102) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u84 Z1425 84),(R Z2876 u127 127),(R Z4344 u112 112)⟩,⟨⟨Z705,(R Z6808 u28 28),Z705,Z705⟩,(R Z1788 u36 36),Z3328,(R (R Z4773 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5234 u93 93) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),(R Z7596 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2336,Z3647⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5533 u93 93) u102 102) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1205 u20 20),Z2652,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z493,(R (R Z5794 u107 107) u124 124),Z493,Z493⟩,(R u31 Z1562 31),(R Z2926 u116 116),(R (R Z4395 u93 93) u112 112)⟩,⟨⟨(R u71 Z749 71),Z6895,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u108 (R u100 Z1862 100) 108),Z3380,(R (R Z4868 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5320 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1046 u53 53),(R (R Z7768 u28 28) u116 116),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2409,Z3754⟩,⟨⟨(R u7 Z335 7),(R (R Z5569 u93 93) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1270 121),(R (R Z2689 u20 20) u36 36),(R Z4209 u102 102)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5831 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1653 u95 95),Z3018,(R Z4468 u127 127)⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z7075,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u7 Z1981 7),Z3441,Z4944⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5401 u112 112) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1112,(R u57 Z2509 57),Z3829⟩,⟨⟨(R u71 Z367 71),(R (R Z5624 u107 107) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1341,(R u126 Z2809 126),Z4284⟩,⟨⟨Z652,(R (R Z5868 u124 124) u127 127),Z652,Z652⟩,(R u65 Z1701 65),(R u126 Z3203 126),(R Z4624 u112 112)⟩,⟨⟨Z873,(R Z7200 u116 116),Z873,Z873⟩,(R u71 Z2019 71),Z3519,(R Z4984 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5045 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z7465,Z943,Z943⟩,(R u121 Z2126 121),Z3611⟩,⟨⟨Z290,(R (R Z5474 u107 107) u112 112),Z290,Z290⟩,(R u71 Z1158 71),(R (R Z2608 u116 116) u122 122),(R Z3971 u127 127)⟩,⟨⟨Z440,(R Z5740 u102 102),Z440,Z440⟩,(R (R Z1472 u30 30) u61 61),Z2888,Z4359⟩,⟨⟨(R u7 Z714 7),(R Z6845 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1794 100),Z3341,(R (R Z4802 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5260 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1008 84),(R (R Z7650 u28 28) u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z2346 u110 110) u125 125),Z3663⟩,⟨⟨(R u71 Z322 71),(R (R Z5537 u93 93) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1219 84),Z2658,(R Z4066 u93 93)⟩,⟨⟨Z514,(R (R (R Z5800 u107 107) u112 112) u124 124),Z514,Z514⟩,(R u31 Z1568 31),(R u57 Z2939 57),(R (R Z4418 u93 93) u127 127)⟩,⟨⟨Z773,Z6900,Z773,Z773⟩,(R Z1897 u53 53),Z3386,(R (R (R Z4874 u76 76) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5345 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1070 u93 93),Z2418,Z3775⟩,⟨⟨(R u7 Z339 7),(R Z5574 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1282 u93 93),(R u117 Z2757 117),Z4224⟩,⟨⟨Z599,(R Z5840 u112 112),Z599,Z599⟩,Z1658,(R u57 Z3022 57),(R Z4531 u102 102)⟩,⟨⟨(R u1 Z823 1),Z7104,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1990 7),Z3447,(R Z4955 u102 102)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5416 u127 127),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,Z1123,(R u121 (R u117 Z2538 117) 121),Z3854⟩,⟨⟨Z386,(R Z5633 u112 112),Z386,Z386⟩,Z1375,Z2831,Z4294⟩,⟨⟨Z663,Z6745,Z663,Z663⟩,Z1712,(R (R Z3232 u61 61) u64 64),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R Z887 u20 20),(R Z7252 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2030,Z3531,(R (R Z5005 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5197 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z948 84),(R Z7568 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3620⟩,⟨⟨(R Z298 u102 102),(R Z5489 u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,(R u71 Z1171 71),Z2619,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R Z465 u42 42),(R (R Z5745 u102 102) u124 124),(R Z465 u42 42),(R Z465 u42 42)⟩,(R u126 Z1544 126),(R (R Z2904 u54 54) u64 64),(R Z4368 u127 127)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z6886,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,(R u108 (R u100 Z1846 100) 108),Z3355,(R (R (R Z4819 u76 76) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5265 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z7746 u28 28) u116 116),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u62 (R u46 Z2362 46) 62),Z3690⟩,⟨⟨(R u71 Z327 71),(R (R Z5551 u93 93) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1226 84),(R Z2662 u116 116),(R Z4095 u112 112)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5815 u107 107) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R u31 Z1579 31),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4428 u102 102)⟩,⟨⟨Z779,(R Z6995 u28 28),Z779,Z779⟩,Z1925,Z3415,(R (R Z4884 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5368 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1082,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3786⟩,⟨⟨(R u7 Z343 7),(R Z5600 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u117 Z2766 117) u125 125),Z4255⟩,⟨⟨Z625,(R (R Z5845 u112 112) u124 124),Z625,Z625⟩,(R u1 Z1668 1),(R u57 Z3034 57),(R (R Z4547 u102 102) u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z7136 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1996 7),Z3491,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5424 u93 93) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1128,(R u121 Z2547 121),Z3861⟩,⟨⟨(R u1 Z398 1),(R (R Z5725 u102 102) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1388 u95 95),Z2842,(R Z4311 u127 127)⟩,⟨⟨Z680,Z6761,Z680,Z680⟩,(R (R Z1736 u36 36) u42 42),Z3318,Z4682⟩,⟨⟨(R u84 Z901 84),(R Z7290 u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z2053 u36 36),Z3550,(R (R Z5010 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5215 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z7591 u28 28),Z969,Z969⟩,(R Z2212 u44 44),Z3641⟩,⟨⟨(R u7 Z314 7),(R Z5507 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1197,Z2632,(R (R Z4024 u76 76) u112 112)⟩,⟨⟨(R u106 Z484 106),(R (R (R Z5752 u102 102) u124 124) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,(R u31 Z1555 31),Z2914,(R (R Z4386 u93 93) u107 107)⟩,⟨⟨(R u71 Z736 71),Z6890,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u108 (R u100 Z1853 100) 108),Z3373,(R (R (R Z4852 u76 76) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5293 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z7760 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2401,Z3716⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1239 57),Z2667,(R Z4114 u124 124)⟩,⟨⟨Z547,(R Z5820 u112 112),Z547,Z547⟩,Z1646,(R u121 Z2961 121),Z4450⟩,⟨⟨(R Z805 u76 76),Z7050,(R Z805 u76 76),(R Z805 u76 76)⟩,Z1937,Z3427,(R Z4926 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5390 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1101 u30 30) u54 54),Z2463,Z3822⟩,⟨⟨(R u71 Z363 71),(R Z5605 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1337 u122 122),(R (R u117 Z2771 117) u125 125),Z4263⟩,⟨⟨(R Z646 u93 93),(R Z5856 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,(R u65 Z1694 65),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4602 u107 107)⟩,⟨⟨(R u65 Z854 65),Z7191,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2012 71),Z3503,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5455 u102 102) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u31 (R u7 Z1137 7) 31),Z2560,Z3866⟩,⟨⟨(R u65 Z421 65),(R (R Z5730 u102 102) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1392 u95 95),(R u117 Z2852 117),(R Z4334 u107 107)⟩,⟨⟨(R Z701 u110 110),Z6786,(R Z701 u110 110),(R Z701 u110 110)⟩,(R u106 (R u100 Z1753 100) 106),Z3323,(R Z4702 u124 124)⟩,⟨⟨(R u84 Z905 84),(R Z7359 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z2080 u102 102) u112 112),Z3568,Z5030⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19750 ok19750)
