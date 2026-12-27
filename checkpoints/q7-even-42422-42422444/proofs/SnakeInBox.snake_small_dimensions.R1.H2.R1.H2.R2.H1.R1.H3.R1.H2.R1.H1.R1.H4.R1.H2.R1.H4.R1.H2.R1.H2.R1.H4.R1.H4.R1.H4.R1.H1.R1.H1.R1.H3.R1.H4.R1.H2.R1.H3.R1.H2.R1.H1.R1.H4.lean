import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s23775 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7896071238244798824472) (lf 90117) (lf 90117)) (node (lf 1515697) (lf 7517012052) (lf 1515697) (lf 1515697)) (node (lf 5704933445) (lf 1071957875511640072) (lf 5704933445) (lf 5704933445)) (lf 3211559)) (node (node (lf 9887652990688889487364) (lf 8634040091381441675308) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106114751783085) (lf 1103489669972656136) (lf 106114751783085) (lf 106114751783085)) (node (lf 123710025162911) (lf 999907975236206614) (lf 123710025162911) (lf 123710025162911)) (lf 3457381)) (node (node (lf 12147925125) (lf 100063074795574) (lf 12147925125) (lf 12147925125)) (node (lf 11732417493144888000542) (lf 1130517866014703642) (lf 11732417493144888000542) (lf 11732417493144888000542)) (lf 7584211051) (lf 94567060668460)) (node (node (lf 53330676293663) (lf 123152013983802) (lf 53330676293663) (lf 53330676293663)) (node (lf 13893198019) (lf 134703463465030) (lf 13893198019) (lf 13893198019)) (lf 2105533) (lf 6845792263))) (node (node (node (lf 1204359) (lf 8634040080386325397528) (lf 1204359) (lf 1204359)) (node (lf 1053937981860438154) (lf 117655261184086) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 135804653068487) (lf 909828289194442764) (lf 135804653068487) (lf 135804653068487)) (lf 3309873)) (node (node (lf 1302673) (lf 8633895980591412068404) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 1130496974353940492) (lf 12282388643) (lf 12282388643)) (node (lf 6510223393) (lf 108863999754272) (lf 6510223393) (lf 6510223393)) (lf 3539313)) (node (node (lf 18143619751945) (lf 1053942375477051446) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 138003608223776) (lf 5033746499) (lf 5033746499)) (lf 16040706222) (lf 98964099989515)) (node (node (lf 11208532131) (lf 1008911876090396736) (lf 11208532131) (lf 11208532131)) (node (lf 129756332376260) (lf 1130525565549002822) (lf 129756332376260) (lf 129756332376260)) (lf 3326211) (lf 119856096542810))) (node (node (node (lf 4630683653) (lf 7896026213243641315372) (lf 4630683653) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 123152819322976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769369) (lf 8191327227616722354196) (lf 66526963769369) (lf 66526963769369)) (lf 3547567)) (node (node (lf 3288473613) (lf 864790091213045812) (lf 3288473613) (lf 3288473613)) (node (lf 135252279746738) (lf 1130512368053829652) (lf 135252279746738) (lf 135252279746738)) (node (lf 6913024035) (lf 936849888703545382) (lf 6913024035) (lf 6913024035)) (lf 3408255)) (node (node (lf 50031738740763) (lf 1053942375477182518) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687948871) (lf 1130500274633703462) (lf 56630687948871) (lf 56630687948871)) (lf 2023651) (lf 5637619723)) (node (node (lf 12148121765) (lf 1008911876358930496) (lf 12148121765) (lf 12148121765)) (node (lf 14027448519) (lf 7231790284410349322248) (lf 14027448519) (lf 14027448519)) (lf 3260685) (lf 774702702684110872))) (node (node (node (lf 9739988966106397196292) (lf 864785692092792876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702695) (lf 1130484879457419272) (lf 11879702695) (lf 11879702695)) (node (lf 1126021967331803290) (lf 891803990382395414) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3211601)) (node (node (lf 1812111379) (lf 981883682867068980) (lf 1812111379) (lf 1812111379)) (node (lf 12953559221) (lf 134703462531094) (lf 12953559221) (lf 12953559221)) (node (lf 1630363545429098570) (lf 8781623065464292442182) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 83571944226840)) (node (node (lf 103364428988556) (lf 105561169854522) (lf 103364428988556) (lf 103364428988556)) (node (lf 1712325) (lf 1130522265135022122) (lf 1712325) (lf 1712325)) (lf 974951) (lf 963875879145439239)) (node (node (lf 12416508069) (lf 117654455763028) (lf 12416508069) (lf 12416508069)) (node (lf 1712335) (lf 936823494652723208) (lf 1712335) (lf 1712335)) (lf 3277079) (lf 7896026202248525037592)))) (node (node (node (node (lf 155655) (lf 864774698855563288) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 8053899348) (lf 1400875) (lf 1400875)) (node (lf 5704818709) (lf 8781650052977196253192) (lf 5704818709) (lf 5704818709)) (lf 3326247)) (node (node (lf 11611021453) (lf 981879284820557868) (lf 11611021453) (lf 11611021453)) (node (lf 106114751766673) (lf 1103496267042521096) (lf 106114751766673) (lf 106114751766673)) (node (lf 8265145767599913156766) (lf 828753601236353050) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424615)) (node (node (lf 47832447000599) (lf 8043645207327418089526) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115557171377) (lf 134701314785312) (lf 106115557171377) (lf 106115557171377)) (lf 62129856897103) (lf 98959939239947)) (node (node (lf 10625612834976808763408) (lf 6845923386) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15772246211) (lf 138002669437008) (lf 15772246211) (lf 15772246211)) (lf 1153058959936815292) (lf 7516880903))) (node (node (node (lf 1335443) (lf 1008889886126374936) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 1008926170815397978) (lf 26941055131685) (lf 26941055131685)) (node (lf 1108007568621101254) (lf 792714901499068436) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3473717)) (node (node (lf 1433739) (lf 98961684119604) (lf 1433739) (lf 1433739)) (node (lf 169328347856916) (lf 1130517865075179532) (lf 169328347856916) (lf 169328347856916)) (node (lf 141302345490649) (lf 936856480001851424) (lf 141302345490649) (lf 141302345490649)) (lf 3375481)) (node (node (lf 10330573015638421454868) (lf 8265105215404137693238) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15235326147) (lf 1130496975964553252) (lf 15235326147) (lf 15235326147)) (lf 202317723713584) (lf 963870384875814966)) (node (node (lf 15235113123) (lf 105560633147456) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 1130525565817438282) (lf 1695823) (lf 1695823)) (lf 3514795) (lf 123154362925152))) (node (node (node (lf 11074183301) (lf 819749697026965548) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 123153356210272) (lf 1433647) (lf 1433647)) (node (lf 123709622509721) (lf 96760244731926) (lf 123709622509721) (lf 123709622509721)) (lf 3260741)) (node (node (lf 5435957257) (lf 864790092555223092) (lf 5435957257) (lf 5435957257)) (node (lf 106115288719541) (lf 1130534358286712852) (lf 106115288719541) (lf 106115288719541)) (node (lf 55531981545509) (lf 8781541983078813581350) (lf 55531981545509) (lf 55531981545509)) (lf 105562176487435)) (node (node (lf 10404369013426501148682) (lf 100063075156022) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 98531217821735768159698950) (lf 1130512369261789222) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056403) (lf 119856096297018)) (node (node (lf 810742502000967812) (lf 1008911877701107776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14966972619) (lf 747672307484508168) (lf 14966972619) (lf 14966972619)) (lf 3211535) (lf 8264916047727113371672))) (node (node (node (lf 1253513) (lf 864785693166534700) (lf 1253513) (lf 1253513)) (node (lf 16040452263) (lf 134699301470216) (lf 16040452263) (lf 16040452263)) (node (lf 794709) (lf 1071947978161569814) (lf 794709) (lf 794709)) (lf 3359063)) (node (node (lf 14161191059) (lf 1008905280094470196) (lf 14161191059) (lf 14161191059)) (node (lf 1548469) (lf 138002668584982) (lf 1548469) (lf 1548469)) (lf 131407411962027) (lf 1053925884748972056)) (node (node (lf 2214846487) (lf 6711574586) (lf 2214846487) (lf 2214846487)) (node (lf 1613961) (lf 138001058758704) (lf 1613961) (lf 1613961)) (lf 16577650871) (lf 105562176798784)) (node (node (lf 11879637129) (lf 117655797940308) (lf 11879637129) (lf 11879637129)) (node (lf 15101206673) (lf 6493992579054663139336) (lf 15101206673) (lf 15101206673)) (lf 3195163) (lf 819738701910687768)))) (node (node (node (node (lf 286739) (lf 83569595285528) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 981902373222563926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775720983) (lf 6124985642184786214924) (lf 52232775720983) (lf 52232775720983)) (lf 3260715)) (node (node (lf 253969) (lf 1008900882584829996) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 1130525561388253192) (lf 3959857203) (lf 3959857203)) (node (lf 1004422578034032798) (lf 891802890870751264) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457387)) (node (node (lf 84023517546408279848181766) (lf 8633941017687197483062) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 140750441906360) (lf 138000520839200) (lf 140750441906360) (lf 140750441906360)) (lf 61030076833871) (lf 963869285364187188)) (node (node (lf 1335331) (lf 128649974825018) (lf 1335331) (lf 1335331)) (node (lf 14027415749) (lf 138004682702958) (lf 14027415749) (lf 14027415749)) (lf 17248813248) (lf 8053751819))) (node (node (node (lf 872488965) (lf 1053925882802765848) (lf 872488965) (lf 872488965)) (node (lf 1351106279510458404) (lf 119854821310554) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 66526426882133) (lf 747678904554356756) (lf 66526426882133) (lf 66526426882133)) (lf 3359035)) (node (node (lf 1695879) (lf 98962892079156) (lf 1695879) (lf 1695879)) (node (lf 9002857885867424759972) (lf 137998641578004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709958062288) (lf 999917870841004064) (lf 123709958062288) (lf 123709958062288)) (lf 3473785)) (node (node (lf 119309428007061) (lf 963870383869182006) (lf 119309428007061) (lf 119309428007061)) (node (lf 1613893) (lf 138001058660388) (lf 1613893) (lf 1613893)) (lf 811059) (lf 100062403674123)) (node (node (lf 55528894341157) (lf 963875880219361344) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 1130534362850115672) (lf 7449747535) (lf 7449747535)) (lf 3211529) (lf 9329049700))) (node (node (node (lf 73735) (lf 94563637608492) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 8053899364) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 114354578259990) (lf 1794139) (lf 1794139)) (lf 3260743)) (node (node (lf 9731940489) (lf 98962758074420) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719513) (lf 137999715434518) (lf 106115288719513) (lf 106115288719513)) (node (lf 1603336999258325028) (lf 972886383511928902) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 810731504870522904)) (node (node (lf 14698111123) (lf 105558753935418) (lf 14698111123) (lf 14698111123)) (node (lf 14027382981) (lf 1130525563401519142) (lf 14027382981) (lf 14027382981)) (lf 1728691) (lf 6845579275)) (node (node (lf 10847144907794593103878) (lf 105561170149440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040845519) (lf 891787497707847688) (lf 16040845519) (lf 16040845519)) (lf 3326223) (lf 7084360455804573614104))) (node (node (node (lf 614411) (lf 864785694508711980) (lf 614411) (lf 614411)) (node (lf 62126769446959) (lf 1103473177297993736) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510338135) (lf 107764488110102) (lf 6510338135) (lf 6510338135)) (lf 3211615)) (node (node (lf 46730922074117) (lf 864791188308705334) (lf 46730922074117) (lf 46730922074117)) (node (lf 532539) (lf 137999044313114) (lf 532539) (lf 532539)) (lf 9224444023324234301610) (lf 810742494416699403)) (node (node (lf 253979) (lf 981902372551442490) (lf 253979) (lf 253979)) (node (lf 1777801) (lf 1130514568956166192) (lf 1777801) (lf 1777801)) (lf 25233924184) (lf 105562176880704)) (node (node (lf 1368201) (lf 119854821228628) (lf 1368201) (lf 1368201)) (node (lf 6107603027) (lf 7305658325498614562824) (lf 6107603027) (lf 6107603027)) (lf 3178785) (lf 864774695634288664)))) (node (node (node (node (lf 1106053) (lf 83570937462808) (lf 1106053) (lf 1106053)) (node (lf 129204227498147) (lf 1008923970986836054) (lf 129204227498147) (lf 129204227498147)) (node (lf 103367511432038939215151126) (lf 891789696731103244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178801)) (node (node (lf 647199) (lf 7896026217641687826484) (lf 647199) (lf 647199)) (node (lf 3959840787) (lf 1130488178260787212) (lf 3959840787) (lf 3959840787)) (node (lf 53332690018337) (lf 891803990382395424) (lf 53332690018337) (lf 53332690018337)) (lf 3408241)) (node (node (lf 13745439023113) (lf 981884780365381686) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 138001997414432) (lf 1597507) (lf 1597507)) (lf 16040935630) (lf 98962757812235)) (node (node (lf 2886000675) (lf 128650914381882) (lf 2886000675) (lf 2886000675)) (node (lf 15906513093) (lf 1130525565414785092) (lf 15906513093) (lf 15906513093)) (lf 3252619) (lf 117654589980683))) (node (node (node (lf 1409392645) (lf 6715425585324827770924) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 1053962167626055770) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882073) (lf 936830091722489876) (lf 66526426882073) (lf 66526426882073)) (lf 3350935)) (node (node (lf 7600842271574581133446) (lf 864790090139303988) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691307031) (lf 1130494775867523092) (lf 3691307031) (lf 3691307031)) (node (lf 1859683) (lf 828759099599880230) (lf 1859683) (lf 1859683)) (lf 3219847)) (node (node (lf 972878684850651272) (lf 981884782378696758) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1614019) (lf 1130525563267301412) (lf 1614019) (lf 1614019)) (lf 2007267) (lf 100063611633675)) (node (node (lf 10773348927598900822020) (lf 8265123235300205346880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6375989319) (lf 6272523563778688778248) (lf 6375989319) (lf 6375989319)) (lf 3326217) (lf 8053899275))) (node (node (node (lf 1122439) (lf 94564845568044) (lf 1122439) (lf 1122439)) (node (lf 385063) (lf 128650914431082) (lf 385063) (lf 385063)) (node (lf 52232909840411) (lf 891802890870751254) (lf 52232909840411) (lf 52232909840411)) (lf 3195211)) (node (node (lf 14026940553) (lf 98964100251700) (lf 14026940553) (lf 14026940553)) (node (lf 12953526425) (lf 134701985955862) (lf 12953526425) (lf 12953526425)) (node (lf 13208400242012121219142) (lf 1071975470918910040) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 83571944095768)) (node (node (lf 12684845197) (lf 105559827677242) (lf 12684845197) (lf 12684845197)) (node (lf 1712327) (lf 138001058709546) (lf 1712327) (lf 1712327)) (lf 991351) (lf 7516667915)) (node (node (lf 12282290339) (lf 1053947873438023744) (lf 12282290339) (lf 12282290339)) (node (lf 1513271052884099088) (lf 747672307484590088) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3277077) (lf 810731503863889944))) (node (node (node (lf 1663115) (lf 94564845781036) (lf 1663115) (lf 1663115)) (node (lf 11216124826914795126800) (lf 1103478674856214536) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 105784551419033653416149022) (lf 130854232637462) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3514795)) (node (node (lf 10268876947) (lf 1008906378532044854) (lf 10268876947) (lf 10268876947)) (node (lf 3959873567) (lf 1130500273828397082) (lf 3959873567) (lf 3959873567)) (lf 15906726061) (lf 94567060504620)) (node (node (lf 778271) (lf 119853613269050) (lf 778271) (lf 778271)) (node (lf 58829979607107) (lf 1130522265537675312) (lf 58829979607107) (lf 58829979607107)) (lf 2056429) (lf 117656804573268)) (node (node (lf 12416491657) (lf 123152819290196) (lf 12416491657) (lf 12416491657)) (node (lf 14698602707) (lf 7969786148149640167432) (lf 14698602707) (lf 14698602707)) (lf 3326241) (lf 83569595072536))))) (node (node (node (node (node (lf 155653) (lf 8043645190834743672856) (lf 155653) (lf 155653)) (node (lf 1450121) (lf 8053882964) (lf 1450121) (lf 1450121)) (node (lf 5973385285) (lf 8191246156226359771144) (lf 5973385285) (lf 5973385285)) (lf 3227943)) (node (node (lf 1206988890464952330) (lf 8265123224305089069100) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 12953460911) (lf 1103490769484300296) (lf 12953460911) (lf 12953460911)) (node (lf 122610245099727) (lf 1071971067906097174) (lf 122610245099727) (lf 122610245099727)) (lf 3539301)) (node (node (lf 810731505810817156) (lf 100063611666486) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1581121) (lf 1130525562596212762) (lf 1581121) (lf 1581121)) (lf 62129856929871) (lf 94566053412875)) (node (node (lf 35736342700049) (lf 1053965465221333050) (lf 35736342700049) (lf 35736342700049)) (node (lf 14698537163) (lf 134703731900490) (lf 14698537163) (lf 14698537163)) (lf 2007277) (lf 9060532308))) (node (node (node (lf 1335431) (lf 963853891194765336) (lf 1335431) (lf 1335431)) (node (lf 1053936882281627786) (lf 117655798153302) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9076798002144061571270) (lf 972878683977744396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375413)) (node (node (lf 1433745) (lf 819754095744565300) (lf 1433745) (lf 1433745)) (node (lf 1482805) (lf 1103478675124649996) (lf 1482805) (lf 1482805)) (node (lf 53332287299617) (lf 118759604551712) (lf 53332287299617) (lf 53332287299617)) (lf 3359091)) (node (node (lf 48930482233365) (lf 100063075008566) (lf 48930482233365) (lf 48930482233365)) (node (lf 5570617411) (lf 138004682096672) (lf 5570617411) (lf 5570617411)) (lf 131407344681134) (lf 100059450884103)) (node (node (lf 11476967587) (lf 105559827841088) (lf 11476967587) (lf 11476967587)) (node (lf 129756332376204) (lf 1130534361642156102) (lf 129756332376204) (lf 129756332376204)) (lf 3350935) (lf 123154362826848))) (node (node (node (lf 4630814725) (lf 8043600165833586163756) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 123153356193888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12691900407449987498068) (lf 891797393312530454) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3178821)) (node (node (lf 5435957261) (lf 864790091347263540) (lf 5435957261) (lf 5435957261)) (node (lf 1107986675685277862) (lf 1130514567077117972) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15772442819) (lf 972878685722574886) (lf 15772442819) (lf 15772442819)) (lf 3441023)) (node (node (lf 50031738707987) (lf 100063075139638) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027664488512300269574) (lf 134702523793446) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2023635) (lf 117656804573242)) (node (node (lf 11611185285) (lf 1008911876493148224) (lf 11611185285) (lf 11611185285)) (node (lf 14966989007) (lf 7305577260705321746440) (lf 14966989007) (lf 14966989007)) (lf 3293453) (lf 7084324427007554584600))) (node (node (node (lf 9739988966106397196292) (lf 7896071249239915102252) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040468655) (lf 134699301388296) (lf 16040468655) (lf 16040468655)) (node (lf 1126020317460381850) (lf 936839987327189014) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244369)) (node (node (lf 5570207763) (lf 1008905279289163828) (lf 5570207763) (lf 5570207763)) (node (lf 12953559213) (lf 138001997414422) (lf 12953559213) (lf 12953559213)) (lf 1630363545429098538) (lf 83572212662296)) (node (node (lf 12617678988) (lf 117653516222522) (lf 12617678988) (lf 12617678988)) (node (lf 14027366537) (lf 1130525563669954602) (lf 14027366537) (lf 14027366537)) (lf 974935) (lf 963875882433953856)) (node (node (lf 11208532105) (lf 117654589980756) (lf 11208532105) (lf 11208532105)) (node (lf 15101206735) (lf 972852292208558088) (lf 15101206735) (lf 15101206735)) (lf 3293463) (lf 8043600154838469885976)))) (node (node (node (node (lf 155659) (lf 864774699392434200) (lf 155659) (lf 155659)) (node (lf 58827026571307) (lf 128650377510996) (lf 58827026571307) (lf 58827026571307)) (node (lf 12544182333624451366932) (lf 666609712141336588) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3162411)) (node (node (lf 1155205) (lf 1008900881242652716) (lf 1155205) (lf 1155205)) (node (lf 12953460881) (lf 1130517864806744072) (lf 12953460881) (lf 12953460881)) (node (lf 1008928926708973726) (lf 747687700647411744) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3457383)) (node (node (lf 84022336846697872777953286) (lf 8265006136212335362102) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 141300197695665) (lf 137999849668640) (lf 141300197695665) (lf 141300197695665)) (lf 62129856897071) (lf 864790088797028363)) (node (node (lf 10625756950164884619280) (lf 128649974808634) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15772377291) (lf 134705074077790) (lf 15772377291) (lf 15772377291)) (lf 909407) (lf 7516880907))) (node (node (node (lf 1597587) (lf 1008889886260592664) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 1008926171352268890) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108007568553951430) (lf 101165002047508) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522869)) (node (node (lf 1695883) (lf 981883680853540916) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 1130525561656688652) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 141302345490641) (lf 936857579513495584) (lf 141302345490641) (lf 141302345490641)) (lf 3408249)) (node (node (lf 10330573011789929414664) (lf 963870382527004726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13624729795) (lf 1103478676735262756) (lf 13624729795) (lf 13624729795)) (lf 202317723467824) (lf 1008906381149601846)) (node (node (lf 8338730055520019054755) (lf 105561170018368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 1130534361910591562) (lf 5436465227) (lf 5436465227)) (lf 3547567) (lf 123154362990688))) (node (node (node (lf 13221666949) (lf 8633895976193365557292) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 1053965465624068192) (lf 3288719403) (lf 3288719403)) (node (lf 14564384921) (lf 12348293142) (lf 14564384921) (lf 14564384921)) (lf 3162439)) (node (node (lf 3288604689) (lf 963869282075836468) (lf 3288604689) (lf 3288604689)) (node (lf 12416639157) (lf 137999044263958) (lf 12416639157) (lf 12416639157)) (node (lf 195719848542276) (lf 8191327237512327004198) (lf 195719848542276) (lf 195719848542276)) (lf 9060384779)) (node (node (lf 85232590957989897410068490) (lf 100063612026934) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14430036163) (lf 1130514568285077542) (lf 14430036163) (lf 14430036163)) (lf 2056371) (lf 123154362794042)) (node (node (lf 1368103) (lf 105559962189888) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 792708304429301768) (lf 16040714443) (lf 16040714443)) (lf 3244303) (lf 774702706844860440))) (node (node (node (lf 106507) (lf 864785693300752428) (lf 106507) (lf 106507)) (node (lf 1071953480082866342) (lf 137997836353544) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1826911) (lf 891806189405683734) (lf 1826911) (lf 1826911)) (lf 3178841)) (node (node (lf 1220629) (lf 1008905280631341108) (lf 1220629) (lf 1220629)) (node (lf 1548461) (lf 138003205521430) (lf 1548461) (lf 1548461)) (lf 131407411765419) (lf 83571944325144)) (node (node (lf 270367) (lf 128649974677562) (lf 270367) (lf 270367)) (node (lf 1777873) (lf 1103489672657010736) (lf 1777873) (lf 1777873)) (lf 206716307161176) (lf 105559961894923)) (node (node (lf 1450151) (lf 119853479051348) (lf 1450151) (lf 1450151)) (node (lf 15101206673) (lf 828752500516749320) (lf 15101206673) (lf 15101206673)) (lf 3244315) (lf 8633895965198249279512)))) (node (node (node (node (lf 548883) (lf 83569729503256) (lf 548883) (lf 548883)) (node (lf 90068884532267570048622602) (lf 981902373356781654) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48934106488855) (lf 6493920523659648335884) (lf 48934106488855) (lf 48934106488855)) (lf 3309867)) (node (node (lf 385041) (lf 819754092120686644) (lf 385041) (lf 385041)) (node (lf 3557187619) (lf 1103512759717183496) (lf 3557187619) (lf 3557187619)) (node (lf 1843297) (lf 936838887815544864) (lf 1843297) (lf 1843297)) (lf 3539307)) (node (node (lf 84023517546408279781031942) (lf 864791191529979958) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140750441906352) (lf 16443179040) (lf 140750441906352) (lf 140750441906352)) (lf 7449960527) (lf 981883680853491723)) (node (node (lf 2617548835) (lf 7517028410) (lf 2617548835) (lf 2617548835)) (node (lf 14027415693) (lf 1130512371275055172) (lf 14027415693) (lf 14027415693)) (lf 3162371) (lf 1008923973335646294))) (node (node (node (lf 1409359877) (lf 83570937593880) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510458380) (lf 1053962166686498906) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48934106603545) (lf 101165002129428) (lf 48934106603545) (lf 48934106603545)) (lf 3391803)) (node (node (lf 1433759) (lf 1053941275965210676) (lf 1433759) (lf 1433759)) (node (lf 9002857885867424759956) (lf 134700106776596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140752589668568) (lf 828753601907441700) (lf 140752589668568) (lf 140752589668568)) (lf 3506553)) (node (node (lf 101165338624136) (lf 8265123229802647207990) (lf 101165338624136) (lf 101165338624136)) (node (lf 55531042021443) (lf 1103489671851704356) (lf 55531042021443) (lf 55531042021443)) (lf 679987) (lf 100063074762759)) (node (node (lf 55528894275589) (lf 8634040102376557953088) (lf 55528894275589) (lf 55528894275589)) (node (lf 5302214727) (lf 1130534363252768862) (lf 5302214727) (lf 5302214727)) (lf 3227913) (lf 9060679780))) (node (node (node (lf 188423) (lf 981879282807029804) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 128650377511012) (lf 3154468903) (lf 3154468903)) (node (lf 6376087627) (lf 118753161642006) (lf 6376087627) (lf 6376087627)) (lf 3293511)) (node (node (lf 11879456909) (lf 98962892292148) (lf 11879456909) (lf 11879456909)) (node (lf 12416639129) (lf 134701314785302) (lf 12416639129) (lf 12416639129)) (node (lf 195719848296484) (lf 999907981276201030) (lf 195719848296484) (lf 195719848296484)) (lf 819738704125280280)) (node (node (lf 981871590588432522) (lf 963875879145439290) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1630405) (lf 1130534359494672422) (lf 1630405) (lf 1630405)) (lf 9224480056518695862450) (lf 128651921014842)) (node (node (lf 10847144912192639614982) (lf 1053947873035337792) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092566125297862) (lf 972852292208476168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3178773) (lf 810731501447970840))) (node (node (node (lf 1155211) (lf 963864884029325356) (lf 1155211) (lf 1155211)) (node (lf 62126769446957) (lf 1130494775062216712) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376087639) (lf 108863999754262) (lf 6376087639) (lf 6376087639)) (lf 3277151)) (node (node (lf 46732801155093) (lf 100061195747382) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362526767) (lf 1130493676758532122) (lf 4362526767) (lf 4362526767)) (lf 9224435015574619766954) (lf 94561892663307)) (node (node (lf 6375596059) (lf 117654455763002) (lf 6375596059) (lf 6375596059)) (node (lf 972891882010476680) (lf 1103496269726875696) (lf 972891882010476680) (lf 972891882010476680)) (lf 2056427) (lf 105560632983563)) (node (node (lf 12416589989) (lf 123152013983828) (lf 12416589989) (lf 12416589989)) (node (lf 6107619411) (lf 7674593206973476683784) (lf 6107619411) (lf 6107619411)) (lf 3211553) (lf 83568521330712)))) (node (node (node (node (lf 1138821) (lf 8043744270026546003992) (lf 1138821) (lf 1138821)) (node (lf 129204361715875) (lf 1008923971792142422) (lf 129204361715875) (lf 129204361715875)) (node (lf 103367511405016791359471638) (lf 936825693675896844) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211569)) (node (node (lf 647215) (lf 8043600170231632674868) (lf 647215) (lf 647215)) (node (lf 12282405043) (lf 137998104789004) (lf 12282405043) (lf 12282405043)) (node (lf 53332689952801) (lf 936839987327189024) (lf 53332689952801) (lf 53332689952801)) (lf 3441009)) (node (node (lf 18143619768329) (lf 1008906378532257846) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 138002265882656) (lf 4765294659) (lf 4765294659)) (lf 16040935598) (lf 98965107032116)) (node (node (lf 3422871587) (lf 8053981242) (lf 3422871587) (lf 3422871587)) (node (lf 14027366541) (lf 1130534361507938372) (lf 14027366541) (lf 14027366541)) (lf 3260675) (lf 117656804851798))) (node (node (node (lf 2483134469) (lf 819749694074175532) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 119854821408858) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769429) (lf 828753600833699860) (lf 66526963769429) (lf 66526963769429)) (lf 3408193)) (node (node (lf 1187857) (lf 7896071253637961613364) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 1130496974890811412) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6913040483) (lf 882806693175001126) (lf 6913040483) (lf 6913040483)) (lf 3416479)) (node (node (lf 118759605084296) (lf 1008906378800791606) (lf 118759605084296) (lf 118759605084296)) (node (lf 1613957) (lf 1130534359360454692) (lf 1613957) (lf 1613957)) (lf 2007251) (lf 105557411708935)) (node (node (lf 11611185315) (lf 981890278594658368) (lf 11611185315) (lf 11611185315)) (node (lf 7449731143) (lf 6493884492663606050824) (lf 7449731143) (lf 7449731143)) (lf 3178765) (lf 128650914381835))) (node (node (node (lf 1368199) (lf 1053936877918699564) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 1103458883646619656) (lf 7449468967) (lf 7449468967)) (node (lf 122610245001371) (lf 936838887815544854) (lf 122610245001371) (lf 122610245001371)) (lf 3244363)) (node (node (lf 14027202705) (lf 8265123228703135580212) (lf 14027202705) (lf 14027202705)) (node (lf 864792845495992472) (lf 138000520839190) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 13208400242012121219110) (lf 8781541999571487998020) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 963853892201398296)) (node (node (lf 12684796045) (lf 105559961894970) (lf 12684796045) (lf 12684796045)) (node (lf 14027382921) (lf 1130512369530224682) (lf 14027382921) (lf 14027382921)) (lf 8121147495) (lf 9060679738)) (node (node (lf 12282355879) (lf 1053947873974894656) (lf 12282355879) (lf 12282355879)) (node (lf 12396716473473078771728) (lf 101164196823048) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3162391) (lf 819738698957897752))) (node (node (node (lf 1155085) (lf 1053936877918912556) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491191824) (lf 1130500272620437512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123710025195735) (lf 1071964470836232214) (lf 123710025195735) (lf 123710025195735)) (lf 3375461)) (node (node (lf 12147925139) (lf 100062269489206) (lf 12147925139) (lf 12147925139)) (node (lf 483383) (lf 138001058578458) (lf 483383) (lf 483383)) (lf 1941677) (lf 94567060521004)) (node (node (lf 14966579355) (lf 1053962166686400570) (lf 14966579355) (lf 14966579355)) (node (lf 12175256455500754599946) (lf 1130525564072607792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2056381) (lf 123154362794068)) (node (node (lf 1515685) (lf 123153356161108) (lf 1515685) (lf 1515685)) (node (lf 14430134467) (lf 882806691161735176) (lf 14430134467) (lf 14430134467)) (lf 3178789) (lf 83570400378904))))) (node (node (node (node (node (lf 286725) (lf 8265006119719660945432) (lf 286725) (lf 286725)) (node (lf 1515657) (lf 128649974825044) (lf 1515657) (lf 1515657)) (node (lf 5973385237) (lf 8781541966586139164680) (lf 5973385237) (lf 5973385237)) (lf 3260711)) (node (node (lf 11611021453) (lf 981879283478380588) (lf 11611021453) (lf 11611021453)) (node (lf 12953460909) (lf 1103492968507588616) (lf 12953460909) (lf 12953460909)) (node (lf 122610245099679) (lf 999917870841004054) (lf 122610245099679) (lf 122610245099679)) (lf 3359079)) (node (node (lf 47830433718291) (lf 864791189650931766) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362477601) (lf 1130534358689366042) (lf 4362477601) (lf 4362477601)) (lf 62129856929839) (lf 819754097288069172)) (node (node (lf 53328528744465) (lf 123152819290170) (lf 53328528744465) (lf 53328528744465)) (node (lf 15772278987) (lf 138002266783818) (lf 15772278987) (lf 15772278987)) (lf 2007229) (lf 6845792267))) (node (node (node (lf 1597575) (lf 8265123213309972791320) (lf 1597575) (lf 1597575)) (node (lf 1053937981793255562) (lf 1008926170010091610) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999917878962176198) (lf 81366008119316) (lf 999917878962176198) (lf 999917878962176198)) (lf 3391797)) (node (node (lf 1695889) (lf 819754096281436212) (lf 1695889) (lf 1695889)) (node (lf 29140480991253) (lf 1130500272888872972) (lf 29140480991253) (lf 29140480991253)) (node (lf 12986944728738332016672) (lf 130854232637472) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391859)) (node (node (lf 48929945329673) (lf 100063611879478) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 1103473179177041956) (lf 13624713411) (lf 13624713411)) (lf 62129856716849) (lf 100064618299446)) (node (node (lf 11476983971) (lf 105559962058816) (lf 11476983971) (lf 11476983971)) (node (lf 129755929673868) (lf 1130517869235929162) (lf 129755929673868) (lf 129755929673868)) (lf 3416479) (lf 123154362843232))) (node (node (node (lf 10000343173) (lf 8264961094718503436332) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 1053965465221382240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12691792317210438565912) (lf 90162369658902) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3195205)) (node (node (lf 2214731785) (lf 8633941016587685855284) (lf 2214731785) (lf 2214731785)) (node (lf 135252279746726) (lf 1130517865612050452) (lf 135252279746726) (lf 135252279746726)) (node (lf 15772442787) (lf 999900283486847014) (lf 15772442787) (lf 15772442787)) (lf 3473791)) (node (node (lf 10404224882845061103626) (lf 100063612010550) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12027736546106338197510) (lf 138001058676774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023603) (lf 119855827861562)) (node (node (lf 12148056197) (lf 8634085138372831739968) (lf 12148056197) (lf 12148056197)) (node (lf 16040730831) (lf 74768938352648) (lf 16040730831) (lf 16040730831)) (lf 3326221) (lf 774702704428941336))) (node (node (node (lf 1188959098322862084) (lf 8043645201829859950636) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452199) (lf 137997836271624) (lf 11745452199) (lf 11745452199)) (node (lf 794715) (lf 972868784883023894) (lf 794715) (lf 794715)) (lf 3342673)) (node (node (lf 1812127763) (lf 1008905279423381556) (lf 1812127763) (lf 1812127763)) (node (lf 1581245) (lf 134703730999318) (lf 1581245) (lf 1581245)) (lf 1630363545428901930) (lf 83571944243224)) (node (node (lf 1302559) (lf 119852807913530) (lf 1302559) (lf 1302559)) (node (lf 1777861) (lf 1130534359763107882) (lf 1777861) (lf 1777861)) (lf 974903) (lf 963875879145439243)) (node (node (lf 1368229) (lf 1053959967663112276) (lf 1368229) (lf 1368229)) (node (lf 1843409) (lf 999873890375434248) (lf 1843409) (lf 1843409)) (lf 3490073) (lf 8264961083723387158552)))) (node (node (node (node (lf 286731) (lf 963853888913047576) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 128650914381908) (lf 58827831877675) (lf 58827831877675)) (node (lf 1761367) (lf 666609712812425228) (lf 1761367) (lf 1761367)) (lf 3195179)) (node (node (lf 11610988677) (lf 8634085127377715462188) (lf 11610988677) (lf 11610988677)) (node (lf 864788446912544912) (lf 1103500665089097736) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008928926708908190) (lf 101166075904032) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391851)) (node (node (lf 84023517438318590189256710) (lf 864791190724673590) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115490054320) (lf 138000118136864) (lf 106115490054320) (lf 106115490054320)) (lf 7584211023) (lf 98965106884660)) (node (node (lf 10625756967207516225552) (lf 7517012026) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 129207314800843) (lf 138003608961118) (lf 129207314800843) (lf 129207314800843)) (lf 210014640652382) (lf 8053751815))) (node (node (node (lf 1597603) (lf 1008889886931681304) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 1053962166686482522) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 891794094777614356) (lf 1777753) (lf 1777753)) (lf 3359031)) (node (node (lf 1302663) (lf 1008905279020417076) (lf 1302663) (lf 1302663)) (node (lf 169328347742228) (lf 1130534357749841932) (lf 169328347742228) (lf 169328347742228)) (node (lf 141302345441489) (lf 999907975236206624) (lf 141302345441489) (lf 141302345441489)) (lf 3424633)) (node (node (lf 10330573015638421454856) (lf 963870382661222454) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 15235375299) (lf 1130500274499485732) (lf 15235375299) (lf 15235375299)) (lf 974947) (lf 100064618643510)) (node (node (lf 1351717) (lf 8265105220901695832128) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 1130525566220091472) (lf 5436465223) (lf 5436465223)) (lf 3383707) (lf 9060532324))) (node (node (node (lf 13221798021) (lf 819749697698054188) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 1053965466160939104) (lf 3288719399) (lf 3288719399)) (node (lf 15101272217) (lf 107756703186966) (lf 15101272217) (lf 15101272217)) (lf 3211591)) (node (node (lf 5436088337) (lf 981883680853753908) (lf 5436088337) (lf 5436088337)) (node (lf 101717107974297) (lf 16441933846) (lf 101717107974297) (lf 101717107974297)) (node (lf 195719848542244) (lf 972878686393663536) (lf 195719848542244) (lf 195719848542244)) (lf 123154362793995)) (node (node (lf 10671579283) (lf 1053942375879884854) (lf 10671579283) (lf 10671579283)) (node (lf 14430101703) (lf 1130517866820010022) (lf 14430101703) (lf 14430101703)) (lf 1859795) (lf 6711361547)) (node (node (lf 56628540137507) (lf 1053947873035321408) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972615) (lf 101164196741128) (lf 14966972615) (lf 14966972615)) (lf 3260687) (lf 6715425574329711493144))) (node (node (node (lf 221195) (lf 8633941012189639344172) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 1103472077786349576) (lf 1450033) (lf 1450033)) (node (lf 53332690034775) (lf 891809487940616214) (lf 53332690034775) (lf 53332690034775)) (lf 3211609)) (node (node (lf 29138736029715) (lf 98963563511860) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362559543) (lf 138003608223766) (lf 4362559543) (lf 4362559543)) (lf 9224444023324234498250) (lf 83570936971271)) (node (node (lf 6375612447) (lf 7516880954) (lf 6375612447) (lf 6375612447)) (node (lf 14564335753) (lf 1103490772168654896) (lf 14564335753) (lf 14564335753)) (lf 25233924214) (lf 1053947873035026439)) (node (node (lf 12416508041) (lf 1053962166686400596) (lf 12416508041) (lf 12416508041)) (node (lf 1728595) (lf 6494001586253917896712) (lf 1728595) (lf 1728595)) (lf 3277083) (lf 819738702581776408)))) (node (node (node (node (lf 548899) (lf 1053925882802634776) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 8634058128869695373398) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 47834326425623) (lf 828743704692031500) (lf 47834326425623) (lf 47834326425623)) (lf 3391789)) (node (node (lf 647185) (lf 7084369478396991160372) (lf 647185) (lf 647185)) (node (lf 3557187603) (lf 1130534357481406472) (lf 3557187603) (lf 3557187603)) (node (lf 6510338129) (lf 101166210138144) (lf 6510338129) (lf 6510338129)) (lf 3285391)) (node (node (lf 1253401) (lf 864791192066850870) (lf 1253401) (lf 1253401)) (node (lf 140750441873584) (lf 16845832224) (lf 140750441873584) (lf 140750441873584)) (lf 7449927759) (lf 1008905281637974068)) (node (node (lf 2885984291) (lf 8053899322) (lf 2885984291) (lf 2885984291)) (node (lf 13624713357) (lf 1130514570298343492) (lf 13624713357) (lf 13624713357)) (lf 3187075) (lf 1008923970718318603))) (node (node (node (lf 2483101701) (lf 1053925883742339096) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 119854284456026) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 66526963769431) (lf 882786895388737556) (lf 66526963769431) (lf 66526963769431)) (lf 3522875)) (node (node (lf 1695903) (lf 98963563167796) (lf 1695903) (lf 1695903)) (node (lf 9002857885867424645268) (lf 137998641659924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140752589668560) (lf 972878685588357156) (lf 140752589668560) (lf 140752589668560)) (lf 3539321)) (node (node (lf 118757524668552) (lf 981884781170737206) (lf 118757524668552) (lf 118757524668552)) (node (lf 55531042021381) (lf 1130512369127571492) (lf 55531042021381) (lf 55531042021381)) (lf 1666396739890462770) (lf 100064618741814)) (node (node (lf 10773132750418740527108) (lf 963875880890449984) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6375989323) (lf 5460866824533992112136) (lf 6375989323) (lf 6375989323)) (lf 3260681) (lf 8053882891))) (node (node (node (lf 319495) (lf 1008900880973905964) (lf 319495) (lf 319495)) (node (lf 385067) (lf 128650914381926) (lf 385067) (lf 385067)) (node (lf 6376087579) (lf 747687700647411734) (lf 6376087579) (lf 6376087579)) (lf 3342663)) (node (node (lf 14026940557) (lf 1053941275965423668) (lf 14026940557) (lf 14026940557)) (node (lf 12953526453) (lf 137999849668630) (lf 12953526453) (lf 12953526453)) (node (lf 56631493189671) (lf 972888582535184458) (lf 56631493189671) (lf 56631493189671)) (lf 83571943882776)) (node (node (lf 10403094669) (lf 981890277923356730) (lf 10403094669) (lf 10403094669)) (node (lf 13356277897) (lf 1130500274902138922) (lf 13356277897) (lf 13356277897)) (lf 2007221) (lf 128649974464523)) (node (node (lf 10847144912193109417990) (lf 105560633294912) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712209) (lf 999873890375352328) (lf 1712209) (lf 1712209)) (lf 3195157) (lf 7896017195049270280216))) (node (node (node (lf 1269899) (lf 981879282807242796) (lf 1269899) (lf 1269899)) (node (lf 62126769446929) (lf 1103475376321282056) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376054863) (lf 118759604551702) (lf 6376054863) (lf 6376054863)) (lf 3318163)) (node (node (lf 10182981044251920580612) (lf 963870381587251254) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 532535) (lf 1130494776270176282) (lf 532535) (lf 532535)) (lf 9224444022773874507946) (lf 94567060373548)) (node (node (lf 253975) (lf 1008926169741606970) (lf 253975) (lf 253975)) (node (lf 1663051) (lf 1130517867491098672) (lf 1663051) (lf 1663051)) (lf 2056411) (lf 105562176946240)) (node (node (lf 11879620745) (lf 123152148201556) (lf 11879620745) (lf 11879620745)) (node (lf 6107586627) (lf 8191102041038283653128) (lf 6107586627) (lf 6107586627)) (lf 3244321) (lf 963853888912834584)))) (node (node (node (node (lf 1335429) (lf 8265105198911463276568) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 1008923972329013334) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122610110881991) (lf 936825693675978764) (lf 122610110881991) (lf 122610110881991)) (lf 3244337)) (node (node (lf 81605370723245044590002182) (lf 8264961099116549947444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170915) (lf 1130493675819008012) (lf 12148170915) (lf 12148170915)) (node (lf 6510288977) (lf 999890383049900064) (lf 6510288977) (lf 6510288977)) (lf 3457393)) (node (node (lf 48930482233367) (lf 100062269702198) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033730115) (lf 138002668584992) (lf 5033730115) (lf 5033730115)) (lf 131407344681134) (lf 98962892029963)) (node (node (lf 6644097059) (lf 963875879145603136) (lf 6644097059) (lf 6644097059)) (node (lf 15906513037) (lf 1130514570432561222) (lf 15906513037) (lf 15906513037)) (lf 3293443) (lf 1008926172358901850))) (node (node (node (lf 4630618117) (lf 7084369473998944649260) (lf 4630618117) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 123152148234336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287332377) (lf 8191102047635353419796) (lf 53332287332377) (lf 53332287332377)) (lf 3440961)) (node (node (lf 1140957193) (lf 8043645206227906461748) (lf 1140957193) (lf 1140957193)) (node (lf 101167352135846) (lf 1103478675661520916) (lf 101167352135846) (lf 101167352135846)) (node (lf 7181475939) (lf 891813892429758502) (lf 7181475939) (lf 7181475939)) (lf 3359103)) (node (node (lf 972878684850651272) (lf 1008906380142968886) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1630279) (lf 1130496976098770982) (lf 1630279) (lf 1630279)) (lf 2007219) (lf 105557411708939)) (node (node (lf 12148056227) (lf 981890279399964736) (lf 12148056227) (lf 12148056227)) (node (lf 7449862223) (lf 6493920521460625080328) (lf 7449862223) (lf 7449862223)) (lf 3195149) (lf 9060679792))) (node (node (node (lf 1630343) (lf 94565516656684) (lf 1630343) (lf 1630343)) (node (lf 909359) (lf 1130480481410842632) (lf 909359) (lf 909359)) (node (lf 1126021967331868874) (lf 792724797103849494) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3342667)) (node (node (lf 1204243) (lf 981883681524891700) (lf 1204243) (lf 1204243)) (node (lf 3959775259) (lf 16443179030) (lf 3959775259) (lf 3959775259)) (node (lf 1925227) (lf 8781587036667273412678) (lf 1925227) (lf 1925227)) (lf 981868290710913048)) (node (node (lf 12617728148) (lf 1053947873035026490) (lf 12617728148) (lf 12617728148)) (node (lf 1777863) (lf 1130514568553513002) (lf 1777863) (lf 1777863)) (lf 8121147479) (lf 8053538827)) (node (node (lf 819750800901554310) (lf 105561170247744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396716473473078771728) (lf 882780298318970888) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3211543) (lf 7084369463003828371480))) (node (node (node (lf 9887652990688889487364) (lf 94565516869676) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124835161333678096) (lf 134702523547656) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123710025195727) (lf 936857579513495574) (lf 123710025195727) (lf 123710025195727)) (lf 3391845)) (node (node (lf 10268876933) (lf 100062403706934) (lf 10268876933) (lf 10268876933)) (node (lf 450607) (lf 1130512368456482842) (lf 450607) (lf 450607)) (lf 1957999) (lf 1053936879865249836)) (node (node (lf 14899470490) (lf 119854284357690) (lf 14899470490) (lf 14899470490)) (node (lf 12175328513094792527882) (lf 1130534360165761072) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2105589) (lf 9060515924)) (node (node (lf 1351817) (lf 6845923412) (lf 1351817) (lf 1351817)) (node (lf 14698569923) (lf 891813890416492552) (lf 14698569923) (lf 14698569923)) (lf 3195173) (lf 83570937249816))))) (node (node (node (node (node (lf 548869) (lf 864774698050256920) (lf 548869) (lf 548869)) (node (lf 828759099600830600) (lf 7517028436) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933972254741) (lf 8191327221019652587528) (lf 48933972254741) (lf 48933972254741)) (lf 3309863)) (node (node (lf 1187981) (lf 981879284283686956) (lf 1187981) (lf 1187981)) (node (lf 11879686289) (lf 1130514566271811592) (lf 11879686289) (lf 11879686289)) (node (lf 1008928926708973774) (lf 1071975465952673814) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408231)) (node (node (lf 47830836387863) (lf 7896071254737473241142) (lf 47830836387863) (lf 47830836387863)) (node (lf 175926222913568) (lf 137999715434528) (lf 175926222913568) (lf 175926222913568)) (lf 7584211047) (lf 98965106671668)) (node (node (lf 53330676293657) (lf 123153356161082) (lf 53330676293657) (lf 53330676293657)) (node (lf 14698504387) (lf 134704134553680) (lf 14698504387) (lf 14698504387)) (lf 1941693) (lf 9328967764))) (node (node (node (lf 1204363) (lf 981868289704280088) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 8634085152666482901082) (lf 1417261) (lf 1417261)) (node (lf 1108004270019068102) (lf 747678904554274836) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3424565)) (node (node (lf 1302667) (lf 864790088797077556) (lf 1302667) (lf 1302667)) (node (lf 169328347856932) (lf 1130512367516958732) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025179345) (lf 891820483057057824) (lf 123710025179345) (lf 123710025179345)) (lf 3252619)) (node (node (lf 48930482233353) (lf 8043744286519220420662) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 1130494776941264932) (lf 14161584323) (lf 14161584323)) (lf 202317723713616) (lf 100064618512438)) (node (node (lf 12013887651) (lf 1053947873035190336) (lf 12013887651) (lf 12013887651)) (node (lf 129756332327052) (lf 1130522267282505802) (lf 129756332327052) (lf 129756332327052)) (lf 3482023) (lf 123152148201483))) (node (node (node (lf 10000375941) (lf 819749696892747820) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 123152819339360) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101272279) (lf 91262015504406) (lf 15101272279) (lf 15101272279)) (lf 3227973)) (node (node (lf 3288473609) (lf 864790092018352180) (lf 3288473609) (lf 3288473609)) (node (lf 135252212596902) (lf 1130525562193559572) (lf 135252212596902) (lf 135252212596902)) (node (lf 128658095751330) (lf 1071957877524906022) (lf 128658095751330) (lf 128658095751330)) (lf 100064618266635)) (node (node (lf 10404368998033136959498) (lf 1053942375477198902) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736550504854511622) (lf 1130511269750145062) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2056419) (lf 119852807700491)) (node (node (lf 99517413499013) (lf 1008911877164236864) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893198023) (lf 738665108095549448) (lf 13893198023) (lf 13893198023)) (lf 3162383) (lf 7895981166252251250712))) (node (node (node (lf 1188963496839159814) (lf 8265006130714777223212) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 16040452267) (lf 1130488177992351752) (lf 16040452267) (lf 16040452267)) (node (lf 745557) (lf 999890383049900054) (lf 745557) (lf 745557)) (lf 3391829)) (node (node (lf 10403094675) (lf 8634085131775761973300) (lf 10403094675) (lf 10403094675)) (node (lf 12685058221) (lf 138002265882646) (lf 12685058221) (lf 12685058221)) (lf 1630361895557480490) (lf 83572212678680)) (node (node (lf 2214846491) (lf 123151745450042) (lf 2214846491) (lf 2214846491)) (node (lf 14564237449) (lf 134702523875376) (lf 14564237449) (lf 14564237449)) (lf 7986798647) (lf 1008911878707740736)) (node (node (lf 12416589991) (lf 117655261069396) (lf 12416589991) (lf 12416589991)) (node (lf 1712273) (lf 6272631650169745866760) (lf 1712273) (lf 1712273)) (lf 3162395) (lf 819738701776470040)))) (node (node (node (node (lf 548875) (lf 1008889885857841176) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 8053981268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775721031) (lf 6051198665889813790732) (lf 52232775721031) (lf 52232775721031)) (lf 3244331)) (node (node (lf 1417357) (lf 1008900882047959084) (lf 1417357) (lf 1417357)) (node (lf 3691421747) (lf 1130522262853320712) (lf 3691421747) (lf 3691421747)) (node (lf 1008928926440472734) (lf 882795691481792544) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3441003)) (node (node (lf 84023517546404981246148614) (lf 864791190858891318) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1153027620096901296) (lf 134701985955872) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7449960551) (lf 98961684070411)) (node (node (lf 87046201075363972919787536) (lf 8053882938) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8634058124478159274122) (lf 134706147819630) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17248821441) (lf 9060679764))) (node (node (node (lf 7158066364012550996100) (lf 1008889887468552216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 119854284439642) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348821) (lf 999880487445118996) (lf 53332287348821) (lf 53332287348821)) (lf 3522871)) (node (node (lf 1433735) (lf 98962757861428) (lf 1433735) (lf 1433735)) (node (lf 101716973625493) (lf 134700106694676) (lf 101716973625493) (lf 101716973625493)) (node (lf 1153045214564909264) (lf 936859778536783904) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3449251)) (node (node (lf 10330573015638421438472) (lf 963870383332311094) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8338874188302428700867) (lf 134702523777060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 974899) (lf 100064618659894)) (node (node (lf 55528894275619) (lf 963875880085143616) (lf 55528894275619) (lf 55528894275619)) (node (lf 6376005711) (lf 1130534362313244752) (lf 6376005711) (lf 6376005711)) (lf 3178761) (lf 9060614244))) (node (node (node (lf 1105927) (lf 864785690750566444) (lf 1105927) (lf 1105927)) (node (lf 401455) (lf 123153356292192) (lf 401455) (lf 401455)) (node (lf 123159866687640) (lf 108856349032470) (lf 123159866687640) (lf 123159866687640)) (lf 3227975)) (node (node (lf 5436219409) (lf 1008905279020630068) (lf 5436219409) (lf 5436219409)) (node (lf 12953526455) (lf 16844587030) (lf 12953526455) (lf 12953526455)) (node (lf 1603336999258325028) (lf 972885284000301124) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 774702707851493400)) (node (node (lf 14698143899) (lf 1053942376416755766) (lf 14698143899) (lf 14698143899)) (node (lf 963883583311200390) (lf 1130522264866586662) (lf 963883583311200390) (lf 963883583311200390)) (lf 1859763) (lf 9060532282)) (node (node (lf 10846928735012479320070) (lf 105560633278528) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714439) (lf 882780298318888968) (lf 16040714439) (lf 16040714439)) (lf 3293455) (lf 810731499703140376))) (node (node (node (lf 352267) (lf 864785693971841068) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 1130493675550572552) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510338139) (lf 972874282441244694) (lf 6510338139) (lf 6510338139)) (lf 3227993)) (node (node (lf 29138736029701) (lf 98964100481076) (lf 29138736029701) (lf 29138736029701)) (node (lf 4362559535) (lf 138004682096662) (lf 4362559535) (lf 4362559535)) (lf 9224444023324234498218) (lf 83571944390680)) (node (node (lf 2080595991) (lf 8053751866) (lf 2080595991) (lf 2080595991)) (node (lf 1712265) (lf 1130512369932877872) (lf 1712265) (lf 1712265)) (lf 206716307161176) (lf 1053947873035026443)) (node (node (lf 1515687) (lf 119854284357716) (lf 1515687) (lf 1515687)) (node (lf 5839167571) (lf 828753600028393480) (lf 5839167571) (lf 5839167571)) (lf 3293467) (lf 819738703118647320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83570400591896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 981902374564741206) (lf 129204361732267) (lf 129204361732267)) (node (lf 52232641372183) (lf 738667307118805004) (lf 52232641372183) (lf 52232641372183)) (lf 3457325)) (node (node (lf 385031) (lf 819754093865517108) (lf 385031) (lf 385031)) (node (lf 3959873587) (lf 137998104707084) (lf 3959873587) (lf 3959873587)) (node (lf 53332690018385) (lf 882796790993436704) (lf 53332690018385) (lf 53332690018385)) (lf 3375473)) (node (node (lf 18143619768341) (lf 963870381587464246) (lf 18143619768341) (lf 18143619768341)) (node (lf 1153027620096901296) (lf 138001863180320) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7449927727) (lf 98965107015732)) (node (node (lf 3422855203) (lf 128650377510970) (lf 3422855203) (lf 3422855203)) (node (lf 15906463885) (lf 1130517868833275972) (lf 15906463885) (lf 15906463885)) (lf 3195139) (lf 117656804704342))) (node (node (node (lf 4630585349) (lf 83570937692184) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1053962167089184858) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348761) (lf 891794094777696276) (lf 53332287348761) (lf 53332287348761)) (lf 3244351)) (node (node (lf 1695919) (lf 98964100038708) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 1130493676355878932) (lf 1499191) (lf 1499191)) (node (lf 140752589619408) (lf 828755801064947750) (lf 140752589619408) (lf 140752589619408)) (lf 3187075)) (node (node (lf 118759605084308) (lf 8634058111277509328950) (lf 118759605084308) (lf 118759605084308)) (node (lf 1459212463387459588) (lf 1130514568150859812) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 2023669) (lf 100064618807350)) (node (node (lf 10773348923200854310916) (lf 963875881427320896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731147) (lf 6051162634893771505672) (lf 7449731147) (lf 7449731147)) (lf 3293449) (lf 9060679782))) (node (node (node (lf 581639) (lf 94564711350316) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 8053981286) (lf 7449468971) (lf 7449468971)) (node (lf 6107521051) (lf 101166075904022) (lf 6107521051) (lf 6107521051)) (lf 3162443)) (node (node (lf 11879456905) (lf 98963563380788) (lf 11879456905) (lf 11879456905)) (node (lf 12416622745) (lf 138000118136854) (lf 12416622745) (lf 12416622745)) (node (lf 61029808136231) (lf 972891881070067792) (lf 61029808136231) (lf 61029808136231)) (lf 864774700399067160)) (node (node (lf 12684845205) (lf 1008911876090232890) (lf 12684845205) (lf 12684845205)) (node (lf 14564335815) (lf 134702523826218) (lf 14564335815) (lf 14564335815)) (lf 2023543) (lf 128652189450298)) (node (node (lf 88859811120685952352403462) (lf 105561170165824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1513262256791076880) (lf 1071931485487022088) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3227925) (lf 810731502521712664))) (node (node (node (lf 1400971) (lf 1008900880974118956) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681342992) (lf 1130496974085505032) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376054815) (lf 122058139484182) (lf 6376054815) (lf 6376054815)) (lf 3490145)) (node (node (lf 10182981059645083369476) (lf 981884780365168694) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959873583) (lf 1130496975293464602) (lf 3959873583) (lf 3959873583)) (lf 1941739) (lf 981879285827190828)) (node (node (lf 6375596055) (lf 119853479051322) (lf 6375596055) (lf 6375596055)) (node (lf 58829979639883) (lf 1103500667773452336) (lf 58829979639883) (lf 58829979639883)) (lf 2105595) (lf 105561169854475)) (node (node (lf 1450149) (lf 1053965465221333076) (lf 1450149) (lf 1450149)) (node (lf 6107586579) (lf 6494019600652427411464) (lf 6107586579) (lf 6107586579)) (lf 3277089) (lf 1008889885857628184)))) (node (node (node (node (lf 1138823) (lf 963853889852588056) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 1053959967663226966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122609976631495) (lf 828753600296828940) (lf 122609976631495) (lf 122609976631495)) (lf 3260721)) (node (node (lf 1187975) (lf 819754094939258932) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 1130494775330652172) (lf 12148170899) (lf 12148170899)) (node (lf 6510288929) (lf 107764488110112) (lf 6510288929) (lf 6510288929)) (lf 3482023)) (node (node (lf 48929945346057) (lf 100062403919926) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570601027) (lf 138003205521440) (lf 5570601027) (lf 5570601027)) (lf 131407344681134) (lf 98965107179572)) (node (node (lf 3422904355) (lf 981890277923520576) (lf 3422904355) (lf 3422904355)) (node (lf 15906414733) (lf 1130517868967493702) (lf 15906414733) (lf 15906414733)) (lf 3318163) (lf 119854821228555))) (node (node (node (lf 2483200005) (lf 819749695819005996) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 1053965465221365856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426865689) (lf 8191246162823429537812) (lf 66526426865689) (lf 66526426865689)) (lf 3522881)) (node (node (lf 2214731789) (lf 8265006135112823734324) (lf 2214731789) (lf 2214731789)) (node (lf 1107986675685277862) (lf 1130500273425743892) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7181492323) (lf 909828290939273254) (lf 7181492323) (lf 7181492323)) (lf 3383707)) (node (node (lf 1269787) (lf 100062404050998) (lf 1269787) (lf 1269787)) (node (lf 56630687883331) (lf 1103478676869480486) (lf 56630687883331) (lf 56630687883331)) (lf 2056439) (lf 9060384826)) (node (node (lf 99517413499043) (lf 981890279936835648) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027448523) (lf 828743704423596040) (lf 14027448523) (lf 14027448523)) (lf 3244301) (lf 6715389545532692463640))) (node (node (node (lf 1122313) (lf 94566053527596) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 1103463281693196296) (lf 11879702699) (lf 11879702699)) (node (lf 1126021967331868826) (lf 101166210138134) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3178833)) (node (node (lf 1543675923) (lf 981883682330198068) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 16845832214) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61030076604459) (lf 8191327255104513048646) (lf 61030076604459) (lf 61030076604459)) (lf 1008889888475185176)) (node (node (lf 12617728140) (lf 105560632983610) (lf 12617728140) (lf 12617728140)) (node (lf 14564253833) (lf 1130517867088445482) (lf 14564253833) (lf 14564253833)) (lf 8121147447) (lf 105562176651328)) (node (node (lf 11879637157) (lf 1008923970718318676) (lf 11879637157) (lf 11879637157)) (node (lf 1513271053890756624) (lf 891787497707929608) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 3227927) (lf 819738700702728216))) (node (node (node (lf 1206973497100812292) (lf 94566053740588) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879702701) (lf 138001058430984) (lf 11879702701) (lf 11879702701)) (node (lf 123710025162959) (lf 972886377069330454) (lf 123710025162959) (lf 123710025162959)) (lf 3424613)) (node (node (lf 12147957909) (lf 1053942375476838454) (lf 12147957909) (lf 12147957909)) (node (lf 450591) (lf 1130514567479771162) (lf 450591) (lf 450591)) (lf 62129856929895) (lf 94567060602924)) (node (node (lf 35736342749209) (lf 119854821228602) (lf 35736342749209) (lf 35736342749209)) (node (lf 99740291233317385788735498) (lf 134703329247300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2105581) (lf 9328951380)) (node (node (lf 12416589961) (lf 128649974808660) (lf 12416589961) (lf 12416589961)) (node (lf 14698569875) (lf 972878683709308936) (lf 14698569875) (lf 14698569875)) (lf 3162407) (lf 864774696976515096))))))
set_option maxRecDepth 524288 in
private def p23775 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x352600b809d1a92165a6a8c573165a2d5403b8d509c2f385c5824237834608da70bc2dd16c9191e35386468cab18e432a4e1580e615cc11c82209c27098c28f4e119b3602726a5c09d1a96051267cc09d07ba33e42e34e0f818a2c2a706c0df15a9382e16e8b549c1301dc0d24e0784ca0c1a11bc57300ee08dc111463d823218f2702cdc503112a3e5758a8e9c0716cc2df4e0181ca042a6ffc06f041d06962b981a49b9f173c2e1809d075e0ed41dc8dcf163518ce35d86329bfb014406281690312042c6b785f49bf7343c0738dd9156218f60908ace84cb1ab431e41a5834a099411246138c26005c6fcc6750b3937de2b980b502f6147c692caed0b162bba58fcd2500c52bae5758acf024e2992575c11f023a29aa547caeb163e046c54746ad8d5e1ab2333c6bb0ccd37be14882a89bc30c0c2b98de11bdd37d62b98de112b937ce04782469bc30bec2b98ddd85e224426edcddb1bba152c29f857304020b0447f8de105ea25726edcddd0ae615ec2bb8ddb1bd937c668a82a69bb737c42a5853f0ae60bd46ed88fe9be315ec2a5853f0aee15cc18782c112ba37be17a88fe9bdb0c4c4ae4deb85220a9a6f4c0750ae6088c11080290166343a6f3c5590ad937960fd8afa9bc7080457d4ddd85f637726f0c57b0aee0c426eec2f10af6152c29f85770ae637741608311122137762bd85770ae6377448882010625377e21f89209bbb152c29f8ddb83de0b1a6ecc11b02322ad22eac5d50d7216c26ebcaf709be2bfa245c48b14cd37562b985229b8f0f1405c4dbd8642005a55bc3b9076a36f2310cab7022e2b420b7c16f1596059c56745158c4201542e68605013a14540eb460b8d6e182a54ecdc7153a2a826e9c11b00c137462ba857316ba34245ad4dcf9b4e00c403f4dcd8d4e180a6e5cad7157629dc6e4c1190215371e117822b165137162fa85b38d4e16ca68bc0551a2d370e26f8b4a9b83046c0c44dbf8aea15cc1db83bb1b7b2d2c6848b489b77014c04e8d6d022536e62ba840d082e12445a84db7819e0272318c6bf0c6136d619283a69b4f15d42b98d091b4d36ce2b989d30a0e27526d8cd150ad936be1028a6a82df05a40b78af0953b08a454e4d1780660182312cd170ad916962d281ad0c4a0a9a6d6cb4b09ae2e726bacd75010136ae35c85bc9a4f349c13c4da984522cdc0fd8b849b4f2e7c1c98aa69b4b15d42b98af515fe135c6848afc9a6f133429a8d370cf5368e35c860c9ad735ac3014da18af6057a6cfc1671b3b027403f8d9b8b8e1adc2dd4d99818208bc13c4d978ae614044c845958062167c03281d10b5e00542ca864b0689365606580c714d5359e1db83bb1739168e32a809d0b4617422cfc5ff0c0e16542cf85af0ca6359a6c9c5cb0139358e6b182510aea359457b8b5b16be29dc1dd8525146a264c0a08599813a171c2e585950b3216bc3278d679ace01926c8c6a70c9d363e11d82209b1b181c33a86529b17015402b8b489b1306441124d87833207426c2c0cd1621360e0628b109b0300a41124d7f8aea15cc1db83bb1afb2dc46848b6e9af734245d04d798bbe042a6bbc0610006042a13dc27b013935d62de8d738d72186a6b8cd6d013935a66b4809c9adf1a9c2ef49d58ae6276428789d49adb177c6b5c6a70b9535a62e686219a02042a13dc5cf04f6167c3104d67800e0d126b2c06d00de2bda6b1c0cf018e2a2a598cb3104522d626b0c6b70bb5357e0298035018a046c6aec0611ab70274692cd250b5d35660f78b588bdb1a542f64d3d9a7a17fa6abc6b70bfd355635c85e89aa7091c6a8c1a3044933f62ba85731a120e541c98ba317362ebc02b83ad063635345d983c9091a1244249840d19f9353e35b864a9a9b0eb402b8173013a171c2e585950b32197c32783d708da0d0a6a5c5e91a931ae42e44d478be2062a6a2c1cf1a87178434a86049a83042c0308d3f8bb634f635b85ae9a7717cc69cc6b90ba934de35f86a29a6b01cc03a815e9a672ebc1c98aac99ff01e467f4d318bc606640e78d2f8b3e181a346c6bb0d1934b6303809d0b3e173a695c199039d34a613b8d27813a1864692c6b70b8d348e2ba8573019e09dc30c85950b8e02741d583ad0d8934862ba857307720ed4362cba31a122eaa34ec6c50a52169e2d3869c9a1f15d4317c07502a516ae2d5862e8d7b343c31845ad8b5a1af268fc331074d34762ad856a9a370a4468cc56f1a2f0aa468ac6ab1a271aec31245ad8b5a1aa42b74d118ab215ba316c6bf0c59343e35f86228bcb0a3c15445a98b521792334c6bf0cd1189e35786269a1b06a4133821e8a8f151c29c8cee84eb09d40c1830687ef0fc41fb8643866e005c32186b70b25342e27b838b07411a5e2c685270d7a1afc34b4d0980f20f1c195838e9a0f155416a82e10561341617185889a071944680c6950bc133fe1e4838e985f31046178413187d33f61a18cfb87ae192c67cc6b70cbd10a61318520884b10a42a18424895712ac2c4448b950e11645484487891602d42434cf78abe11042b74cf589f6152429d8cf385d61622678c5490a7633be172858899db099c1104ceb8ada133433ec6ab07d71aec33e43e387c60fac05c4ce98d7e1af2673c55d087215ba50dcce713f210c450d4ce7886a10ec4f345058abe15ba281c5030a0a0272672c2730a55338e0d2826503b9) (ReplayFast.packedGroup 6 0x96415c82c71bee380405e817d1222350454d86031c2a1a9c5868637153d05f60d0817c9c03059415c82591bee01b405a80b300a215cc6a086070cea173c04e8e291aef15d42b983b70776388a488c2b91bee15ec2bb857306262d1c6bb89109bfb089c1104df783422bc26e9c25b00a2031c04e85c70b961adc35386190c0609f40e884ff1b6537061128b0c8d4b1aec35285349af335c410581a10a9614fc15c82c71c4e3784578817d1aef0ae412c816500a2017c6bb8a8f1b8238026bbc0e500da059402885751af22c646bb8b1d094e121c20681131b83178434a86051a8135de0b2805101920eb46bb4d7980da059402885750ae6342420e8b1b090e0ddc2538b1d019235de04e85cb0d4e180c6a04d7184162c2a6afc2f51c4d2d1e2ba890905f62552325c11b1bf90bde028864a8417059417b820b0236031412c85b684170bdc0d0820b02362bd40728dfc953f0b7418042f7834205f415c82f68c3f16cc30e42f79abe2a7c0d08af50416046c06281650166029c028857303122d1c2fb82f705ba1a5459e861f0442385411382771681357e0d08af500da082c08d80c502ca02cc05380510ae606245a385f705ba1a5459e85c10442089c31e4b4781ca01b45a381449a4303145acc05100cd2d1e2ba85eb0bd21a9c35c85df0be604340c58795881a124c243420b85ea082a325c03500c118f6018807c877b046c062824d0b6d0bbe5b282371675082e105857b0342057c028811b02ca0bbc70085db0d6e16bc08d80c502ca02d405980510ae616dc030824d04a6096c01a8d511c2a18f2177c11b018a06840b280b30b6e09341298af91c2a2bda105c57b0342057c08d80c502ca014457a806d01ca38042ed85e10bbe1adc34a86a70b5e17342f58145028e082c5a58395168e00dc031420b80da05942a5853f058e37841778377013906860b280b50166029c2ba854b0a7e15cc0bd8d771bee068410582c71c1e2d445858ab71a422cf46f48225044e00b41c78b4b00e20ef41828e271682388470a8695153e170403e43bd82362adc70781891bfa17dc7068695157217040aa807d153d082e6fb817b1c12192c2de83bd041516f62ba853f0aee15cc2a4806f00d601c45868aa116ba37446848393082e10ac25a8b5f09361e52105ce09034237dc0b2805104162c34062811b16b202742e585bd0d4e000c6bc4b599c1202d4059857304ba18f62918b648b7b37dc7048b0d0236031458f420b9bee059402885bd041618f408d8b151ab20954018809d0b8e1adc2dd807d045638ba105c5bd034237dc0b280510416000c08582551ae116f605e85bc84170594028820b0b7a2d6258fc051163d356654d8155156916f66ed80b5016615cc06280c9163a2a6c1c98d591635082e6ed816500a202f42de820b1ab916f605e816500a201f42de86b90b92095404e464b9c1237dc0bd816500a22c845b180c500de0954325809d0b8e1adc2f88dc1060a2e340f38b7a8c9705ec05a80b30aea15cc6e98ba91a122e841dd864a834337dc6bb817b02ca02d405980ad014e15d42b982b703422d445908e0916c62e34037825503c22ce46af8dd317520e3c01681dc9ba702d40598573076e192e2918bb285e7137c5d441a19bee35dc0b280b50166029c02885750ae606847078b0b0236192c55b8d21167a37a41128227005a0e3c5a5807105e61ae42de807d153e38545a08305049e34a2179c5c90be6027417981889a4335dc55b864b1bee2c2c08d8e0f02ca01440378b5984aa357255bc03100662a7c0aa8ab88c9715d42b98ab6834306841dec3bd1c3e34820d0cb59006a068432586b70b5e38246fb80511c662c340628dd29c6b09745b24e338342193c35385cb02ca014402f806f04aa38cc04e80c51b2a38be0f38b109ab3137c7144b598342193c35385cb02ca01445ac81e11c5e2c1c03782551ab12d660d0864f0d4e172c704816516b201bc719c05104aa2c546acc0c501392cd6182827c834337dc0d08d5903ca02d405380510aea15cc59b8d09071e2cd418c8417068538be7048b5903c22ca26acce091ab201bc6fb816504aa357c0f78b14834338246fb8ddb02ca01c40d084df161a09745ac81e11abe2ca20d0c2b71c5e0682718cb3b03c22e420d0c0b5016602b42b981dd0a46068459d4e2f80e238246fb8165016a02cc2b9852316462d9412a8d5e9c57126c1ee4e1f816a02cc6ea4dcf8166029c2b98d2b039e362456b4d779bee017c6bb8dcf018a36545884dcf9c3e05ec0b2805104b216dc31e811b156a2c840aa8a9b00d6350430386751b9d350605980a70ae634ac0e78d89161916de02885b70cea181c0e78011000a35026bbce1f02f6059405980a700a215cc12c8e2f1c562c8408d85b70cea181c69581cf1b122d8a2dbc0510b6e178c6bb4e2f84b2387c0b280b300a2031405e8a9b02aa385455a8b0d0232037c6958d43021538ae12c8e1f02ca02d405980510ae638ac34a85cd0c0a073c006809d0a4638b61de8d209c57387c7158e211c5935ae6b581d49c5b02d405985730b1638a2715c5f71c3e152c29f81cb058e02d405985731c4e162c6e08e298a3e2c8a713c5751c4b0bc447b4e239636342458c4e218bee17840b2805102360444236818a9b8305946e04e1f857237de0598df69c3b147c5774e1b876a027270cc2b915b5)) (q (ReplayFast.packedGroup 6 0x2cf43098ad695530f4431ec5731c25184e0728455857236ea00fc01f08aa392412b8aa88b33135c18042578b3201b40b882dd04ad166605e80c90c25095e5d982570ae615d46848ba10776014404e85c70d6e16ec72d8b7b0b3239745d683930c7a2aaa72ec5730a4a143c4cb4e5b8ae615d46848bb317420eec12b8051013a172c353860303d62ecc12b8ba100a22d440cc84d703ae396615c8aec9553007c22a8bb30ae615d47248d0917420eec03c806d16c606945a8825b09ae2aa40b88e58955311545b18e49018e2aa412f8b7a9cb315cc2ba8d090b322e8272bc4d71321385612f8e148c7b08ac31e4e559ca613fc1ec4e5380a20d1c23683d69ba701e42ba85731ba539461928e4f81a60e9a6e9c3bf01b6374c1c74b9184022e426fbc0511bee2e6a554c07902fa15cc05d80c7017a03240ef8225004602e41df8b751c2a2aa2725c4d70b312e662c58baa8a1b01442b98077034a08945a581a304b6143200fc06d00a215d42b9801f08aa392403c8d090796391c1c78ba116c60c945cc80371c962eb41c98aab017a3934124826304d22dec5a8822b0332083c032860f8b66183a726c3cb1ba9392e036805101920eb46ea824902e2389a724c45508ae2ea2722c3ab00a20c841a24dbd80a20d120d0c0510ae606941128b51034609640d08b388287031c05e8aa4828315cc03b8225004615ec2bc857300ee088411280b90346392200fc1410286007c6de4e119c2201f26e9c0250171170e1e28dd4803f11642ba857305ba170c011801f004a02bc05882251ba536f6036857305ba2d8c03b81a504ce391c1128b51175206440d18259167200d46de8bad1c5f0f1428f4dbd80a215cc06483ab013a172429186b9079e165c6de8ba08b87116416e85c31c5e099c7238e449c9303541234e4780ee15cc1338225005a15d41e5838e9c8b15cc5ce83cf0a45170e16e8141077201b402885730b860f541e28e1d161a077c06280311b3e092428f4e1d878a35362b982670a3d170e1dc845900da05f42ba85790ae6170c03c83cb071e00b418c8325074e01ec70e8d4d03be099c1124d4d80da03246a64e1d8ae6092412780b9044a034c5aa45c380a215cc58d8b5d018a01dc0d28267044a2d2c0d182590a1b2cdc0d0c09d006a170a0bec573016602d40d0850d017a03240be8a9916020e4c28f8e1c9c872ecc20b8aee962f2d8c550c58b16c9184e55583931759077e5b18aa116be11641c98b5c82fb143406280bd1536032458e8393163605f418e839b162d05f628680c5017a2a6c0648b1d07262c6c0be8e09161a387c59184df018e2c4404981a11aca0b7456780e50c26077c583461380a200d40ca86130429390657780e51c7f0b740a54e3d9b66383271dc37b1ba10bce2c582f28ba3174404e4e3995da11645734e3795de0edc5734e359c1237547184e339c1237547004e319ba20edc5b246c58aea15cc3624e2f9ba211645b14d259aca38bc0a580e51a4938be70b82dd1c53162c5b14e27813a170e2e386b70b85388e08c80629c430464086450d82fa07ac2864e1d82fa38240d08e0f9bb6375c5824e0d89be0dfa700c2551c6937de01b80649ba70e3c5ae4cf9893633e26e7c6b70cbe0f626e0c5b30cc536ce12a82dd002600540a5837904291436286817d03de2da2286ce1f0a19166602885988a1b14345918051034205f42868e09049e35940b28ddb161a137c6bb809d0b961a9c3278d77016a029c02885750ae6143c58d8d09071e2c6418c83449ae334245d44af788ae25ea4dec4171b751436182817d016a15cc059851f0aee15ec18989bd15ee382412781a11aca059402885750af214345828b651c2e35c44aa895d048634a46918377175e0e4c5d5450d834205f47048d6502ca01442868d2895ef09cc05a85730166147c0be8e0903422bdc4ae8db31c2d2bde05a85730166147c0be8e090a022d941148e30937b15dc2bd817d0ae60c4c70481a10aea370418289bd12be27641068af702860bec3258ad69b8305f470480b50ae602cc28f824f0aee15ec18981a102ca01441828d650ae609ec4af89d90a26385a6b3cd6717460ecc5d54d7b80f6057a6bcc5c7013935c618282dd109d34b60cc830095bf02cc0538573032206646e04a9f85ba25d2488c25d04b22d4a31bcd7b1751170e2d780648a07137c4bd43019a5a0742105c013028d05f60be8acf04162b7c182820115b5082e0be8ad50a060684565806d04b22b3c062854b0a7e0b1c0b280b5016601442ba8573041607442e1852315b62bbc26b8ae31a122b9c1db809d0b8e172435b86b90b7618341808ad705ba137c10a45c38a060684565806d02ca15ec2bb826d062637d470f8aef0a22374a281c0b3014e15cc0c88199044a2b5a105c05102fa06845658ad5159e0314105806d04b2152c29f82c702ca02d4059857b0aee15cc30385ff0cea1adc2e786190b863864189827d1bea140c70e45c382fa2b3c06281a1159601b456a825902ca014430386750b9e027430186a70c1e170c05a80b30ae60c0456b819905ba08542898e1c86030684565806d159e031405980a70ae6088470a82270c7a2a5a105c06d04b2059405a80b3014e15d42b98dcf0c0e180c33a86a70b9e18dc04e830105ba2b5c112802d071e2b9c1db8e1c82fb059405980510a9614fc1058d711af2) (q (ReplayFast.packedGroup 6 0x2c4458c82dd153601cc3ab8b271726369c58d8b0b0c7a0b1c5678b23172f0ae426f88fe964f0f0c1e68b9e8eaf019c06280bd01922a6c03980c716222c6416e80bb02fa1d5c5c98b2707262c725c9c05b04c202e23abc01f07921d5a593c5730c7a2c6c5918b0b09be395a2f5cba5175e137c2f54b19961a385454d475780ce032400f83c308ae2e922f5c5731cae2d32033c0670bd601e42ba8573003e0f241c783251a122e4c18c803700a201942d886b90c8a119c19b47539af6369a2f5c5eb003e019c1e48b1904aa15cc1dd83ad0ea6148c03c85750ae60f241c7832506321d5c1c9857b027e057a3abc06d00a22d345cb8199006e01942d786b70b26005c0728ae88ea705f4036813f0af633f40af45eb8aea007c0be8067079212342498491081a01e42b9838f064a0c646848b1904aa05c40368051013a171c2e586b70d4e16ec32f864f0bbe39845c980370bd62d3c3088b6f07ae369c11580808c2301e42ba8573071e0c94012857904c2374c72780b88bd7019c03c85750ae6007c1e4838f1a1205f418c8491081a2c6412a806d02e2014404e85cb0d4e193c73082138c262b8a033cb1905ba05c400f806d02fa01442ba8b2707521244206806704262e7420e8ae7174e039408f810d07d3177c35385eb0289084e00f8b19164e019c2ba817d07521234249849105ba09540b8806d00be15cc1db83ab06ee1d4c3ab8dc51c9a359c7238baf083a176c2f083e90d6e1a545918a8f132e02e42f8861104c2063c109827316f937162b983a90a9614fc6e2863d15de2d4c15c82c711fd37162bd854b0a7e15dc2b982c71bc237b22e1c30512b9019e2ba817d07521234249817100a20cf41d983ad1ace2e9425385c316362e9c131812716e20c140338dc5031d2c9e58c825502e2007c036817d00a215d404e85cb0d4e177c5938457173a0f34573849101ca103420e810d023e2e9a726c5730a45391e2ba817d1a5a1244206805117462bbc20e80e5021a047c5d84e1384c23752309c17100da184a696c3cd07a22e8a593cb1904aa01b40b88051013a172c353864f0b921ae416e801f02fa15d45938491081a0d0c2f4806d00260512593cb1904aa01b40b88051013a2c9c22b8d2d0b8e1adc32f801f07862e940f58b711c0714941ec4da980a235d600380649a67124c1ee4d2d964e0cf458c825500da05c4028845716962e6e6d68d2c964f007c2b98b9b164e2eac1e8852297372e6c58c825500da05c4028809d0b921ae430682dd164e2d2c5b881991b52083a5cdc01f0ae62c9c5d583d11c252c9e58c825500da05c4028809d0b961a9c32785c90d7218342f485c70d6e197c00f8db30f2a05f40288575164e2de61e183d1175d1e56028857506861e541eb4b1982e2007c03685750ae62de41ba80791a120f241c7802d064a39347358e47044a088c12f822717361b145b78b93076200dc6d38d7516312e6e1dd83ad173634cc6fb80371c060202735c375027e15ec6e883ad16be0e4c0af4e4d8aea05f41e48491081a01e42b9838f064a0c640168d0900a239340d28e47044a244412f809d0b8e172c35b86a70b5e193c6fb8e611cd62d22730c051068539362ba83c900f215cc1c7831906ea01446e88e5d0c9e1a9c2e5809d049239347004b7982e2007c0be8aab1cc22de41dd8d67076e38c402e8077034a38dc6df82b916360ef45b8825f1ccd2de6730825d02e2007c036817d00a215d404e85c70b961adc353865f0c9e177c5bc8e0916ba39a45ad83cd15ae1244072840d083a043408f8b609cd338240288575064239741e181eb16be2d5429283dd0f2a0d0a72ec17d00a215d45934b799cc20974036817100a202742e586a70bbe007c0be85751cc639a45a78457173a0f3472e8ae6969f05f4028857516920f3456a849101ca103420e810d023e2d3a088c0511c322de456d811f022139ae03b85cb0d4e180c2e386b70c320974028857316de2c6411382230322073c15c8ae29633097413b8305163139a612e806d02e2014404e85cb0d4e180c19e8349169636b40ea82b915cd0d260368051013a172c353864f02fa15d41908349003a02dc593c491081a0d0a00ec0770b921ae42cb85c70d6e17ec2d7806d00a215cc1108225044e0074014819103462c9c01a801700c206d407081150546040c55c4349864201dc028809d0b961a9c327817d0aea15cc26b8349081a124405b822503220c02733c5750aee0f34248848d0172107406d84b69ccb01442cc4e6384ba01b40b88051013a172c353864f02fa15d45ae8b3d1cc62d6c1e68e5d15ad398e0be80510aea0c8426b83491c8a10345af83c30921398600f8aab0a9614fc5b28bab00ee06945a98e6106ee0b1c5778de101ca0ae43258b229cc32d9403b81a516a624440b8806d02fa01442ba809d0b8e172c35b86a70b5e193c5568ba3079a2bbc72ec49101ca0ae46c7c40d1b752ab6190807702fa01442ba8573068601942068031006a12445568b3b016e363a177c5cb0d4e180c5b28077034a2d4c488805105de064c0e782b915dd2aae2b983d11556148e1348522955715d40be83d1092205c45548e491556397420e8d4d167a2d8456b811f1cbf0ae42db4e5d9cb62e745ad83ab1c3a2e7a72dc3b3075a2d7470e8ba49c93093c12c8b40955705f42ba83d1092210340b8806d1a9a) (ReplayFast.packedGroup 6 0x15d46b84a9f964e2a7c6f68e0d8b16140a6f6ca9f175e0f045d14aa796be0f045ad4a9f878a0f3c5cf425783420984704806d00a22a9c6ea8e01013a095c03680510342382413082ef154e3754700809d00b6007c0be8575153e35c616e87490b1602e406d8bae9ad70f441e28bac953f172435c865905de06841308e09003e01b40be8b5f1ba62a3e5758b5c85df05bc54781a104c201b402882ef1c6602742e586a70bbe2a7c7268ba184c2382402d801f02fa15d42b985030922391c3088b6105ba25ec3a484df1cce2e725b0c40d00a22d6c20e8ad716c2039408f810c8a0715d42b98ba116c62ecc68482dd0a062ea2177ca8f034238240368051153e35c4700809d04af172c353864f0b921ae432c85e90342382400f806d02fa01442ba825709221034308834305de004c71f4257803e01b45d98b6304ae35ac5d44d719c26068254fc1a11c1201b40288d711c020274235858b153d36fe0398079074535c60d08261151e37526b5c3211c1925c62ba897508e225c2547c171034238245478e0100da014404e8d6b003e15d42b98e6d0b1635c416e8da992f6143c4bc4d7196c60f345ad4d6b82e22a9a575c32106f52a9e0d08e09151e38040368051013a172435c85e90b8e1adc2d78aa7003e2bac16e8b998296000c0324aeb9c122d8c1e482ef8b961a9c32785c70d6e197c70482ef1cd22d72553ca8f00da014404e85c90d7217a400f8e3b0b160bba547c1a104c2395a49bcd6b013906860d0801f02fa15d42a5853f0ae605c454783a9154e1244246863d09262e643a98d09083a0b1c71b8d5f15d636fc15c8513126d2bae02f8e471762176c5758b230d6e37b23a9c13f0af61d4c6b34b998aea0ea40be848d07760f945d74aa78aea15cc5cc8e2d17660eec1db8d71154d2e661d4863c951f05c40d0806d00a22e646d4863d122202742e586a70c9e177c7258cfd169e2e640d08da902e201b4028817d003e18f4488809d0b8e1adc2f88575091a124c248840d00be152c29f861315d2129c1638acf151e357c0c74e4f824e062a725c57502fa124420680511cc2391a6d4c01f0aea15cc1e18b79164e36cc5a64b99973218f4738817100da01440d08b990c7a244404e801f0aea15cc6d4833d1a12392c72782dd05e625ea727c05d02fa162c5d68b6301b61e52725c17100da014404e85c90d72196430685e9003e0bbc69286c49b53007c2ba8573154e36a46d9c4d71466140451a4da98b921ae42f48171003e01b471d82ee9733068472e891117322a9c1e08d89975a162c5d74b999ce205c40368051013a172c3538603016e02ac00f85750ae62e6426b897905ba0bec2c58b631b12075a5ccc17100da014404e85c90d72196430685e9003e2ecc5d782ef077e2e64692cdb306f5084e326820b8d7219620d0c1a107520eb41d883ab0c7a1b120d0c1a107aa05f42ba857704161244246863d1222393c109479580ee097c05c42138aea05f4248840d0c7a01b40b88051013a172c353864f0a1a084c5a4450d80a23982105c171034201b402883cd07a20f24488809d0b8e172c35b86a70cbe193c1058b4916960c843ca420b80da05c4028809d0b921ae432c85c70d6e16bc1e883cd0792007c1058b9d1b520dea105c06d02e2014404e85c90d7217a400f857504160b740a5897901ca135c577420b80da05c4028809d1c960bba0d0c20b034215d42b983af075618da0d0c1a1041618f44888aa700da05c4028809d0b921ae42f48171003e01b4692850d1c770b740a4450d8ae615d468485c90d7219640b8801f00da0bbc71d825f06f614321bfc051013a171c35b85af00ca001418041a18416014400f837f075201b40b88911013a06845534e6d8b921ae430685e902e201b436282ef1b6639b2738cb511cdf162c5a941a18ae615d468485c90d7219646928e6d0b1605c41d480b70156007c03681a09cdb172435c86590752007c036837b0d8906860d08ba91c1a2d8a692c5c70d6e16bc6d44aa79742162c5d1437f82e20ea405b80ab00da15cc1e583cf173a2d2412c809d0b8e172435b86b90b7617a4306865906f6001c6d98b5b1c2a088455382270101082e692863d12220eb4036805102e202741d6863d0b961a9c32785c90d7219642f485c70d6e197c0b885750ae62a7c1058079071e0c641ec85071b79082e1d6833d003e01b41058dbd1b5a135c1bf8b51161613fc7154a9f87aa15dc25a801f0aea2ecc59182ef09362a7a105c01f00da082a730c33d06860d1c18c83211ac636b45d54d25875a01b402881711cba244404e8e6100da05c4028809d0b921ae42f480b70156007c09f85731a4a390c0d08225082e06447328ad49cc3172c353864f0b921ae42f48171075a007c036805104160d0a72ec0b71caf15cc28d4e4f883a12da6f6c5f1031d378604e8d6d021937167338d7b80e60e8a6bac09d0b8e172c35b86a70b5e193c6ba834282df04fc0b74cfd87760cf42ba817d092210340288cfd06320c846b18dad068d358e2ba85731a6701e41c74cfd8776397254dc65f07ad264e2e586a70c9e171c35b865f00a215d41908e450686135c2068b41090e149469947579b2e264a1a4c75700da01441a48b710a4a349a3abc25104b62d02033c05100be2d5459e84d71ac5007e00f817d0a9614fc2b980670176031406380bd0192)))) (q (q (ReplayFast.packedGroup 6 0x2c8c3abc30512a91d4e00e875304d215cc1d4851e8bdf01b402882b71a56181c33a85ef02911d4e0b7801f0af6152c29f857706260b1c0a0cd5f168d019e00e83a902de007c2bd854b0a7e15dc0a08e2d0a06019c29183bb1c6201dc0d283131aee19661638637860a2d1a308c5750ae618da291c17d0af615d42a5853f0aee2d945d98077034a1234253831316462ec41828127168e200c16982be80cf007403385750ae62ebc1dd83b70ea634245d245039afe2df20a0c01d0282140c6e88375076a2aac5b145039cd6396a0a0c3a91a9904465ba8b5504ce050200ec01d02e2148a00ec067003a38245af811106b22d6a088c611003a140c0b8811102de093c00f817d0af615dc32c8d5f06262d1a32cce0900da15d415b8b1715ae12440728d8e8c230074704806716be05c403680510222093c04e85c90d72196400f83bf151d140e033817100da0144088801d049e02742e486b90bd218441348e090ae638bc5af401d82e2044403680510a06244404e85c70b92172c35b86b90d4e18642f4860d0c0600743ab801f00ce24440b8806d0aea15cc16e897b02960044107822b1b4e264c51bcdc316a5264e0b8806d003e01446c38aad1c811d5e00e817100da01442818911013a172c35385df0eae2d4c5a78ba08eaf00740b8806d00a2140c488809d0b8e1adc30c8111003e264c3ab8a37155b15d42b9850f0a0e2e8c4bd4a3780da014404e85c70d6e16bc5564993803a140c00f8b651ba20dd47318e0c8eaf01dc04e85c70d6e18642b9893706020adc0c88d5f0446089c13b401d82e201b40288503122202742e486b90bd20074308c2dd003e0f4e036814884af088c1138d26803b007c03385030c2205c40368051122202742e586a70c9e095c5a98b3d003a33f45d0401d816e0efc00e83211695095e28181711222007c2ba85730eae135c1e982568eaf007c033861100da014404e85c90d7219642e386b70b5e37dc1c88aeb175518462ba8573169a36cc5d7450382e2140c291c255003e01b4028809d0b921ae42f48e3a8a07140c1e286108a0704440338573169a2d7c12c807704ce089411081710322089c5cc411180ce05bc5ba801f00da01440b8850316fa097404e85c90b961ae435385e90c1a19642ef852316de0d240888e091c7a2d52088c3c116fa05c40888b408a4705bc0b8806d00a2140c5be825d013a172c353864f00ce148c704899316a9148e5be8b75153e0f0c67e450382de019c5ba8573078a148c0b7817100da0144724809d0b921ae42f4816f02e2019c5ba801f00da38743ab40678a06019a3a4c2dd057223da281c3ab075a0ec43628573075214621a4c5750ae635f2033c51b00ce007c036817d00a215d41a48749164e38247008171013a172c35385df146e14942c5897d0a060b745b08490946f146c5938e091c0201b4028801f00ce05c404e85c90d72196430685e9146d2c9e0b8851b122201b4028809d0b8e1adc30c8349003e15d4593852512fa2e8e178827c964f146c488806d00a202742e386b70b5e019c556c6c500ca01b4028809d0b921ae432c801f000e0dea3a4c3490a361d247048e0102e201b4028809d0b921ae432c860d0bd2382428d8067003e2c9c1e68aac964f15d45d18b5b0a4a0b744be474982e2146c1a48911003e019c28d8749079a02dc0558573164e08941108191044e2e647384ba18b162d425ccc06d00a202742e586a70c06007c69481cf056e357a593c06d00a202742e486b90cb218342f4851b00ce007c556c5030b1628de3628d2516c91d265568ba2869305bc28d8067003e01b40288b6f16fa0d240b8825d00ee069404e8b410b961a9c2ef8749022328dc0be85750922103420e81108e9305bc1e68a368a373974308450d816e146a1e9c5011465019e0b887490a1a3824700806d00a202742e486b90bd2171c35b865f0b5e007c0b7834900ce05f41e9857516ca14941ee858b092612345b1450d82de1d24033801f00da0144488850d02e20272286c17d0aea172c353864f0a1a10342488a9f1c862ab62928256953f2df451bc58b16f5264e036805102de095404e85c90d7217a4104801f0eaf382c0a580e515b51d2603386118ae61462177c2671cad019e0b8801f02de019c7048e5d1c0201b4028809d0b8e17242e586b70d721a9c2d785e90c9e0bbc1e9c2dd003e01b40288b98869315d42b98e0b1b522df2177c5750ae62d545b28525146e162c2878b631c8a0f245ae41a183422dea033c17100cd095e2ba8573146e143c51a406782de39744888067041201b4028809d067a0bbc12b8b5116a60f2416e89931b5a1d5a177c209122239bc12bc06d00a202742e486b90bd2171c35b85af003e04fc1bf806509ae000c70b814a80cf15e42bd816f0ae602dc055813f07aa39740338221044a068c1238227067a01b4028809d0b8e172c35b86a70b5e197c327825705de0f4c1a48aad17550bbe1ca83d90a4a37da033c33d00ce2d9212bcb411aa22df40c98e648343105c56d416f82fa068402d8e0904c205bc1d4825705de38d46ea8e2d003e05f42ba850305ba1d4c3a48e6685df095c1d48261067a0ecc1778dd30c7a359a177c6111749095e1d483ad07620eac72686c482df05bc12b82ef03420984704805b003e01b40be8051153e3754719809d0b961a9c2ef8ba11542) (q (ReplayFast.packedGroup 6 0x1bc08c84171bc106865b88b5509be2df2088c5ef021e146c4888ac10aea01d40be815301ce0374014853f0ba60cf42a4814302221244562848c8223146c488810f158201d42e9857502fa054c01480dd01ce050c19e8d6700a21e6404e85cb0d4e177c2ed851b021e244456087990aea01d40be815301ba174c19e8d67022206846f48227154d1e662a4853f067a10ac0388bab15ce2ea46d684170f312a9e0288aad1a52349c26b8d9705da24da0d0cb711c322b6c0d080711b75044656080750ba615d40be8153005203740738143067a359c0288111162e2a9c0378b9a828715cc05b822502852b0619e8d67003a2c1457f8af515822b1e0b58af09583135c038801d15f2031c02883010326379457945b795c616dc5604ab196962b9c56185b7857204642db45ef82ea05ac56745d3818a031c588411186420ecc0388e490aea01d40be815301ce0374028809d0b8e17242e586b70d721a9c2d785970bbe180c08885d30bb72b5455c8db91c41174e2ba807502fa054c07380dd00a2066400b803315620ae469541118aea01d40be815301ce2aec56b81111679115601981191ab90bce12a824f16a9019e033805115761d1456b41118232345a087c16f02fa15d42bc85730222043c70482610bde11542ca83d500f20e3c7288b92821f044400e817d0aea15cc179810f00f234241c78afd0056054a087c2f302de24440888ddb02fa01442ba8ac700ea054c2f780dd01ce097c5808491081a2c6459384df16962e745738ac3083a0ae40198119174e043c2ed86b70ba603d4203835317292c9e5ae8ad702ea2bb258cc05115de2d945a98175057234c45504b0184be024c5538aed0c23162c3084aed8aea01d40be815301ce03746ed805100e20edc26f8b3d15762b5c08c82b90216178434a85cd013a03145864aa7812615d403a817d02a6039c06e805116ca2ecc550806f1c5a178434a85cd154e0272563c01d02fa15cc57e859500ba01dc12f8221050e02e2179c1110aea05f41798491091a0cf429f8549158b111c21342f382de044400e817d0aea15cc1798079071e00ac6878ac485e705bc19e89110222376c0be8d6715d617bc12f8b1700de0bcc556c57500ea05f40a980dd01262bbc7218b53057236ec553c0c5164517be2bd85750bdd165600e8e0e822307ac0884455803a376c0be8b01160a374c6eb4111803a04442ca8093016e02ac0b78ddb02fa15d42b9891108aa37b45568153005203740738225154e137c5638d091ba62e7a563c14300ce0f045ce4aad96020f0457e4595816e02ac00e8ddb02fa15d42b983c316f20f245808ba502a6137c014822516bd11560b78111016e05f422a8dd31b111156049816f122202dc0558ddb02fa15d42b9845502a600a406e80e7044a050c0628b171646137c58d4455875202dc055801d1bb615cc5828af515fe375c0388e15044a2a640c880bd1cc904460f584550222024c0b789110b29044605b80b10156376c0be8d2d1cce0f2408884df1739165606483a9016e02ac0be80510aea15cc2ca815300520374073822502860dd46848dd116922b8c560806f057204646b441438752376c028814300de02742e586a70bbe2a8426f8b4b15ce14545614aa180a22bbc564851516a5050e1d480b70156014402f8143167a2b5c03882b9013a35b46e5459581920ea405b80ab003a376c02885750ae62bf45828d091bae2bfc11b8e15044201c45798a99044e027401a8d9b010111560b7859503d6007e05b8573015615d40be81530052089407380dd1bb611541e4801f146f05d45778ae71427137c56b401f9c0203241d48ddb00a2007c555806f013a172c35385df146e014426b8aef1592145615c8dc8803f03241d480b70156014400f8bab1696050c57385151585115629f833d016e15cc055857502fa054c01482251c02039c06e80c90752376c0288549012610ac5508455162e01bc04e85c70d6e197c1ec83d70936284c27f8b22942715d42388a129543024c700805117662d8c5a88aed158e145603781990572046428a44559c0203246ed805115422aac037809d0b8e172c35b86a70cbe193c1eb8e5508da2bbc22a8b5295572d9426b8b3c954338040648051154201bc5554595803a376c58285951c122ab22cac01d160a097406483a91bb62bd426b8595155b375c1e48aac8b2b00740288e150b2a2a62575c01d158b2c14556c58b16052aae04e85c70b961adc353865f0c9e394a547c5791b7d26f620b8e209327095412c8b3c8bdf01d40a9802101ce17bc05c4979813a373c2e34753882e388456247458066388a350c2b9137917be06981628b47353c2d74269878a18f20b7c2631cad044600e817d0aea15cc57e811116b5050e00e817d0aea15cc57f8b5d022336040a9409382ea05e4576401f80a201c42d18e44803b007406380c5003e2c42048c6a10c8218fc183401f803e024c16e80910aea15cc4bd89790a1e2e42049c01d018e360c00e80bd018a2c62048c16f078a18f400e80c702fa02ec0a180730aea007c064811105ba1d1405c82691682024470c88f6812305f40b783c50c7a007406480c702220b7400f85750176050c0398745017209a45a08091012617ba0b7c01d00cf03240638b7504022e2200ec01d02de007c2bd85750aee15cc03387530a060b744bd85130626) (ReplayFast.packedGroup 6 0x15dc2bd831307aa152c29f8b55161a077c32c41ff803a15d453b8a7b14d6122c16e875682cb07fc59e82dd01262d042bd85750aee0c4c585830512aa11640b28b50877f0eac6db438f88b2095e102857b0a9614fc2bb82bf061e05020ffc0931c9215ec2ba8577062605240b2c3d1091a124422384b6829301540b8806d021e0b740b285c90d7217a40a4814501ca38e20b2c16516ea2c745d680cb1c3505961d5809d019e3612087c577096a15d45aa8b0d16c62d7c1828459093626e2049c5730126029c0598165021e2bfc57a807100aa096470f8e0f160a08dc70a8221076e2bcc54c82270076384405f8af0821f043c00e8a8703fe2e12087c2571222043c11b8e15040601b400e8a73152a29ac5378a5d00aa0edc01d80bf1b3d043e2a5853f058e095c087414388b2162c0a142579c3e024a0bec44d096d04462bb84b5003a15d42458a91151629ac24d8974821f080c00e8a7705ba05f2049cde3012615cc03b825f044a008c70a810f0222036c1e080b8821f024c2b9807704be089401182371c2a0884113825700da05c41018d671b16043c18c834981b60f0c05c4319803a2a542c58a9084af024c70a857904d20e8a088c5790745043e00e8a73151629bc52e82590076030c7084093821e024c0b88e0e81272aa4049410f9aca043c707811104ae152c29f82c7132615d42b982dd06322d2c5738bab00aa066407282b911fe162c2878ba903ae0f342488607081a19d42f1811286330b7419e854b0a7e0b1c2ba85730632115c4bd879909be0ae45a9431985ba15d42b9872311ee23fc22c879909be03945d98d2d092210341f4811284af14fc08781111c1e152c16382dd04ae2d2c5738bab1b5a0ae447e42578222043c707854b0a7e0b1c16e820302fb00742b98a7314ca2e5c54a4111821e383c2a5853f058e264c00e857514ee2d7459e8ad716ca015407282b9022238a41e68491081a044c2f086950c0a07d45948193039d04462ba8b5b1556115c49a410f8a9614fc163801d04c609a40878aff14ce016406b817d079e04420becaf515960ae42ba853f0a922aa457e842b1606105c2298926821f09a4131857902fa043c02e83cf1b8a09a413185790632035c12b410f8a9614fc16389931aca2aa431e826905ba152429f842b0752362c2bb84b5071e38e41a480e516962e745d4810f0d410e3e2ba88f712e239645a843498752116471c8b211ad603940668d4a8633152c29f82c7003a15d45398a6509161d220bec26904c6152c29f82c7003a15e453b8b5d167a2b5c02c80d7057205f41e782579af602e20becad70aea14fc2a48aa916b610ac5b1841708b2249a0a1cbb30aee12d45d7857505ba162c4ba849b1645044654780b8821f2e940668b1a8103083c008819902962d2c22c8b5080cf0804188402b8d2a176200fc3d11c9900760878067003e382417980810bde15cc2ba8d0900f20dd400e817d02221b1457e815300560e3c1e48610822315cc2ba807902fa014408881530ba600ac06e80e7071e0ea41df83c9153e050c12b809d00de2b5c2de8b6284af01442e385cb0d6e1a9c32f85df1c062ba43a98bac828701445b28aef08aa2b22088c01d02fa01442ba8af91596359458280c7077602742e586a70c9e04446b183190686103420b8491160502061e58e4c803f17bc0878e490ae615d40338d0900f20dd400e817d003e0d2457e8b49018e054c07385b6803f043c03380810ae615d403c817d0286054c015838f003e0efc1e48d88828739240408375003a01445828af915ea36941dd80c706fe167c00681d082230f2457540818ae60f2c28c40679bb6146c0408e09146e146c0408e090b2a15d403a817d02a6039c08785d31bb63804033805102221b145738ac316ba00cc08c806f163e144c04e41118a36020470485950aea01d40be815301ce043c2e98ddb03423804028805f0af615dc0388799022202741d48d67076a0edc1bb8ac917660464248841d06262c8c09a8305100504466ed8e090f3201442e386b70b5e044426f8745157504462e386b70b5e01443a28ac8810317bc087851b122204442ba807502fa054c07385d31562146c488810f022201d42e9857502fa054c01480dd01ce050c6ed82570412020428183b5076e0ddc1d58523175d02066f480710aea01d40be815301ce03742e98051013a171c2e586b70d4e16bc2ef8aa10a2a020455b8ad51c462ae2040c07100a202742e586a70c06171c35b86190b76089c6ed827909fe0c040ea800503260ae40408ad104762a5a28ac05115b62afc28a8b4084af15d403a817d02a6039c06e8aed1631044600e8b050b2a2be457f8af500e20edc56380c700ee00746ed80510ae602742e586a70c062b2c15c8937039e13fc0c8825680cf146c0878ddb022238242e981a1146e16542ba807502fa054c0738e01067a359c02885db00ce2d745738ac308ab01bc22a40678aea01d40be815301ba38046ed805100e21e6404e85cb0d4e177c0338491081a37ec08640679c020144038809d0b8e1adc2f885af1bb61e642ba807502fa054c07383c300ce137c6ec8b23137b0c140c445db8b2a15d403a817d02a6039c06e833d1ace376c02885db00e202742e586a70bbe1e644de84df1c86388456449bd80a22aec4de8b628f33284c57745db80a22d745738ac31752))) (q (ReplayFast.packedGroup 6 0x14d200bc5a1002d09a62cd801684c3165c00b42578b26005a030c0c500a2018211dc0771a1908de2b984ee83bb016c0ee422580ee089210ec0770439087e03b821e844701dc11142218aea117a107c57309e507fe2ba846083f315d423141ed8aea11720f4c57309e1079e2b984f483c715cc27641a58aaa0aca0d0c555056905962aa82b0803f0dd400f415380b6338a00ec01d150d018670280608297130c0174149846a18a40a1c69f0c2d05066b9860c822301741a7410f862a1604186409d8c721972040c6b70bcd007e04e8b85003e043c04e811300e2152c29f82c11bb615dc2bd830f02820ddc0408e0903c60bcc08882f316d22c540ba805301960c145988d28822301c45678adb034a0c140a44081803e0274087811303fa0202059c06b018208bc01d807c813b007c087809d003a2a1c0f68b4b03f22cdc0c98e4915ce014c15c81cf0bfe1adc30c854b0a7e0b1c5b88ddb0af615dc1898b1b01960c144788277041a089c6f48b5c813b08140d040818aee15ec18981110a9614fc16380711bb639240a0837706f206940ba8153016602045888b0b160e0ae456f8d410c0e19d42e7859d013a03046ac80df02c902060ba8e49022202040aa81e68103052c0a18081060a2a746944081954a2cb45aa822d0101054e0888e49034a01d42ba815301ba039c0f48b0b160e2ad415c8193007e073c0f8c0171bf2181a0f4c57500ea054c07381751c9204440f3c1e701960c1404e8d290b8e089c35b8de90be2062408b862104522aea0f3c11116822afc5968e19032635140c641a5959e2b6c568816b01960c146948227045237a456b41a180e2376c03a801d0af6152c29f857714f62994127805302ea0c4c6ca8a6b03420c146f481a5044e0b1c69483770c6d0526704857300ae1db457181490f310686038801d14f636545328a6b00a605d418281a114c2037c08b81e702f62a441da809d0b8e172c35b86a70be2177c0c7810b021a0adc236814083cf0074532805300e215d40c485f50bee1a9c34a85df0b9a043404e840d07520ed42488a908343007453b8a7b0af615d42bc815501ce29741218d0f045621940bd84531521063606f81170215043e00e810f03ce07a453f416f80ea05ec1a44165807e005a089c01d14fd043e00f8203021d0446029805515a9043e6ed801d14e62a1c535805504b201c40b5816f152a0edc26f8a771bd208dc70a822714de297405f80818076384200fc01d0102007c53381ed15f5007e2bb857b02220c4c0408e090ae6043c5b88b1b16ba0c1416e895d04ae007c0898baa8297032c05f8aa4821f020408885770af60c4c0f88e09003a29ec0ff801f021d0446040801d0296044404081e91c1200742ba8573152a29dc26f82dd15ed044604082610ae604441e8851e829707a45434111810204440f4831882230204704826903d204420a4c3cf1c99044600e8a7705ba0442049c07719d902060408afb003a0814533408182ca024c724817100da15ec2a5853f0aee15cc1898081014e02cc0a48b4b16e22eac58d8055060a032c1638ae71bea0ae447882dd0a2614045ae8dfd04f50526049854b0a7e0b1c2bb857b06260682040c57701260594724817100da15d40408b4b16e22c6c02a8305019605240a58ba9041e0ea4110414b803a2a1c58d817100da38b404e85c70d6e17c40c6849b09322e941b68ba682932dc458d8305175615dc2bd83130ae62d7416e895d022714044af40818aee15ec049831302ca0204089814b02922c5400e8dae8343115c0a041499c9215d42bb83050342083c5a983c302922d320d0c0cb060a05c403685750aee06841db820f0443015403b8573016e08841138d2883430c140b8806d0aea15dc0d0820f891a124422383e5096d068602a80770ae602dc5bc8221044e348a0a5c09302ca0c640a5838f1641052e2bb857b0626152c29f84570cb1044e724817100da15d45a08b110a062df402a858b16f6052c0d08491081a083c56d8e1901ca3514089420f80ee15cc0c88193044608ec59641d180aa07420d0c055162201dc2b980b707860f341128b7516de06440668598829715d455280bf028602dc248840d0781050e03b857b0af215cc6a98220810315dc2bd809306260594724817100da09ac0d08081021e01646d0807301a202e41e183cd1b160bbc16e8143077e172435c85e90c1a083c00884570295083e10782150452137c0fe8b3a85df2d945868b5f060a052629289d4828717ac5cf410f803a15cc54a8a7714d6137c16e85c28103024c0b285770af60c4c08781ff028602041f441439c9205240a18b50834315d42b981a11c162bda0b2c2ef1c3e05921f4c38f16a1043e2bb857b01260c4c59e8081021d0596049816516ba0b7400e8a8716e215ec2ba857706262c6c182825707a21234248844706de12da12bc57512aa15dc5d4847308de254c4ab8447096505960b283c5012639240b8806d0af615d42bb85730626095c59e8b4116160b7418280cb0e7625744aa837708b202745a885c7091a1adc24985f10319095e0b2825701010f063098ada84af15d41e283e50919077e2e6809c810301542bb857b01260c4c724817100da15cc0ff8da103be0b741e0825708b22c8418280cb12ba0ddc04e85c90d7217a4306808104522ce40fc8b8c87830e3c5bd41df80f6) (q (ReplayFast.packedGroup 6 0x1c3a212c44b08490276295809d0ae12a460638460951f34fc03145a18796099c275851c88c31684230441b88620fbc20d47318e622ffa545c731179a1cc408e8bda950f064c12c81ce8b5b15642d64a7f863a0dea246c3c90919146627b84c30712078a286c50d0a3117de25d85fd0a0e17da21bc433086e10e44fd468f8ab612ec347856c94f729ec3bd84350ef129ee21d84310f251946328856c8d47135c3514a778b02058a2d6c5ad0b19152601c8548895b12b42c44a7382ee105c086426584ca15c2537c273060d01860b4806094cb05a45324a6b81d6058a533c039017e01fa1dfc039017e0efa532c0c50236146a185c6b10ae10c26185830894c3064c0e74a5d8eea0bc43ad4a378e9e0bb43974a138a0e13624eac2f50e4d264e2ae856e92f70ae40e7451b8a36018a4b8c65909a5254e3de82730ee90ef615c83bc804b157c00fcdb10bc900760588059004a358c00f801c833b06740cd826a926f15ac328c26b0d51002e3288d911a02364c005810c926b05a412c8e5e924f344c156491198e2046c64f48f78ab216323dcc38b03c5123622d848c8f4f13ec04783a68f330c841bd47858e021c7c0d887b28ed712ec26546658cca15c23abc1b109a50efe03f83bf01e9168600a80050b411cee02c873a8ea716bc6a783428c3f0d242fe42798c3e09e23a4c0b1015a0174247874909191d4602e8059180e2f542098c028d2f141c34b474987f2109a3a2cbff023a2f3239dc7310e762efc02c811717991cee398805917b51cc6398811b024230aa398cc330232312a2f6c5ed028d1c8e23487828e3b1e4c23487788c070bac30146c59a260aa235fc1090e5d1aee02e805918e62ff408d8ca08587016c14d82c28d731b7c23486d88d6f1cac357c4690e4d118623081d08d4f064c351c25b03a113c61eb84f10cc51a861d5865b86f60cdc323865a8d3f0e0c241469585d6057c0b180e70c5d1a4609f837503fd1a3e35583eb09951a2e2b485528d13163c6824685897a132a166c2cd0c091a062bf83128c4f0e2c1d2441d8c4e10742ecc5d9055119fe2bf8385074519e628085e9897a17a4270467789fe12fc270424385d613ec04782428ceb107434d4673897a13341a4c3490d05162e2c5806482cb0b840b2466f80d204ea32fc07900e613dc32f41e78a42079a332c6ab1a2637ba32fc3e5074519762668659861a18a232bc07300ea0582320c2e51a69029e05580a700f201d4320848f03fd194e3558d131bd5193e10684e28c8b12f4266464180f201d41fc81f88c7f0b940af41a985ca0c420d3c1a70352154a31ec0550326095a31cc25902f2364a31bc1930369185e30b8a0c8c6b134c315c67d0ad9188625e84d08c2f119c51c46158b86138a309c529013b169c3584017813a005a308c05d084917b62f685c100fd144e02085128c1f13dc11b45d5880e018c2ea80f48c1b09842d8460b80a6378213bc04d005d05061258277028237fa303c24b032a08a4108427d8a4a09f2302c29b05d20692301c08f02c517fe1e884288bfb12ec26645f789b60bcc33d45ef897634da2f5c1c102c9171e2e387b88bd3132c2f3c41d0d1d0d261a482a68bc70e2c2cc45e18d56379a2ecc5310995171e6f386ab0c66171c3d385d90ea104f6034813c8bbf0e2c0fc45db8a0213922ecc06d00de0b7c17d82910e620bc438e876b05920ba42c783108baf0e2c0f645d38662132a2e7c2730465173614882de8b97068c10f45c980e201bc2de45c788d21e122e1c6ad0d1d16f625e84e68b6f01543298d911a5e364c00681d08b4736d469945a1868a168c03244838906167e1fc81ec8b3b13ec1d2459b889a12c22ccc3f908f607b22cbc08f02bd165601a8064829713140a5459385d205922c5cd3d03a114d61008c2085ef064c17b8d3d039d074e29a81d28b0f0a6c0b243cd879a04422bdc3af071d0c261848588842b00c41628062828b13dc1074081817a00c4031401185ba0954040860b028a004410a414585ba05c40a2457789460f5a2a5c31b068515260c5853f80fe36ac2f945359b1a0d1a1dfc3bf0b7d148e6e083d68a3f128c0c541d79a86075a134c10d1a0209a228dc5b50566062a28ac0290391144e20380f48a070e3c6a344f5805609a2279c20f098a0722278c5b300c913be2aa82da89db0c6c1a24241807201f211ec2410b0e08f226fc4f70b11122e27c82428653183c032432786520c9c2a9446d855e118e0248102858b16c46d5807e857b0af42a282c487ef36341a2430180aa0c021fac3f507ed118602b859e88bf03241eb445d875e38aa22bc24f166906360b4818c877b05a41de4455875a36f2032c05100c9018e0288062828b01b40a241cf80aa073a108c06f0421051e0368146868b015c1a2407d80d601f21bec07106f90d0e02b8342868f015c1a341d380aa074a0ebc05503ad075602a81d4821b014c086410b80a6042a1bdc07106f501fe035807e810701ac041421580de0852229c6af0d111076357867e87d31aec30a43c18d4e19ba1dfc6a70bad0e3e35b8d7884af1adc12b43798d6e195a1bbc6410c7d0d3e32086348693190431543198cf219da18ac69f0d210c3e34f868a861b1a7c340426b8d7e09aa179c6bf0d090bbe31c8664856b1a5433942b38d2a17da130c6b904c10ac635c864484f71ae42fe426b8d46) (ReplayFast.packedGroup 6 0x1b345d4c40d089d2ade06480cd02591b363d5805d0d9a31fc2068a7a8d9b1eac2068a7b17521b3416b871505a61cac14787ab0aba016468c80eb02691b365d486cd05aa0b2c3b389f185ea1caa366c0590f561b7c21c8bd30b56314c06289f10aba1b3438a8ce71a322adc3548533006a19a403284190b662eae1dc863897531eac2068a7b18e916ae02d8c5f17521eac2ae840d05a60b5c3958715051e0aec2d586b514f615ba5d4c05b0f56103436f8439089e3192306c60d00c92e9e02e8059082e046c5e14ba5968206b4104823e950f103453d878f085e1eaa0f8c19303e22a1a2fbc5610bed09f6128827c9747045c5d1459d811e1672239c2e908e5189e27b8626848302fc120400b80a6002a1fbc4d707ee1a8a5d1c16902192e8601b806285130a2414080b8973f0b9418945eb85ce17aa5cec4fb19e504e6034844b02710b060398079074907e603a807903f1078616081e1058d2e6e090811717952e662a78541058106ae0ec81aa972f11ac25947db85e21f6a241c1ed03f2120c0bd80b8972b0ae463c446382c6057c0738462960b012c0814821960a20845154b9380ea18bc056802e8c9f12fc3274b9185d2058c0af80fb172108c61068230972301d40174b8d88d222425bdc07916f52e2617a82f11075219e430846910cd1a2e1fc868a970b097c131823696fb097c10e40c3807a030a5bdc325005d043606f810c95ff10ec3f949f193e22f4c0908c5293e3045c08c8be28e931d2430843f187e22bfc4f84915829e0882481c903122927264e489aa96f303ec017429f853a0a7c0174b7580b60af25b8c58d0ac2265450bc2f113ad24564b082fb122920862388a1690032004410482588d61b0a40ec08f074511ce07f81a088df11bc412847310392dbe4a882fb1209240e17a82f112052da60a781f896cb05ec0af46958e9611c43a146538ca6379a042c0b9010a1a524dbc481085523ae46c846911d51b0e36188f68d1313e42b98688904326dc4d5480196ca10c45b2843f1001019e03383128cdf0b4c3374815902a10c421f882096cb267421c87fe936f26dc219880a8b47168c1d140278ab2100c315401b804e006a3e3cb65086210fc3e34b6590e610e43e2481593ca10e440a497192e20a9a5b1c20906ea139a5b0c4bd09c12d7e1f2837296bb042463a4b5b84e62d5628086131a212d4e198868e8037006c081865695870fac56145a38792168a25ac46b09690fce1f2817c87e30fc41f989e88c4310d44f0430b861613321a4c3490c41052614781489487290c2348a0286170c341854b4f969e15c249bc55f126d2d462b58b4f8cfa191215ac43f086220720efc1df056a11e2514ca2908ce27e2441c88308ce21da5a6c08b02c52d2e23489fe96930a3c5a3c0f305511456024851489a30cc4268481b88ca11a443a414983620522237c46f08e2206a5a0c4bd09c52cf6045815e967311a459c49ef88d227ba59dc28f0ce706c43394091812214aa46ac46911a92ce623289ea959f0f2424443e187c22b3a586c15d02be011e023810293ef2c344fb4b378a022c5a59ac37506620e82598c2730a51159628085650b192cb62808273162d2ca6358830f09b52c0e09f815c8c2b18542b6414982920a9a499c46708d224ca57ccaf916052c9e2af855b123d26e623484671371233e46788db08ca2332556caad0e1927be23289ee9647016409d48cf91b6233a590c4bf09fe138a58fc55f0aba226258ec55f0aba241a4a9c9530e012c6e2ac8d189633140447b46978ab21a5a58bc6131bcd2c562838526962311cc2c64b0d88d211944f64b0b83622bbe2ac8aef1bcd1d5e0d886350eae14bc1a44b07946211945214b0588e611bc50e4ad18cfa15aa48cc91908ca246a315c62b0d09267e568899e960727c423289fa960327ac23289f295ff0fbc50b4afd81e62ada513c46708d2289a57dc50f0ac2163249bc28f126d2be623484671455236e233846911b51ab63568aec95ef0bcc354465d897619745744af583622bce25d855b19d5159e147856704d52bc621d88e495df1aac68982a70a6233aa32cc6590559272623489c8949b11a45264ae395c61412576c55b0ad92bae0d88ae9851e0a9a50cc43108762862573c4bf0a1e1382263c1ad19d50cb619684c695c70a3c6f84adf9bde0aa414788fa954f0b8c5534adb8ae21aac6898def05520a3c47f4ab7956e15ba56bc2cf05792b5609f85cc95a311944d04acf87ce02e21fdc3fb005d2b2e703856a8ca312fc2ad8650959337bc68a8de6954b2b04361caa50d852b1e6f88570958b1a34561c6990a4d2b062b085070b192aee55d8a0a957f276428389d29577141c5024a478a02143c5234ab98a02143c503426584ca0c1a55bc9270d552ad62338a249563008c0578224955b11a438a46bd8b9a1af46f54aab8a0216b2554c2f1131d2a9e1428246954b1ab46f34aa185a20af21b3c13706ce04ca2edc5c30bb52a7e0348134953b10d44064287850e091a278c0c909e1152605f85489427158450946a1863a1a8213ec0cf04f918e602a863895330314727441b8aba106a53fc0350c6d030e061807e88bb033422e44578196115a274c3ab14fd12360bd848c831b014c0c642cd81fe0b3211dc4e904752a5e3a68a9580da01bc2e6471387a2099c05c4235836208d2387c71308ce))))) (q (q (q (ReplayFast.packedGroup 6 0x21621685370afa14ec6f386a919d202144fe8a01158211ac2118359095d0216216865701de03b429c85850b062c2c04285c710f21e0432184bd140a2bbc0d684b3046e08fc10783cb0851190e6f386ab07d61aa42ac84cb19d60a940d7826b063e190a042cde70d620c3c2ac85390b0612ec562887d010a0cf426c84fd1572282c11b84b3842e12ca042cde70d5233a429c85370b0614ec21189b708d611fc23d86c315f613f45058237042e0212562c6a919d21ac418785370a76284c560833d08d6108a0e8c24d03a12ade6d58a66955b0eb41eb4aa183f629f254cc1af0c3d2a460648ba08e7f12ec39f4a8f885a2a1e0758a9e896728f42be84b3096e12041f14a7b93ea11044094a518fb206c4419482b887610fc415482d887610fc416413985a604e232bc0eb0b0a195a51ec5370a760174213481f887e207a41bc0f3106d2756148820d05bd185625f84ff0c291c561368714926b031c06580cf17c121de2b484268f93140427147a98c0236ac059422181ce03a411045878596161a3d1c95b05f6243a3cec0bd00c91e6e0b580cd0ba11d163a28127023631d23c7c78f024e046c637478f979604745fc434586420ecc1a2477b86ea07b20c6c18d17362ef20a0c1950452050228fc06f049608a469443c7819a147a022c04502050cae51e89fd08762942088c3c7065604422dbc5b7068a003c00a83008577014c02a82ba84f3031c13c80648ecf0eac1ec475b88f21f2421d87c48ce321fc448843d0f9511e6220843f10ed051e23c81471aaa19c23a8c5270cea132a39fc507099619ec17984db057f072c15f471d85c21c72395c2d1021d1c7616485868e2b12f41868315174a133236fc501062609b458b44e1958a1382366c04d16f51abe1268a908bab2704210c4691345107e210841f034d123e0288e2688e30ecc190834288c312640b68a98882b00cc2ea41d7880e0cda0c6c121023630a20c2c2b91985042e0638064815b132438a871d0eb6042c21680b1015a123c26481d7030a1054230811502620b4c3b3818c88c3113c0854415885a132405880ad091e1cbc16782d30aba017402d805908e21da436f86e4831b1e7402d805908e216b420a8c67193a2fd40c68c3c882b017426b87a3195a320461f818d818a06340198a8e830b042c3ad871d03ae132414782f5030a0b645504185821610b43ad84c90e3a11c44c986a919d202c4056848f00ba01640c286e515821baa0c2c9930d520bf423885ad0d660c642d4862d0aba042415d8bd519021e4c1dd8461156e061425241d7899202c4056848f03ae10b426480b1015a123c02e805b08e2334c6628793057a1cba0ebc05b08e21aba085c72b016202b424784c900ba016c3ad85590e7e3444354871d08e21d4466f8ccb190a30bc3668259082a1e4c06f81750232042c0ce81d68e7f29ec3ad472b816202b424784c900b6008400c8103022a1c742388751150e332c6428cb1018a24d2357c78f19891a5626486af0e5610ec34a8a7b0ebe1324357872b087615a44ea472b8d5e2a1c3cd85690e551abe3ad86950d5e1b5e55084c8884b017439484250da51abe26484690dae1abc39385690f511abe3bd86ae8daf1324234873e8d5f1b5c357805b05a60af2357c4c90d5e0bd4556473f85da1cfa556c4c90d2a2a86234875e93e30bd417887248f530bc43a146d789921a542ab80b1015a017402d80590dae1ea44f885690ec6123c36f49f18d2a1b5c010801905b61eae081873a8f53103405880ad091e1eaa36fc5ad04ba061c64e8cad17ca2b2c1dd879315211b5e34a86d705e21b521fbc3bb03260fda34ac75b0dbe29ec34a46cd80b6332c15c8c848d2b02c436f80ad091e1a54264875b0d9a1ea43d5c05d00b6016401080190206113c6658c85180e337c62081190f261b92366c4690d9a1c9a3d4c05b15411e960d885fc8f47017402c8c0309ae302234ac6950ef711c426446958dbe1d6c55687a30e5213242ab8a7b0ade1aac6898b7505a21dec34a8def01e61de23d1c2fb0d291e7627e85ac8f27135c2d6478f857231da3bdc4710db51d9e23887288eb713243a5c4690f1d1cae39b82fb0eb51c56234870c8dbf13242b486af0b561b3617d873e8b5711a4264c05d0f5613243c987a50f521b3438a85ab0ad21cac14785071bce1b0c355846b1a26109436f8b470ef51b363a585450e9615443d587a90f4a156c2b686a919d213243c9805d0d991d2e3a587670f561e942ad856d0d560fac68387a3035a17f23a5c4c90f2614244f845ab8f561ea43d2855b0ada1aa467484c90f2601743bd85ab0d9b10ac2358ac08b5713243c983f90b5514262b485088b57119c3ce450985960b0a264c7a509921cac3d5855d0ada1aa43d184bb0a121c543bd83ef0e960a44135450980b60b2c15e44c989921eac2ae81090dbe142416b856d0e2a1aac1478d130f460aa434784090ef514262d587ab0aba016c02c820704da1eac02e805b00b215b435586b107d6169c3d487a30bfa14a4347852b0a12010c2788bef09ae2ff22d5c7ab0aba06b42b686ab07d617f43d144c98d9a10b42d587ab0aba15ac35586b10d520fac2d38669175a1dec1f7841b08320ee426487a90f4a1e8c26b85fd0a4e24de01a84f0899310b43d58059179a0b4c16b81fb06ca1cac38a8bc7179e1e8c2648936975b) (q (ReplayFast.packedGroup 6 0x1e7627c84c5043208da3ccca4714951c4e03b87128b8734742e18b2088671e6421987ef08621f82219c433087e24c23ccc7df122e10e4492461d8066031409080628303336465a8cd719a2060466142138c3a084c2384605859618120d5c219098a06aa09dc44b02751b161838acb0c7614be29786c48d4f06ec0e1802e8d470bc444943bf81be0efa12ac25904aa32da13ec16704f91a2e12c897a868f0ee41a3461d87661e62131c3ad0a95036e06d826289db00c43ce445591ee2dc21ddc5750d150c0622d881c84fb02fc0c5425b896e15fc1d0418184b60604611425b83261a8c6ab85af00761e1c5ff87a9040633320c0c1930d46182432a84d709da333c0c0839519a906060c986a30c12135c3538dcd0c3a0bbc12d83bb0642115466680cf04fa0f6c180818119451a9e0c986a30c12195426b806b00e2308c66a839319ae13b41ca8cce88ab135c35386090caa11541018bfe936f116c67f48e784e2142c29448d584da0f5429548a19142235447348c587ca0e82309c6130ad922ce0758b02914322cc17882fb118a22844d5c2cf0ea126762318246820f041c0828d4892e310e45ae469d84e6141c34e8ac0922b245452b850f14b12456280850714a924466528c7902363002241c483071a02e4242c4851229242e2808ac30d09083e10781e311fb099c29047458a0e1d12155c2910555196632c85fc90f3325462f811b17dd1b0e2838b168d5b0a5c352449788d221fc43c85070d5a125c36146ad962a1ab434d41cd83620fac68981cd099923e63f8854d0bbd213e4b78469130d20de5078469149d20be0b4818a80c3046c0304499852225c2222c501168103b61dc8499081e0d0c07684448247048c1e38d3b0a25105607084148ea71e1c1d6875287f7083459040e981d20fea3dcc20f072a0912111c4f70f7100b6016821d0446099c28c45ed807a02fc2f6447385ae11ca21ec0eb0c050b9e17381c10b0d10de21b843d087e11044ef482b905629ea21ec437087a2872411c3e5074d10f621b843d13d10ad615a882f103210bc411481d82f62b3a407c17b0c5d1cc65458730856b207415a880e903b10ec54e47518b1e06a23a2c4bb0ea1047e3a2811e902713fc293480d86620dd42ce480381f2180a3f8c38b02891d2627d881c8d2b1a543a446438c860bd43edc2fb0fe1098e131828c8af703342bd43cb8a1a14841e5820e8f8b10d421d899c8f03198c1eb458b806e1e1a276c3ad09d9063e0b58305031d122606d878087870f0c253848886ff162c1bf478b82da1e2a2bbc3ad0aed1e061318dc68e7f031409380628017002c1a142f78e7e302c17b811b18190bde3c08c110572096460680c5077a0bdc60781f718251e960d382248e7f1cfc5da4347882e0d1a3d1c0c9091d1e361d5831d06f91e2e1d78cf88f1305ac127838e864f01bc12a8d9284ef0c9c13b4787819201922c5c001001a162a3c0c1ef18291cfe1028c1487b7033c1d8852507b51b9e21f844113e51b8e55489d08d0f268c17889688cf719ec486868385f6256233dc2f50cf30bc447d46718f460bd417888fc8cdb2e2441e82fb109d047e6518bdb023e312a335c90b05f6255a32bc91117f5182e305800b0027004c1a146438fb61f722e3c89d108a06c449d456785e20bd447c44b38dce10fc3c344798dc610fc3bf422f819e0502116c52103d108ae117822b176e08a45dd422b845608b45f441e7815602a403c807703cd08be5dc8be7045e2fda221c245048e2ac43ca442395a21a12202c3a707460cc41ba867887830e0c23e81ec850313ec140828907c60e0c1d1434d88d2119c402847b10050c8e2aa88ef106e283a179c5550e4e1b4c079870485270d3421342578192031c5b9419b8326066c15341cd8a620a9a076cd4f0cd50216202842d0aaa021446588d911a2235c07688d2810b095c54785850b060214408881910262c2c57981cd0f8902160428123024a11045898a0304ae02142498a8f0b0a160c10281fb14da06c46f9867084af02142498a8f0b0609b412b81230882280c5078a0909760a4c338828513560c1c048863b07aa0fac265808f1a3d0a4e0d885fd07d61a6424e852a84af2a3c04288111032205c409826d16162bb43e286b10d6a0a142d383770ffe14ac2518306810b10b412b8a8f010a203c4fd89f3024627d4149826d15da1aac35a83eb06ee0c1c4d082850f4a1d6a149c42d04ae021454789fb101e27cc585847901d616142c1808f048605841238209027e06b435e896684af28f43bc41cd835a37ca042ca8f085a021440688111032205c40980ed89762b146f34085824602144f18a8f13d2278458587c715da1ad41bb80ed04da0a14183880081db27844f48af3035a2a3c58587c70b0a160c6f940858b0a15f404281cd01da27f448f8b0b05ea21e44d28285062503b66f386a919d210b42be80ed14022e5c56040ed9bce03bc076842d09762b143c4878b0c85073607780ed0f22280c5078443141224943c6866b0526095c0d781cd0bed0a4e25d85610a0e108c265867b05e6159c19184d8810b03bc07685370a7a02143c88a03141e110c504878d0a0e19b41e0856109760a4c13084230e7e132c167867b0d0626ac67482f306ee09d456084d91756136a211c4bb0ac20c6c18f8a130d0e0fac35282a50bf90a4e50182931531) (ReplayFast.packedGroup 6 0x61c04a85d30002046415e802101ee04a42368365186904a62e98365191d03de264809514ba00d40dc868f0e45027e2e9805d06ca329a04ac4750992061c212800d00020af402e8059004202545ef8cab0232162c61b85af1aae11b464881930d1502562e9842d08ea297402c85710d6616a43558d130992061c212800d00020c6c04a8be1025e037c0208ba904c619342348d39009e1b2c07b819b04c1025621285d3089e00dc18d85d3085a11d452e80590ae21ad41bb86b3063213240c3800d0002013c2068753094a05dc1dc84690a960c1c365865504b224d42e8400d8ba6109423a805d00b6016400684c9030e32645ec80951936027c64b803706362ea43a9409f86ca174a04ac36b0ba500362e9836b0002003408d805b00b211d415e8201060a2fb203ec2710f5900362e98001001a124c21282bd00b6008403e8119193630c42368937191501f602d805917b1003602e805b00b2003403e83ad17e2046c64c407d80b601645f9811b1935003602e805b094e003408d8c9907723272006c05d00b601645fa83b917e100062e9847500ba016c0008c61012a061c264800d07720eb463384a718c5003602d805900022f2415e8475012a060c21280210ba6061c2648121184e11b462a803500ca16e417785b104f6006408182a302fe2974216807d0ab615bc35885a707ca318c1ee88e70402123c62e800d04e606d204ac05b0002311a03ec05b0002311c02d805900022f2423a8425057a008400c8121184e040c1658a36800311d452e85d3085a000404f807d030e132422387970f06264c2ae83ef0d5219a420d83b9083101f604f8095013601f400084750ba610b409686b30b5204a401980650b5e355c0ea82ed0e9d04b652e85d3085a10940108019132614143cb872f0a121e0c081871b01e6309204fc07d000229742e9842d057a017404f812d0992313c3578c4903e631140c98253132633dc0e942539c0e11d2096c00100fa027c23a8a5d0ba610b422387970f06264c2ae86a90cd2106c3578aca813f11d40c1817f04b20dfa03ec00108ea29742e9842d00ba01645e8809f030e132422387970f06264c2ae83ef0d5219a420c83b900f9027e02c8bc480fb016402e8bd1000211d40c1817f04b216da000c0b1015e017402c800117a2135c2908bd68003174c23a812d030e05fc0c182bd14ba109402e80210242000404f803500fa30b42368c5880fb10b403e409f8ba6297421680650b6216e413d82ef013e01f421282bd00ba008400c8c2d08da040c62c82a30c6d027e2e984c914ba10b423a855b0ade1ac42d3805d07ca01f463e83b116620f7a03ec3b90f2500062e98a5d085a11d42ad856f0d62169c212805d00420064000809f00ca16c42dc8dab04f60bbc137807d04a60bdc60c810309ae0a8c53f836b16620f7460d425380d60964247407d94ba174c21684750ab615bc35885a700ba316460b84d700fa094c59883dc84df0af404f80650b6236ac2128475004211b417b81f300d601f4614826f091d027e21282bd004200d401882f708da305a000c5d314ba10b42ad856f0d56199c1f5809f09aa13c40008035006e133c12c85d3085a013c6ba877d07de102a278c47500ca16bc6ab8259091e003417a81ce84a70dac62d409f884a0af4057809f00ba0084616846d02aa3164621803500da123c126825318da1b5c635412d80ba313c2e98a5d085a156c2b786b30b5204b409480330ba610941b5836518a231341d6831b0ea61034227849309e106360818201060a06322e9c5d308ea0bc43a7469588621b622e9c695084a0af423a805d00b21bbc3d9820109761ef435b870112a6174a35bc2bd03f618ee10086108ba71cd43c780910c760f541f585d306e51a5634a84250dc2156c34a87af057a15b435a837704021cd435b86f88e6b11d402c82730f1e29ba35bc6b705791a564988475057a1a5416582f50e691a565a98694815b0f94056493195da1ac42d386ab07d612ec02e805909960cc41b983d516291a5649880ad8d2a02b2498c05d00b22d7a212c2bd05a610923d6c55b09fe184a31ac6350f5923de21e85e48f4709b430846b783f61846175808f09f6091a212c6110e6e04543d1846b0d6e10923d1c7350e6e2a9439746b78d6e113402c81350e4e03fc38280eb0aba10c468d87248eeb016409980ff01591dc6396868f0e5d1da6347871a8ec71134591413b80b204ea3afc0ff02651b5e11c828c830b061463a42bd88ea016c15e89f08d9310fc21c87788caf016432b461185ea11d223bc4bb165111d636b877108ea1d8c223861088eb1d7c3b887750ab215bc3548ce911ee24c43b886c90ed211d423b80b1015e016c02c85070a4225ec20b8c6917ae0d941b5825918f61e8c641497b80ba016c02c8cc9180a09641b2836b19b633743d1c0370f4524c63af8771016202bc02e89310ed2141c2908ce1082e321a498c75f0ee21dd42ac856f0d5233a447bcac10ed11d7e3ba8771085a18443b184310ebd1846308846b0eea2a943b4460b8662102a007c57d095d002e305800f001510de17d895e856b10dc15a43fd87fe0ff4017482389f6208a449c169078d20762b686ab0d1a184c11484e28283156c27f8aed0c2a2bcc30986b10282169c06785268c2b156c30a442f9436293c511842f141d08460cc82530421))) (q (ReplayFast.packedGroup 6 0x414280b105ca058c1ca8555066202b402d805915ae013c011805d002a03c637786cf0dc21d5c368405d95660ae41794023803215540068001050a008c0e4830300b6016402e40b1801a0804058405d961229c4592803500c1013e02e805b00b2013c5728acd155e2b84531807107660314019812102d6357412c8ad28163003405880f103ee016462b8beb02363232078c0f1001a07dc00240b181e206b402d8059000a195c0588879015e1aea058c059122200340588428800b000468385450aa21c74056805d0dde1b6437086e50daa1b4c07b8109085a109c00241098976347435583eb0d5a10043b540f1801a000414280ad021210b408b86cf0dc21b440d880f0822f006405680210f5503c605686ef0da22b8c0784109803202b40108103001a0004142826d00ba01641b9873107aa1bac36786e10da21b9429581b10cea17f2082c58f096d03c608286d281df07dc0d040af86360fda056c00d040202b40578774815b02b43b140af80020b6409d400d815e0dac00640ad85b20002006c00d015a02ba006c00105aa03bc264874b0992016400082d500b6081c0d680f7001a15ac35583eb08d203c2006c4c900020b54220843b001a1b62078c77d0bfa1e0a057c0af01e2000416a80ee81ef155c16180f6815f016407880af0002016c2d582d5040e1df43c181ad15e503de2af855b0e5d03c6057800101e203dc16787050abe15b43548669022e0b64368870d021216aa08bc05d00b20dcc19887690e2d0426000858f0abe10b4223870d0e220fbc08484b5083103de02d8059040e06b438b8af30e3503c605780f10002016c56b805b00b21c9c07b8207035a1cb4579872e81ef03dc216800105b21b4c07986650e4903de02e805906e60cc43b840f1815e03c42af856d0d56344c147811701ee169430840f7851e000402d80590032008c0e4820705b203dc57586f5087e1b3a08bc05900ba0dcc198855f0ada1aac68983eb051e000402d80190046045c0e4820705b203dc575876b0df503de07b877c822f017402d86110e92090c0d681fb0b4218d46688cc309ae3362078c0af0abe15b4355842d1a260fac1b280f10efa1e0c57585fd0dea06b430840f18abe15b43558d13051e000402d80590032008c3d381c9040e0b6407880f7968e1b82078c55f00020c0c57586ff0df61b3c07984671a361bdc0a08d0b0df902be07b87b3015e06b43088784815f03dc00080af059e1cdc3db865d0e3d02be05880af00b6016410381ad0f7a1ecc3db810501e21cda082c00100b62b5a07bc00100b61ecc07b8ad70e6d03de3db87bd00b2016c00082d5040e06b405880af01e314842838b950bed03be2c782e5062d02560798d1a802b046c08b8a5e801b01643af40058d921a5436d4001884a174c2168a5d00021b942ad856f0d560fac00286db001a1b641f780150da2025435282a50bfa1b8204ac42500021b9425d86e0802b000421282bd08ea0b2c36982ed0da9003621280010db2000421280050db629742e9842d08ea1b942ad856f0d62169c355866707de119c227840b0dba0cc41f287a71a161b3c37486eb000f13fc5984005884a00042e984470d7100062e98005088e03bc00682bd085a297404a86ab1a2600540008117000e04b438840ef8002005408d81170ba6003452e842d084a0af402e80590042006408480ef0f061c9c165810317862e9c3c940ef857a000408480f102ee174c002844701ee10b400a811707de297404a86ab0cce102c0778105001a013c08c8af3066607c2078c2bd08ea00542128059004200640c640ef8002042400a8117057a174c2168a5d000a111c04a86ab0cce03bc07883ef08160cd438b82bd02330b2c39640f18e4e0b2c38640ef8002005408d81170ba610b452e8005088e02543558d13084a0164010801905460ab4081804306ca2f0200ac2bd0ba610b452e8005088e025435985a90d56344c0008015021203c439382cb0e1a0464077812f006a0ab208cc00d08ea0af42e9842d14ba001422380950d6a0ddc0788001002a042439382cb0e1a1aac689819b0d16355c2d78601060e1b2c3c1810500ba0164027810b02fd03c60008015020a042452e855d057a174c2168475000a111c04a86b506ee1acc2d486ab0cce1aa4006805d00b2013c1f78129023203c40ba80f7033a1a2c300817702ff098419f8bde82ef0b2c363417588ea174c2168a5d001a001422380950d521aac33386b30b521ad41bb80150002042409480f308ea0bc438341298aba04a409740158ba610b452e8005088e02543558d130ef2005438880f3025b37bc3a1412987de09640ce840b039e0c1c01b8d570b5e042a07bc79705961afa04ac56f1326156c3cb40058ba60dac0028425089e174a00ac00d00020af4003c2cb05721ca2002c09508ea13240c385d300b200141b28bdc800b103404a84750992061c000805d0232005400285fb04f6353c2d884ed000e32ac6548c1d08e20e546574007881a109415e805d00421e1c0038035013e30dc2368c90813f0eb41a14015800204642e9840d08ea13240c38425001a2974216805d00b2013c01080190546040c3628469186e30e40ba8259126a1b2c1d68d74800b000408c840d012a11d42648187084a003415e8021013e03dc00a800503261d4c61c846d192503de264842508ea) (q (ReplayFast.packedGroup 6 0x41e1f284b081631aac1fe89a713a626cc4e684bb07de1ab44ae407d800e228403e85d31142157c2b586ab1a2616dc4ff8b49106101f600388a100fa24843f580f3050d01f600385710d56344c2bb4017912e2474585883e800f02c40a0819f02560ff42b586b10b4e001c00b807c800f24bc4968007108101f64a18847000e24fa00bc3fd0ad6119c35885a7061e1aac34686a916a212f421185c906660cd41358197081201f400b8b5b1291005e1a080070e6624041068299002e139a03ec56b0d6a0ddc358830f0f7e2134424883b04ea0d0403e829902e6041a095c1cf07fa15ac355868d033e070402782050412250c590893e820f1ad41bb86b30b5209d4083812a816305040cf891f07fa15ac35885a71246001c058883e839f067c2b886ab039e1f8444c891701e614bc68d88f4839f15740cf81cf0f9a1f9c2b886ab0d1a081458587be839f073c1f7855d0282067c10982bd12862d6c42342bd857a20e45ad88a2857b0254585883a842715c4355868d0cce023c2348205113e24ec079860b104508165a884bd0bd6108a0e7c55d033e225c48e85710d561a345a884bd08462c2c0d683310ba220fa0cfc2f502830504483890507de2c742b586b10b4e0c3c48784bf06821944489861509fe1eb4409824b033e136c06781cf0c120bbc23483d682832c742b586b10b4e0c3c355868d040a124c0a089b1136a12fc27f86770f5a204c26c83ab08e2033c67d4141963a15ac3558141134a272c1f784bd0d5a256a0a0c56b0d5612fc109814113460fbc3568958828315ac358830f097e13fc26d80550b4e204c3d680cf0c2a0d045a8814105f2147a109c56b0d5626a41f786ad12bd081658e856b0d620c3c355868d057a12fc1028765135e1d844da8b510846050430a84ff0cee010c0ca86ad09b20fd41094205897e113c58e856b0d62169c18786ab07d614444b8820504ee13fc40984d907aa0cf432683728a2312fc3ff8809100e0fbc288464d86621a142ea45118d5a05021a0c4bf0a220d0426c463b92562c2c42046378bd61a1231ac3310ba118362838b308163185405887ac8aef23dc4504415819a15da083c053020d07c602a81f082e70144306414782e6051a0bbc3f902ed049609284148c43032c3c4457b82da15ea2dbcb0b0b6e21b2300c5710d561a341f584bd0d0a17ee32285eb866206b42e845d392822c2c42545d1809e2d8c2ce45b790960bb442d428795b6228213fc27f086210fc3fa427f8fe610e44b1408989f602241434225838218ec0e085eb053a013c308827f0449008e6f380230d6116ae178890084d712f4315840104d503be07784728b4b0bec4ae456f8ade23cc17889048adf0bd45b7452b8a5620fa267c06901fe133a2a9c5530aaf377447f45538ab210cc2b586ab0d1a2d6c47881f31219152e17a84188a572cb4482452386fe148c513820d053d148e4fb820d0a13259423289668a0b24cc48c422f8abe15ac35885a70d561a345a884bd0a022d543e482fb045d13c62808b3089cb2d641d5852289ab24ec234891c899f0b6409944c985aa1d42244c58f07e5120e241843b08821f7a21ac4350912246a21ac43b086a245a09ec44d027912d644e843b112d129650084311441123e3f382f5100d12262188928890b12144b442a594320a92242c91d05da268a1fec55b07f9120e3f2843f123511d657888d285af1b9c16b44298fb61f720e2c41b038a06f40d244258aa2109a20dc2e90b2606840808120834b0ba400281210349106617d895087fb15742af892c87ef19e448643e388d60f5425843e185f625a21efc89f0fce24740798ade873f28042348a4086ff206c441437b916a0bc44634343841a275434884e4867f163c6774319905a27e4220881685130a24503431788d61dea183c0050c090a4e2258292860b1f144d6843113410bde4f08467142109c6138881f13c10bce4d1846713750b5e414843b10210b0e472846911a50af64e1846913490ae61fc8484854b18844f9429f88ce11a44ba428d851a1f4c21c88ca851b10c421f87d484df09bc471428988ce28d2140c8d708d223a213bc9a908d2271a139c4470cdd09c621c8431102109be23488d084c309b40e9422f845e149a12cc1ad0f45094e07f813785ae04da0efc46703bd090e1758596812b10fc04a41f3841a11120eac28503a7163c5cf40238a02008a0c3c47301fe0b5c0c341b9806a299200bc01706f506d61488672833b23543d3419b836212620c6cb4f1141013e175804e830f07f4099400180021c4a0c1c00107f905fe00086a682ef000424140e9800203a20bac00104ed05be00086cc82970004244413b80020a02097c001051104b60008b7a825300045c8412180020a7a08cc00107c5045e00083e0821300043ca4103800205ba05cc001017100be000802e81ef1a8429340f187aa3392077c1ad0c8902c6104826d048502b60d68aa680bb18a418685fc80b70a143084059835a11ca027c4fb011e0912011c5a70e2a14a2010cb8501a60a3200ec699166100662a980158002052a006c2d9021d0016000810116f1000600681f70162006400080ad0042005408182d500b200141b2811e802b008c00a80b100020b94006801d02c60e7c1844023804602c41988001001a0a14056873b01e1008e00082e5001a0b540774015801a) (ReplayFast.packedGroup 6 0x17da083c3bb065a167c2cc846b0632007c3ad869d105503be14b810680b309fc1788800805b01ec0c2829b052e164c0d6802d020e0aec07782f105e500b603d81850c0a0a6c14b8593037a040415e802d1a221aac35886a90d1a169c6748059139e256443489cb07f6273202cc05905e2262202cc1e10f62294c0c1805883c30bc42838b3110ad00b60c2829b052e164c0de81e10a8615040fc802c83c30a6c0f042bd80f606b416a82bd0ad62d4435583eb0bfa264417889d285ab06f40d685590ad61aac1f584cd0972079c016c02d060d0aee15d82bd8a5a0c2a15dc56b16a21aac1f585fd1466119c502429d8976136a14cc3d1041d041e1748d35020d0a5e1658184851f11a44c04287930a11a44b6428393de28a2135c7f7087e259a11ec5670cd5077634f838b041d061603d81dd00f6240c03d82e90aaa08f433d86710d1e0cc40c28d0a847b15642b686ab0cf619c42b7868f0976119c200823d0d5a0bd44aa4253811e0ce44114245911e11a443e41858ae60f940c2423d9c4a2422119c02d005d047e1a58447023d087619c84f7071223120c0c21d08d21e645238180843b2ae455d4107838a130c016c02d020d07760038902837f028c0528520823f0f9408f419f89ee05140cf81e2834315cc26f41858b22137a08fc339023d06062838a4480f7133c03d4165843a070203dc4c900f5047e0fe8372820f0e240a240b188d2292203dc07b05aa043a03dc1f705aa043c10182d5021e0b54170807b016204441a98359074215fc18840b185aa059403d871d0c820a7420d82b5089e0a0c14281dd0a9e1544058850d020e0cbc1b08180820f0c941b983d5070e047c0c2846f0fde1fb434b87e8816308742a781be80f70b5414182e103420594320828508360404145826d0a8a153c2a8823d069602c42168365065e0e241c080b9057210ac0bd831102be15fc03d81071a2208cc3554107922a2c1c41b85290d32041c30b423d8a8a0dac1ac8424838f08f412384f90f4906fe27b81c0834b106c0df81c7034908ce1f4852304660dfa11bc92508d224f2112c98d05f6250a109c4f9154d07061e58236833f099c10e4197846e07a403c80148283064c3d481d0826f2bdc2b6412d897e143c57d840f09b1041e1f5868d0d0a2cd45b040ef92ee119c4b440e38ab2140440e407d8b7a2d0418e83b70cb50166573831715f5007e0718441087e2682003c007003e155a00bc50104262c62003c00701de005c02c844904a5016633d8059002f005c00f83f6802f001c00f80ef00fa04b400b8467020e226c5858842820f1124083407d81de007c003812d00fa1aac1f586850662113403483e506e6044412d412d8ab2050202cc00707fa12f402c8cea81ff20fc234884481df03bc00f80ff09aa009c25e800708e62c9c26340ff800e007c07784d5097a016418540ef803e03bc07f84d5096a005c0cb8aee81ff03bc00f819e81df007c07784d5096a10d41758aef035a0702077c5710d561a341f584d5097a18dc185407d8ada157431d8b1e803f0bd400f4073911a11a443d401f803e169201fc07700e6091200fc2f5007e007c00380ff00fa112409b407d800e00fc2af856d0d560fac07785d4807f007c003803f0892157c2b68225086d00fe0038115025a157c01f856d0d5209ac2ea403f91720a3c2af856d0d5218b415d86ab1a2622e44d189a10c4a2ba401f807c84eb12f42fd862a845f26e44cf42258d5233a435885a70a021594109c3e30a4d06be67581ad0c560cc42b681af0d5508165808b391569007e17a801e839f22a423488ac835f1a342e8401f800e073c00f821301d603fc2af856d0d56344c10285e5035e23041f784bd025a1a92102c55f1a261a342f288c1117610c4102401f800e073c00f8213889a2a7a00fc55f01d603fc00f88b8839f073c2af83050ad61aac4d089ad13820fbc25e86ad12ad073e2af8305000e084c0e784208427175403ec55f0ad61aac3468d13040a11a403e41df88d222e20e7c56b0d560fac0774007800e073c0ef8ddf0fd5073e00381df039e1f7c2418433085a119c3f1810788f6041a0e7c007087e077c6f386ab0d1a0fac2ac891d097a18ac32281ad0c6a073a0efc2f508520bd4003843f083106be45d8863167626ba071c7ff0876201201fc03f0ada1aac34684bd0b9218ac0d786a501c60c7c27a8512828315b4355868d097a18ac2f58cea825b0a3c0a0412b8f4e04b43a44007800e04ac2ab419d833a18420b9c33101d61762095c00702e604ac2d58b5b0cd9073e2958922825720f4489890f025623c20b9c22502e50706282808f09f61a7c04482b9088505ce0038173039e1a8c2b886b10b4e070417884f1107507063f689010382248a0e7c8950fba2414079866511e107060798664833f15c435583eb09aa005c322819788d2171a0b9c0070ae21aac689860107bd001e17a817313b21dbc3b6855f0ad61aa467486b10b4e001c20689d3134e065c2498abf15822c5458b82fd05fe033c1d781de832f11a44e2417382e60bd4341417385ea12f42a5855f0ad6108c35584010d5a08bc4af4141852e229a095c20d0b85048631a868481631514212834b024101f64d1886115d622e2003c07d0162001c4a383fd0256212c2a9894c82570704308826d129a141c30940b1800e0ff42b582f50161)))) (q (q (ReplayFast.packedGroup 6 0x1ee2ea807b05e22602050c43d0cc901ee2ea846900f61354176896880f711a4521808f09f60284027861104be01ec301896901d6199401688d080f711a43bf8a43040a10b415282b907f221dc1a9807a814311a43bf8a43035a00b446881bb051a0b5c05082a4851b2b1c148896885170244132c4a1093a0992048c09d093e0242144c2f1109d04fe6f786230c620a44175804f04120b7c09f8596850300b4475427f971a21fa11ec86705e209aa0a8c15107fe177a110c27705e20a1a0f6c29f0a11044e12382030402044a081c749020607b210ec9950437285c058c0b11329045e08b8748816302c417d894a816328244d580b083f3158c2808b1083cf156c23b8aec83bf077c45f41e389ba0df20eec451090d072621e892680bb06c402e8dea803b073400e41bd80ae01c41d98d9283730934530418d95de06320d5c00d000d069e1d5845e802735846a784170772004c53941a58f861f445858806800726ac0018203059e043a0d1ca510f95000e1678303056e0ad42278bff18ea000c651419f871a07b2030c2eb1339000e325800300c1065e1f680e907e105fe68886ab0d1a18cc555850108d60d0a0b7c3310c4d052e5268a0c820315d427b82230716153429c8541020207a209cc90b101a138207dc2a101f5022e19d808b0c4d04d604787490962116c0af40fb837606aa074c4f70bae0e2c0c1407d841a01f2046c2b907f20232050c5690272112c07c80fd005e03a41a58426811b0a4c05c4087811a0cec411405989f606ec0b78d7b02fd0086010814b00b20f9401687a70053023c17586030052057a010c14b07ca052c010842d09620164016814b0042069c00680070bc600340d3819f08ce10fc1a682f50fc501660a583e50296008421684b70b0202840068007043a34d4258819700d20164017801509ee060c0438373072a203c0af4087801a001c27b814b004210b425884b7030615642b686a919d215f423585730222107c30784fd0b19016607c8134808b0864027402180b20084016814b09260034003865f010e0b6c04782eb0c06057c2318ca301ce011465a8bff037231d2043c021011e0bac0a5800d000e0284301815f01ce00541f282eb09ee1e9c07d812a80b3008404782eb005a052c006800709ee15cc301815f01ce113416d8045160a1e9c2568b1315ba29f408d86428043003400384f7005a06941c5814b07ca342c19d81a3010e0e8c19882db0ae21aac1f584cb09721fc4010815300b1068e0e481a309e50696016800d0ade19b42338b0b03cd067e006856e810f052c006800707ca0fcc2cd85810cbe0284043819789ee0e2c23e820f0a9a00540a885de810f052c1f985710d560fac2c0800d000e0f942cd8069089a08740cf8481034a18bc0af800d000e13dc0a583e50b360fcc2c080a10cbe113410e80690ae21aac1f5819f034a00bc23f84810d5233a423580870172086c0cb84fd08a9069607c8a9e833f13dc1e683730662132c25c8183070a0e545b2849083070a640f1415d871200ba0a5c00d0ade11a411e414589ee0b042ce838903490036016800c8213023c27b8aa705ca118a077c4f703b900a60738b04801b003404784fb05ca0a14553810f05b2118a006c23305ca00340fc80291bce140435583eb0d0a0cc435885a70d1a2d84293852906ea0f541368681074100a60148280814303f45a64067871613dc043818280b3081c1b4836f074100a65858244801b019c01480a1010e0a2c006827e8053019c2be864109ee15cc11982e500b200a42a68541098a042416c810f020217fc0f4848d02ba2cf407c80ee821308cc0a2854d0716177c5b4815104fe022c00a402980b208cc172802905b2043c0a285ff044500a60a2838b04461fc40cf8001005205ec586405980ce08cc02c82d9021e06f416c86410466051427b838b04461fc411081ff0212052c33f83a102aa0d9a02cc233037a01640a282218716053c0ff41bd8a9a175c0a2c28d03790166033827f04660b94144805902ba2c340148221033e08cc14b4059828a016417d8482828b04fc27b85710d5618cc14d838507420514198820905762c2c2e6868f10b10aee34782c2853713dc107838b052f06f41c5828d96160dfa0dec8db037a1412144c4f7072605140cf81e304360f14290427f94ee18fc0738b050c4e18ba033c2e500cd09ae42a846910a104ee047863f02f6190409d81d284671d4410081d280b3016413541f991422c2c03940fb837603ea0f3c89b05ea22f20e2c539038907864548b0b10a1071611185d709fa20920dec2fb1151069e3e3827116160a320c3c0cd0f1506160b385ec81ef03dc5b04133859e04ca08fc36106ca12ba080c1a716fa043a00cc573003103ee10c87b880f7045c1d3405988822bfa016c2e9005a01ec0c282e7059618142c3810101f606b40de8059023e2774178899a823f047c43889d113ae25844ed85fd041a179c222411f922a0bc442f811f0cea2cc20c1c3e70745047e4ca85fd131d041e24b8890805b00b4173818480b30164077c015046501665cc81e6805b061403d8297005a061c02c829b0b2603bc16b8479023d03be2aa807b030a0a6c01680ef030e0a5c02c8593037a06b4083818315e60a220c1c07b030a00b40c3829b052e164c0d680590ad2060c259882b023f047c0e24183857e) (q (ReplayFast.packedGroup 6 0x2e8c62f4081997a004461d803f198a05b4046810d18bd01fe008861d187501ee0088c3b0726299c60f4075819626f2039c03f00ea317a033ca911b82069a030cc5f01be32540b4812280bf0f940014031806e1cfa00fc03f06aa2fbc0648066802300fc00f805f198200c460f8c9502aa32240b38003092603340c585f905de17cc6aa85f100c2330c12d841507ae32f41d88cc70b4232dc00882dd09ba0f4c2288d0880c300fc00f8cbb00be33040188c1f192a055464481670006124c066818b0bea16cc5488bef0bf20bbc1af8aad1979017e00f8cbb0062307c64a81551912059c0018493007e017c5f78037018a146a02fc031183e0554644815b00060db46618c5f01ca124c5a18b4507260e7465f84ab198a116420883b5028d007e0188c1f073600c460f8c9502aa32240b38003092600fc66080cd031617d42d98369003d00f61ca806107ad00c60398bef192a00c402f8cc0806301ec6448157192a01cc5f7803d1976000c5a18b450062330c1cc84ac806300c405e8b43168a0e6403f84ab0b823314159846080f732540398bef006202f40018493007e14fc13e4073807a0da465d403d807a02fc64a403d8006317c01e8493007e01ca03ac82f192901ce64a853f105d01a604080bd0589019e1ca84e5197d017e066803f0429017618e8336807f325462f803f17de04741b88cc2807f017c43c401f9a422fba00cc05d198600fc5f78c95024e348400f8cc10032307c02e8cc3007e2fbc64a81270946034c65c80bb0b6a0acc0c7401980323252030c3ab197d006601f8bef00620174661873f0b6236ac00c403f81a2307c00f8cc1007e32ec02e8cc3192a128c05d80c30b82171415982ef07ae02641e3811d18bd00fe01f835519790176030835d00b901860308c1f17de02ec276803105890186030835d01a221e403383651975019e64a80d3197203445f7801f198232f41d6805701760294051803700c616bc2dc85b306f20bbc0338525198e147426e816b064e1e3465b84eb197d019e00f8cc11a9e098c2068c9501a632e41d6805701761d9c1ee8cbf09260c04644806d0c4101860308cc5003e330424d8c9480c333140398cbd00c2307c64a806b00ae007c66083af017601a403d801f19820ebc03a8bef01ae32e41258cb700ce198c3308d911b56020c65f8471011b105c62f40838176028c27580b31966172c113808280eb007c66083af01761e0402f85b300e901ee6638c9500ae007c660807b0122117433185170119024600f8cc1075e02ec2858781011b36441a38c5e80f73254035801f19820ebc05d80698af62a6a030c073197a015c662801f1982034c65c8c9500c232fc03881bf198e0944292818680c301a42dc82ef003e33041d7806080d303445f7801f19820e540344073998a007c66083af00ce198c33085b31b5601ca03ac879010101ce00f8cc100e6307c0618cbb09da0d545f7407381a22fbc00f8cc106a601a62c58cba80cf007c660806181760f5a029c05318bd017665e803f81ae32e402b801f19820eb464a80d1183e01ac01f86210b7500fe05981fd1965007e06a80d9183e2fbc00f80d910f1007e04085b11b5603645f780d5183e00c400cc0bb00fd005625e808f080a0f5409c4003805a000c00f8015109e086c02e88ea8007000c2ea82f100f5005600f8b0b039e0bc40ef8003807e029c00f801900e600b40018015039e2c2c03d4015803200fc00f801505860184585839f065605fa00ac01f0ab615b4355868d0c9e007c0338af51141000e03a803f014e13dc1c5815101160054077822301d2060c107800319e207fc1e2867f00d2055409940758032003403a84d480e701cc01f407585f601ea039c4fd0302054403a4019850200645214067969628fa00cc01f109e00640da814a803300fc033803f02a2006403b807300eb088c0458014803305443f888f90a9a153c29c854100ea022c00c4073807e007c113884f052201dc133823b02ee007c0d8821d032e15842f74061948a11a4502403f95f200b4467801f007e06c4102403f805a233c32981ec803f00b40308af9003e00fc102808f09f6233c0568aee80c301cc00f80610afa0b3c0d44061807e029c03080b7016a0e0c08b4061803e00fc27d808f00e615d404682d105920c24030408d814e0b942cb810f029e04ba044c08f0c4e05441c5857509f6088c3ce81e90a9a153c29c8541042e177c0818175038d01ce00f8073001a213c00f800d05f608da039c07309a901ee147896880e700fc521802d0c0603ac012826e807f09ac01f82fb01fd00fe00f82cf003e091413f837f021e09b458b8b3709fa0404039402382c2082456a401f803e0a244e4401f804608f4016807b011e063400f81ad15de2bcc23a85710cfa05ba00fc07b08d200840c684fb05d600fc027861104da097c04882770112007c2b8809d0d560f541f587a70e920cc41c58685134d007e00f808d06090246027861104be09b427d82eb007e11a4132809111ae0224050842f063202362b4808c81430284143418d845e233c1418aef04b20a2a011c023130e0bc44e44023847a063403d822f0aea13ec01688bf15de06b4308826d04ee0bac2c88023162e2e744e284fd0a72088a0c6c23d05e207b42ba807b09f60bac110859100462e7467a81c5130505be269816f0319) (ReplayFast.packedGroup 6 0x1d5203ec633005a01ee54b871880f3019c038806f0bb6379a039c0770d5618cc03940779bce019a039c02d00e501d601686f080e71c2c54a873c80db1d64178877280cf019c3bb82f10eb901a6178870880cf019c00180690f761a2429d879108ce1e7c09d85d680d300b439087b50b921a4c1a78a950eb9019e381800300d601bc3da802d13561c840a4873880c7004c6f7802880a301dc03c80a9015608b2013c07902b9007e17d898a802f00b40294007802e09c4033801f1bce1aac34683eb0ab2001c228862b0c8a09d4031804310e601f44b1401f902a005e0038003002e12244d382f112d5005e2168003000e007c2ae856d0d5233a435885a7061e005c0288a06803f27944f38de70d62007c3544007800e10c4001842d143e379c35886a9094a007e2d38ce9002d001e216800308620f9408280070806019c013881502fa0b342ac8581003e1d5c09a888080cf019c03482f7086227aa034c06704e2000c1f2859b08d6379c03486a919d22c64252406988ce27fa033c0030356019c40a82cd11422c2c034846710f613ec04783e50b46166a034ca15086227b2033c027097a019c034855d035d01a600a89e680cf01a4016806680d306ac21c855d0ada1aac35483eb19d201a402b8b0b059a23340fc805280d321f40fc887480cf232c585887280c7379c3548ce90d62169c18786ab0d1a0fac2ae843108a218ac32280510086281c28080f680bb191445040578c8a00b40d8801280531fe401687fd00262c2c3e08de70d62169c57781ad0ff600a40ce4053804623ba028c561025901060d884bd052208346f586bd069218a40208143062a08d411884e309ce030412e83b702e23672022c19d02e6180a01fc2f113b900f6553859080271f643eb80130fa200e600680319356000a015c85f05e221c200ac50109f60052011c37b000623b44d58020803f18ac450401981ce2e4a009c2f10f9d00162ce8389028a0abc022800480230bac0478023009d002e2ad813709b500260638607006a0ca2000cc9500020024660849b019a002c65f83b5002230ec01f8013197a006465d8041063a019c1eb8bef0cc60d7c32381d7198500660098cbd0012020c60f80011982126c00f4013801632fc19080010012330424d80cd076a0f5c33180191b22027a004c00102da002c65f8011187600fc0048cbb0082004c015836d06ae2fbc65e80c500c616cc0de402b9986002c65f8071001232ec00083b502da004c0188bef002230ec203831d007e0d6c0768cbc803302340004013802600041ac8cbd081e0dac661401398be025c124800b197e002465d831d002230ec0208001076a05b4038803f01be2e8c13485dd0416004c5f78081183e00641278cb8803306440058cbf03ea32cc0ca8cb70472078c10f40139a0216d403f400998be0004004808100d1002620b8351197900060058cbf00020ecc1d58cbd198200241a88cba8013004c0058cbf1986004461d800917de00cc39f85b10562101c02e4009801632fc00083b3197a0eac1ad8cc080030024663816b0026330c662800b197e01c40088c3b003200e45f78033018a1cfc01e85b10b6a09546d582b3000200ac039817b183e128c6448cc1024a0e6c65d40398126014c01c824f012100e60098cc302d6002c65f8071071e17c46c98647007e0f1c660836300f632ea015c16b002230ec01f8083048201d40c4822719720c0c06d400982d6004c661800b197e01c40088c3b04ba002465d802b183e00e405f8083007a0d8c5f7403d80a200f2015c25d02d6004c661800b197e01c40088c3b00562fbc0288033018a00f66ad873e8057002465d825d0026330c1aa8cbd00ae00ac1cd8cc08057002c65f8071019a128c01e879a8013004c66180111876101c0368009001632fc18e80111876010401f83370c9200ac07a406d801632fc0388013198605ac12e803117de01b4049c0cb012101ee0058cbf063a004461d840700820cda036c00b197e01c40b5825d063a004461d84070082364c3238336806301440628d5b006101a61cd8c1e807b0bbc01e406188ae188430c4013998a0d7465e800b197e004461d836500c2004c2068471013a317a030c3651976002c65f803f0926129c660806706e22fba009c36b1976002c65f803f19820dc45f78a910b5e0de40ee84e88017002c60f8c95002230ec041809919760104030803f00f601a45f7400b801632f41ae8060801732540058c8902ce01b41c98cc1013200fc3d3801304ba095466384eb0125004e1d68057019a1284281400b802602841c98cc1075a3254066839700c201e401f801916862d140bd80b9049205642c484a90602103462f81690015004e1c98cc1192a033401f801281430e4c6608c95019a00fc1e48013998a004c0b6849b031502766818ba28027026465d8061007e17d42d98a9117de004c1af8cbc802717c401f8cc50026317a04cc3950132307a030c0a11982330c04e8c1f072a32ec00880611875028604e8393183d02766618011187600fc64a8083072232ec20383bf18bd02661c880828123080c65c40839982004461d803f192a317c0b484a10a9102060088c3b17462adc2ee407b87220e4c03d8cbb183e16fc2e08d6f0566020c644835b0101020e0088c3b007e038413e8465030902060088c3b010205ec22d83c3081a))) (q (ReplayFast.packedGroup 6 0x4e00489bb05e225da007c1ad005a003c009802985e222aa009c0050ca62bbc4bb400f800a00b400489bb15de22f2006c2f110a50026006805703aa00344428003000200344bb802d11ba0014172858f03420024516400d80720012005c285005a1cac08440099bce1aac3198ac911662752002ca3b146225fc004868d000a28e40f98015111100160048d1307d60014444802d039a2382002c005035a002a002c7a1000a238421e82aa8017023c109800a800b134c19880050c05002e17889be80131a64004800b002a16740ce87a714720f5429384fd0f3a180c024802701ce090a005c02d11c22224000897f052219cc1788a39137e15cc27b808c801325fc19880091112066c00640098012003c00a8a3904321a6400587490712023c198897f0a5209b430881ad009a126409488e0801f0cc400781ad12fe00b424c88e0801f013c444897f0d821a6400482fb0a4e2cc449c89bf016226ac56084951455003601688e080170cc41ea874504390026283821c800f10f409f400180060f94000857d06e212da000c05f00660004004803480030024005800700022c4c1de8adc800f29f401b800714be017c2be813100c9001e014800b001229c4126805500be2a240678007075e05e40344007805200341918a7d000e10b400980090b5a0d740fd8042800f017c003800f0005001e01480131502017c29c8583151a0dcc2038085141e10340038111030500360758a69001a2a0c1ae8a9e801b00a402f8a89001229c402a800b075a0032014c01300be160c1d08029006f2a84004807f040e00d603f85370a7a0b1c020402980262a8401b807f0012081c538800b00be2a242928a930b4229d40cc8a81049a0154067802906ba04c45418a5f14d2298c1d6831b01be01ba014c07f00122a8410382d30016017c54485251526168453a8a6d045216142c1823f0afa2a3424b84b7020e008444540139542002403f8353002601e45388a8309ae017c54483ad06ca2a3453683310016093406785850b0600a41ba83950b4208ac1238a5b14ea00ec01a861b0cc2366424b83d6806b064c6d1827b01260842014c05f15120eb4005800914e2093402a80cf150a0c84014809f1b2202040334029951a104c531401380120d4c5418a7114da064c00581d10282182452d86550121002e02f807f16e629e412b800b0b6a0acc2d88dab0b5e002459f857d0052004c5b3807b00fa2cac01a806500fe15541b2835d16d62db4061831b154601b406e804680fb01fc0fd8b6680f701fc0988b7715b2224c5874065896e000a009c07f00be29e412b801300be00ce2be817d0005004e014801300fe2af4019800b0b6a0acc2d88d390b5e358456c80df01ea019403d8ba3161d01ee03f8b77081a113c249882f161d01962188084805301fc587811b15b1002e03f859509da01945ac8b2b154600cc08a8abd16ce023c014400980be00240f78b86801307bc0f2807f00be020c12b800b02a62d9c5978b57012e00245c784dd0a19002e0e5807f03b62d9c59785950b720bbc03d800b04522d5c001849307b62e3c47e83a907ad002e2ca85b905de16c413d85af1a9e00d403f8b67013200d403f8b670a72160c2928b8f079623f42d083cf17062e04722800b03ce13040db407b965e16542dc82ef0b5e0de46a7803500fe2d9c0ec81db0a7215f42c1807b09ba070404d80990a4a2e3c47e85a1079e0f4403e8b8317022e2c3c6847116fe103408f8820813714e42c1822702c9026613c809b07b1025e01a85550a4a014c1288279021606c42dc8a0105de11a41ed40938bd206da048c395068a2a12041c1ef14f902060b58a6880872a045418a6d015e29c201bc0371502010c536406f82d201ba01bc037006a2cca03fc20103d6080c0fb8b13000229f459780c5032616542d78d570d162b7203ec53b033d01ee2868915171d01e65388a8309ae2a4a03bc217170a122a03ac4fb011e0e1c19c83a480e70044564406b8a0e12ec15b8de700162a943618af30d6206e418785a71b9a284c58a83ad019e01aa030c1e112d10036006806080e300340f8406f801a3522036c00d0c7901ae006863880d300344bc4067801a364a02dc8df110e2c2c517405796722892020c57d0b0a0c4c277402988da0abc28a40138006003402b8069101601ac41a802d00261bb402d87cb10660104016801300d2202c035805700b61f2c41a81a3055a00a4314814300d9015e034880b00ae00b4171806680af00b400987cb00d620d441981ad00de0ab4314830d00ad01be01687cb106601ac41a80130dda0034020c041005101b6130823080d701a440584f71032000c233858f104e33c42a3838b0782083a008c0eb002101a6178802880cf023c231400d80ce1784037806900e606b4035802d001901ae036838b0c66344c1f582a3054e01ec29884d10b3901a6039806d00e201ac1c5808f0a6a1842006c069001901be03e83e9001a019c035806f00ea08d42e7802d004501d603a8633010501b6033806d1bce01fc355406d80f20034181806c801b003403b4073805a18cc3878081152a01ca040c6330e822a54387407388ce1d1a006c0730102003203fc02d0c6601fa041ca950de50036006802d010500363558633152a019c006874c811b0cfc001408380ce003438c4081806201ca03fc8a1152a) (q (ReplayFast.packedGroup 5 0x872011c001120500860008960803f0004464401b800222da00cc0011149005e00088d8802700044ed401180022662007c00110bd0036000899a801700044b74009800200c40094001801600340048001100e0bc43fc4001802215640078001087e344435885a70d56199c57e81ad012a03cc004898d163614cc305819c801f00340048686801b000c0ea80008017000400180871006002a000c02d001a000400489a305e20182006c003135600240078001802e004400480010032003421f848e8033005c000800907ee000c2268011150e0092000c003002e163c17280090002089436f801f1281005e00189ab0006005c075801905a604f200cc0090022005c079802d0ff20bc40d240179bce1aac68980111bde199c15482ad0a6214cc00b84670816001419880030012215c4c68de70d62169c00480e3131626ac68580f112b1005e0088de70d56344c6f78003001210c400b827312e5005e21f8de70d56344c01680628023000c004802d115e004400b858f0001005e01680230012228459b826d03a6230417888ae80230bc4460400b87ca094c00580590f4d002e00b804e801300d430180350016379c355808f05d6002427d80eb01f203f449381ad009e00cc008803d002f023c175815f09f60f942cd8253074604ac4db84eb0f39002601a800b1bce1aac0e48de70d561a3401a800b0c66344c00483eb0ab209d417582a300361ac42d381ad009e008410c801908ce00140458016803300d4084801912d9005e03a8016804306b40228996802f08640a8802e801700b46f386ab07d6002c02e81ad0d1a228401a84bd0241002e0058017006a008407d8de70d62169c35583eb003300d42b98011011e0bac27d80510b22009c0d68611033a09b429484fd011214640b1815f00960062013c08f05d613ec26684d309720cc403b87a7033a0e9408c81c3004e05340af400b805a00846f386ab07d600d41428611035a002c02e400185ca000201ac039005a00dc01a8de716161ac401185a70c1a0bc44584037805a00dc010802300d6230a01bcb0b006b00d4010886f00d621aa01ac02105e221740358858806715e408940298dc6290c1818029128a0bec4c7402993562742009c94f05f62662000c001034100460008b9c801b1564247800d0909003e1f0891c801b34443558d13012a2d2447d40099bd637bc0d68010800b0014016800900b600b400488df000a379c355897d1a260a4415381ad000d00260048005002600a4585800d10ca379c3558633001e01cc4aa400d800a004c0148b0b001a004c00280291bce1ac42d386ab1a260fac00780448053002401680291179) (ReplayFast.packedGroup 3 0x18233005a004c0028001000e06c4013400780020024148800a800b00b400480050522000400381ad0017187c0124009805a0024005800f0042006c0128507003a0002005c01b0016002401182b705d6023c00080250ac2141c5358659035a06cc308826d0a521a6434d8d1308a61074154829d06660a54038400980560032002c053000a0024000808f0716189c3a4833107aa1d14012400980120054000400580220012009c01b05f6006400182f11356007a008c467002d0026004801305e20042000c001005100ae000803e804f000401540258002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23775 : (runProg 6 (evenMask 217) (s23775,get4 s23775 0) p23775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h63 h64 h75 h78 h80 h84 h93 h100 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s23775 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5776 u106 106) u114 114) u120 120),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u46 Z2141 46),(R Z6847 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3500⟩,⟨⟨(R Z270 u38 38),Z5281,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1210,Z5998,Z1210,Z1210⟩,⟨Z2434,(R Z7275 u75 75),Z2434,Z2434⟩,Z3780⟩,⟨⟨(R u78 Z483 78),(R (R Z5428 u93 93) u120 120),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u31 Z1574 31),Z6276,(R u31 Z1574 31),(R u31 Z1574 31)⟩,(R u63 Z2827 63),(R Z4246 u124 124)⟩,⟨⟨Z768,(R (R Z5566 u93 93) u114 114),Z768,Z768⟩,⟨(R u102 Z1898 102),(R Z6542 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u126 Z3203 126),(R (R Z4569 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4872,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1073 u93 93),(R (R Z5804 u114 114) u120 120),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2232,(R Z6995 u28 28),Z2232,Z2232⟩,Z3550⟩,⟨⟨(R u71 Z320 71),Z5323,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),Z6056,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2469 46),(R (R Z7446 u28 28) u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3832⟩,⟨⟨Z557,(R Z5469 u106 106),Z557,Z557⟩,⟨(R u1 Z1672 1),(R Z6340 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4307 u124 124)⟩,⟨⟨(R u65 Z840 65),(R Z5610 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6644,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z3327,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5213,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1125,(R (R Z5840 u114 114) u120 120),Z1125,Z1125⟩,⟨Z2261,Z7167,Z2261,Z2261⟩,Z3620⟩,⟨⟨(R u7 Z337 7),(R Z5346 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1390 u75 75) u95 95),Z6144,(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R u57 Z2522 57),(R Z7592 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3882⟩,⟨⟨Z615,(R Z5495 u114 114),Z615,Z615⟩,⟨Z1782,Z6408,Z1782,Z1782⟩,(R u121 Z2955 121),(R (R Z4383 u93 93) u106 106)⟩,⟨⟨(R u84 Z901 84),(R Z5632 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2010 71),Z6740,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3376,(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5237 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1161 71),Z5960,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2345 u110 110),(R Z7220 u75 75),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3690⟩,⟨⟨(R u1 Z392 1),(R Z5395 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1539 126),(R Z6206 u75 75),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7829,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4026 u114 114)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5519 u93 93) u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6480,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u63 (R u57 Z3029 57) 63),Z4433⟩,⟨⟨(R u84 Z998 84),(R (R Z5755 u106 106) u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z6788 u80 80),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,Z3427,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4835 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R (R (R Z5781 u106 106) u115 115) u124 124),Z1023,Z1023⟩,⟨(R u46 Z2154 46),Z6882,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3506⟩,⟨⟨(R u102 Z289 102),(R Z5290 u124 124),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1222,Z6010,Z1222,Z1222⟩,⟨Z2449,(R Z7322 u28 28),Z2449,Z2449⟩,Z3787⟩,⟨⟨Z503,Z5435,Z503,Z503⟩,⟨Z1643,(R Z6298 u80 80),Z1643,Z1643⟩,Z2831,(R Z4259 u93 93)⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5572 u93 93) u114 114) u115 115),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u102 Z1903 102),(R Z6552 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u126 (R Z3210 u110 110) 126),(R (R Z4577 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4883 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z5820 u120 120),Z1077,Z1077⟩,⟨(R Z2240 u75 75),(R Z7042 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3568⟩,⟨⟨(R u71 Z325 71),(R (R Z5330 u93 93) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6084,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2486,(R Z7463 u80 80),Z2486,Z2486⟩,Z3858⟩,⟨⟨(R Z569 u28 28),Z5474,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1695 65),Z6356,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4334⟩,⟨⟨(R u65 Z856 65),(R (R Z5614 u106 106) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,Z6664,Z1977,Z1977⟩,Z3337,(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5217 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R (R Z5845 u115 115) u124 124),Z1129,Z1129⟩,⟨Z2275,(R (R Z7191 u75 75) u80 80),Z2275,Z2275⟩,Z3637⟩,⟨⟨(R u7 Z341 7),(R Z5350 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1421,Z6168,Z1421,Z1421⟩,⟨Z2570,Z7617,Z2570,Z2570⟩,Z3923⟩,⟨⟨(R Z623 u14 14),(R (R Z5500 u115 115) u120 120),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1791,Z6424,Z1791,Z1791⟩,(R u121 Z2959 121),(R Z4392 u93 93)⟩,⟨⟨(R Z915 u114 114),(R Z5636 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u71 Z2018 71),(R Z6751 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3384,Z4777⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5241 u114 114),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u71 Z1174 71),(R Z5970 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7226 u75 75),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3716⟩,⟨⟨(R u65 Z422 65),(R Z5400 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z6216 u75 75),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2758,Z4034⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5545 u93 93) u106 106) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6496 u28 28),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u121 Z3060 121),(R Z4450 u115 115)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5759 u106 106) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z2071 102),Z6795,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3443,(R Z4808 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4862 u106 106) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,(R Z5790 u114 114),Z1046,Z1046⟩,⟨Z2196,Z6888,Z2196,Z2196⟩,Z3522⟩,⟨⟨(R u7 Z304 7),(R Z5296 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),Z6020,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2453 u127 127),(R Z7404 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3806⟩,⟨⟨Z518,Z5439,Z518,Z518⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z6308 u80 80),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,Z2837,Z4278⟩,⟨⟨Z811,(R (R Z5577 u93 93) u115 115),Z811,Z811⟩,⟨(R u102 Z1951 102),(R Z6568 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z4583 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4890 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5826 u114 114) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2245,(R Z7069 u80 80),Z2245,Z2245⟩,Z3589⟩,⟨⟨(R u71 Z329 71),(R (R Z5335 u93 93) u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1336,(R Z6104 u75 75),Z1336,Z1336⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7483 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3862⟩,⟨⟨Z588,(R Z5479 u124 124),Z588,Z588⟩,⟨Z1712,(R Z6364 u28 28),Z1712,Z1712⟩,(R u57 Z2946 57),(R Z4351 u115 115)⟩,⟨⟨Z882,(R Z5620 u115 115),Z882,Z882⟩,⟨(R u7 Z1987 7),Z6700,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3352,(R (R Z4684 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5225 u93 93) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,(R (R Z7197 u75 75) u80 80),Z2295,Z2295⟩,Z3647⟩,⟨⟨(R u71 Z361 71),(R (R Z5376 u106 106) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1426,(R Z6180 u75 75),Z1426,Z1426⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7750 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3986⟩,⟨⟨(R u78 Z632 78),(R (R Z5511 u93 93) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u100 Z1845 100),Z6440,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 Z2963 121),(R (R Z4403 u93 93) u115 115)⟩,⟨⟨(R Z940 u20 20),(R (R Z5641 u114 114) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2023 71),(R Z6757 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3390,Z4786⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5245 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1191,Z5978,Z1191,Z1191⟩,⟨(R u63 Z2407 63),(R (R Z7249 u28 28) u75 75),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3752⟩,⟨⟨Z455,(R Z5418 u93 93),Z455,Z455⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z6236 u80 80),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2769,Z4191⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5551 u93 93),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6512,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4458 u120 120)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5766 u106 106) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u57 Z2089 57),Z6811,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3469,(R Z4813 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4866 u106 106) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1056,(R Z5796 u114 114),Z1056,Z1056⟩,⟨Z2212,(R Z6910 u75 75),Z2212,Z2212⟩,Z3545⟩,⟨⟨(R u7 Z315 7),Z5318,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1254 57),Z6040,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2461,(R Z7416 u80 80),Z2461,Z2461⟩,Z3827⟩,⟨⟨Z548,(R Z5465 u106 106),Z548,Z548⟩,⟨Z1659,(R Z6324 u80 80),Z1659,Z1659⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),(R Z4291 u114 114)⟩,⟨⟨(R u1 Z823 1),(R (R Z5582 u93 93) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1962 102),Z6620,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z3322,(R Z4603 u115 115)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5193,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R Z5833 u124 124),Z1105,Z1105⟩,⟨Z2252,(R Z7077 u80 80),Z2252,Z2252⟩,Z3613⟩,⟨⟨(R u71 Z333 71),(R Z5342 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u31 Z1358 31),Z6120,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2507,(R Z7578 u28 28),Z2507,Z2507⟩,Z3868⟩,⟨⟨(R Z596 u75 75),(R Z5486 u124 124),(R Z596 u75 75),(R Z596 u75 75)⟩,⟨(R u102 (R u100 Z1739 100) 102),Z6392,(R u102 (R u100 Z1739 100) 102),(R u102 (R u100 Z1739 100) 102)⟩,(R u121 Z2951 121),(R Z4363 u124 124)⟩,⟨⟨(R Z888 u20 20),Z5625,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1995 7),Z6719,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3359,(R (R Z4703 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5230 u93 93) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5869 u120 120) u124 124),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2310,(R Z7208 u75 75),Z2310,Z2310⟩,Z3663⟩,⟨⟨(R u71 Z367 71),(R (R Z5380 u106 106) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1437 84),(R Z6190 u75 75),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2634 u52 52),(R Z7765 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4010 u106 106)⟩,⟨⟨(R u78 Z686 78),(R (R Z5515 u93 93) u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6456 u28 28),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R u84 Z945 84),(R Z5647 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6780 u80 80),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3417,(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5272 u106 106) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1205 u20 20),Z5986,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2423,(R (R Z7256 u28 28) u75 75),Z2423,Z2423⟩,Z3763⟩,⟨⟨(R u78 Z467 78),(R Z5424 u93 93),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u31 Z1565 31),Z6252,(R u31 Z1565 31),(R u31 Z1565 31)⟩,(R u126 Z2807 126),(R Z4230 u114 114)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z5561 u93 93) u115 115),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1888,Z6520,Z1888,Z1888⟩,(R u126 Z3197 126),(R Z4554 u106 106)⟩,⟨⟨(R u84 Z1010 84),(R (R Z5771 u106 106) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2121 121),Z6835,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3475,(R (R Z4820 u93 93) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u46 Z2147 46),Z6866,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3501⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z5285,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u84 Z1213 84),Z6002,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2438,(R Z7286 u75 75),Z2438,Z2438⟩,Z3783⟩,⟨⟨(R Z490 u106 106),(R (R Z5429 u93 93) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1606,Z6284,Z1606,Z1606⟩,Z2828,(R Z4247 u124 124)⟩,⟨⟨Z775,(R Z5568 u93 93),Z775,Z775⟩,⟨(R u102 Z1899 102),(R Z6546 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u126 Z3204 126),(R (R Z4570 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4874 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u93 93),(R (R Z5814 u120 120) u124 124),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2236,(R Z6997 u28 28),Z2236,Z2236⟩,Z3563⟩,⟨⟨(R u71 Z321 71),(R Z5324 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1288,Z6058,Z1288,Z1288⟩,⟨Z2472,(R (R Z7449 u28 28) u80 80),Z2472,Z2472⟩,Z3833⟩,⟨⟨Z559,(R (R Z5470 u106 106) u120 120),Z559,Z559⟩,⟨(R u1 Z1674 1),(R Z6348 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2877 u115 115) u127 127),(R Z4313 u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z5611 u106 106) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6652,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3328,(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5214,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1126,(R (R Z5841 u114 114) u124 124),Z1126,Z1126⟩,⟨(R Z2263 u36 36),(R Z7181 u75 75),(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3632⟩,⟨⟨(R u7 Z338 7),(R Z5347 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1391 u75 75),Z6148,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u121 Z2550 121),(R Z7593 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3883⟩,⟨⟨Z618,(R (R Z5496 u114 114) u120 120),Z618,Z618⟩,⟨(R Z1787 u36 36),(R Z6410 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2956 121),(R Z4386 u93 93)⟩,⟨⟨(R u84 Z902 84),(R Z5633 u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2012 71),Z6741,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3378,Z4771⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5238,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1165 71),(R Z5962 u75 75),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2346 u110 110),(R Z7222 u75 75),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3691⟩,⟨⟨(R u1 Z396 1),(R Z5397 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1541 126),(R Z6208 u75 75),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2741 u54 54) u61 61),(R Z4028 u114 114)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z5542 u93 93) u106 106),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u100 Z1857 100),Z6484,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u63 (R u57 Z3030 57) 63),Z4434⟩,⟨⟨(R u84 Z999 84),(R (R Z5756 u106 106) u115 115),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z2061 100),(R Z6789 u80 80),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3428,Z4805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4836 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1027,(R (R Z5783 u106 106) u120 120),Z1027,Z1027⟩,⟨(R Z2160 u58 58),(R Z6884 u75 75),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3517⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z5292 u114 114),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u84 Z1225 84),Z6012,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2450 u127 127),(R Z7398 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3789⟩,⟨⟨Z514,Z5436,Z514,Z514⟩,⟨Z1650,(R Z6300 u80 80),Z1650,Z1650⟩,Z2832,Z4263⟩,⟨⟨(R Z780 u14 14),(R (R Z5573 u93 93) u114 114),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u102 Z1905 102),(R Z6558 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 (R u31 Z3231 31) 63),(R (R Z4579 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4884 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z5821 u124 124),Z1079,Z1079⟩,⟨(R Z2241 u75 75),(R (R Z7043 u28 28) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3570⟩,⟨⟨(R u71 Z326 71),(R Z5332 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6092,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2488,(R Z7469 u80 80),Z2488,Z2488⟩,Z3859⟩,⟨⟨(R Z570 u28 28),(R Z5475 u114 114),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1698 65),Z6358,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4342⟩,⟨⟨Z859,(R (R Z5615 u106 106) u124 124),Z859,Z859⟩,⟨(R u7 Z1981 7),Z6672,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3339,(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5218,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5847 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2277 100),(R (R (R Z7192 u28 28) u75 75) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3642⟩,⟨⟨(R u7 Z342 7),(R Z5373 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1422 84),(R Z6172 u75 75),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7627,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z3935 u106 106)⟩,⟨⟨Z625,(R (R Z5501 u115 115) u124 124),Z625,Z625⟩,⟨(R u100 Z1793 100),Z6428,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2960 121),(R Z4394 u93 93)⟩,⟨⟨Z917,(R (R Z5638 u114 114) u115 115),Z917,Z917⟩,⟨(R u71 Z2019 71),(R Z6753 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385,(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5242 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1177 u95 95),(R Z5972 u80 80),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2401,(R Z7231 u75 75),Z2401,Z2401⟩,Z3725⟩,⟨⟨Z440,(R Z5401 u124 124),Z440,Z440⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z6220 u75 75),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2761,(R Z4038 u120 120)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z5547 u93 93) u106 106),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6502,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4451 u115 115)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5762 u106 106) u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u100 Z2074 100),(R Z6796 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3445,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4863 u106 106) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1047,(R Z5791 u115 115),Z1047,Z1047⟩,⟨Z2198,Z6890,Z2198,Z2198⟩,Z3524⟩,⟨⟨(R u7 Z305 7),(R Z5313 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1244 57),Z6026,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2454,(R Z7406 u80 80),Z2454,Z2454⟩,Z3809⟩,⟨⟨Z519,(R Z5440 u120 120),Z519,Z519⟩,⟨(R (R Z1656 u80 80) u95 95),(R (R Z6310 u28 28) u80 80),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,(R u63 Z2839 63),Z4283⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5578 u93 93) u115 115) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1954 102),Z6604,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3317,Z4594⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4892 u114 114) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5828 u115 115),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2246,(R (R Z7072 u28 28) u80 80),Z2246,Z2246⟩,Z3591⟩,⟨⟨(R u71 Z330 71),(R Z5336 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1337,(R Z6110 u80 80),Z1337,Z1337⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7491 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3863⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z5481,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1720,Z6370,Z1720,Z1720⟩,(R u57 Z2947 57),(R Z4357 u120 120)⟩,⟨⟨Z884,Z5621,Z884,Z884⟩,⟨(R u7 Z1990 7),Z6708,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3353,(R (R Z4686 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5227 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5857 u114 114) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2297 46),(R (R Z7198 u75 75) u80 80),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3649⟩,⟨⟨(R u71 Z363 71),(R (R Z5377 u106 106) u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1428 84),(R Z6182 u75 75),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7751 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3990⟩,⟨⟨(R Z651 u93 93),(R Z5512 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6448,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u121 Z2964 121),(R Z4406 u93 93)⟩,⟨⟨(R Z941 u20 20),(R Z5643 u115 115),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2024,(R Z6760 u75 75),Z2024,Z2024⟩,Z3412,(R Z4789 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5268 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1197,Z5980,Z1197,Z1197⟩,⟨(R u63 Z2413 63),(R (R Z7250 u28 28) u75 75),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3754⟩,⟨⟨Z456,(R (R Z5421 u93 93) u106 106),Z456,Z456⟩,⟨(R u31 Z1558 31),Z6240,(R u31 Z1558 31),(R u31 Z1558 31)⟩,Z2770,(R Z4199 u93 93)⟩,⟨⟨(R u7 Z720 7),(R (R Z5553 u93 93) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1866 100),Z6514,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4459 u120 120)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5768 u106 106) u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2095 57),Z6813,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3470,(R (R Z4816 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1062,(R Z5799 u120 120),Z1062,Z1062⟩,⟨Z2213,(R Z6912 u75 75),Z2213,Z2213⟩,Z3546⟩,⟨⟨(R u7 Z316 7),Z5319,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1265 121),(R Z6044 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2463,(R Z7418 u80 80),Z2463,Z2463⟩,Z3828⟩,⟨⟨Z551,(R Z5466 u106 106),Z551,Z551⟩,⟨(R u1 Z1663 1),(R Z6328 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z4294 u115 115)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5584 u93 93) u120 120) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1963 102),Z6628,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3323,(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5208 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5835 u120 120) u124 124),Z1108,Z1108⟩,⟨Z2254,(R Z7097 u28 28),Z2254,Z2254⟩,Z3615⟩,⟨⟨Z334,Z5343,Z334,Z334⟩,⟨(R Z1365 u28 28),Z6124,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2509 57),(R Z7589 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3875⟩,⟨⟨(R (R Z597 u75 75) u80 80),(R Z5488 u114 114),(R (R Z597 u75 75) u80 80),(R (R Z597 u75 75) u80 80)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6400,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u121 Z2952 121),(R Z4369 u93 93)⟩,⟨⟨(R u84 Z891 84),(R Z5626 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1996 7),Z6720,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3372,(R Z4715 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5231 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),Z5954,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2336,(R Z7210 u75 75),Z2336,Z2336⟩,Z3665⟩,⟨⟨(R u71 Z370 71),Z5390,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1443 u124 124),(R Z6192 u75 75),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R Z2635 u52 52),Z7802,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4014⟩,⟨⟨(R u78 Z695 78),(R (R Z5516 u93 93) u115 115),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u100 Z1851 100),Z6468,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z3020 57),(R (R Z4414 u93 93) u124 124)⟩,⟨⟨(R u84 Z948 84),(R Z5648 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2054 u38 38),(R (R Z6783 u28 28) u80 80),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3422,(R Z4799 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5273 u106 106),Z247,Z247⟩,⟨Z1206,Z5988,Z1206,Z1206⟩,⟨Z2428,(R Z7271 u75 75),Z2428,Z2428⟩,Z3775⟩,⟨⟨(R u78 Z472 78),(R (R Z5425 u93 93) u114 114),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z6256 u28 28),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4234 u115 115)⟩,⟨⟨(R u71 Z746 71),(R Z5562 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1893 u38 38),Z6524,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 Z3199 126),(R Z4562 u106 106)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5772 u106 106) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u121 Z2123 121),(R Z6840 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3488,(R (R Z4823 u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4831,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5779 u106 106) u115 115),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u46 Z2149 46),Z6868,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3503⟩,⟨⟨(R u78 Z287 78),(R Z5286 u114 114),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1219 84),Z6006,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2440,(R Z7287 u75 75),Z2440,Z2440⟩,Z3784⟩,⟨⟨Z497,(R Z5433 u106 106),Z497,Z497⟩,⟨(R u31 Z1614 31),Z6292,(R u31 Z1614 31),(R u31 Z1614 31)⟩,Z2829,Z4254⟩,⟨⟨Z776,(R (R Z5569 u93 93) u120 120),Z776,Z776⟩,⟨(R u102 Z1900 102),(R Z6548 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u126 Z3206 126),(R (R Z4571 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1075 u93 93),(R Z5817 u114 114),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2237 u75 75),(R (R Z7038 u75 75) u80 80),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3564⟩,⟨⟨(R u71 Z322 71),(R Z5325 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1296,Z6060,Z1296,Z1296⟩,⟨(R Z2479 u64 64),(R (R Z7452 u28 28) u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3835⟩,⟨⟨Z561,(R (R Z5471 u106 106) u124 124),Z561,Z561⟩,⟨(R u65 Z1692 65),Z6350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2888,(R Z4314 u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R Z5612 u106 106) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6656,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3331,(R Z4654 u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5215,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,(R Z5843 u115 115),Z1127,Z1127⟩,⟨(R Z2264 u36 36),(R (R Z7188 u75 75) u80 80),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3633⟩,⟨⟨(R u7 Z339 7),Z5348,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1392 u75 75) u95 95),Z6152,(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R u121 Z2551 121),(R Z7594 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3884⟩,⟨⟨(R Z620 u14 14),(R (R Z5497 u114 114) u124 124),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1788 u36 36),(R Z6412 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2957 121),(R Z4390 u93 93)⟩,⟨⟨(R u84 Z904 84),Z5634,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2013 71),(R (R Z6749 u75 75) u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3380,(R Z4774 u106 106)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5239,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1167 71),(R Z5964 u75 75),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7223 u75 75),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3696⟩,⟨⟨(R u1 Z398 1),(R Z5398 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z6210 u75 75),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R (R Z2743 u54 54) u61 61),(R Z4030 u115 115)⟩,⟨⟨Z705,(R (R Z5543 u93 93) u106 106),Z705,Z705⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6492,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u63 (R u57 Z3031 57) 63),Z4435⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5757 u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6790 u80 80),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,Z3437,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4859 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,(R (R Z5784 u106 106) u124 124),Z1032,Z1032⟩,⟨Z2189,(R Z6886 u80 80),Z2189,Z2189⟩,Z3519⟩,⟨⟨(R u102 Z292 102),Z5294,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1232 u120 120),Z6014,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2451 u127 127),(R (R Z7401 u28 28) u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3803⟩,⟨⟨Z515,(R Z5437 u114 114),Z515,Z515⟩,⟨(R (R Z1653 u80 80) u95 95),(R Z6304 u80 80),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,(R u63 Z2833 63),(R Z4274 u106 106)⟩,⟨⟨(R Z782 u14 14),(R (R (R Z5574 u93 93) u114 114) u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1911,(R Z6560 u28 28),Z1911,Z1911⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4581 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4886 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z5824 u114 114),Z1082,Z1082⟩,⟨Z2242,(R Z7046 u75 75),Z2242,Z2242⟩,Z3572⟩,⟨⟨(R u71 Z327 71),(R Z5333 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6100,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2497,(R Z7471 u80 80),Z2497,Z2497⟩,Z3860⟩,⟨⟨(R Z571 u28 28),(R Z5476 u115 115),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1704 65),Z6360,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2939 57),(R Z4346 u114 114)⟩,⟨⟨Z864,Z5618,Z864,Z864⟩,⟨(R u7 Z1984 7),Z6680,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3341,(R (R Z4674 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5219 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5848 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2286 100),(R (R Z7194 u75 75) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3644⟩,⟨⟨(R u7 Z343 7),(R Z5374 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1423,(R (R Z6174 u75 75) u80 80),Z1423,Z1423⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7693 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3947⟩,⟨⟨(R u78 Z626 78),(R Z5503 u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u100 Z1796 100),Z6432,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z2961 121),(R (R Z4399 u93 93) u114 114)⟩,⟨⟨Z932,(R Z5639 u114 114),Z932,Z932⟩,⟨(R u71 Z2021 71),(R (R Z6754 u28 28) u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3386,Z4784⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5243,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z5974,Z1182,Z1182⟩,⟨Z2402,(R Z7241 u75 75),Z2402,Z2402⟩,Z3726⟩,⟨⟨Z443,(R (R Z5405 u114 114) u120 120),Z443,Z443⟩,⟨(R u31 Z1554 31),(R Z6224 u75 75),(R u31 Z1554 31),(R u31 Z1554 31)⟩,Z2766,(R Z4041 u124 124)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5548 u93 93) u106 106) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1862 100),Z6506,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4453⟩,⟨⟨(R u84 Z1004 84),(R Z5764 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2083,Z6807,Z2083,Z2083⟩,Z3446,(R Z4810 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4864 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,Z5792,Z1049,Z1049⟩,⟨Z2204,(R Z6891 u28 28),Z2204,Z2204⟩,Z3528⟩,⟨⟨(R u7 Z306 7),Z5314,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1245 57),Z6028,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2456 46),(R (R Z7413 u28 28) u80 80),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3823⟩,⟨⟨Z546,(R Z5441 u124 124),Z546,Z546⟩,⟨(R (R Z1657 u80 80) u95 95),(R (R Z6312 u28 28) u80 80),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,(R u63 Z2842 63),Z4286⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5579 u93 93) u115 115) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1957 102),Z6608,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3318,Z4595⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4899 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5829 u115 115) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2248,(R Z7074 u80 80),Z2248,Z2248⟩,Z3596⟩,⟨⟨(R u71 Z331 71),(R (R Z5337 u93 93) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1340,(R Z6112 u80 80),Z1340,Z1340⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7527 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3864⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z5483 u115 115),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨Z1732,Z6376,Z1732,Z1732⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4358 u120 120)⟩,⟨⟨(R Z885 u20 20),(R Z5622 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1992 7),Z6713,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3355,(R (R Z4687 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5228 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5864 u115 115) u124 124),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u46 Z2299 46),(R Z7202 u75 75),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3651⟩,⟨⟨(R u71 Z364 71),(R Z5378 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1431 84),(R Z6184 u75 75),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2629,(R Z7755 u28 28),Z2629,Z2629⟩,(R Z3994 u93 93)⟩,⟨⟨(R u78 Z683 78),(R Z5513 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u100 Z1848 100),Z6452,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4407 u93 93)⟩,⟨⟨(R Z942 u20 20),(R (R Z5644 u115 115) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2030,(R Z6761 u75 75),Z2030,Z2030⟩,Z3413,Z4790⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5269 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1202,Z5982,Z1202,Z1202⟩,⟨(R u63 Z2418 63),(R (R Z7253 u28 28) u75 75),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3756⟩,⟨⟨(R Z462 u14 14),(R Z5422 u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z6244,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,Z2771,(R Z4214 u106 106)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5559 u93 93),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1871,Z6516,Z1871,Z1871⟩,(R u126 (R u121 Z3156 121) 126),(R Z4462 u124 124)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5769 u106 106) u115 115),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2100 57),Z6815,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3471,(R Z4817 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4869,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u93 93),(R Z5800 u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2220,(R Z6941 u80 80),Z2220,Z2220⟩,Z3547⟩,⟨⟨(R u7 Z317 7),Z5320,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1270 121),Z6048,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2465 46),(R Z7420 u80 80),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3829⟩,⟨⟨Z553,(R (R Z5467 u106 106) u114 114),Z553,Z553⟩,⟨(R u1 Z1666 1),(R Z6332 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2874 u115 115) u120 120),(R Z4295 u115 115)⟩,⟨⟨(R u1 Z827 1),(R Z5608 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1966 102),Z6632,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3325,Z4622⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5209,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1123,(R (R Z5838 u114 114) u115 115),Z1123,Z1123⟩,⟨Z2255,Z7104,Z2255,Z2255⟩,Z3616⟩,⟨⟨(R u7 Z335 7),Z5344,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1388 u75 75) u95 95),Z6126,(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R u57 Z2512 57),(R Z7590 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3880⟩,⟨⟨(R Z598 u80 80),(R Z5492 u124 124),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1765,Z6404,Z1765,Z1765⟩,(R u121 Z2953 121),(R Z4371 u93 93)⟩,⟨⟨(R u84 Z892 84),(R Z5629 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1997 7),Z6737,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3373,(R (R Z4722 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5232 u93 93) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5956,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2342 u110 110),(R Z7216 u75 75),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3670⟩,⟨⟨Z387,(R Z5391 u114 114),Z387,Z387⟩,⟨(R u31 Z1461 31),(R (R Z6194 u28 28) u75 75),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2719,Z7826,Z2719,Z2719⟩,Z4018⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z5517 u93 93),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6472,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u57 Z3021 57),(R (R Z4415 u93 93) u124 124)⟩,⟨⟨(R Z969 u115 115),(R (R Z5650 u120 120) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z2055 u36 36),(R Z6785 u80 80),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3424,Z4800⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5274 u106 106) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1207 u20 20),(R Z5990 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2429,(R Z7273 u75 75),Z2429,Z2429⟩,Z3776⟩,⟨⟨(R u78 Z477 78),(R (R Z5426 u93 93) u115 115),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z6268,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,Z2825,Z4238⟩,⟨⟨(R (R (R Z754 u75 75) u80 80) u95 95),(R (R Z5563 u93 93) u120 120),(R (R (R Z754 u75 75) u80 80) u95 95),(R (R (R Z754 u75 75) u80 80) u95 95)⟩,⟨(R Z1894 u38 38),Z6532,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u126 Z3200 126),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5774 u106 106) u114 114) u115 115),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u121 Z2126 121),(R Z6841 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3489,(R (R Z4824 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4832 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1017 84),(R (R (R Z5780 u106 106) u115 115) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2151,Z6878,Z2151,Z2151⟩,Z3505⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z5289 u120 120),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u84 Z1220 84),Z6008,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2448 u127 127),(R Z7289 u75 75),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3786⟩,⟨⟨Z500,Z5434,Z500,Z500⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6296 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u63 Z2830 63),(R Z4258 u93 93)⟩,⟨⟨Z777,(R (R Z5570 u93 93) u124 124),Z777,Z777⟩,⟨(R u102 Z1902 102),(R Z6550 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u126 Z3208 126),(R (R Z4572 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4881 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z5819,Z1076,Z1076⟩,⟨(R Z2239 u75 75),(R Z7040 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3566⟩,⟨⟨(R u71 Z324 71),(R Z5327 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6076,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2485,(R Z7461 u80 80),Z2485,Z2485⟩,Z3854⟩,⟨⟨Z564,Z5473,Z564,Z564⟩,⟨(R u65 Z1694 65),Z6352,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4330 u106 106)⟩,⟨⟨(R u65 Z854 65),(R Z5613 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6660,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z3335,(R Z4655 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5216 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R Z5844 u115 115) u120 120),Z1128,Z1128⟩,⟨(R u100 Z2273 100),(R (R Z7189 u75 75) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3635⟩,⟨⟨(R u7 Z340 7),(R Z5349 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1393 u75 75) u95 95),Z6160,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z7596 u28 28),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3915⟩,⟨⟨(R Z621 u14 14),(R Z5499 u115 115),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1790 u36 36),Z6420,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2958 121),(R Z4391 u93 93)⟩,⟨⟨Z907,(R Z5635 u120 120),Z907,Z907⟩,⟨(R u71 Z2016 71),(R Z6750 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3382,Z4775⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5240,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u71 Z1171 71),Z5968,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7224 u75 75),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3708⟩,⟨⟨(R u65 Z418 65),Z5399,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1544 126),(R Z6212 u75 75),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2744 u54 54) u61 61),(R Z4032 u115 115)⟩,⟨⟨(R u7 Z707 7),(R (R Z5544 u93 93) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1859 100),(R Z6494 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z3033 57),Z4442⟩,⟨⟨(R u84 Z1001 84),(R (R Z5758 u106 106) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6794,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,Z3441,(R Z4807 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4861 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R (R (R Z5786 u106 106) u120 120) u124 124),Z1044,Z1044⟩,⟨Z2194,Z6887,Z2194,Z2194⟩,Z3521⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z5295 u120 120),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u57 Z1239 57),Z6016,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2452 u127 127),(R Z7403 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3805⟩,⟨⟨Z517,(R Z5438 u115 115),Z517,Z517⟩,⟨(R Z1654 u95 95),(R Z6306 u80 80),(R Z1654 u95 95),(R Z1654 u95 95)⟩,(R u63 Z2836 63),(R Z4275 u106 106)⟩,⟨⟨Z783,(R (R (R Z5575 u93 93) u114 114) u124 124),Z783,Z783⟩,⟨Z1923,(R Z6566 u28 28),Z1923,Z1923⟩,(R u126 Z3306 126),(R (R Z4582 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4887 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z5825 u114 114) u120 120),Z1088,Z1088⟩,⟨Z2243,(R Z7050 u75 75),Z2243,Z2243⟩,Z3579⟩,⟨⟨(R u71 Z328 71),(R (R Z5334 u93 93) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1328,(R Z6102 u75 75),Z1328,Z1328⟩,⟨(R Z2501 u110 110),(R Z7474 u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3861⟩,⟨⟨(R Z572 u28 28),(R Z5478 u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1706,(R Z6362 u28 28),Z1706,Z1706⟩,(R u57 Z2941 57),(R Z4350 u115 115)⟩,⟨⟨Z873,(R Z5619 u114 114),Z873,Z873⟩,⟨(R u7 Z1986 7),Z6688,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3351,(R (R Z4682 u114 114) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5222 u93 93),Z88,Z88⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5850 u120 120) u124 124),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7195 u75 75) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3645⟩,⟨⟨(R u7 Z344 7),(R Z5375 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1425 84),(R (R Z6176 u75 75) u80 80),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7744 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3982⟩,⟨⟨(R u78 Z629 78),(R Z5504 u124 124),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1817 u115 115),Z6436,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u121 Z2962 121),(R (R Z4402 u93 93) u115 115)⟩,⟨⟨(R Z938 u20 20),(R (R Z5640 u114 114) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2022 71),(R Z6756 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3388,(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5244 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,Z5976,Z1184,Z1184⟩,⟨(R u63 Z2404 63),(R Z7244 u75 75),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3727⟩,⟨⟨Z454,(R (R Z5415 u120 120) u124 124),Z454,Z454⟩,⟨(R u31 Z1555 31),(R Z6232 u75 75),(R u31 Z1555 31),(R u31 Z1555 31)⟩,Z2767,(R Z4042 u124 124)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5549 u93 93) u106 106) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6508,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4455⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5765 u106 106) u120 120),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u57 Z2086 57),(R Z6808 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3447,(R Z4811 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4865 u106 106) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1053,(R Z5794 u124 124),Z1053,Z1053⟩,⟨Z2207,(R Z6903 u75 75),Z2207,Z2207⟩,Z3531⟩,⟨⟨(R u7 Z312 7),(R Z5317 u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1248 57),(R Z6036 u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2459,(R Z7415 u80 80),Z2459,Z2459⟩,Z3826⟩,⟨⟨Z547,(R Z5464 u106 106),Z547,Z547⟩,⟨(R Z1658 u80 80),(R Z6320 u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u63 Z2843 63),(R Z4290 u114 114)⟩,⟨⟨(R u1 Z819 1),(R (R Z5581 u93 93) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1960 102),Z6612,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3319,(R Z4602 u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4901 u120 120) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z5832 u120 120),Z1103,Z1103⟩,⟨Z2249,(R Z7075 u80 80),Z2249,Z2249⟩,Z3609⟩,⟨⟨(R u71 Z332 71),(R (R Z5338 u93 93) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,Z6116,Z1341,Z1341⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7568 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3866⟩,⟨⟨(R (R Z595 u75 75) u80 80),Z5484,(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6380,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 Z2949 121),(R Z4362 u124 124)⟩,⟨⟨(R Z887 u20 20),(R Z5623 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1993 7),Z6717,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3357,(R (R Z4702 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5229 u93 93) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2304 46),(R (R Z7205 u28 28) u75 75),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3661⟩,⟨⟨(R u71 Z366 71),(R (R Z5379 u106 106) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1434 84),(R Z6188 u75 75),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2632,(R Z7759 u28 28),Z2632,Z2632⟩,Z3998⟩,⟨⟨(R u78 Z684 78),(R Z5514 u93 93),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u100 Z1849 100),(R Z6454 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z3018,(R Z4408 u93 93)⟩,⟨⟨Z943,(R (R Z5645 u115 115) u124 124),Z943,Z943⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6763 u75 75),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3415,(R Z4793 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5270 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1203 u20 20),Z5984,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u63 Z2420 63),(R (R Z7254 u28 28) u75 75),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3762⟩,⟨⟨(R Z465 u14 14),(R Z5423 u93 93),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u31 Z1564 31),Z6248,(R u31 Z1564 31),(R u31 Z1564 31)⟩,(R u126 (R u102 Z2806 102) 126),Z4222⟩,⟨⟨(R u7 Z723 7),(R (R Z5560 u93 93) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1885,Z6518,Z1885,Z1885⟩,(R u126 Z3195 126),(R Z4463 u124 124)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5770 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u57 Z2102 57),Z6818,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3472,(R Z4819 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4870 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1072,(R Z5803 u114 114),Z1072,Z1072⟩,⟨Z2226,(R Z6961 u28 28),Z2226,Z2226⟩,Z3548⟩,⟨⟨(R u71 Z319 71),(R Z5321 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),Z6052,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2467 46),(R (R Z7445 u28 28) u80 80),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3830⟩,⟨⟨Z555,(R (R Z5468 u106 106) u115 115),Z555,Z555⟩,⟨(R u1 Z1668 1),(R Z6336 u80 80),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R Z2875 u120 120) u127 127),(R Z4306 u124 124)⟩,⟨⟨(R u1 Z828 1),(R Z5609 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1969 102),Z6636,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3326,(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5212 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1124,(R Z5839 u114 114),Z1124,Z1124⟩,⟨Z2258,Z7155,Z2258,Z2258⟩,Z3619⟩,⟨⟨(R u7 Z336 7),Z5345,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1389 u95 95),Z6128,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u57 Z2518 57),(R Z7591 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3881⟩,⟨⟨Z599,(R (R Z5494 u114 114) u115 115),Z599,Z599⟩,⟨Z1779,Z6406,Z1779,Z1779⟩,(R u121 Z2954 121),(R (R Z4382 u93 93) u106 106)⟩,⟨⟨Z895,(R Z5630 u124 124),Z895,Z895⟩,⟨(R u71 Z2007 71),(R Z6738 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3375,Z4769⟩⟩,⟨⟨⟨Z141,(R (R Z5233 u93 93) u124 124),Z141,Z141⟩,⟨(R u71 Z1158 71),Z5958,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2344 u110 110),(R (R Z7217 u28 28) u75 75),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3689⟩,⟨⟨(R u1 Z389 1),(R Z5394 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6196 u28 28) u75 75),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2735,Z7827,Z2735,Z2735⟩,Z4022⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z5518 u93 93) u120 120),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u100 Z1853 100),Z6476,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z3022 57),(R Z4430 u106 106)⟩,⟨⟨(R u84 Z997 84),(R Z5754 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6786 u80 80),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3425,(R Z4803 u106 106)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z5275 u106 106) u124 124),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1209 84),(R Z5992 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2432,(R Z7274 u75 75),Z2432,Z2432⟩,Z3778⟩,⟨⟨(R u78 Z478 78),(R Z5427 u93 93),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z6272,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,Z2826,(R Z4242 u120 120)⟩,⟨⟨Z764,(R (R Z5564 u93 93) u124 124),Z764,Z764⟩,⟨Z1897,(R Z6538 u28 28),Z1897,Z1897⟩,(R u126 Z3201 126),(R (R Z4568 u106 106) u114 114)⟩,⟨⟨(R u84 Z1013 84),(R (R Z5775 u106 106) u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2128 121),(R Z6844 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3498,(R Z4828 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23775 ok23775)
