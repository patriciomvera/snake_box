import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s26512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026915282369413164) (lf 90117) (lf 90117)) (node (lf 8264866511433774596240) (lf 9150449837458353291292) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7047028807) (lf 1026940568519524410) (lf 7047028807) (lf 7047028807)) (node (lf 1144046262788341966) (lf 8781532959386884407304) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 352267) (lf 126450682773515) (lf 352267) (lf 352267)) (node (lf 1908913) (lf 7822284272944942678060) (lf 1908913) (lf 1908913)) (node (lf 1745107) (lf 954875276826345544) (lf 1745107) (lf 1745107)) (node (lf 3318163) (lf 7969714097152671875092) (lf 3318163) (lf 3318163))) (node (node (lf 46732801155093) (lf 1117019160485757030) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 9150449850652492824628) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 8486529217773582450784) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391803) (lf 1044923081460072480) (lf 3391803) (lf 3391803))) (node (node (lf 85232590957989897410068490) (lf 1080947480969412632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244511) (lf 954863182198407222) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029942616103) (lf 5903651732698609958920) (lf 61029942616103) (lf 61029942616103)) (node (lf 3252619) (lf 1071975465952673862) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 954862086109429812) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 8855355975473992138780) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1117024657037197370) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 6124985642184786214924) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 1080969473014235200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288703019) (lf 1116987273641525292) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522401300) (lf 1026940568519524424) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162383) (lf 7010456384819777716246) (lf 3162383) (lf 3162383))) (node (node (lf 7822230220957885309074) (lf 8264843990133075312664) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11437512784544503578662) (lf 8855355988668131672116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321375) (lf 1117019159479009382) (lf 15101321375) (lf 15101321375)) (node (lf 3375437) (lf 8560262117887677497380) (lf 3375437) (lf 3375437))) (node (node (lf 88521223348365) (lf 9150611964845915668504) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371810785588483047582) (lf 8855419040162426601526) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1108016365787996326) (lf 7453205256490795139080) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 83571943604235))) (node (node (node (lf 2483134469) (lf 1080962875944468532) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 7084360466799689891884) (lf 15369347237) (lf 15369347237)) (node (lf 13758980237) (lf 918839884214009920) (lf 13758980237) (lf 13758980237)) (node (lf 7986798647) (lf 7010483400919983849484) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 136348770959432) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 819754092120686644) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568621060246) (lf 1144039658134208584) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3162395) (lf 8560145016600784257046) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768341) (lf 7822230218754297856024) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499317) (lf 8486529193584326639668) (lf 1499317) (lf 1499317)) (node (lf 123709958062240) (lf 630578719320277000) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244383) (lf 8781505956480817807402) (lf 3244383) (lf 3244383))) (node (node (lf 6375858207) (lf 7822230220953321111580) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 954868679756480570) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 7231871349203642138632) (lf 15638257893) (lf 15638257893)) (lf 864774700399067160))) (node (node (node (lf 73735) (lf 1035927979182309430) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 819749697295401004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 8855446067257749012544) (lf 16040845519) (lf 16040845519)) (node (lf 136905708339416) (lf 972854491232124940) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 5570224147) (lf 1117012563684425818) (lf 5570224147) (lf 5570224147)) (node (lf 16174686383) (lf 1008905279020417076) (lf 16174686383) (lf 16174686383)) (node (lf 16711885013) (lf 8855464088253328293964) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 882790194058133530) (lf 3227943) (lf 3227943))) (node (node (lf 10268893321) (lf 1080947480969297944) (lf 10268893321) (lf 10268893321)) (node (lf 3959840795) (lf 954863182198292534) (lf 3959840795) (lf 3959840795)) (node (lf 55531981545509) (lf 8191020976244990836744) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457383) (lf 8560172060188781084734) (lf 3457383) (lf 3457383))) (node (node (lf 53330676293657) (lf 85766739279900) (lf 53330676293657) (lf 53330676293657)) (node (lf 954875284410613892) (lf 131948912115770) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876141) (lf 792708305905909768) (lf 1876141) (lf 1876141)) (lf 85771235573788)))) (node (node (node (node (lf 155659) (lf 1080958477897957420) (lf 155659) (lf 155659)) (node (lf 8265006124671490523280) (lf 981870486714122268) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 57729259986953) (lf 1080987063388209210) (lf 57729259986953) (lf 57729259986953)) (node (lf 9372026984762097385646) (lf 1044909887320539144) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1400971) (lf 131950724382778) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 864785693569187884) (lf 58827831877675) (lf 58827831877675)) (node (lf 1794259) (lf 1080976068271767624) (lf 1794259) (lf 1794259)) (node (lf 3514795) (lf 747678906701889556) (lf 3514795) (lf 3514795))) (node (node (lf 99516339626131) (lf 136348770959466) (lf 99516339626131) (lf 99516339626131)) (node (lf 819754100241744018) (lf 981883680853655604) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 120410617757850) (lf 9371972933313251541088) (lf 120410617757850) (lf 120410617757850)) (node (lf 3547567) (lf 7453250307880231714852) (lf 3547567) (lf 3547567))) (node (node (lf 711654513434574986) (lf 8265060162915189489688) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823216705591) (lf 100062672257078) (lf 69823216705591) (lf 69823216705591)) (node (lf 65427854647335) (lf 7010456377123196321800) (lf 65427854647335) (lf 65427854647335)) (node (lf 3449251) (lf 8781695132953935151192) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 1008905281637974068) (lf 1335435) (lf 1335435)) (node (lf 29140078338083) (lf 8855446047466539712540) (lf 29140078338083) (lf 29140078338083)) (node (lf 927853687049044106) (lf 954868679756546112) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 7231790286609372577804) (lf 2023635) (lf 2023635))) (node (node (lf 1216014782356865030) (lf 116557292929096) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 3288703013) (lf 918828889097732140) (lf 3288703013) (lf 3288703013)) (node (lf 118761551708356) (lf 1117012562409111624) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293455) (lf 720658408449245206) (lf 3293455) (lf 3293455))) (node (node (lf 30238247673875) (lf 6641602569237720039448) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388647) (lf 8412670159695316156468) (lf 12282388647) (lf 12282388647)) (node (lf 17114587355) (lf 1144050653250650218) (lf 17114587355) (lf 17114587355)) (node (lf 3342673) (lf 792724798580326438) (lf 3342673) (lf 3342673))) (node (node (lf 86321998758028) (lf 9372062965723380514840) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356162593) (lf 8486529194683838267446) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755045) (lf 8781370829800298774536) (lf 66527500755045) (lf 66527500755045)) (lf 123154362793995))) (node (node (node (lf 4630814725) (lf 100059450884107) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 8043591158634331406380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 647243) (lf 8265096213702441074752) (lf 647243) (lf 647243)) (node (lf 17114783975) (lf 8560009903114404757516) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731940489) (lf 1026932874287022156) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 7822239241346715402292) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 1144040757645852744) (lf 1777753) (lf 1777753)) (node (lf 3293467) (lf 909809593067552790) (lf 3293467) (lf 3293467))) (node (node (lf 48930482233367) (lf 9150395792063801491480) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499289) (lf 9371972909123995729972) (lf 1499289) (lf 1499289)) (node (lf 1859683) (lf 8781280757807751200776) (lf 1859683) (lf 1859683)) (node (lf 3375457) (lf 1071950177185087530) (lf 3375457) (lf 3375457))) (node (node (lf 14966595743) (lf 8855247889082935050268) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 1035933474257109050) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016101) (lf 8191102041038283653128) (lf 16712016101) (lf 16712016101)) (lf 954846692946640920))) (node (node (node (lf 1122439) (lf 1144014369970962486) (lf 1122439) (lf 1122439)) (node (lf 15637733541) (lf 918828887084318764) (lf 15637733541) (lf 15637733541)) (node (lf 6510190665) (lf 1026926275271098432) (lf 6510190665) (lf 6510190665)) (node (lf 1720444884563640382) (lf 675621312663830548) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161191059) (lf 1035951068658057312) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 1080962874132086836) (lf 16174686381) (lf 16174686381)) (node (lf 16711884953) (lf 8412724220483030745172) (lf 16711884953) (lf 16711884953)) (node (lf 3162411) (lf 738678304516898848) (lf 3162411) (lf 3162411))) (node (node (lf 10805780629) (lf 7822284261949826400280) (lf 10805780629) (lf 10805780629)) (node (lf 532539) (lf 1116992771199549494) (lf 532539) (lf 532539)) (node (lf 1603336999258325028) (lf 5903633718300100444168) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441003) (lf 8560262132181328658494) (lf 3441003) (lf 3441003))) (node (node (lf 10625756967207516209176) (lf 1026906483658801180) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1026937276964839556) (lf 1008918473160097850) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856929895) (lf 7231979435594699227144) (lf 62129856929895) (lf 62129856929895)) (lf 954848892238331932)))) (node (node (node (node (lf 548883) (lf 98959939239947) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 85769021095964) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 1080989262411497530) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856913457) (lf 8191327221019652587528) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887797112474035109892) (lf 139647305891898) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 10994736881380117200906) (lf 918828887084433452) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698569875) (lf 1008922871206674504) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 7969849205141493235732) (lf 3211529) (lf 3211529))) (node (node (lf 117108525703317) (lf 1144050654123114616) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387137825643986964) (lf 98963160629300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913153249393756454942) (lf 8855473108646722584676) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211591) (lf 8560081973902582349860) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 8412670144302153367576) (lf 1286173) (lf 1286173)) (node (lf 140200686117039) (lf 8412634131997808754742) (lf 140200686117039) (lf 140200686117039)) (node (lf 128108608643239) (lf 8191047997842755108872) (lf 128108608643239) (lf 128108608643239)) (lf 3187075))) (node (node (node (lf 1597603) (lf 1026919680415924276) (lf 1597603) (lf 1597603)) (node (lf 10773348927599370608674) (lf 8855464061865049227292) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1679437) (lf 1035933474257174592) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 8191020978444014092300) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 123154362794056) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 9371900847131911159852) (lf 11611234469) (lf 11611234469)) (node (lf 14967054547) (lf 123152416637000) (lf 14967054547) (lf 14967054547)) (node (lf 3277077) (lf 738672806958759958) (lf 3277077) (lf 3277077))) (node (node (lf 10256632915856673923078) (lf 7822194189957278826520) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12282290327) (lf 9371900851529957670964) (lf 12282290327) (lf 12282290327)) (node (lf 9371954918371161129118) (lf 5682227753418909384712) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473749) (lf 882796791127900198) (lf 3473749) (lf 3473749))) (node (node (lf 2214846487) (lf 7084324429206577840156) (lf 2214846487) (lf 2214846487)) (node (lf 12953460897) (lf 1035927976967716918) (lf 12953460897) (lf 12953460897)) (node (lf 66527500755017) (lf 7231862342004387381256) (lf 66527500755017) (lf 66527500755017)) (lf 702645114081869848))) (node (node (node (lf 13221568645) (lf 864791188308672523) (lf 13221568645) (lf 13221568645)) (node (lf 1324114369164140550) (lf 810742498040643628) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 5302214727) (lf 9150539929242110165056) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 747674508655378444) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879587985) (lf 1117004867103031372) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 819754095341912116) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 1117024657037197384) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 8560289131788860375062) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233353) (lf 819738699897421848) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482905) (lf 1080962874132480052) (lf 1482905) (lf 1482905)) (node (lf 6913024067) (lf 6051198663690790535176) (lf 6913024067) (lf 6913024067)) (node (lf 3514795) (lf 8560145030894435418160) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 7084369465202851627036) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 1144019866924613690) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545429098570) (lf 7010528434717234380808) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1026904286984699928))) (node (node (node (lf 1188963496369373188) (lf 9328721978) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1368201) (lf 1026915279751823404) (lf 1368201) (lf 1368201)) (node (lf 1513262256589733960) (lf 1035933474525855808) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 140204243271870) (lf 7231817312605183361044) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013756563) (lf 1035953267949748324) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 7527136372163099492404) (lf 16174817457) (lf 16174817457)) (node (lf 1794139) (lf 9150611997831264501844) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 8560081971703559094304) (lf 3178801) (lf 3178801))) (node (node (lf 119307817394313) (lf 9150449835259330035736) (lf 119307817394313) (lf 119307817394313)) (node (lf 532533) (lf 8265006136212335362102) (lf 532533) (lf 532533)) (node (lf 15638241477) (lf 6493929528659879837704) (lf 15638241477) (lf 15638241477)) (node (lf 3309935) (lf 1044942872669372484) (lf 3309935) (lf 3309935))) (node (node (lf 106113677893785) (lf 1144000075715264540) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217785703672605851654) (lf 1117004865827602490) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503521126143666995278) (lf 8191210127429340741640) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1116978478823964700)))) (node (node (node (node (lf 1138821) (lf 98960878764043) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 8265060165114212745244) (lf 12013838499) (lf 12013838499)) (node (lf 7047028745) (lf 1080990361923141690) (lf 7047028745) (lf 7047028745)) (node (lf 16175194345) (lf 5534689831825006821388) (lf 16175194345) (lf 16175194345))) (node (node (lf 112710479126669) (lf 1008911878707740736) (lf 112710479126669) (lf 112710479126669)) (node (lf 94569476931722) (lf 1026915279751938092) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531272257522516036) (lf 1080980466318344264) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326217) (lf 972858889278636052) (lf 3326217) (lf 3326217))) (node (node (lf 117110136348821) (lf 702645108646051864) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 7822338320538517733428) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 1117018059967381604) (lf 15101321435) (lf 15101321435)) (node (lf 3342663) (lf 8560145024297365651492) (lf 3342663) (lf 3342663))) (node (node (lf 18143888187405) (lf 8412724187497681911832) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 954863183674900534) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108016365787996386) (lf 6493974564656153624584) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 98963160465419) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 9150666010240467468316) (lf 12148056227) (lf 12148056227)) (node (lf 5167947789) (lf 1144019866924679232) (lf 5167947789) (lf 5167947789)) (node (lf 8121147495) (lf 7010456379322219577356) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 126450682888203) (lf 1695883) (lf 1695883)) (node (lf 11611185293) (lf 9150611975841031946284) (lf 11611185293) (lf 11611185293)) (node (lf 16577667223) (lf 1035953265466703944) (lf 16577667223) (lf 16577667223)) (node (lf 3277079) (lf 792716002487304214) (lf 3277079) (lf 3277079))) (node (node (lf 12282159251) (lf 810731499703140376) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 1008905279691817012) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288929) (lf 6272523563778688778248) (lf 6510288929) (lf 6510288929)) (node (lf 3440987) (lf 1044926379994955814) (lf 3440987) (lf 3440987))) (node (node (lf 4228112411) (lf 810733698726395932) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 9372026953419035902006) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642313) (lf 8560027915313891016712) (lf 66528037642313) (lf 66528037642313)) (lf 810731505138958360))) (node (node (node (lf 11074183301) (lf 981884783385329718) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 819749694074175532) (lf 12282355879) (lf 12282355879)) (node (lf 7449731143) (lf 9150566950839874437184) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 7231979437793722482700) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1812111379) (lf 1117009264881107028) (lf 1812111379) (lf 1812111379)) (node (lf 167133284139057) (lf 98960878813236) (lf 167133284139057) (lf 167133284139057)) (node (lf 53332287234073) (lf 9150539935839179931724) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260709) (lf 8560009910810986151962) (lf 3260709) (lf 3260709))) (node (node (lf 88520954929301) (lf 83567716024344) (lf 88520954929301) (lf 88520954929301)) (node (lf 2039961) (lf 9372026952319524274228) (lf 2039961) (lf 2039961)) (node (lf 15504007363) (lf 7231790284410349322248) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 8560262124484747264048) (lf 3457381) (lf 3457381))) (node (node (lf 53328528793625) (lf 819740901202378780) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377247941) (lf 123151745351738) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974501) (lf 8191120055436793167880) (lf 1974501) (lf 1974501)) (lf 1116976279532273688))) (node (node (node (lf 684626317392527492) (lf 119852807700491) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879620745) (lf 1116987273641410604) (lf 11879620745) (lf 11879620745)) (node (lf 1728595) (lf 1144019866924957760) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 7010483405318030360596) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 1117018061242564708) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 8412580087702768582708) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 8412724223781565628506) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391797) (lf 882793492593016864) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 981868287690866712) (lf 1269787) (lf 1269787)) (node (lf 434205) (lf 8855301946572114755638) (lf 434205) (lf 434205)) (node (lf 1044961022799544484) (lf 7453160220494521352200) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359091) (lf 8560289157077627813956) (lf 3359091) (lf 3359091))) (node (node (lf 123708011454621) (lf 8265006121918684200988) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964805) (lf 116555346772026) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203907735759) (lf 7453367386077380771848) (lf 140203907735759) (lf 140203907735759)) (lf 94567328596012))))) (node (node (node (node (node (lf 155653) (lf 1035922479140667403) (lf 155653) (lf 155653)) (node (lf 8265006124671624773784) (lf 9371810766343270563868) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4899528713) (lf 1117012562409111610) (lf 4899528713) (lf 4899528713)) (node (lf 1144046262788341934) (lf 909801896486158344) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 614411) (lf 126453166161978) (lf 614411) (lf 614411)) (node (lf 1908873) (lf 8043645201829859950636) (lf 1908873) (lf 1908873)) (node (lf 14698586323) (lf 981896874993221704) (lf 14698586323) (lf 14698586323)) (node (lf 3326211) (lf 8191075026037589147668) (lf 3326211) (lf 3326211))) (node (node (lf 46732801187861) (lf 1117019160754192486) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 9371810779537410097204) (lf 12148170899) (lf 12148170899)) (node (lf 122060489244874) (lf 1026943867457142880) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162431) (lf 8560262115688654241824) (lf 3162431) (lf 3162431))) (node (node (lf 87421711769747) (lf 1116976278525247512) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956091) (lf 981884780365283382) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273252903) (lf 6125012661583527231496) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375481) (lf 1044957166320730182) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335431) (lf 954862086377865268) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 8412670146501176623132) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 1144046255204073530) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 6272559594774731063308) (lf 679987) (lf 679987))) (node (node (lf 7527046280383705464964) (lf 1116998270033264704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 1144008871808401452) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 1035947767908483144) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211535) (lf 693636810684973078) (lf 3211535) (lf 3211535))) (node (node (lf 7822230218758660702340) (lf 8412417942723020161048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578646) (lf 9150503893848021368884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862863) (lf 9150666050922397696102) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490125) (lf 8781623046772594769956) (lf 3490125) (lf 3490125))) (node (node (lf 720662262378037388) (lf 9371972893730832941080) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1144019320927797406) (lf 8412724203990356328502) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1108016365720846502) (lf 7969714090555602108424) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 100064618266635))) (node (node (node (lf 4630618117) (lf 1116991671687872523) (lf 4630618117) (lf 4630618117)) (node (lf 12148056197) (lf 810742495758942252) (lf 12148056197) (lf 12148056197)) (node (lf 13758931085) (lf 8855355995265201438784) (lf 13758931085) (lf 13758931085)) (node (lf 17114800375) (lf 7231844329804901122060) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695903) (lf 139647037456456) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 7084369478396991160372) (lf 16040468655) (lf 16040468655)) (node (lf 135254427451542) (lf 126450951569480) (lf 135254427451542) (lf 135254427451542)) (node (lf 3195163) (lf 882787995034877974) (lf 3195163) (lf 3195163))) (node (node (lf 13745439023113) (lf 8264952076524132401176) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581239) (lf 1026919678201331764) (lf 1581239) (lf 1581239)) (node (lf 15101313184) (lf 7453115184498247565320) (lf 15101313184) (lf 15101313184)) (node (lf 3277151) (lf 882798990151155754) (lf 3277151) (lf 3277151))) (node (node (lf 10805829787) (lf 8264952078723155656732) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 981890277923356730) (lf 15235326147) (lf 15235326147)) (node (lf 16175145191) (lf 747672309632122888) (lf 16175145191) (lf 16175145191)) (lf 83571943997464))) (node (node (node (lf 188423) (lf 1080963975187660854) (lf 188423) (lf 188423)) (node (lf 11879637157) (lf 9371765739143089799212) (lf 11879637157) (lf 11879637157)) (node (lf 5302231113) (lf 9150593972437638709312) (lf 5302231113) (lf 5302231113)) (node (lf 2089087) (lf 8560262104693537964044) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 1144034161180262490) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 1026919677798334516) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564368537) (lf 9150611993433217990732) (lf 14564368537) (lf 14564368537)) (node (lf 3260711) (lf 8560172040397571784730) (lf 3260711) (lf 3260711))) (node (node (lf 119307280507017) (lf 1116976278525132824) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959775259) (lf 1008906378532044854) (lf 3959775259) (lf 3959775259)) (node (lf 57731139018789) (lf 8559955857719852957704) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309929) (lf 972881979022819390) (lf 3309929) (lf 3309929))) (node (node (lf 10625612834976808796184) (lf 918820090991296540) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1026932878448541828) (lf 136347495497786) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1679533) (lf 7453277314084833198088) (lf 1679533) (lf 1679533)) (lf 864776899690758172)))) (node (node (node (node (lf 286731) (lf 1116987274916986924) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 1008892084880998428) (lf 1335331) (lf 1335331)) (node (lf 5973286981) (lf 1117015860944044090) (lf 5973286981) (lf 5973286981)) (node (lf 1144045712428351662) (lf 1071931485487415304) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1663115) (lf 136347495383051) (lf 1663115) (lf 1663115)) (node (lf 58827831861283) (lf 8855301941074556616748) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728707) (lf 1117004865827602504) (lf 1728707) (lf 1728707)) (node (lf 3547567) (lf 7010528441314304147476) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670547) (lf 1117024658043895920) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 1008905279020531764) (lf 1482805) (lf 1482805)) (node (lf 999919527894007962) (lf 1117015860944126048) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178821) (lf 8560054952304818077732) (lf 3178821) (lf 3178821))) (node (node (lf 8043492070650799079562) (lf 8412634115505134338072) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732696719620923932702) (lf 1080963973643829302) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 108203214782563847118798918) (lf 7231817306008113594376) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473785))) (node (node (node (lf 1597579) (lf 1008905279020367883) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 9150593952646429409308) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982156300426) (lf 981890277923422272) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023603) (lf 666609715362562060) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 116557561364552) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 9371864818334892130348) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761551708308) (lf 1144034160575987784) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326223) (lf 7969714098252183502870) (lf 3326223) (lf 3326223))) (node (node (lf 30238650343447) (lf 774702702684110872) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388631) (lf 954862084163272756) (lf 12282388631) (lf 12282388631)) (node (lf 14967070879) (lf 9372063014101892137072) (lf 14967070879) (lf 14967070879)) (node (lf 3375445) (lf 855775193363628070) (lf 3375445) (lf 3375445))) (node (node (lf 87971467526284) (lf 6641602571436743295004) (lf 87971467526284) (lf 87971467526284)) (node (lf 12953575601) (lf 1026920777712959542) (lf 12953575601) (lf 12953575601)) (node (lf 57731273498697) (lf 6272631650169745866760) (lf 57731273498697) (lf 57731273498697)) (lf 131950455947275))) (node (node (node (lf 9463472261) (lf 100064886734902) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 8264952087519248678956) (lf 1368103) (lf 1368103)) (node (lf 647239) (lf 8412670166292385923136) (lf 647239) (lf 647239)) (node (lf 2089207) (lf 7010501415318493364236) (lf 2089207) (lf 2089207))) (node (node (lf 10805715085) (lf 1026932874555457612) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 8264961099116549947444) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332425) (lf 131948912394312) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178785) (lf 972859988790263830) (lf 3178785) (lf 3178785))) (node (node (lf 48929945346057) (lf 9371756720948718764056) (lf 48929945346057) (lf 48929945346057)) (node (lf 2039991) (lf 8855473082258443518004) (lf 2039991) (lf 2039991)) (node (lf 6913040483) (lf 5534689829625983565832) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 8560262121186212380714) (lf 3408225) (lf 3408225))) (node (node (lf 10671579287) (lf 9150395794262824747036) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 105560230330426) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712081641) (lf 8560036922513145774088) (lf 16712081641) (lf 16712081641)) (lf 954846693215076376))) (node (node (node (lf 1237127) (lf 105557411708939) (lf 1237127) (lf 1237127)) (node (lf 1450151) (lf 954857684640153644) (lf 1450151) (lf 1450151)) (node (lf 7583932489) (lf 8855464081656258527296) (lf 7583932489) (lf 7583932489)) (node (lf 1720444884563509310) (lf 8559964871516177481748) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403111059) (lf 1080987064931844192) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 1116991671687921716) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 9150593983432754987092) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195179) (lf 747685503771656224) (lf 3195179) (lf 3195179))) (node (node (lf 10268876937) (lf 8265006119719660945432) (lf 10268876937) (lf 10268876937)) (node (lf 483381) (lf 864791188845625398) (lf 483381) (lf 483381)) (node (lf 1603338648727093284) (lf 6051207670890045292552) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457387) (lf 8781695118660283990078) (lf 3457387) (lf 3457387))) (node (node (lf 106113677910173) (lf 85769020981276) (lf 106113677910173) (lf 106113677910173)) (node (lf 56629748359235) (lf 1026932871938015290) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826572574827) (lf 855758700689211400) (lf 69826572574827) (lf 69826572574827)) (lf 1008892087498440732)))) (node (node (node (node (lf 548899) (lf 98965375107124) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 1080949679992668188) (lf 6644097059) (lf 6644097059)) (node (lf 57729259970569) (lf 1117018059967332410) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584210993) (lf 8560262102494514708488) (lf 7584210993) (lf 7584210993))) (node (node (lf 9887797121270128132100) (lf 105562176553024) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 783720904639398026) (lf 954857684640268332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 1026937269984591944) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 8560145015501272629268) (lf 3227913) (lf 3227913))) (node (node (lf 117110136316053) (lf 6346382606463792283672) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170901) (lf 1080962874132201524) (lf 12148170901) (lf 12148170901)) (node (lf 105785658228184424664121374) (lf 9150621013826612281444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227975) (lf 7231979450987862016036) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236565) (lf 954846691000483864) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117023) (lf 918834386655871030) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805726957799) (lf 8559982879317617229832) (lf 135805726957799) (lf 135805726957799)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 1035926877187244039) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 9150611967044938924060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167996997) (lf 105560230395968) (lf 5167996997) (lf 5167996997)) (node (lf 135255098540210) (lf 8559955859918876213260) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695889) (lf 125353386082376) (lf 1695889) (lf 1695889)) (node (lf 11611234445) (lf 9150593961442522431532) (lf 11611234445) (lf 11611234445)) (node (lf 14564352151) (lf 1080987063388209224) (lf 14564352151) (lf 14564352151)) (node (lf 3162391) (lf 747680006213517334) (lf 3162391) (lf 3162391))) (node (node (lf 10256632915856606773254) (lf 8264916047727113371672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16577388711) (lf 8412697181293080428596) (lf 16577388711) (lf 16577388711)) (node (lf 1843297) (lf 5903588682303826657288) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 909818389160575014) (lf 3490133) (lf 3490133))) (node (node (lf 4228128799) (lf 774704902646890524) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 8855473083357955145782) (lf 106115624206496) (lf 106115624206496)) (node (lf 66528037642341) (lf 738665110377365512) (lf 66528037642341) (lf 66528037642341)) (lf 774702707851493400))) (node (node (node (lf 10000375941) (lf 864791193341919286) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 8855247897879028072492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6375989323) (lf 9371900858127027437632) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 8560054939110678544396) (lf 2023607) (lf 2023607))) (node (node (lf 792721505079361672) (lf 1008922873824018516) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62126769446957) (lf 9150404814656219037748) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972287513) (lf 1144046255204073544) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178789) (lf 7010483408616565243930) (lf 3178789) (lf 3178789))) (node (node (lf 10330573011789929414664) (lf 7822239225953552613400) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2039989) (lf 1116991671688314932) (lf 2039989) (lf 2039989)) (node (lf 15504023779) (lf 6124985639985762959368) (lf 15504023779) (lf 15504023779)) (node (lf 3375461) (lf 882802288686039088) (lf 3375461) (lf 3375461))) (node (node (lf 14966579351) (lf 819740898920677404) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 112155286896698) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098538) (lf 7231889363602151653384) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1035911486239457304))) (node (node (node (lf 9740205143286557491204) (lf 112155286781959) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1908903) (lf 1035922479140782124) (lf 1908903) (lf 1908903)) (node (lf 1513271052682756168) (lf 8855473088855513284672) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 140204243140798) (lf 693635711173345300) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14161240211) (lf 1080989263955099748) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 7822284277342989189172) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 9371972926716181774420) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 855771894828744736) (lf 3211569) (lf 3211569))) (node (node (lf 14563942553) (lf 9371810764144247308312) (lf 14563942553) (lf 14563942553)) (node (lf 532525) (lf 8412580088802280210486) (lf 532525) (lf 532525)) (node (lf 15638241445) (lf 7010438362724686807048) (lf 15638241445) (lf 15638241445)) (node (lf 3408241) (lf 8560199085085080240196) (lf 3408241) (lf 3408241))) (node (node (lf 123705863938201) (lf 864776895194464284) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736546106405347334) (lf 1144026463994478650) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13503584177088541540430) (lf 8560145008904202862600) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 810742494416699403)))) (node (node (node (node (lf 1204357) (lf 98965375221812) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 8412634117704157593628) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1117019159478976570) (lf 1663051) (lf 1663051)) (node (lf 132507124957360) (lf 5682263784414951669772) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 95118293049477) (lf 1026926277485690944) (lf 95118293049477) (lf 95118293049477)) (node (lf 95668988559498) (lf 1035922479140896812) (lf 95668988559498) (lf 95668988559498)) (node (lf 1531272257522515988) (lf 1117009263874179144) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178765) (lf 999880487445512212) (lf 3178765) (lf 3178765))) (node (node (lf 117110136283269) (lf 7084252369413516525592) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 8265060178308352278580) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202833862875) (lf 9150666049822886068324) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195211) (lf 882795691616272420) (lf 3195211) (lf 3195211))) (node (node (lf 88521223397525) (lf 8855446045267516456984) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287656622) (lf 8855392018564662329398) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9076870068535266394278) (lf 7010483398720960593928) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408255))) (node (node (node (lf 2483101701) (lf 98965375500340) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 9372062967922403770396) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495237412451287052) (lf 7822338327135587500096) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147447) (lf 7231817308207136849932) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 126453166161992) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 1035922479409578028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967005335) (lf 125351439925320) (lf 14967005335) (lf 14967005335)) (node (lf 3293463) (lf 855766397270605846) (lf 3293463) (lf 3293463))) (node (node (lf 12282224791) (lf 7084360455804573614104) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 8855446060660679245876) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457315872) (lf 6493884492663606050824) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473755) (lf 8560081977201117233194) (lf 3473755) (lf 3473755))) (node (node (lf 6375596059) (lf 7084360458003596869660) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 9372062982216054931510) (lf 5570617411) (lf 5570617411)) (node (lf 13282160193960349040712) (lf 8781388844198808289288) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 819738704125280280))) (node (node (node (lf 13221666949) (lf 1008906381149601846) (lf 13221666949) (lf 13221666949)) (node (lf 15503581351) (lf 7084369473998944649260) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 9371927879724791709760) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 7969849200743446724620) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3422724115) (lf 1117009265149542484) (lf 3422724115) (lf 3422724115)) (node (lf 11879702701) (lf 918833285130829876) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769369) (lf 8412724216084984234060) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309861) (lf 747682205236772890) (lf 3309861) (lf 3309861))) (node (node (lf 10268893333) (lf 954846689523875864) (lf 10268893333) (lf 10268893333)) (node (lf 1116998272919437464) (lf 864791188308705334) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 15504007331) (lf 666607516339306504) (lf 15504007331) (lf 15504007331)) (node (lf 3506533) (lf 8781623053369664536624) (lf 3506533) (lf 3506533))) (node (node (lf 35736342732825) (lf 8855256896282189807644) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289221) (lf 125351037042746) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974477) (lf 8781415865796572561416) (lf 1974477) (lf 1974477)) (lf 1143997877296545816))) (node (node (node (lf 1138699) (lf 123154631229498) (lf 1138699) (lf 1138699)) (node (lf 1351817) (lf 1144008871808286764) (lf 1351817) (lf 1351817)) (node (lf 6107603027) (lf 9150666030031676768320) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 7231844334202947633172) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 126453166194790) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 8486367063997741006900) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 8486529214475047567450) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522869) (lf 8781532972581023940640) (lf 3522869) (lf 3522869))) (node (node (lf 50031738724379) (lf 1008889885857742872) (lf 50031738724379) (lf 50031738724379)) (node (lf 368669) (lf 9150449851752004452406) (lf 368669) (lf 368669)) (node (lf 1892455) (lf 7969669054559328321544) (lf 1892455) (lf 1892455)) (node (lf 3391859) (lf 8781695121958818873412) (lf 3391859) (lf 3391859))) (node (node (lf 123708011454617) (lf 8412580074508629049372) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259987013) (lf 1080980466318344250) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735727) (lf 7969876220142187741192) (lf 140203907735727) (lf 140203907735727)) (lf 94562832187403))))) (node (node (node (node (node (lf 286725) (lf 1080958477629521964) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 918820090991411228) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57730333745223) (lf 1026943867054456890) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080995317645164718) (lf 972852292208869384) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1155211) (lf 7114014731) (lf 1155211) (lf 1155211)) (node (lf 1044931881714614408) (lf 8412580083304722071596) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14295916739) (lf 1026932871938015304) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 8560009907512451268628) (lf 3350935) (lf 3350935))) (node (node (lf 83418980732527781374738436) (lf 1144040758518464614) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388643) (lf 918833285130944564) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244826) (lf 8855464099248444571744) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277119) (lf 747687702794911780) (lf 3277119) (lf 3277119))) (node (node (lf 120407194837147) (lf 1143997876692123672) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356211743) (lf 1008906378532159542) (lf 35738356211743) (lf 35738356211743)) (node (lf 56631493189671) (lf 6272586614173472079880) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408249) (lf 1071984262045827142) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597575) (lf 981883680853491723) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 8412697168098940895260) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 1144050653250650170) (lf 120410416439491) (lf 120410416439491)) (node (lf 1666396739890462770) (lf 6493920523659648335884) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253963) (lf 112159246352456) (lf 253963) (lf 253963)) (node (lf 3020251173) (lf 7822338316140471222316) (lf 3020251173) (lf 3020251173)) (node (lf 119311307530389) (lf 119853881704520) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244303) (lf 8191048005539336503318) (lf 3244303) (lf 3244303))) (node (node (lf 7822230220957885309060) (lf 702645111867277336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11437512780695877238806) (lf 9371864822732938641460) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862815) (lf 9372063008604333998182) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178833) (lf 7453250308979743342630) (lf 3178833) (lf 3178833))) (node (node (lf 87971467575444) (lf 1116976278525526040) (lf 87971467575444) (lf 87971467575444)) (node (lf 1581121) (lf 9150593966940080570422) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 8191075019440519381000) (lf 1908841) (lf 1908841)) (lf 9060286475))) (node (node (node (lf 2483200005) (lf 1116991672963498036) (lf 2483200005) (lf 2483200005)) (node (lf 15369412773) (lf 7527082324569524437036) (lf 15369412773) (lf 15369412773)) (node (lf 112713499443340) (lf 9150503900445091135552) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130791) (lf 720652910891106316) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 954875280248963148) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 819754093060210740) (lf 11745452199) (lf 11745452199)) (node (lf 135254830153878) (lf 1080990361923141704) (lf 135254830153878) (lf 135254830153878)) (node (lf 3244315) (lf 8560172038198548529174) (lf 3244315) (lf 3244315))) (node (node (lf 48929945346069) (lf 8412526029114077249560) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953510041) (lf 8855464075059188760628) (lf 12953510041) (lf 12953510041)) (node (lf 123709958062240) (lf 8190984947447971807240) (lf 123709958062240) (lf 123709958062240)) (node (lf 3318163) (lf 7453367404769078444074) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 8412526031313100505116) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 1008911876090232890) (lf 15235375299) (lf 15235375299)) (node (lf 16712016103) (lf 7453232278088559411208) (lf 16712016103) (lf 16712016103)) (lf 83572212432920))) (node (node (node (lf 319495) (lf 1080963975456096310) (lf 319495) (lf 319495)) (node (lf 1368229) (lf 864785690750566444) (lf 1368229) (lf 1368229)) (node (lf 6510207049) (lf 9371954901322555981888) (lf 6510207049) (lf 6510207049)) (node (lf 69826438225983) (lf 8781695091172493295628) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094675) (lf 1026943869403299936) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 1035926877187293236) (lf 12953460909) (lf 12953460909)) (node (lf 16711950553) (lf 9371972922318135263308) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 909811792090808346) (lf 3309863) (lf 3309863))) (node (node (lf 14563877015) (lf 1143997876692008984) (lf 14563877015) (lf 14563877015)) (node (lf 34638576050203) (lf 1026920777309962294) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339076) (lf 8781316786604770230280) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359083) (lf 1044939574134489150) (lf 3359083) (lf 3359083))) (node (node (lf 10625756950164884652056) (lf 954848888547131420) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1026937276495052932) (lf 139646433034298) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131956697825452) (lf 8560081958509419560968) (lf 131956697825452) (lf 131956697825452)) (lf 918820094950866972)))) (node (node (node (node (lf 548875) (lf 819754091852234763) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 1026906483658915868) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 1144037459110920250) (lf 7047028805) (lf 7047028805)) (node (lf 1974385) (lf 8191264170624869285896) (lf 1974385) (lf 1974385))) (node (node (lf 42333143932933) (lf 136348770959418) (lf 42333143932933) (lf 42333143932933)) (node (lf 10994520700901422022666) (lf 9150449846254446313516) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1728659) (lf 1144026463994478664) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 792714902975676436) (lf 3383707) (lf 3383707))) (node (node (lf 117110136283283) (lf 1117024658312331376) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187621) (lf 1026919677798449204) (lf 3557187621) (lf 3557187621)) (node (lf 1826911) (lf 9150666047623862812768) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 7010555471708161441828) (lf 3195205) (lf 3195205))) (node (node (lf 981870491076804746) (lf 8855355973274968883224) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11732696719620923899934) (lf 1116992771199664182) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 108203214782563847118798886) (lf 693629114103578632) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506553))) (node (node (node (lf 1335443) (lf 1026919677798285319) (lf 1335443) (lf 1335443)) (node (lf 29140078338053) (lf 8486529180390187106332) (lf 29140078338053) (lf 29140078338053)) (node (lf 981896882577490058) (lf 1008911876090298432) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 119855827861576) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 8265096202707324796972) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112082825364) (lf 1026943867054456904) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178773) (lf 8191075027137100775446) (lf 3178773) (lf 3178773))) (node (node (lf 84022336846697872777953286) (lf 7084324427007554584600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292327) (lf 8855392017465150701620) (lf 12819292327) (lf 12819292327)) (node (lf 17114587343) (lf 5460866824533992112136) (lf 17114587343) (lf 17114587343)) (node (lf 3391829) (lf 7969849215037097885734) (lf 3391829) (lf 3391829))) (node (node (lf 1302559) (lf 6715389547731715719196) (lf 1302559) (lf 1302559)) (node (lf 12953575585) (lf 8855464076158700388406) (lf 12953575585) (lf 12953575585)) (node (lf 66528037642343) (lf 6493992579054663139336) (lf 66528037642343) (lf 66528037642343)) (lf 136348770959367))) (node (node (node (lf 10000343173) (lf 864791188308672519) (lf 10000343173) (lf 10000343173)) (node (lf 1324087979878400006) (lf 8412526040109193527340) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 778319) (lf 954868681233039424) (lf 778319) (lf 778319)) (node (lf 17114783927) (lf 7453223273088327909388) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456909) (lf 1035940071326973963) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 8412535051706494795828) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 136347495776328) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 999881586957139990) (lf 3211553) (lf 3211553))) (node (node (lf 18143619751945) (lf 819738698957897752) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581237) (lf 9150620987438333214772) (lf 1581237) (lf 1581237)) (node (lf 7181475939) (lf 5682263782215928414216) (lf 7181475939) (lf 7181475939)) (node (lf 3440993) (lf 855780690921766960) (lf 3440993) (lf 3440993))) (node (node (lf 12819095707) (lf 9371756723147742019612) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 1080969471201902650) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117024664621465828) (lf 8781397851398063046664) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 981868290710913048))) (node (node (node (lf 1368199) (lf 105562444922938) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 981879282807029804) (lf 11879637129) (lf 11879637129)) (node (lf 7584096333) (lf 9150611986836148224064) (lf 7584096333) (lf 7584096333)) (node (lf 140203773386943) (lf 5903651739295679725588) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013723795) (lf 1117015861950873696) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 1144013269854797876) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622493337) (lf 9371954912317672259668) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244331) (lf 765699902281170976) (lf 3244331) (lf 3244331))) (node (node (lf 119307280490633) (lf 8412580072309605793816) (lf 119307280490633) (lf 119307280490633)) (node (lf 483373) (lf 7527136373262611120182) (lf 483373) (lf 483373)) (node (lf 15638241507) (lf 6124994647185017716744) (lf 15638241507) (lf 15638241507)) (node (lf 3506539) (lf 972885277557702724) (lf 3506539) (lf 3506539))) (node (node (lf 123705863954589) (lf 1080949679992553500) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630151028807) (lf 112157300195386) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826572574823) (lf 7453340364479616499720) (lf 69826572574823) (lf 69826572574823)) (lf 1080949681536499740)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790088797028363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1116978477548503068) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 1144039658134208570) (lf 7047159881) (lf 7047159881)) (node (lf 7584161841) (lf 8560289124092278980616) (lf 7584161841) (lf 7584161841))) (node (node (lf 9887797121271134789642) (lf 105562444988480) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 783720904639398026) (lf 981879282807144492) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 46734814781461) (lf 1035944469373550664) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260681) (lf 882786895523250196) (lf 3260681) (lf 3260681))) (node (node (lf 99516339626117) (lf 6641530511643681980440) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148056213) (lf 1116991671688036404) (lf 12148056213) (lf 12148056213)) (node (lf 12913288357932668928030) (lf 9371981942711529554020) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260743) (lf 855774093852000292) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236557) (lf 9150539907251877609496) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833775) (lf 8855355989767643299894) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143526567) (lf 6051252706886319079432) (lf 131407143526567) (lf 131407143526567)) (lf 3416479))) (node (node (node (lf 1089541) (lf 1035926879670681652) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 1035913683316555804) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5167996941) (lf 1080969471201968192) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 8781316788803793485836) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 125353654517832) (lf 1302667) (lf 1302667)) (node (lf 11879686309) (lf 9371954890327439704108) (lf 11879686309) (lf 11879686309)) (node (lf 16577716441) (lf 1117015860944044104) (lf 16577716441) (lf 16577716441)) (node (lf 3211543) (lf 7010528442413815775254) (lf 3211543) (lf 3211543))) (node (node (lf 10671562903) (lf 9150359763266782461976) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841255) (lf 9150566944242804670516) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338137) (lf 6051162634893771505672) (lf 6510338137) (lf 6510338137)) (node (lf 3359067) (lf 972868784883286054) (lf 3359067) (lf 3359067))) (node (node (lf 6375612447) (lf 7527046286976412385308) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 9371981917422762115126) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 7453223270889304653832) (lf 62129454227529) (lf 62129454227529)) (lf 774702708119928856))) (node (node (node (lf 11074117765) (lf 100064618414134) (lf 11074117765) (lf 11074117765)) (node (lf 11745419427) (lf 9150395803058917769260) (lf 11745419427) (lf 11745419427)) (node (lf 7449731147) (lf 8412697187890150195264) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 7010555458514021908492) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1026937272333533268) (lf 1204243) (lf 1204243)) (node (lf 167130062790700) (lf 9371765743541136310324) (lf 167130062790700) (lf 167130062790700)) (node (lf 66526426865689) (lf 1144050653250650184) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195173) (lf 7231844337501482516506) (lf 3195173) (lf 3195173))) (node (node (lf 10330573015638421454856) (lf 9371765728147973521432) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1581209) (lf 1144013269855191092) (lf 1581209) (lf 1581209)) (node (lf 15369789635) (lf 6493920521460625080328) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 972874282441424944) (lf 3391845) (lf 3391845))) (node (node (lf 14966841503) (lf 8412535038512355262492) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 116553870278714) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545428901930) (lf 765686708141637640) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 83571944275992))) (node (node (node (lf 1188989884648439812) (lf 112155286781963) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15637733513) (lf 94565114003500) (lf 15637733513) (lf 15637733513)) (node (lf 1513271053890732108) (lf 9150620994035402981440) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 1148553160883421374) (lf 8559982885914686996500) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7748434236364146507923) (lf 1080989264223535204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 8043645206227906461748) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275530) (lf 1035944469642133588) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244337) (lf 7969849211738563002400) (lf 3244337) (lf 3244337))) (node (node (lf 14563877001) (lf 918817891968155672) (lf 14563877001) (lf 14563877001)) (node (lf 532509) (lf 8486367065097252634678) (lf 532509) (lf 532509)) (node (lf 128108474179749) (lf 7231799291609604079624) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457393) (lf 8560262135479863541828) (lf 3457393) (lf 3457393))) (node (node (lf 106113677893777) (lf 7527136358968959959068) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106338197510) (lf 1008922871206674490) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203907735783) (lf 8781505937789120135176) (lf 140203907735783) (lf 140203907735783)) (lf 810742500255236140)))) (node (node (node (node (lf 1335429) (lf 918833289090400308) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 8486421093999130017820) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 131948912394298) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 5903624713299868942348) (lf 974947) (lf 974947))) (node (node (lf 112711552966797) (lf 1035933476740448320) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 94565114118188) (lf 1417261) (lf 1417261)) (node (lf 12544182333624451366932) (lf 1144030862041055304) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195149) (lf 1044916484390305812) (lf 3195149) (lf 3195149))) (node (node (lf 6641530511650192507012) (lf 702645109585575960) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638307581975) (lf 8412634130898297126964) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321423) (lf 9372026978707803340900) (lf 15101321423) (lf 15101321423)) (node (lf 3244363) (lf 7969876235535350530084) (lf 3244363) (lf 3244363))) (node (node (lf 88521223397517) (lf 9150593950447406153752) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019871287656606) (lf 9150539923744552026166) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1071984270166999206) (lf 7231844327605877866504) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3441023))) (node (node (node (lf 4630585349) (lf 1080962875676033076) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 6715425585324827770924) (lf 12148121765) (lf 12148121765)) (node (lf 13758980293) (lf 8265060184905422045248) (lf 13758980293) (lf 13758980293)) (node (lf 8523800679) (lf 693631313126834188) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 9329000520) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 9371981911925203976236) (lf 11879702699) (lf 11879702699)) (node (lf 135254830153938) (lf 1080989262411497544) (lf 135254830153938) (lf 135254830153938)) (node (lf 3326231) (lf 7969849206241004863510) (lf 3326231) (lf 3326231))) (node (node (lf 6715326495144419672198) (lf 810731500642664472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 9150593965840568942644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025179297) (lf 7010393326728413020168) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490139) (lf 7231979454286396899370) (lf 3490139) (lf 3490139))) (node (node (lf 4228112407) (lf 810733699665920028) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 105557948629050) (lf 6644359235) (lf 6644359235)) (node (lf 132506789404901) (lf 6272640657369000624136) (lf 132506789404901) (lf 132506789404901)) (lf 83571943882776))) (node (node (node (lf 13221798021) (lf 1026920777309929483) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 819749695013699628) (lf 15503646887) (lf 15503646887)) (node (lf 14966972619) (lf 8412724209487914467392) (lf 14966972619) (lf 14966972619)) (node (lf 206716307046488) (lf 8560145011103226118156) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1812127763) (lf 1144030862645379156) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 954862082686664756) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426767385) (lf 9150593979034708475980) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162407) (lf 8560081968405024210970) (lf 3162407) (lf 3162407))) (node (node (lf 88520954929289) (lf 1008889885857628184) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228341803) (lf 100060390441014) (lf 4228341803) (lf 4228341803)) (node (lf 1035953273856082082) (lf 7453151213295266594824) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359079) (lf 882809985267433534) (lf 3359079) (lf 3359079))) (node (node (lf 53328528777241) (lf 9371765730346996776988) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182341) (lf 126450682888250) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974445) (lf 7010555456314998652936) (lf 1974445) (lf 1974445)) (lf 810733703893778460))) (node (node (node (lf 106507) (lf 125351036928011) (lf 106507) (lf 106507)) (node (lf 1908901) (lf 864785691287486508) (lf 1908901) (lf 1908901)) (node (lf 5704933443) (lf 9372026958916594040896) (lf 5704933443) (lf 5704933443)) (node (lf 3252619) (lf 720657308937617428) (lf 3252619) (lf 3252619))) (node (node (lf 46731190542357) (lf 1080990361923141643) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 864790091615698996) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287405265141786) (lf 1026940568922259546) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3359031) (lf 972865486348402720) (lf 3359031) (lf 3359031))) (node (node (lf 85231410240267290920763402) (lf 1026904284635660312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 9371810780636921724982) (lf 1564735) (lf 1564735)) (node (lf 65428391796839) (lf 8191029983444245594120) (lf 65428391796839) (lf 65428391796839)) (node (lf 3424627) (lf 999917870841004102) (lf 3424627) (lf 3424627))) (node (node (lf 123708011454609) (lf 864776897476165660) (lf 123708011454609) (lf 123708011454609)) (node (lf 40136939708425) (lf 1117009263874179130) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452495) (lf 8191237149027105013768) (lf 140203773452495) (lf 140203773452495)) (lf 94567328710700))))) (node (node (node (node (node (lf 548869) (lf 1080958476085461003) (lf 548869) (lf 548869)) (node (lf 8265006124671624741008) (lf 954848888547246108) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 48933166964745) (lf 123152416636986) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144046262788145326) (lf 999873890375745544) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1269899) (lf 131950455947322) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 8486367059599694495788) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 112157300195400) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 738671707447132180) (lf 3482023) (lf 3482023))) (node (node (lf 83418980840616371454885892) (lf 131950455947370) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12282388627) (lf 954862082686779444) (lf 12282388627) (lf 12282388627)) (node (lf 122060489179290) (lf 9150612004428334268512) (lf 122060489179290) (lf 122060489179290)) (node (lf 3350935) (lf 765702101304426532) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 7822338305145354944536) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956087) (lf 1026920777310076982) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 6493947543058389352456) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424633) (lf 8781695125257353756746) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1204363) (lf 1008905279020367879) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 8412724189696705167388) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 918839882200711232) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 7010429357724455305228) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 112159514787912) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 8265060173910305767468) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 1080983764853276744) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 6125039690877872898070) (lf 3260687) (lf 3260687))) (node (node (lf 1237015) (lf 9150287705672744402968) (lf 1237015) (lf 1237015)) (node (lf 12819292339) (lf 8265096207105371308084) (lf 12819292339) (lf 12819292339)) (node (lf 14967070927) (lf 1117024657037197418) (lf 14967070927) (lf 14967070927)) (node (lf 3244369) (lf 8781415882289246978086) (lf 3244369) (lf 3244369))) (node (node (lf 87971467575436) (lf 9150666008041444212760) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362592305) (lf 9371954895824997842998) (lf 4362592305) (lf 4362592305)) (node (lf 62129454243941) (lf 8560009900915381501960) (lf 62129454243941) (lf 62129454243941)) (lf 112159246352395))) (node (node (node (lf 4630683653) (lf 1144013269854748683) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 7822230229749414133804) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695823) (lf 9371864829330008408128) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 7453205258689818394636) (lf 2040055) (lf 2040055))) (node (node (lf 7600842271574581133446) (lf 1008918475777507404) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 7527091336166825705524) (lf 12819226795) (lf 12819226795)) (node (lf 135254830104726) (lf 1117019159478976584) (lf 135254830104726) (lf 135254830104726)) (node (lf 3277083) (lf 8781532967083465801750) (lf 3277083) (lf 3277083))) (node (node (lf 18143619768329) (lf 8855247886883911794712) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711688375) (lf 9150611980239078457396) (lf 16711688375) (lf 16711688375)) (node (lf 15101264032) (lf 8559919828922833928200) (lf 15101264032) (lf 15101264032)) (node (lf 3342687) (lf 909820588183830570) (lf 3342687) (lf 3342687))) (node (node (lf 12819112095) (lf 810733701947621404) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 1026926274868150330) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 7969741112153366380552) (lf 16175145189) (lf 16175145189)) (lf 918817895927611416))) (node (node (node (lf 581639) (lf 1116992772475125814) (lf 581639) (lf 581639)) (node (lf 11208532105) (lf 94562832302124) (lf 11208532105) (lf 11208532105)) (node (lf 7583948873) (lf 8486529200181396406336) (lf 7583948873) (lf 7583948873)) (node (lf 1720444884563640414) (lf 5682272796012252938260) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013707411) (lf 1026943869671735392) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 98963160514612) (lf 11879686289) (lf 11879686289)) (node (lf 15101272217) (lf 9150666036628746534988) (lf 15101272217) (lf 15101272217)) (node (lf 3326247) (lf 972862187813519386) (lf 3326247) (lf 3326247))) (node (node (lf 88520954912905) (lf 864774696171208728) (lf 88520954912905) (lf 88520954912905)) (node (lf 11584834533905444192282) (lf 1080963973643714614) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1603338648727339044) (lf 5682272789415183171592) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391851) (lf 8560199081786545356862) (lf 3391851) (lf 3391851))) (node (node (lf 10625756967207516225560) (lf 1008892084880883740) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8412670172895966150788) (lf 954875276826345530) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 8781442887394336833544) (lf 1957999) (lf 1957999)) (lf 954848891969896476)))) (node (node (node (node (lf 286739) (lf 819754097556504628) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 1035913683047874588) (lf 2885984291) (lf 2885984291)) (node (lf 4899512329) (lf 125351439925306) (lf 4899512329) (lf 4899512329)) (node (lf 7584211049) (lf 8560199052099731406856) (lf 7584211049) (lf 7584211049))) (node (node (lf 9887652997285959254020) (lf 139646432919563) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 10994736873683535806474) (lf 9371810775139363586092) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14698569923) (lf 981901273039798344) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 855765297758978068) (lf 3178761) (lf 3178761))) (node (node (lf 99516339658901) (lf 1144046255808168048) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557072917) (lf 1035926877187407924) (lf 3557072917) (lf 3557072917)) (node (lf 69825498701915) (lf 9372063005305799114848) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162439) (lf 7453277329477995986980) (lf 3162439) (lf 3162439))) (node (node (lf 981871590588432522) (lf 8265096191712208519192) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117047) (lf 1144014369366540342) (lf 140200686117047) (lf 140200686117047)) (node (lf 131407277777123) (lf 7453178234893030866952) (lf 131407277777123) (lf 131407277777123)) (lf 3539321))) (node (node (node (lf 1597587) (lf 1026919677798285323) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 1026906484061798428) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 981897982089117834) (lf 1026926274868215872) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 7969660049559096819724) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 119856096297032) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 9150539918246993887276) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761551593620) (lf 1035951066443415624) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195157) (lf 8560009908611962896406) (lf 3195157) (lf 3195157))) (node (node (lf 10256524826167014998022) (lf 774702703623634968) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819292311) (lf 9150539922645040398388) (lf 12819292311) (lf 12819292311)) (node (lf 17114587295) (lf 5534653800828964536328) (lf 17114587295) (lf 17114587295)) (node (lf 3424597) (lf 8560145025396877279270) (lf 3424597) (lf 3424597))) (node (node (lf 2214846491) (lf 774704901707366428) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 9371972910223507357750) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454243913) (lf 7010501413119470108680) (lf 62129454243913) (lf 62129454243913)) (lf 702645113813434392))) (node (node (node (lf 11074084997) (lf 864791193073483830) (lf 11074084997) (lf 11074084997)) (node (lf 1324114368157466630) (lf 8486313016404165951532) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 909391) (lf 8855392024062220468288) (lf 909391) (lf 909391)) (node (lf 2023655) (lf 8560027917512914272268) (lf 2023655) (lf 2023655))) (node (node (lf 10805715081) (lf 1080976069815566412) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 8486322028001467220020) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332377) (lf 139646433312840) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244321) (lf 1044917583901933590) (lf 3244321) (lf 3244321))) (node (node (lf 48929945329673) (lf 7084369463003828371480) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953493657) (lf 9371981916323250487348) (lf 12953493657) (lf 12953493657)) (node (lf 7181492323) (lf 5903624711100845686792) (lf 7181492323) (lf 7181492323)) (node (lf 3490145) (lf 7969849220534656024624) (lf 3490145) (lf 3490145))) (node (node (lf 14966579355) (lf 819740897981153308) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 1116998268757737530) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 6494019600652427411464) (lf 61030076604459) (lf 61030076604459)) (lf 1008889888475185176))) (node (node (node (lf 1122313) (lf 9060286522) (lf 1122313) (lf 1122313)) (node (lf 15637815463) (lf 1008900880973905964) (lf 15637815463) (lf 15637815463)) (node (lf 7584096329) (lf 9371972915721065496640) (lf 7584096329) (lf 7584096329)) (node (lf 140204243271902) (lf 7010456383720266088468) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14161207443) (lf 1144037459715145824) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 864790089333997620) (lf 12953460881) (lf 12953460881)) (node (lf 1117015867454554264) (lf 8855464092651374805076) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309867) (lf 792721500045443104) (lf 3309867) (lf 3309867))) (node (node (lf 14563877013) (lf 864774698452910104) (lf 14563877013) (lf 14563877013)) (node (lf 483357) (lf 7822284278442500816950) (lf 483357) (lf 483357)) (node (lf 128108474425541) (lf 6272568599774962565128) (lf 128108474425541) (lf 128108474425541)) (node (lf 3285391) (lf 999906875724578884) (lf 3285391) (lf 3285391))) (node (node (lf 88521223381137) (lf 1116978477548388380) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027628456416746422278) (lf 1080976068271767610) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826438324327) (lf 7969849198544423469064) (lf 69826438324327) (lf 69826438324327)) (lf 1080949681804935196)))) (node (node (node (node (lf 1106053) (lf 98965106786356) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 1144000075715379228) (lf 11476967587) (lf 11476967587)) (node (lf 5973286921) (lf 126450951569466) (lf 5973286921) (lf 5973286921)) (node (lf 1657386792662138928) (lf 8781695088973470040072) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 95118293082253) (lf 954868683447631936) (lf 95118293082253) (lf 95118293082253)) (node (lf 95669055742090) (lf 1008900880974020652) (lf 95669055742090) (lf 95669055742090)) (node (lf 48933972254741) (lf 116555346772040) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 909808493555925012) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670533) (lf 6715317487938654404632) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517749035156) (lf 1144013269854912564) (lf 99517749035156) (lf 99517749035156)) (node (lf 12913288357382577569822) (lf 1080989262411546724) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293511) (lf 7969849213937586257956) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 9371900836136794882072) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551833759) (lf 8265096208204882935862) (lf 140200551833759) (lf 140200551833759)) (node (lf 135805726941351) (lf 6125039683181291503624) (lf 135805726941351) (lf 135805726941351)) (lf 3359103))) (node (node (node (lf 872488965) (lf 98965107064884) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 8855473069064303984668) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 1116998268757803072) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 675616914617319436) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 126452897726536) (lf 1433739) (lf 1433739)) (node (lf 11879686285) (lf 8855464070661142249516) (lf 11879686285) (lf 11879686285)) (node (lf 14967054487) (lf 1144037459110920264) (lf 14967054487) (lf 14967054487)) (node (lf 3227927) (lf 765694404723032086) (lf 3227927) (lf 3227927))) (node (node (lf 12282175639) (lf 6715425574329711493144) (lf 12282175639) (lf 12282175639)) (node (lf 100617327796375) (lf 8412724202890844700724) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338081) (lf 6124949611188743929864) (lf 6510338081) (lf 6510338081)) (node (lf 3391835) (lf 999890383050162214) (lf 3391835) (lf 3391835))) (node (node (lf 2080595991) (lf 6715425576528734748700) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 1080963973644107830) (lf 5570601027) (lf 5570601027)) (node (lf 66527500738633) (lf 7969732104954111623176) (lf 66527500738633) (lf 66527500738633)) (lf 810731504870522904))) (node (node (node (lf 13221601413) (lf 954863185621057590) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 9371756731943835041836) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 8855419045659984740416) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264484952) (lf 8560081960708442816524) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1543675923) (lf 1080980467862077524) (lf 1543675923) (lf 1543675923)) (node (lf 167133284016172) (lf 864790088797077556) (lf 167133284016172) (lf 167133284016172)) (node (lf 66526963769417) (lf 954875278302806092) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227941) (lf 720660607472500762) (lf 3227941) (lf 3227941))) (node (node (lf 10330573015638421438472) (lf 864774695634288664) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 2040001) (lf 9150666023434607001652) (lf 2040001) (lf 2040001)) (node (lf 15369789603) (lf 7010429355525432049672) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 999895880608301104) (lf 3424613) (lf 3424613))) (node (node (lf 1318945) (lf 8486322014807327686684) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 119852807815226) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630361895557480490) (lf 7453250292487068925960) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1080947482513244184))) (node (node (node (lf 1188989885655097350) (lf 116557561364538) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1450149) (lf 1080958476085575724) (lf 1450149) (lf 1450149)) (node (lf 1513271053890732104) (lf 1080969471202246720) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 3162371) (lf 6125039689778361270292) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 1117018060974129252) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 8265006135112823734324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1558297154224275482) (lf 9372062998708729348180) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309873) (lf 8560145022098342395936) (lf 3309873) (lf 3309873))) (node (node (lf 7969714099905612644488) (lf 954846689523990552) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 434221) (lf 864791191127326774) (lf 434221) (lf 434221)) (node (lf 15369543845) (lf 675614715594063880) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 8781623064364780814404) (lf 3482023) (lf 3482023))) (node (node (lf 123705863938193) (lf 7822284264148849655836) (lf 123705863938193) (lf 123705863938193)) (node (lf 4899528773) (lf 1026937269984591930) (lf 4899528773) (lf 4899528773)) (node (lf 132507192058031) (lf 882780298453483528) (lf 132507192058031) (lf 132507192058031)) (lf 94561892663307)))) (node (node (node (node (lf 1597573) (lf 918833285130780683) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 918820093004709916) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 136347495776314) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931))) (node (node (lf 6346382602072256233604) (lf 1080969472745799744) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 1080958476085690412) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531270608053633044) (lf 1008926169741606984) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 5903651740395191353366) (lf 3244301) (lf 3244301))) (node (node (lf 7822122132367603810436) (lf 7822122132363240767512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 918833287144243252) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114603743) (lf 9372063007504822370404) (lf 17114603743) (lf 17114603743)) (node (lf 3342667) (lf 972867685371658276) (lf 3342667) (lf 3342667))) (node (node (lf 86322065875085) (lf 8855464059666025971736) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019871287591070) (lf 9371900852629469298742) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1108013067185963174) (lf 720650711867850760) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3506559))) (node (node (node (lf 1409392645) (lf 1080962874132037643) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 810742494819418156) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 8412634137495366893632) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 8559982881516640485388) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 131950724382792) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 9150666019036560490540) (lf 11879702695) (lf 11879702695)) (node (lf 122060287918230) (lf 1117018059967332424) (lf 122060287918230) (lf 122060287918230)) (node (lf 3490073) (lf 8191210135125922136086) (lf 3490073) (lf 3490073))) (node (node (lf 1253401) (lf 7527082313574408159256) (lf 1253401) (lf 1253401)) (node (lf 12953510069) (lf 9371954894725486215220) (lf 12953510069) (lf 12953510069)) (node (lf 15101313240) (lf 7231754255613330292744) (lf 15101313240) (lf 15101313240)) (node (lf 3211615) (lf 8560145027595900534826) (lf 3211615) (lf 3211615))) (node (node (lf 6375596055) (lf 7527082315773431414812) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 918839882200645690) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 7010510420318724866056) (lf 136904835916005) (lf 136904835916005)) (lf 83572212318232))) (node (node (node (lf 1105927) (lf 1026920779927552054) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 8412535047308448284716) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714443) (lf 1008911876761583680) (lf 16040714443) (lf 16040714443)) (node (lf 16712016089) (lf 882782497476739084) (lf 16712016089) (lf 16712016089))) (node (node (lf 3422740499) (lf 1080983766396960858) (lf 3422740499) (lf 3422740499)) (node (lf 12953460911) (lf 981883680853540916) (lf 12953460911) (lf 12953460911)) (node (lf 15101272277) (lf 8486529206778466173004) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 8191210137324945391642) (lf 3211559) (lf 3211559))) (node (node (lf 10805780631) (lf 1026904284635545624) (lf 10805780631) (lf 10805780631)) (node (lf 4228341787) (lf 918834384642457654) (lf 4228341787) (lf 4228341787)) (node (lf 1876069) (lf 7969660047360073564168) (lf 1876069) (lf 1876069)) (node (lf 3408231) (lf 7969876249829001691198) (lf 3408231) (lf 3408231))) (node (node (lf 53330676293661) (lf 864776894657544220) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276964839618) (lf 7114129466) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876173) (lf 7231916385199915925512) (lf 1876173) (lf 1876173)) (lf 810733704162213916))) (node (node (node (lf 221195) (lf 125353654517818) (lf 221195) (lf 221195)) (node (lf 1450121) (lf 7527136367765052981292) (lf 1450121) (lf 1450121)) (node (lf 5704933395) (lf 9372062987713613070400) (lf 5704933395) (lf 5704933395)) (node (lf 3293443) (lf 7453205263087864905748) (lf 3293443) (lf 3293443))) (node (node (lf 46730922074117) (lf 1080990363735162982) (lf 46730922074117) (lf 46730922074117)) (node (lf 12282405043) (lf 8855301945472603127860) (lf 12282405043) (lf 12282405043)) (node (lf 122610245066907) (lf 9371972930014716657754) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522871) (lf 999887084515278880) (lf 3522871) (lf 3522871))) (node (node (lf 85232590831888008332066826) (lf 83569997840408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 918834384642572342) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616135) (lf 8559964864919107715080) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506547) (lf 1044953867785797702) (lf 3506547) (lf 3506547))) (node (node (lf 7084274890716363292816) (lf 8855301932278463594524) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5973286983) (lf 1144030862041055290) (lf 5973286983) (lf 5973286983)) (node (lf 140203773452463) (lf 8560172030501967134728) (lf 140203773452463) (lf 140203773452463)) (lf 918828891043889196))))))
set_option maxRecDepth 524288 in
private def p26512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4233dc7930cf51c363c9870c8dab1e4c36a46258efe1892341c7790c49005634180148cf719ec00a46778cee00527f1c0651fc53ed60448fb48527022414944278116109a051c085014510a60458428885b022c216426180da098214dc08905350a560448294852f022414b4f9f81123e7a14cc089053104f6035813c81430214050409f810a027a0c5c087031506260438188831b021c0c6504982b64122845c0511f453e2e0368f8a9feb01ac0e2815f027905660e2806b02b23fd282bc5df069a092281fc0cb1cff021405085e3013d057603581c502ba04f2723ce47032a064c7164e479c8e065c73f501587520b52375d0150dd53f6e1d490568d97012c0348fda8d4340fc22685370d421e44365872503ce0b4c23a5089839214f410050878a621c7e24485088dcb1c1c38f46c18f221b0233fc0150cfe1b92842c02f00360f92841c06d038a0cc409e424f80ca093a840c36d13bd01e60348078a0ff1b74049507d939e0e1c4ef507b85c2031a358c76f0d611a9e29e84c281531a9c0545079810219f283bc70f0d1d41d60309072a01f403c054471b8e221c4e3c9871a8857022c21546a581521a8435287910f021a3c3898073000e0fba839c0a90d421a943c887810d1e1c4c83983ee885f022c217506b837201fc8355073800e01d2838c22f06e20b52837c0a90d4a1e04389858707e941b618e8ff2a0d7037418e867ca0d30e9c16c5067806e024a832c45120b14186224806107724182831c06120c3100c1f844738e4a11ca355c6ab0151417e05486a10f221a3c03a505d80c2051c097505b8a6e131282cc409204701848115057853e0b5282ac3190cf9414e35080a89fcf0bc41d947959fce093a3bdc7950ef61892827c061209d414634986f480ef018403b504f807601c2826c1471fe5412e1d482d8a03314dc23b4ff380c240643a286e5049a003c0028ff2a033018434b86bb2031403e80782508e0b1dbc38246c5a0261b12351c01501521a8c33d46ef8e8a1bba156c2170559412607190308e331c1c38c46dd8dba02a27fdc36501523fec0be44c5815211dc26286a0a077022481d42ad81120ab414c428d86ca0a32823c081051941161b8904386d22b9a820c36b06e22f2a81fc44d01511c063ca8700a07b404c36746818d021ca281dc21d058a0a6a33fc7450cfd3f4623d84d51fa140e63a6853aa06f18dc32c47378f2a1cda3c3c7890f0d1aa635480a88e5b1e54396503583f20eca819c1cd0745401606590048f2f1e643cb8fca9fbb02bc05a8fdca06301ac0e8832f02791ba63c886e88dc31e04370502f8d9e1a4e3c08692a057019481541e3828e078a33ec0630cf940b614f901c8d6f030c1d1467d81521a9433e86b7026540ae01c80708d3b1e4c34e50299f261d4a7f6c6251fda1d4a80ec08100ca084480e828f0dbe409e3c986eaa01f403c370500b80ca407236ec6a10f221a6a342c7190d0302a434286aa8cf31b7437286790d021a3c38b900aa04b1a94054502381521a8435286790cfa1a3c389900ba01601d2810c7810e25407e37287450e2d4076108824ea0370ee41fa4167809a059a80cc071000604b280bc08f05aa1a7480ac7930de5404680880a8a01b403405450138f021ada808c6b7201f1e04352500d8d4e1ae409646f78d021bda805c00707e1402619683a2a00f17bc5275005810a06847ee46b38f221aca7fcc0631ff1400e031803b028e40060388fe181523f8434746c78ede1b1a7f7cfef0db93ffe3c886dc8d871e4c361470f8f221c3a7fec0a90d4a19f438983ee9ff71b0c351c7930d453fe606e8ff781521a9433e86b7025d3fd6071813c9fe704b40388ff18d663fbe3c8868e8d5f1e4c3574fed8f321de27f2c0891fc93fae19783a29f57022c7d54fe98d021b923cdc79b0ecf1e543b34fe78dca02a434086a89fcb0b1c14b418f810e063a7f1c2110499063e075818e8de30b5405486f11fc31e443504fdf8d4602a27eec053013d1dd625381228d0f1a1c3ba4fdb819201e27ecc6370cd23f5e7ca86569fab021c0c74f998c6e3e621cec79b0cd10e6e1ce80c107351bfe2fa86708d171a2c37f4fd3843e08843194fd189361a26399865b0d121e32346cfc10d1a1e5a7e7c1dd0a753f3631c85b10cad3f2e31b866a8df31e5437c468d8d1a1e0c32d4fc9950a0da45384fc78c6e196a7e2c21900653f0e397849a9f8318fc33546fd8f321bf27dfc48109c60444255477d8efa1892397c7890e5d3ef632186708d7f1a2435f4fbb8e561cd63cc873485eb07e42a342e387660bd417180c69f7300b4017855c9f6f07d404c81a685270b1c1494fb5858a0a523a6c7870f121d327d9c01b005e0f827d8c415080238127d7c6dd0f221bc2381c7910e05105620a83ff1c11086e10d84c282cf01a4067816700f13eb638a86b98ede1ae210dc1c90c9614c210cc219043618ca7d5c45d085d3ea632386609f4f197c0b984ee9f4b11840634fa3819e01a40b88078841302b405d8204840708240578202898b1e4439244bf898a18a425f4fa18c76136c32d4f9f843a0a4a7cec7850eab1e543aa44fb883a13ea7cdc6370b3e168c2d285e71f3319647cbc6691f2b1e0c7c9c7990f2d3e4631d865a9f1f3e3c1b4837513d93e3e4ff836f17993e36242848700653e2e10e82c504c13376235846f19b9) (q (ReplayFast.packedGroup 6 0x45d61b6880aa2e71534144841d0bad45c60428087034d458e1a69162a2df120c284516b810a022404382bb0762069a737c0b5004e04f41aa8e6e8b1f163c31950ed88a243b2345c3230d161962285c08b010e1224294850aa2bf15342d985669c8302140438e399c8238e2769c63b22d539e60fd91669c83457c73c81971c8138e671c8ed2a2db1a2c191516b8646196c345c68b0f1d459e28f85409cdf459c737836f06d21f8a8b3c027016a459c09e480f86d6203a8b4c085010e07cc0d35167810a021c0af815b034545961b488a2a2c70dac4224e6f804e02d409e815b004e39bc3f08085010e3fd40d14e6f9cde45861bc88129cdf009c05a8351027938e673781991c71457e0c981951c4d3fc67f8812c826f04dc8aec4810985089611182250c65456e04086a8884311441dc83f50e36108233bc065041a19da22ac4550772161c1fa51598b0e0fca8abd10d085d455604184530e11454e0e09024a2a30834117514f8a6a14528a6c1cd0311452e31e8668a29303440e480c6a28f0ec41d68f4ca28b16dc2d98cc4a2870dcc63551418b5a16c42d48cbc8f2f1e5c3c1513f8b6615ac89ecf9d0cb140ce03584be9193137c459c4812065229645988a5079a2322459c3cf079222ca89dd0f10ba544e630b86870f152b46568837116ed24de1b88936a26f438c1f7414b9c5e052c70c50778896100c83b83f2a26b01640915083a1061a7a899c0f11faa14a41cd513181ae037470d512f81e23f52896c3ad073144ae0588398a25300e40384ff780c63fda893c05d006544962ac86510c65448e05980b10cda181a375c2d50dd6411a890c4590afe0fc2808c61305b104c60d890110261447e0e682c707311e7e39e879f0e761d942f585d10c3a199a066c2b7019a028a7a0c2890bd63d02346c3890d19447604e81aaa2373e4c333511986e22bb288bcaed06ee29ea88ac1fb0a8d444e4f28375178144462a58566a21f18dc7e8510d89121412092c0e503110486092801b0241442e2f58668a2131594390c7510ed10fa6390843a87bf0f7c00f83e8a20f143c29d5105890612aa881c72d0eaa15943108498a203120c25650ff87b212b287ec653098d43ee24084aaa1f317ac2ea47218eba1c827e1cfc30e71155e08b84ac8aab155c2aa8032a1ef120c28145fb8bf617e447ec1ed0a8522062fd80c683db07dc0f680c69007200c44048cd82320c5a45cc2cf0c09220647e88811172233287ac64b0ce522e623588b8a1e7137c29f48038bba200a877c083010243ba440c5e31007200c1b68880a1e31e1c3b450ef8a9a175a819c11909553ede16390329dbf019438b90211fd24094005824e9d7f021406580c69d4b3edc0638085034d3a8675081b71d7d3a867528ea1037e3b7a752c1bd037207047524ebf837606e475f50ed87721024875c3f120ef41dc03a50e9a1d235cc0e08d7ca1d306f40df8df0a1cf018c3bf8fad0265439601e841300e9438e83b807282bb03ac0ae45278a4e43862448502a1bf072c0758188a1bb03c40c450db8966140a86cc15b0279435e0de831d0259435624485190a05434e07281c30336062233fc67f049d434601d8074a19f157431950cd8e320fba7fdc0811ff53fbe7f7824ea197419c1f050c98a3e14fa863c481095143162fc866ea18708348278fef04994306347844d0e1142fe03581d1018d42f6325851f0ce542ee0e9813ca173057c0ff50b78da608ba0bec365037205f27d2c1d51f4942d61da83eea16701741f046cd83ca024434e86cca163419c1f250af849e004c1f850a188c242827d2c2cf1f4940be81781e4a14319b485050ad88720242855c03107c542a62018075000e0fba81ed03d025d11ce3848472a1430b3c30446c5825e1b140bf46ada1421ab284dd09b0731429e33683a2a14b00f42078074a147086412450a18d6604ba027c04f00f1427e336839ea13b0e6c1cc864b21370b3c33750998c9619ba84bc1d1212b038c09e50938cda0b3c1d050918aea0f92847c73509e942361d28398a1071a4c038507f9fe201c2833c3c3078218ca02ac0550572110c0515065838e081c831c39907360b3c82ec64b0a3e19ba801c0410556400a829c3c90931413637186b9026540fe02981a1207d406e370824ca033094480bd01f07e1403e06e8132a00701f480b4fb180fa41fa3cac0650f291e66032900e8f27013403c47918106419233cc0670cf11e260d89002851b02041464781889a40623bfc45320351df62d28fb08ef306c482e4777836241323b8c44b20c51dbe03e9066882b105c20a407580c201d2038c06100e101ce030807282fb01fc0be424d80ca0932049c07d01250a3e040828e82ff01fc0bf418180fe06021f8c06707e1023e03e808e87df019c1f743f580ce0fd21f9c06707e5094e032825284a30194128413380c604ca097c063025d04c60318130825b018c096441f8106107a048c07d0121025603e8094852302041484421810610823b5c15f21051d5e3c4877c8ea31e243ab46d78f021b5a384c79120a519de3c886768df71c2437d474f8ea21d3a39ec7510e791cce3a887328e471d4439147658eee1daa3b0c7770ec11d663bb87588d071e64341475d8f321d923a3c7990eb91c1e38387468e531c1c39447458e8a1dc23b1c7450ec51b6e3a286da8e871dbc3a146d18ede) (ReplayFast.packedGroup 6 0x1a470991cd1bfe22dc6b186c5113e01a4200840307fe138c70946c580d210041ff84031c260fdc232846908de03fc27788d7027e1264362847b11bd17ce1fb8403080201a42f98dff1187009400b85db0bb20f8a362c401080601a407f83ff1c260fdc6ff88b71ac647348de86c5239205cc8e148b782de129c27746c5836213c406b86c5025e364c35a85010e263a0c70748ad82e6081a38ed0390cb91c6e38d841e8be70fdc201846508d211bc07f80bf017601a401088ad1bfa22dc38e85311186198c034806b1aea01b46e0805f00fe06dc8358de90cda38042c385f28e3b01a46fe84830e3a1424427c0bf004a213a38ec4f100d201b46e085011bf20ee420f871d2042115430c8e00916f01a41fb806b080635d41ff8dfb09de3e9c09f816f1b3a47040d880d7025e1ad438988b709e21b146c585011bf23a0e1dc841e916f01a40358d75036202ec01088b711873f546c548b780fe3fe2458c64b22b91e8e02f831d0f4604c2456c025002e176c454c57107c5227e7408863828214ea427c5db08511f0e7fb84e30f4103fe3e1865f01fd1d2e431885a8e932264237889e81ff0d5c3e184c9017602b4036806b235604fc103864709c20d2c42791af116246a4454853b0e961d243968f93116e230c7418529115a45bc0a180ff1d5e3aa4753858320ed230e46191ad1f8122de09f91a91162224c05d80ad040e01b403580691da2369c6cb8d9f1ad2160c18e91b1116d46be05d80ad027e081c0108017239647248e68141235e215603491ce909f02ec056813f040e215442791cb2391473e6b184011ab543ae009800521d546c68d88d9aa39b01ac0348d7f080235da8e5c06b0832100c76781471e0147260348da70802367a8d5c3592355241e2ed8906a38f152c2b251c5881e3b0a8e1c7cf1d0211a42ed87c6a3834704201840f1d2947060348d5b07ee356240bc81706d621ba431c46f10c504a609581290d4546fe01280170ae20f928dec069237746ec7c184191c0d46ee20184011c29413608084a08f870d6482687c306ae46ea708c0691c22100c7be51bb817602b41038069004a005c32386610b96172474091b91c0a0fdc6fd91b507c946e603584031d96051c77e4e818f9e11bc3eb47c386b2413405d80ad00d601a401080170f860d5c1a9820723523aac6d181430c8e3a048ae8122a36f3f84827504d86b2191c82651b58c8e45728d9c06d00d20ffc20b8dc2a09b46cc8ae904ca3671f3c3e1915d09961f228d8d0930b414576035915ca09b413426984cf1161413646984d911513b4605d80ad00d204fc0f082071b493ab682682529d070d5c09f8021002e3ab48d78e829d5b01ac7688ecd1d5a10248d44e838286051c74151af86a6048a8d6c8c3070e224a8d5c35306ae1eda427c85b03c2213a8d4c8b10f86078444947b78f820dc43db47e78fba1f9a8d3c06d234b154c2cf51a38d2a1c5420183ef000e01ca33cc679049d468607880e70349467e336860aa2ef10fc213c3bf084d414e326867089ff13fc7ea500f8a523f525d9c4f303012e860db900e9737032c0ce809e972b122c1e2863296cf016c1f14a23837a04ca450c4230a4d1b160db80dd0326050436248878b0e020c410c2110f291fbe31c863b217a417428f82cf0fde208460c85fd1112221c47e8f8e904346245b347ef86de0da43f7836d0a3e417485e86390c76208451182cf23120e4c5d988630bfa467a410c369217a18ec4108b95071e310a410c63b217a0da48cd8b9b0c3e187441087690e5e2e8426890528fdf22848bc87ee97432e2c1c78c3497372e6c1c78c4e904341742f3851f10422e848c49177176d467e1cc80c703fa150a8cec1a7035603947ea519b8a3e43ca8ccc7650e752e86410905d0bce31dc5e685d10ba610741448c431447178c5454821a0ba179c85e8a23071e315c86a882118ed288e82e85e7174243545db882188361742081c8210206248c0808a22820703ec0818990904325144e280fd16511f9e3d787c902061eda3eec8210fba04043f3482181fa03ec41051978f0a1d542b251958bea464e324866ea32318e432b518f8902194c319518d879a462e2a68564a31319341c78672a2bf1224263479f879616dc2b2479b8a1e1e7c310861f0ba21e6c333479f8a1e1e7c8af51878c6e195a8c2c4cb0b6a46061e69102a2d7069c0d280530145458e32984bca213153488485d0a2c30c0c0868316a2bf143c27a4fef8bd2153c2e84fa185a2185a43dc08501120b94407c23d05751f867f780748dff192437f47bf8c5a131a312c6250f1f1ccc24c46fb86ae458c8c086fb0f1e0d341b587f48f1f0b942ee808501120aec2f0878f069a0dac420478f844e0d343df878f0f0a1d541b5883b22be20c23dfc63b101d1e3e32c85b30b7222d2120c24105751bee8c087f906ae458c42586fb0fc20d348b046fba2f245ac43d8227230603dc18a881305f60c4437d878f1f420d543df5183810a021c0d4518186da46028bcc085010e45e28c0c34d06ee204a8bfc4df21f517ce2f987450d513c361c48f989cab0a9c14f8e549c97392c1518f0ca2fb15342b3517b8116021c28d8506a2f307e40d35177883a17428b7c4cf104711ec24d47e98116021c8b747cb8fd2208c3dc81030f95208e07e80fb10451fa63d887df02021fa28b1d1631119))) (q (q (ReplayFast.packedGroup 6 0x4c64678069004a005c0988d5b2382106474e822904361e8e46383e30adf11ac3d1421b845204c40348d5b08323a748e0806b1cd2233c05d80ad04361f3c0a38e7d04fa0a0410082071d0e3a340c883a52006110c715421b919e04c40348d5b082e08a410d813f00d2356c20c8e9d082e3a648e0806b1cd201b47448025002e20141f2856f0f4e119c3d1c5c711d508a609880691ab6106474e84171d32103c8e0822900d2356c0358e691d363a6429e8e7d028e3a7432f87d922fe1f2428f87db206e0fae3c2872d09410ef60348d5b08323a7420b8e992382009400b83e107c613b43e3846b0b8e1f5a116c481095904c62018130845313b48df413180d204c407f84e511bd04c642a88cf00d23584114822d11da1ea409f806d1aa601ac6a580bd0176017c2d2844b07fe086c6af8fa71a9e06c43d181311216355c18c90a71ac908b6035806911e6139c0bb422987fe01a46af84b1096a08a48bf88d6845301a40368d5300d6352c05d805f0f521f3c476885508961004431890b0d52359437b8fe9077a16241f586570f1a1afc0ab82811aaa09f46a88229041a226412683a90632424c6ab42298f52017c1d28343069a0b5442d8829045208b409443bd8f520ef4474486380d601a46a580bb015a06f40d88d5710c6353a1dec06900da354c0358d4b00be242c1dd8d6505f2163a1ddd02520420fd400883bd077619f418f89069217161c812902107ea00441de83bb0cfa0c7c18d89078cae1a0c3c148f38a7a237e1ff8d5e91af47048df8854919f14cc0aa48ad80da01a46e388b71b81161631686270985037e02f8fdf0d521e5433d8fe90b12161406f80e1049a1a0c09487830cae1f6244fc64f22b9168638d83f48b3b1684313859c907b02ec05688ac900b009400b90908f8700341fa420984123b5c0cb8e44841306640c98e3c82ab11f42078419082e0554232846908de03fc0358209027e1f0c40291b9116e3b0c40ec1471df1201607f80bb015a01b40358025002e0804103819b075a1fb42f983e31d863cc43ffcf5d20d63b823f6c5df0bb2233a3e1c209027e11f42078419082e055423780ff00d61fb40a18ecb1d9e3b0c27784a30f851fb60aa847d0412105c09f840f083211bc07f91c11d363a7474c84b109de1f0e2b887c28fcb01ac75481431cf91f0e07f8025002e12b4362c3e30be7176c483890b11e615348cb865c841311f4207841702aa1194234846f00d6009400b85f30d8a086c10483e50f85086e05f806b00d2138c2408e1102ee441410d42098412103c20b806b0f873db48e08ec302e600e406b87e51df1082620c841700d608247678f7f1d3a05cc01c80d70fca3c02104c55f00da01ac2ba820902e61f0c7598eeb1d1200e406b87e5a0fe1de23e1c1730aea15bc2af806b0042008c3d38e691d523b347588039096a12c4106904f0c661a4434b86d50dee08d418587c31d760c9c18447c380d6412c1408eb88f4f1e9c3e1868f209e44a474347c380be1acc09780090e111e9e0b980bb0042008c0de81b703623bcc7748ed71dfe12d425890c30c660c64899834f06110826036806b00d2005c7658f351d3205dc78f803901ae0834827868f0d221acc34e86d5025e435c11981b71ec60a7477383ad17360824730819101211b162078419082e0554232846908de03fc3ec87c70cba1e143c1878d0eaa3e4c3a7853b0f4e1f443e187d309de1b147b647d3890243fa3e1cf7f1ee20f6427745bd8b7a193c8d347a78fae471c3e987a70bce17d43ed87ab8c6e199a3d3c06d0c9e168c2a485648be711f42078419082e055423285f323851e8e18e81308be7009400b816f02d23dfc7b68efd0d8a17cc1f246c580d63b2c2ba8f1f209e1a3c359877900121e222f9c06d1e6a01ac76580bd017622c48ae86530f460d541d08f6288fb055407f806908fa132426b84cb09b214e446c87d91b3e05a487d447d88de11a40aa80690be61194702847d027e05bc0b98d5b1b3e01a40358d77036219ae06b8ff68be71e9c2ed87aa88fb0554034806d1b8601ac6bb8465017602b423e8d9f0402081c1d68deb037a0c748358d8d033a066c6a08d5b00fa035c33e447d80d205540358d77036203fc70284ef08ca11a423e85f31ab6035c0a087c28be7176c3e381dd0fca046440e85dd06ee1ffa23ec0ff02aa01a470284ef00d635dc234846f119e3a040a081dd1ab61fb408c883d0bc60ddc402415588ca11bc07f83ff0802100c1fb85f3121619743c287830f1a1cb47c9874f02aa235c25084990a76187c23f847d08f6237c33581410d8919ae3d5806d00d601a402f8d7d1ada14a4487866b0cce06cc83747498d0a0fd2362c7ab03b306c47fb415588de17cc0aa835506a21d241b8883c82ab1b1407f846f0be6242c20083ff0cba1e3435f8469119e1eac1fb840308ca02ec056806d00d23a040aa81d91b8e37ec1ec85cd04fa15ec6db820d0f2a06f40d88def1b46218e1d6820683b303fc3d5890b0cba1e3435f886302ab01b403580691ada35d40aa83d903b2173413e857b1d0635aa431c0ff121619743c6874f1f9e1fb435f87ab00da01a4431815703ae06c444f8dc10bbe3a9e2e6827d0af636c4741c20d0f29227e03488b7223a2014140827d1aaa0aa46a846c581fe11bc2f9890b08020ffc32e878d0e9e1e1439683f70806) (ReplayFast.packedGroup 6 0x10040348d6310ae197c098806b1a9606fc0368d5308ae009400b83e50be61a4c30685cd0af609f476f8d5107ea083400687948d27230c26f88ea8be7215c1de840100d2100c6b1865f078e132423785f2877b0f1c42b84c9026201a4012801710d2356c20c8e9d0cbe0ef423784690fda1b121dec0691ab6106474e865f00d639a40df844d00da3a2402f8025002e0ef444390250d561a4c36b86e10e521a841f1843108ea18342e6857b04fa093c1068e868d43157c2ba8e870076083482782350f12093409f830b1cfa0c6418e835b075a3a3a1dec0691ab6106474e844d00d639a40128017113e39f40a386a107c60ef42ba87a90f123a1a350c06b1cd201a46ad8147037e143402f84310d4238ac21f8e970a064554241868f100a413c74346a180d639a40348d5b028e06fc226805f00fa00dc7d886a11131227e278806b1cd206fc226805f113e1aac3838510914b0834126489f815a005c03e808300fe38ac74b8e73033a10fc050489985023a32443c0bf00fa020c71591771d2d21a62b688568c4f01ac3168627098d215e098850d206505a63848ff70d1e000c038413190ae100c0988857082e086c20781691ed904de32981368edf01b47828e5100760aac841876e90b306f48364857826220a6034877d10523814704840b02d237da414c0690efa0ffc70983f702d237ea382c797206d05a61c688c30ae205a2379c6d50de50fb610682ab1f62024c1f6869f0dc2093a2c4c3991bd50c563218660842702f40348023053a0a541098d35053e34e2109c2a3055636aa0b4c89f236a1732098c213026201a40128017062a05a41fb85891bf905a6098816904260c54200853d07ee1c140368069004a005c2c48dc08e0b1c14000844b015a01ac03480170ada37fc6ba8d9d0cbe06c42de8dd3103a3a9c2ef85e10ae6028c6d880411a7d2076034881c8e0b01ac034856d1bfe35d46ce81b10cbe1a6e225806900be16f46e980810e121a6c3828ea7103b18644278e01110e37e2382c0bf015a01a401280170bbe17842b980a3085236c469f8df9054e10d404945bd817a01a401182950bc217741598ea700fa34fa2b6c4a707190c7e45288c50796235218ac213026201a40128017062a10342c48df6862b01a41098e070962084c0348e090cbe05a4703813102de008400b831509be12d409188d906260e343198df70ada0f3447b4315862a084c03481691c0e04c40368dc300d635dc26485bd063e0c7432b87850f061cb47c98fcb0992137c28f88dd1046238a2dec06902de02f405d8021002e16f46f5851f09be048c1a0834d074116f61be851f02de01b40358021002e137c25a812306260cf43dd885710d2443c42c4315842601a40b485191c0d084e207813102de04c40b488cf0e0a14f440e821309be01ac01080170246047c18a8191071a100c7618f1b036216f21c6c025002e0e3240ec025002e16243edc4031df11c162018025002e16247b745bda05e413a109c025002e084c2c4c4a7071b0f942ef83e0842701ac2018f6f1d8614f440e416982d2100c46781690b1223a407f88ed0b62084c0988069071a22dc1f5438d919e03fc476858911d216c410984c90c72195c3c686bf02d204c445b816f0f9e054c0ab83f7036203fc47688e90b6218e432b87831f260fb43d4806900be22b46fe85871c020a046ef80a90e0a0e3433388ee871b06c4331866d1bd20c741d4838c8b13084c07f8131116e233c0988169042616242d28403099203fc47687a900d601a40b787cf0b7a22b46ba844b0b8619743c686bf02ae06c42e08ea68b7b0fdc0b44589880603fc4768069116e16f41f5c3f71bfd084e0b484030426233c07f88ed00d20fac44f88e90b6220a470943eb842605a4467806d00d216944148dc707d6227c47443eb81fe23b42c485870cae22c43c1911b11dd084e0b488cf01fe23b403488d309a20fac10983f71bf5084e46780ff11da234c268806907d60f1c3be821287d7233c07f88ed11a613440b483fd0812234c109c3eb0cb905a646780ff11da04c403481690426234c26887db10c715bc70247db81fe05bc277421391ae106446b813110c605a446787db042623942ec889884271f3c26480ff11da1ea405d80ad00da01ac46388eb0cba1e143aa840f08ce3cc47618565028e152c1098ef90f2a081c0de83ad1eb9231e463840f1ee1231e07f84c911da170c47486390a96195c3c287550f3e176c46348d78262218c2648169119e03fc47680691bee05bc3e785bd0b8e23941e588c70bb601a4704806d1b8601ac6bb88ed0f5223ac2e684670af609f432e8db30f1a08343ca86bf0362055a2e3c06911da16f470485c7113323ac23585df118d16f62d885b70b7223a447285bd11d5218e034886310523812431c169105215be2078f6c82d3233c07f88ed0f5204c405d806b00d215bc43184a707b21e9c47285b710523dfc7028f7d1d9609f411482811eaa05a477e91b903621ddc3c487cf20da0c6422783551ec6424c7c04169817602b40b48201040e06440d083a520063982431c56f004a005c42dc5df07c920a646780ff11da04c426e87cf0fb7044408987eb06f220a22b7c025002e231c1f187db004a005c1f084a707c6231c0348e050ade086a3edc0690ade10523d3c06d23663cd2114c4171e3d086e20b84191efd)) (q (ReplayFast.packedGroup 6 0x3c5406b90d68d0302f405d912c8ae71eec1a183410f6d15be0b9856f02861e842b983ad107a14f420c814300da017c79c8f83205606fc86045738ade01b420c8f3910b23d922b7c06b08323b3a06dc047055e029c023813101ee036c2b7822d1f4d15be0238131014e036c0b9856f028615cc0fc87af06de1ef22b9c0a7008e04c406d865f02e615bc0a187d90992169407b87c10ae645fc3e445c786b609f418b45738cba1e143aa857306e61eca2b9c5e10fa246343ea456f80d64712232c34d0fcd07a61d8828103d20abe20784191ee107a605e80ad004a005c46182f70bc617841f140db882e15ba053c047014e036c777841905023c0206dc131014e011c05d802101b606440f48189041107a60988047014e036c0c880f70fca01b4775902b0d2e1bdc0568017013e0a741ba82d481b701ac75480d701ee1f940368eeb20561a3c35990d71de61a4436a86af00720414249806d1dd6009400b8023081e10643ed8f01100a0f94774855f041a08cc14e829f05263bb2053c131008e00e4036806b029a11941578573014e06c40d98eb31d72103c20b841902aa40ac7618ecb1d9e1a3c34886950d32197c7ff86af0daa1b4439481e90b8e124c082800f01b6093476988ed09da1f622e3c06b00da3acc0128017100a0f841f28eb10862157c106847505a608ca2b9c0470262053401c81550d89125e2498104855f0554023841908ca04c401c82af092d05562998154892f01ac1408ece88cb00840c880bb0262011c2078189032606440a680ad00da01ac02f801704123b6c7518ee1014206c421f8ee5010611247f0902a855f06c43e740ff82aa1faa023c0690262011c6cf80ff0a6601a40358d770362035c0a0812f20261b3c056801703ca06440cc8e7f1a8103fe034806b1aee04c40238d9f0362035c0a0812f20261b3c0aa81e50322066407f8d4082ab14dc0aa40ff80d201ac6bb81b101ae050409786bb0dee1ae402f82af1baa03fc23784670f5202a2157c06900d635dc0d880d7028204bc80986cf017600840408ff708ca07940c481931b1903fe0568017013e0a7403482af05ae378202ac081042219ea023c069008e38140358d7701ae03fc41e806900d635dc1d68deb037a01b46e1831d00aa125c33e906b00fa36340ce8d40892f01a4232844908ce380c42788ea81ff01a40238e0502e601ac6bb853d1c0e06fc22680d700aa07e40368dc3015a137c07f8d8d00fe41ac33e8deb0632419207fc0690322017c0ce8d4100fa00fc1c68df70dba42b202ac17300da01a46e1806b1aee02ec0568021211207fc70383ad1bd6113483581891b19011e023849300d2125c1c68df6808f01a40358d77028a132407b80bb004203fc2b98d41008e36340c5819d0b8d011e034806b1aee051407b80ff0ae6350405680171cfe01a40358d77028a035c0db812f0d6a1abc2b98d410322041402380451bee01546d945c782ee43ec3e44055815a01522b9c06900d635dc06b85c71b1a06dc35685728b8f02ec0108fd481ff13240359105097e143428c80ff11a6135c46c4573807e065c08244a583321b3223fc583077b3b7c1fa800d0427004c3ca416f845a13ba098c3bd08fe21548e0857310ae04c4286806b00d2017c0b7865f042613bc34984a5115a131c327864b116223147058df708b614dc3d488e911de171c2f688e507961a02462c3bd08fe470442a885702de197c098850d00d615cc27784a5098e193c32588b1042622b4036806907ee14dc6e08e010b0e23a2458c0bf017a182a456c069110f36741fb8d9e90ab01a42de8df7081a38222dec40107d5084e098850d00d611fc03483bd2382215c0b780bb0ae602b410383ad21d208040d0819107620e9413e85bd08ae1a6c109881d87ee34fa34dc3f71bbd084e03e805f04261bc22dec0691bc235048018db28ae711fc1de8857026202f4035806900be008c42a88870ae637dc6cf8d771ab606fc81f844d081a3504704804308720a046f08fb1053a0a8c14a8dd48ae701ac034845707ee35646ba8d9d037e100481f84e51bfe34fc03e869b0b7a01046e98db1103a15cc753489f80fa1aaa44cc50d0a85221e098850d03ae150a434c06b00d20fdc6ba485588fe0ef403680690fff370c3f6c3f71b8111fe207847e8eef0c743bb47cf828e1b1681780708d430aac049447f88060ef442b8131015a01b40358e951d863cc40b781bf089a10647b886a108fe3be43e786c5049a0c6418e8f5d0faf0eb483247cf80da3cc4106827d1e351b1602f86e11fd240948ad807d1e86397c159900488ff113474a816f00d63b0c0a3847e8d4311340b7806b1d861a843ed8537028e1f3a350c06d1e6201ac76180bb015a081c10083ad03361ffa2f9c5b90b6e1f5c2ec87d0893b1e2c32e447f837e132429984e509be1f643e4865d0f0a1cb424e847f08f6144609785110adb1c1c35e43bd90ae0ef42b685f30806009400b83e1094e21522f9c017004a22a42b6c8570ada17ca349c06b00d206d40df8d688be704c41de845710ae01a420184011ac617cc1ec86930a6614dc7d38d4e8d2701a435085751aa201ac6a581bf0862017c34986818d0211d2350c07d010634b421f8d5c8d2701a40368d53041a01ac6a581bf00be1aac38385150f2a198c30680bf017a01a42bd85ed0c1235922f9c3bd0806) (ReplayFast.packedGroup 6 0x11c01180f9037e04c406b845701b6005406f814102fa19f418d88ad0a7a189c0348401020e1324036805f01f6168c2c383bb120102fe05f80bd0c32181a0c5c855015a01a400b80a30bc20acc2ee82b9063e17346e98db10af6020474140d981ee035c0a0817d115a14f431380f910aa45fc08380bf017a01b40358069004a176c2ef85cd0af6193c2d1827d098e181c3188489217a0c5c21786810fba111418c819d04a21b8c35c80d881bf008c00a80db008e04c406f817d82fa041c277417d81ee08b2083c0690cbe16f206fc01501b6037c27287d881bf005401185f301b6132409880d7008e03dc8bf87c90cba1e1439683f70896011429980690f9a14646fe81bf0a21011623d849880470054098802302821e840ec4023808e10042258403002a036c09880d701ee01a4011818b03ca4724699865f050213bc6cc8493020e10c421f87d31b42020c1dc81e9008e100c034806d1b2e036c8e4865f0802112c00a84c90262035c022820d0cee05f406f87250c1a06fc23e8474820f01a40368d97015a009400b83e3014602842af8575053a06446ca8045041a08cc36986d90dae3ffc35886f5049a041c16a831906160e941ad41e5815a01a40128017107a07941f185710bc2028c6a341e5875a01b403488c3088610f42ef8d371a8e34f46a1865f0b9a06f418e80830af61e620c5c023008e100420180db00d2062c29e81e50452110c6a34229889601b4034865f04fa230c221843d0ae2173469b8d451a6a350c2bd81bf041a020c3ca41e5808e10042018069004a005c1f1822903ca351a114c0ad002e178405141e5804a005c454418b8806009400b91c9115201a420184431a6505f6034806d1b2e017c2e6857b04fa08a46ca40918dbe093a011c047002a036c09880f7007e0e340c5917f0896100c05d80ad00da01a402f8025002e008c0f2883d04020ec40c888c323860a541f184310bc6024482b869f204205f432f85cd0af60d0c1fa874b077204ac6e28de307da36d20bec401080601b4034805f1b9637940be8db8852b1004201806d00d2017c2b885771b96383c6f28db9086a05f20f2c0690806368421a91c911860a046cc8403239201a40368d9700be3a040be81e8831702fc012843d085105f610686a107da1a7c095901a81b32e8409981bf1b210056023813101b603640c5844b00da01a400a8dc5010601a403681731b2e06c409f866a802b011c09880db01b205f40c58173027e035c27180150362055409790130d9e079200ac44b01ae02fc05e806900be36848e48083077220146ca8045041a00547fb8719037e06f422a83f51b4a366c6d4857b233d07960f3837503c908a6106867e831705f406d8025002e062c27183e0831705f4218843f031608a4098803f01b2036c0b9813f050247240d88155094908a606c804700d210041408d46831705f421f80db01b205cc034818b00fa34cc0aa84e70f51062e0be843f0862036c06c8173008e04c407b80bb00d200841148d991a66112c8e48295037e06dc6d28d810a0206ac0c54295807e01a402f8fb1055607a2114c13f0262076606b8047089607620f4c27d1b2905f603480d9008e036c0b988ad036204fc09880bb00420fdc0aa817d03ca06440c981891b1505f60d880d72079041618c911e81f70fdc70040f980da01a43f640db905203662018046814f45fc1c6409f81ae04ba049c1bf025d011e053804703d2036404984171ea9024e06c80db014e04c40238039004a005c07c814301ae024c10d87a720561a3c34886971ffe1abc36a86f704fa08a4106824f0af6027c1f2855f055208ca04fc0fb017602b400b849307b204140c8809f053a0b5416b83a50c1a07fc1ac85cc81f702b4012801701420f840c884968127086c07c814300721e9c815868f0d221acc34e86d504fa08a404984171cc1024e1068025002e024c15584310466157c1f140938046024c350829d05461a4c1498f0681f301ac20b8eca81b3036c0988047014e07a401c806b0ade197c13e80f902863ae475883851d7603ec71b829502fa067406c8ea281f701ac03681431d6605cc01c80ad00be01f41558449032203ec84491511d9a1b5c226915288930aac1069003011e0e9434f86d70dc24544126830b06320d6a0bec06b015a017c00b8295033a05f475186c90d8e01fc0dc86f70152119c22482d71d920a7421f80a2852b02b400b8443014105f603580bd004606440ce8ea302fa3adc1598294870b01ac0368eb304fa3ac41068173017602b40128017075a1a040ff83190322093436f869d011e38dc2b8812d88860f8a047c2ab011d03e60238131014e07a406d856f0cbe05cc264803900d601c434786b3070a03e475c80d721ae451c7a6883d0d0214f418c8f57037e04b21c2c56f04fa07a401c806d00d63acc79480d700d601b475981730f42017c038868f0d660e1479581bd0e12118c22487c70ede10fc799438580d601b475983ad0d0220f418c853d025a06fc79b40f98fb21e842d2803900d640ac34786910d2e1acc7ff86d50dee09f42b983190c76195c3c587610d021a4c106824f01f23aec06b86770aa2162c80882358c260dcc16b40f99ffe083412787a100d6017c18e83850b1615442a58677046608d406c82ab01f23a8c71b819d0f5d0e16808844f070a1c22349c06b1d62)))) (q (q (q (ReplayFast.packedGroup 6 0x67c25648e38992431a46fd0390cb523767ce865691b3017402c84ac91af170c30d48d5a27a462a434c5e720b920f64348a509073462c3c7c78f0eb5207e40f837106f220f240fc81f10711d163a2871691a707c40d548cf879e0f3464348c7879e440a462c8c506e20ddc54748c594ae0dcc58148c38ec61c5a3fdc7fb0eb522c631c8ace89d313a47d448ad8912458a454c553103b194440e489f86e22712449c377150921a61b98afc90b30dcc52642f385e641ea42bc5b7231921568038a56909f190c337483d86ee26c241cc9ab06e626ea3f5c6390fd507ee0fd85408daf1b5c117481f86ea207a414c3771511207e1bd8a40903b09742cf480786e2270a402c37915ed200e2db8aee8ff71ccc25046b1a2061ac21e2c3c50ab91fb64df837515e11fae2d486588fcf410436e47e58c9618ca3eec1df03b626623ecc64f0b451f561b789bc8eff16cc2db8b128efb1dfc3be46a58d4a27ea3a6c53b0e9a195a3e9c5b30b6a33322b7c7d30add155e1ed85568fa70dc41b58bbc8fa30dac5ef47cf802a224a3e6c1f923391f261b58c068e430dac39047c7805e007c09147c186d22b7a3dec36915c91b66570836915ed1b4e369836b0db11eee1b887b28f6f17bc67d47b386d62f0a3d7c48b00651ea61b88c4a8f4f04047e847a38c7e0e1c33447a18c9e12f23cec6470979094631c82511fdd1aee35d879c8f3716b48c84799899a134465947958b72195a311c62309351dfe1bc837114011df64e5837516011dbe3c286588edb1e1432e4751972a10ba34dc48d01c6131a2dfc5bf0aa61d422eac5d50d351d4632285988e9717ac2f78cc4825b12343194107820e04b239ec48d027243f2394c05d07c91c8e1bc89d08d131a24250472186e22f3a36ed04315f91b661b88bc08da72b741b48af28d9f030410346cd8f2e196a2f9c383182515d62f98574826304c466546c98bd63f62362c9c906ea2bfa35dc787206d1ad63ab87688d631e148c346af8e42159a356c4cb099a32fa2ebc7850cad15c62eb85708d4b07744b646a195f20dd44e2469f8d3e0de41b889f68d3f27041ba8af28d37271c1ba8afc8d272ba41b789c88d23190c339468d83be31ea340c36b123119ae33583790cff0dac4f346798bd63c32335cae106de270a313c6010c070dac1bc89e48c0327041b78adc8be70de41b589ea8baf0dc41bc836b13bd17561b8837913f916f631b863b15a915c62b8837506d226e22bbc4cb099a2c522bacae70ae70dbc4e3457193760dbc56b456f95de0da456c4551937a0dbc56c453d8c7e1a32288c1b91ff5008e2d4802289ff395472544c5889a453a09bc4e3026d12960ea9132892f06fc873405580ca015223ec5eb0f3511d60dd8bb288cf11648ac44658b524512231c4e71cf11156033877e889f169c888443f870e3f0207cc1cf01f110ee215842909060efc25644158b0e086a1f6c37106d621aa1f4c36b06ee1fda1ecc2e507650f4e1bb87fa877707e42a143a185ca40d21c2c377100d01f61c283a1107e206403e87f307a6207c2ef882f107216d41dd43d390320e84235883e80fb2064041807d0bc2178c4178839103e0f2c1f490ee877743bc2a6876905521d442b343a1810601f41d04385810601f41c2883f0743176c2ec8839103e20bc877876d0e460e8421d43858106020441c838510060eec2ea90f921de175c2f38847105e152432485c10b310eee1c28803077620e403f80830eda1d9c39e87730c2e179c2f588472326143427c88250a3620ac236881f0bc60f4a1c2c3bb1072020c2f483851fdd0eee1dd882f0bc20f4e3f9836d10210eee2da881887430f2c40c438d871e414a1c2c7670ee6185a18fc6a50002003489b431b8c9619c214ac709001a0fba128d0f10cb508ce317859e8453117c1648604843743ac33c42018c96122429484bc83d314a488641e586d60da449d41d9a2260da41b789f6833b247c48e84d1124d062e2da85af0b72344a0bec403055d05560988cc90bd2333a098c5ed0bd6330a083c1070ef904b608384151c25041e201821a81ff169c2da85b3198d03ee65f9141197103e607984fe81bf120c28240db839e049206cc63320ce035e2ad8032817f18dc7eb8666817b08747da40bb839a0cbc04780eb1f6e05947ea8489201e192c25e40a7809210342b183d2811f03ac818405f81c60cac86c40478c020314301403f8c2a1312012c05100f1008e31c854b232e196200bc587049d00560238015002e100c035806907fe35ea00bc06b00d2005402380bb015a009400b803f00be100c6b48173107a080401183a5076206448e68d7104fa35ac8018571025a34ba02fc047080604c400a806b00d2017c697819903ae00fc07b81ab01fd017e00a803f008e008c0aa805f239a009400b87a280bf00540238443004500fe00a8047026203dc0538023880621a200ac047080601a4023802301b604c400a80df028205f4456853d007e0fdc6fe403f8262011c06d80150046037c06c814102fa22b407c885501ee035c8bf8107017602b4034805f037e115c14080bf0d36192c329818b103a01f401f8fdf0cfa1a7418e808f08ca07fa047c0bd017601a40c881f9011e09f41d08dae817f011c22b81bf0262008c07c885501b600540be80f722fe14cc083806900be062c40e807d113e1c1c28a8663017e) (ReplayFast.packedGroup 6 0x2acc26789349edb136c26a8aac9eaf17b42d68f0c9eab30141c48ba29d6709741d149c38bd623542198db48cff19fc4fc46f183821bc233fc34d0cfe270a378c44d0de123b62f58eb307660b4447642ed85da0eca7a6c05d1d4d393629490e0850f0a1c1538e4c9e870dc42bb469d8eaa1cb42b5830f093d02561dc845100ce020c0db86ab1fbe1b94813869d083e411c0bd80949e73018482f40a78866029a04fc1bf013d3cde22883b907dd3cd60df813285530aa43784f3389ae40e47e648df899a237a795c4890a52131a794c6871f41369e0a181411b4d3c7e112829a9e1f191c78742e18b860b8278dc065236d04a603181289e2b018c80642eb8b0e405c00b4011828e468c20186b90ef20044001913685bb0bac16e80c69e1f13943304f098c9217fc3384f0789ce459a782c05b07c127661ba89d89e0307f477e48818bf2220277fc2c322913bf61c98391018d3be61c88671058640d2779c51b0a851e5e3cb91869ddf143c7e04eed80ae016c0d14eeb816202cc3034ee98182030c3034ee7810e022c2844e459cfe3a322fbc087010a02ac05a8e4485c30b842fb861a9dcb03240514ee186e2228a76dc5970c653b5e0fc81aa929b0e0c4a64ed18a06142429381cf018d2c3e2bb837119ed2b3e5678b0e996f0f7465b4ecf8906121c7ea4ecda306044448546cf81621b3a765c1c31fa93b260d581a701ca44d263fc05b02452eee5dd8c7e9a8b194c6a24ec386d228fa75dc519221904b6327812c9c9b393478782a31e113a9e0458ea683df043c0f781aa9d730e1c1c18a589d6f0dfc56a4e11830e3842759c37d1f313ac610b82989d57072c075813c9d5307347ea4ea7877e00ca747ce8f17b213445fa4e8f899a3a3a6d1c37706d629ba52bc36d06d6295a6bdcda31af605347554da38282050c6d14ea3858e0a6a567cacf09ae3a5a74ec2cf0c15060e0c181a5038a03d25ddcc2506fe2eea74dccb30a113a660c285049d2f2e045c284cd17192da631b916d1f8d26565b489949d2b0e0c5ae4bd197a20a2463c4e8f89ae2f52746c65302593a2608480329d0f2a5c2668a929d030c041818032996f0f5c65b4e7f860a39fa25ccaa11566132c55744b3897212cc3194e7f860e00ca73cce7912ee136c6484e7989aa13344bd4d538c6e354a734c06502d1392e30f8498996f046465b4ceb890614240cf9104972f392c4834995979e0e245bd44d9972e265426c8cea99ab2f441b58b02996f458418b830100652e76329848d060e18ca597ccd5196e2cba587cb0f173933de5798c3718a2132c6314af395e613442668c2c99ab335467b84cb1a1d32de26884cd196d39860f9854492cb0dfc4b2431f80ce0c7a72fcbc107122dba5b4c38707062da272ac13b21f9039e07380e90c65394605980c3040d392e0e481a49c8b081c0d14e3d812e069a71bc1ed018e025c8ce4e11892214124c9cac307122b5a3d5cb2108d22c4a35dc6bb0f5524be4c984d109aa24ba4c9ca9309ba24c24bfc99309a213544bf4993992e13744c94d9d804e36726f2c64f0b35372e6ba84031d8536e626190bb09791e7e2a6879e977318dc31d8bb89b6f17341424d919b222d5a6dac54d0ba136a62d58d229b4b2a1432b49c18c762352449c9c1112536862f59139230d36661e78d989b3b006409191829b3707cc3eb4d99879a322a6cbc3cf079a320a2fdc5fb0cdd13ee8cc84fa9b2b136c49e44f98ba2466427c4d918b6a2c522adc64f0c66035e2ac80d684af156c12b48ef878e23ba6c0c3d509591b362f58d808acf179c337449d8c6e1b32121c49d0acd08e611c8243006536062d986ae893b1d6424e46778cee083485b477384860c5a357c6af0ee61d543b3917d054a35626b5cd6b0cb935c632b8d6b9f3a45f2530c37314c135a684787529acb05e40d24d6189c243ea6afc227062d1abe2a6861705420aa43578d5893830dc44e04569878e15a2449c89315fd35761b88b489ab315342e9489386ee2a2a42cd1990ba120f641e837110b120f64498af8905320a441e4a7f94fe0ddc5784839879e20e26abc1a5034e355602981229aa73e5c32d44d989b2326a6a8c41b1fdd213e2f3850d109d1e1e39c873b0f0e1d9432c861d0ba5353e164831a9a97122c3f2442b88ba10aa6a3c2450af1351624586329a7f17ac4764d3788da11a464c4d33976a344e02b81a899f717ac3d14ced883a3fba664c2d30c2d199e2f5863f0ccd32ce22e842884af095c2cf4c498aa615e25e1c3c900892ed60d281a90196028a5d9c01d00620f825cbcb9713292e8626684d109aa25ea5cdd13b0cb119a631f8668972f133c2698cb4965f33b426b8c9c961f2e942658b8c95ef17ac7cc4af395e631222bbc577162a2cf42658b2e8aef2bdc2bb84d7160d2bde58584d1164d2bce26b8c28959f2e5c2688b84932b26744c184cb13292a1631b863b0c722ed24fbc4d712792796236846f1609277e2a785e90ba527262cf859904b6181a4e0ca5306e62bfa4ddc5b9161d247e5a885b91621243e24087e4921702ac05a820722e1241e0d281a90196081a480c3bf085123de2f587aa91e707d41d948d38222234a477c479095123b689c9036885b0efc216479d89021e72475c8eb0b6616e465d48eb9a2e16dc66548e9827a131a414c37110511e76270879c8fd71da43c387ea91cb)) (q (ReplayFast.packedGroup 6 0x19441d14199850e0e7c0cc81270f7e16942cf812900aa02dc05a8eb2850f015409480b7016a022c04385a50a1218a43168eb30b3d06662bd824901160214015801903320a1c6978d79073e13c43f483e707ca35d21f3c3b908a20fec21b871b07e10e7e02a82490b4a108420088c0850f015401580190b4a12ec25b8ee7084223e41cf828707c612a21cfc5db073d0a1e46d88f9049200ac00c83e711a20f3c46084051bf506660cc8055025202dc05a8fea833315ec124808b010e359c6be8d7909e6115c1dc85a1011635e40428d2f0056006424b412980aa0924033808b010a01ec0158019010e0a1c1a58e6f02523a840cc8d671a5e35f46bc84f308ae0ee422a841f092f10c421b83e31ae9115637286aa825316941a58e6f025210843f4845509fe02240458dd7010a34e4015801907ca125c6e944ff8b4a10843f4808b010a00ac00c808706ca34c46c783e51b16125e2228401092d11562008870884302e405a8f0f0a6106661a58e6f025206f42bd8067011601ec0cc8e0d08a21a140458e0d077211441fa4199837a15ec045802b0032115c0cc842107ea0ed46fc879d07c9108622b806700f61a120ccc57b08aa408422b81bd00ce01ec81241298af6022c042807b0112021c69e8ded1b1237440cc8d73025237c20ccc08b1bda021469e8645005600642d2842103320f942008de9088a125e21b88a68843022c05c80b5010e421a094c1b701ba0ee422884f3092e115421087110e2a1b0c38986b908ea05fc20f812f05160234094428780aa15ec124808b01122444143888d04ba1d2445183831bda37446df84510772401c805428780aa24442bd824910ce1d244518387050e0dc44224287811637b41dc8451011237440428d3d06160fd438887170daa3fa48058dbf04ca09ac6d784ff0082083c117405584920a1c33d80550eeb3b843a4c3430df5015637f80b5004e0d2c1ac813d0af6022c03d8089010e1d2413582770eea01546c28dd71ba236f46d581b908a23a0a02ac08b010a021c3da8d3d1bda36246b98dbf1b5e0ee406e8211008201523dac08b010e0d946c18d8f1ace11441dc831d10be21942da8e7c8eeb21fc44485b510e11d262bd8067011601ec04387751bba378c6c381b908a20ee43a447758802185445f467b8dfe19ec1a98831108216d440d467b91f22424422834d121a16d42bd88a30682021c44680670116021403d808910ce39bc1bf8d3d1bda36246b98dd108a20ee406e828905160fc44058711047a19ec0208dae850f0a1c3ba83470df51dd605b80b506960e62143c5a511f2242414385f5073f24342da88c0850f0214044859d04ca09ac15d880b050e0e7c2e785899a7236ac1558dce873f35246f382ab1b750a1e04580850112350c1438dd6849316946ad82491c0e0e7c2c4866d0ee90e7e70387b51dce23840438d8d01123754819888d073e35061b28dea8f6b02dc05a86290c5a16242cf87750cda40221cfc0b7016a22341cf817b22f21fc23bac0871b1a02246ea8deb06ca22322c4c0891baa022c7018e0b0b9e2422124c0891baa02141ab835906a60d2c124826b04ca1dd46f082bb1b660a7c3da42498af6021c6c680891baa02dc05a80190052370c108900b0dbe409c6a08db304920a742c44d418112375410880871b1a02146a080b7016a0a9c2c4c28d0b111dd605a802706960d6409e8d7706a602246ea80ab010a169413582651bc20aec6d9829f1002158c6fb8f0f0eea081c6cf4d5b80560064817903d2082176c1f14775804e00640a081491ab61dd47025041a08222d42d388bea08316ac2d788f4a07b022c0428d411c0637dc21b8445119616ac453503991f216ac4605033817202d40458087210e381e0438d8d0116141c70388e08b03382c2c08dc2a05f240c05b80b5004e00a41a5826110c2370c1ab8359027a35dc18e8588a05700c401783088ad311e431085690959237646e918aa03f16dc7e5501b8a52426280cc3cf2315405e20d8db4a01f14b4263500d83f215027f6cfed0ac9401e80f83f48e171c3c38550038a5a43127fdc4d109ba16dc4c84ff99eaa342227cc41d09f12e6e2a785e90b5a2e6a7ecc4331fdd25764ae896b069a3f624aec36912b9036e06d85029fc3440c2eb4fdf803a42aa7ecc9431faf0dac4ae4e459c8a00ca77fc4611dfd3f3e325852f0ce51ac61e485b70d613f3630a82d89f430ea48014ee59f42413a025c04b1dc935a623d854d079e159420e8d689f97215c26888dc9f8345fc26f8fb580b612a27d8c5eb0ba53b5636f86e10daa1bd48384e7d8b06406212bc64f04ae24cc019441588b2105273dc0470c0a11843394e4385920a6a71dcefd0ce513ae1e58564833313ac33041978332065c0c98e42833338ec0cc8ed49ce739cc7154e719ce2065473d4e739cfa065473942eb842211641754e759d0a38cc0ca8e749db306640cb8ed89f530b3c3034fa793560dac4d74e079c0e13cc7014fa1a0a20b527cec1891f03006c7c04f9794a6399e1b58a769a9b399c0a38d4c9f07083c14f86ea9f0300bc1f14f7f806200bc18490669efb283c2da8a36920f241c0e281a49edf01340914cb3819e081a3a2c3bf196517c62bf83f50e8a17c2048c06300ca0c9202ac05501213db61bc8a4495670dac53449338ab2167a498cf6d126613344984aaf955e) (ReplayFast.packedGroup 6 0x1a8e02a80cf0d0a01a4225871720423fa439386e504fe389435184768dcb4084393868508961184718853508ee1a9e13f8e2488ef185423b46a38a6a38c40e480c705920b347118e210422160c127468588060ffc1fb8d2d1c5e422c714467b8102388c2c1903b1c41194614f82d6883f15fc714841f07f6448446185ba8c17020441045f39c46447c70d44678b42119a2f8c58708b2408437083f10026005a2d0c4030829119e13d8d2c846b119c808823508cf15fc200844b0dea40841f942eb8806105471082651c4a100c3098e1f007601d434b86f705ae0dcc16c416182c2059469684071c5d02ee0d680bb1c3a3fd40af80eb1c3606e471383ad22561f5a05dc1ad035e06d40d98e1b1c62389c75580bb1c420b2c1aa8398817702ec7118e2b1d56058469681651c5e101c09f82eb1c6a0b3c85342eb85d6119c00390e28b27005c715458f8d4e131a2c4c5930b1d16061fb84031bf5136626c856d9cf22e8426e84d7131d14c666a8369223113fe26a84db19d113a65fe84cf1815128e546836914f1125e1a3836d06e62b5a239c5f318d911565d78c6f06fe305221bc43716e60e245e34437870e0e0c5b24435880a296c5328389151d101675c8a6306fe29ea1f5c2f712ca25ca17bc2f712a90f9e4ca8bba873f0da4535438192622aba1a3c37106ee0dac53241e583ca255c1b8893885ef25344a742af88f63f0c27a428b870e3a52120cb9f17fe0dfc629420986ea0da44f0414f86e60dd44d9412988060faa02ac0550bb204a202ac055041216dc12087fd06ee0a2c02a82090b6e22540a7881a851709041b483730ff10a1e08c918284831774094420990fe04a42ee836d100104a610482410bc204a440442418bc201542dc824106da21c2120c0550b721ff2104c20900aa16dc2dc88f48413015445f85b3116905fe0bf87f506da204a0bfc36b06ee1fe20a7c33f0df504a61b6888880f7107442c84f480ab01541a9807a811b18ac317859880f70154446807b10f6459203dd1751119015602a807b0eea211203dc35700f60d2c1ac8129016a009c09e80ab010a0064043811d03fe0234037814f0286053474f414f9a9a39b203dc5a509d201ec094d1710b4a0d5c05a80ab1e1e081a04ac5a508120aba03dc357016a02ac0ff8019004e047405a807b0f9602541a5813c812b13840378095029e35ea04ac085010e02363d880dd08121f1203dc019004e04740458085010e01ec06e8e47011a0de43dc408d86ae102444a80b7010a00a40ed8e1d006e0d2c876857b0b06098473b407b8fbe0d5c1b887e280ab02341a5805500f60904484880b012a223414485d90251025602a807b0482202c1388265012904a61048903121202e405b80890c0a24342f481291e9101ee104808d017202dc044807b068e0bc4172890912062234302890d10160a242f48ddb1e9209b4094c5831e4d01ee104808d00aa0d2c3d689091206228c143860d05d2202c4468289025209fc05c80b7010a01ec044808702fe361469c8dd50afe11446ed860b073e100421a838108e504a604580891bae09b40944287816e02ac2f082f68413023402a81998b4a22a2046c055011a1bec2f080b70156176417b417f9baa160c6de408d8842023206ec2091ce5025604280890b12025469a829f1a75025615182a71b590236045808500f6022404386fb07ce06643d688671212228c737888d092e0dfc6c48dd11a7a37b46b98289051611441dc81b701ba025405486a3083a1b1c046817e833301541f386fb016e00a42d28199080a098444e886d092e160c1438dbe880b1154251419980aa0f9c01380290b4a066432183151f7a10dc2a9859f04ca0d4c1848404886f3ef405c80b7086d066602a83e7094606642ec84fe833302dc05c860b005209840cc858089ff02dc05c860b11fe241443088fb0bd60e1c6fa44a3817202dc2df85d90c0d125e04480871baa35046c641998b06066222acfbd062a190c05c80b7004e00a41a98309080a09948d284378bb21812202c0b700560064014828504c2165462486330bbe128c1f04241810a0224120405580aa0f9e1f38404884302dc05a8436880b101421044378df60e62210c6fb049108ce3158232883f387c2b18e28880b02ac00c835900f10f9e1a583e70686228a1f3c34b06d22232124d165111904a604580891e8e160c792405582520154124834b20710e7e3318319011602246eb8dd11bb6114419c866d1ade376406e81b709e6145c2b68f34850f02240438dbd06ca360a124c34b120504a602a8249025206642c186fb113a0da44414199816e00a413080b50112021c6de8d83074636fc37d836510da212c1c38890825302dc0148261011602240cc82871b8a04a46e6857f11f50a1e2d2858312060c542c188f1011600ac00c808909c222ec1f283fb0b6a374c6fc8e0108a20ee42e785f0833306642c189030b060d5c1a9889d06e220d20ccc0b7005209842d2819912060c54015801909c222ec1f283fb1b81066605b802904c206647378d6c833302dc01482610cc606646e4866d011236f40438d831b7e0d94015801910e216ac20283fb11f2371c6e084e107c906660438d83036e022c6e283b908a200ac00c84f30a2e1d0439f90210e260fbc20f83fb08620f8c6e041299b7a173c6e64055816e02d402a81290332))) (q (q (ReplayFast.packedGroup 6 0x19603a80050499009e18e824c804338ac05480271c6a0b0c71282cd1c4201940758e1b059e389c1648e2306ca0844010807f01aa04e412785831c660a0c6968163027e05840af80771c3a1a3c34a869707521ba438186c10e121b4437b82d90716079c148818108a211f20b1c0a9004e38d41668e2102720b24711821101620b0c712824f0b0638cc1678e271fc60c640758e1b06ca024c13e8e1f05760a7c7c18405074a0ea485e82071c3904e605480271c6a0b34710806501d6386c1678e270592388c1b28021018a01fc06a802f0dbe1b843619025030211440b14027835e1b7c05481391c4a0afc71082bd004d06be0758e1b015204e471282c11c4e0af47118365057e38841088021018a035401790270d860a440c085cf02c713c42178e2c827338ac09c8e2102c634b403080eb1c3602a41658e27058a388c1b28021016201fc06a809308b21aa428886f7032206bc1d283a9217238720d7cf8304da0aa20b1c0eb1c3602a409c8e210596389c1628e2306ca389c01f8e1d07523e0c1338e1e8273058c718845b004201940758e1b00fe107a00bc139002d058e1f98065004202a40758e1b00fe1aa437b8fe9035e389c0b18d2d007e3874309904a82c7008403280eb1c3601fc8128e2b02c617c20d7c2c7004f388c1088592804302a405880eb1c36008401381bb035e06e47188e1d1c4e3e9401f82cb1c6a34b47108e2b082a058e20385ba815338ac0548e3504ea38840758e1b00fe161c22c80ef1c3a06bc76f82128273004c1fa40ef807e1a1420a8d2c8153024c1468e27015204e41d140a982c60a3471382751c4201940758e1b00fe03bc01786630cda38c40dd84311c5a114c27980a90e86145a0b1ce2b04ea38840b18e23088e01940758e1b00fe03541f88e3508c2117c7188e2d037602a4363836308e90fc6108844701d6386c00d80170b0e1b9c305871903760fc471883b908ba38b21f8c44701660fc43b883ff1a5a14d403c428d81d6386c03f81b904ea388403287150d521bbc06a802d0536388c108851106f60a32218c505085d109e14d8e22883f40948108e2b0b0e084e10983f487e711647154275866238ac07780ed005a09840758e1b04e209d469642a99c6609a470f4275835a38d422c857b00fe193c31985911c66102405d9022826704cc7d68f36838b100c20f8d2c835b165476d4163805a0a6a09ac26b1c41024e71580931c4204d469684030896086c2c38e3504ea38640e28e1d0896072c70d807f035a024c71080650e121c940e98e310a6e04d4696840308e210c4226860d01521d0c06180c10af61824331851309e213cc7168f39084e00f471441358126388403282751c32112c0e58e1b00fe06b48129021015e04d40b1807900a238a40a4c3f7216904d613a8e19038a38740e98e310a6e38bc2a2814907fe04d44bd414984ea38640e88e270896052213ac2751c3a112c0498e2100ca06b40088d2d0ec6389c0e68e1b00fe0aa48129021083e0fca154c2751c3a112c0088d2d01260aa4710476384ea387422580111a5a024c71082530553160c0ba42758896024c71081c3038e386c8358e2682a30a0c696412f855a388a049c1ad0126387401f81c3039204bc69640938e82024c0d681471c32072c0e9812f84e6099470d8e311c66387c03f803b1c56102422b8f3881271cfc060827104ca34b470f82a90d2e1bdc0978e27012638640e28e1d1fb64054711829d1f3d024e138812f02a238c43b186b304ea38740e19131012504be3b186b3035a07440e68e19226204ba3b1c68f0e820aa61548e3304d2413c70f42a980ee1024715415183aa072413a8e1c829338bc0a88d2d035a00fc70e81491c32072c138827f04f6386c7108e251c3e01fc03283a905510546717814b02a2071470e474184e234b239fc26b1c4918461398e3284eb09ac0608e251a5a389c1d482651c3e3b9414e829f1f3e388a136c61105b1013e13682751c4a08d4719403f807e013c717403f850638cc01f8e2a84a706f4031831d0e7e409433e86e1001e094a39fc00900163ab238dc61305960b1c7108e2308ce387c8058faf0ca10ce670c83391c4d1c562258e2a8e2704fc0a386f5827a3862372c29f211a3b920aec1bf037606d470c8e1b1c3a057413c8d2c8d470b2c01680f10d4618cc746864f04c11a8e01682cb0b2a0cb4130444d889a416a33dc15100ed05c61328e1e819f419c893406986623862027d08b1c5205c471580cf009e387c03481748b7712dc717441f880205d61418e32804b083422580670166118422f8e311c5a020c20f8e1d036a40948108f3707ee0ffc7148e2f02ea009229ac1631c5d107e041844b00ce1a1479b871720423fa4812824d037e06ec18c8e1902ba386a13cc685007601d4347870f05d638d422f8f371c59029e0678d2d0d0a4342034c3b50d0a112c1f7856300920ed4388870d014e38b438c86990e2e1d8c34280751a5a01a413f845f1c4a18542dd857f1c6a160c71082cd00da1c6434c902100aa112c03390e50cf634b406780c7035a4092034c03f1c5e422c71483b51c6a08d43078e2504f2107a01fc055019e1a14034844b00ce1b9400683b91c5a1bd4351845f0e26160c71082cd018e06b40e48e310a6a00fc35347138d0a112c1f946e58dca1bd671a82350d4d1b96342844b07de) (ReplayFast.packedGroup 6 0x388403280731c5200340408e23043a020c7168017015a3d3470f80090632001c70c803f04d6034c031868f0d66288a031c063002d01ce032800900020c640038e19037a005c01f8d2d014e38940688e1d081e051c7f88072814f01940408e2300d61a5c37b82731c66185405e82d680d700fc8528d2c80cb001c70c81bd007e34b403087090d1e01948528e2880cb001c70c81bd007e34b403080170e121a3c05680ab001a09ac06983290666013c70f8063814e38aa027c215019d004e0038e190496389c0de800d0126194c835833d1c3618c47ea803f1a5a001c71590fd080641d42808062800f005c01f8d2d00c20034049800701a23874009870f0e2a013c389832f1c4e38ac0d984030529013e0328e2100263ffc02783191fc6388c003803f1a5a0ab48618e1e80cb0cc4027ce2b007e34b4201844b01760c7a009c68f002e001c0688e1d007e34b40098e2f096e38ac718844b036a01b2009c4170cf5001e71580070d1e1c3c0e2806b1c4200fc00b8fff001a034c22583ef0026093418c8ff4800f00fc696800d0126001c09e813f02c201da003c03f1a5a01ac7108017015a02ac00683190ca6001c71884bb096e38bc20390d100ea01dc70f803d009e08640678e28800f00fc696845700da06d470e868500ce019400390cd0dcd01b601f8d2d00c2100c839800100cd01ae00b803f001a1dac0694017802e38aa034c1b11c39013e0068093027e0cac09e402586320034049813f02561bd200bc017009e388401f8d2d012616840128403089638d410d857b0b0638cc0348e2301120b24063806b1c3201b43d2907480db06f406a8e2680d3013c710803f1a5a005c22584030436160c719857b0b4238d401280691c4e0b3c03680d51c3242fc0438e1b037638c43368e9c81ab06fc07a8e3080db0204225803f1a5a100c83a4069809e38841088081089600fc696840300c241cc225803f1a5a100c0278e2100d209343738fff0d1e01d400390cc80d306f470c83190175013e00b82d1007e34b4027806d002e00fc696809304e638cc02a8419018e035471582351c6a04e4230845f04c238c4716831901de01a40998f3700061c6434c806681ab38cc715857b088e00fc6968419002e185404982351c6a118422f8e311c5a418438b90210e321bdc393869908ee1e0403b85331c3a04fc10383a51f9902f614e80bc802f005c7124067880601d200bc017026a019c2c18e2a80cf00fc696806700da3884715840904ee387c054c20d00761f82033c13500ce38d401f8d2d1c561164204821a80cf015401f8d2d01260b0c063845f1c5638b483087171fd243b401d8e1f04c63884805812e807f1a9c07582831c6600fc70c80671c56112c200858308ee1c9c81086e1215d00fe1418e33007e38740d88e2b089611fa033c03f1c3a14dc29c85bb1c6100967158e2100ce387c0128e350b4208d4054406780ce111c2338e3508be11847168e3101060ee40e28ffd001a024c0da81bf1c3a386401f8d2d1e6e1c5c38c8fe90d3201dc032813f01a90096168845f1c5a118471881c50106111c0128d2d007609e479c81b51c3904e61688e3508be38b42308e31038a0ee40418067088e085470f8ffd02ba03be0df81c10671035618c813c80c7020c716402180fe06448a68e1a802f0a047194011a0da3882006ce2b0896005c7108e2b004238640068e1d0362004409c400d9c56005c710868501de38d40068e31007e34b410d85831c6615ec0108e1900c603540a59073037a389c07ac619214103be71580171c42161c0108e19077a06c40778e1c81ab005c7108e2b0042386406a8e350b0e094c71382c10e36389206ac0171c42008470c80d5059e0b247138e23037a0c7483c40a982a238ca00bc017058a388c04080211c32018c1658e27037a409480980d5015238743bc8740815300fc6968017057e013e1668e3505d638aa00bc0171c3603cc07880211c320354016804f1c6a06b40a58261063219f40de86a31c4d013e0278d2d1c5609ac175404f809e38aa006c0a91c5603540108e191e6a1af438c80f51c4206fc0af83ef001a19f2054c0f51c42008470c81bf1c560c64138826502be34b470f803b00ea1a640548f390e3215ec3e1415f84e609c471984091a59052e0168081084d03d60108e19037e38ac07a81399a5a11fc0ba40f5804238640df8e2b005a0ef42c385831c6a38cc07a80811c86388a07ac0211c3206fc00b8e1b01e203547fb867d027e051c0a58319063a387432f8e27075a171a00bc0211c3206dc03f806302c61aac38380f51c4204e418e8e270632057c00b8e350126429c71883a3004238640db80930cc614541cc83ad0a6e38720b1c0211c3203d47108139063a389c18c815f002e38d4715809308ae429c7184139827238aa0afc0171c6a03d471080211c3238ac1678e27063a04e6225815e802f38ac22c80f51c42161c0108e19036e01fc03186a90d563fa438c801681eb05e409c80f5004238640db807f1c56058c71a827304e238cc696857f20b1058e03f80211c3206dc0bc813901ea035401682cd20aa098207ace2b004200b422c8e35059a098418380f4827304e4308415f8042386403f81b701aa19f209cce2b089615ec0108e19036e01fc715827120b234b207ac48d01e903ae1388e2081533e2c71180811e71)) (q (ReplayFast.packedGroup 6 0x407479f42638efe364212fc38306fe2772129ce851b4e3aba126cbe7099a2fa211ac32b098508760f081db13cd086e244852903d2192c86f84c0842f31ac1b48c10842b09bc81d82ba84270de44fa420b9a1a1a3451c420583c6457a0f3cc6b06e22d120f1c4b721be44320e9c43708a9072e5e3837513d1071631586311e3d0706349836b06f227b20dec5b30b722f6c1b78a0c837718bc3158631044a40ec721859a815b02b428441b986d62cd2091c63d024504a620081288293112c0a440218c9e00820dbc16d0f2506d614e8496828b193c499409f828a027a030c1a100c106ce3259002836312047e0418f8396063a0d7c4891da106b62769114831b07dc6cd418b8722353a02cc0591f8906260c483ff0b010626431840b082e37da0c0c1170216035a0bacd5f0ad505861e784cd1fc10576270805e826b06442ba4133826a2ce4588813308d22c7a099c5e30265052e2a991a50b320b340b8413984be05c209ac13516a60d5c2ea8161026a052c5a9413582ba04e409a4169a272196209cc139123e05a20b8c4610c0d05a60ae850d106e20ec382837d15ce0e0c57e857303f20ecc1b68a5102d2148416e41698a3a05720b1c47b104613dc07b8d6482a30fdc0a8415f89a22f0a0aec15d163e150c0af89c702c307e436e415f86f6178c528415d82722d442358b1082731b742ba81390775056e2e58f0e82a3152c2d5858a827304e428f8b550bb22d0c2ed8b1f1622052c5a985470992137c3588b2a829713942a341398bba20a42ee8a5103f20dec4e341358a3e2d52099ca5106da2b9a097c12f1a4617bc693412f8bd617b4690412b9a4a34ac2f48d288083083415580411da9048e2a785ef0b1904162958e98814f129c05340d181a2081a07fc36b1485038e26180e31b7103ee02d84a71f66048a07ac2cb04c103be20e84fb0ba1017e24090fb0952016c1f1802f078612f426181d302b604f402f918e81d7179c80d40e986d629e206dc2fd0ef5035612e8597035a033e7e9830881973bf47e78880817f192429180bd8bfa19ba05dc0bb13620da44d740bb86e64202056c189031a073c28140a780b61f1c1f240a58062216c5d940a1960a0f3c5834093822a042406b407780b642c203ac6672052462a039c5eb1ab101b684d867280d70dfc1c48c3880d3069c02981a480cf02ac05a820480cb03a43d7406381b61c7a030c0cb00a60282027c5a30b3e179c2d280be8007000c0c5804f0b6e16c4688404f8316346c2af818b1b5100fe67f87b719f9009e1e78564804b0f6c25640218ab2166200bc38f2179004e5eb801186d230aa007c02f003e0472002c0051cae393c14f8e52801b073c7ea400b86da2b82004c36b1819001e17b83eb070e0e244ab4005800a3cec1538f10800b0aac1518f0a800703ec23280ff19a1000638a80011c4200240038e19002e02c401f8d2d0126000c0a38e1d065a44b2001c0071c32000c034800300c61a5c37b868f0e1e001c70c81bf1c6200240008e210016003c7128011066a0cec715800d1c3e001400b86510c1a184c8918e34801b005c05680ab007e34b4006804f1c52103c85a4011802e000c0038e19036e386c00480011c42002c0078e25016200fc696800d0126004471186e502e100468a681f5223d000e0008e210016001c70c803f1a5a01848008035000600f401d8f151c52387c18c806480170204002d03b1c45000600480071c3200fc696800d0002387c00286950da2002c1d283ad1c3a06c40f180210f11002e01f8d2d0126000470f820d002e02c400480050d1e3ffc12683190016004471286e51c46001c70c8013223e3c6c0db8e1a8017001c70c80011c3e0834002868f1ffe0934004803f1a5a01840a380251c3a1c241d6800a800b000470f803f1a5a00ec0334001804e1a3c00086e70e3200fc69690a91c55000600080270d1e0014126802500da38aa002c03f1a5a0014033c0671c55009e004803f1a5a001c70c8001028e38741d680611ffe002c3848025049a3f8c1058e2305620a4a005c08100fe002c7118e1b020a0932000c009000e386401f8d2d0022389403583a500021a5434b83ad0da21bdc70e82d503620dec0f14001807e34b403880630002009a035c009000e386400b80b1007e34b40498013004e06fc7188e2b0b42427c71a4063800e38640d88e1d007e34b403b86851c55009e0038e19007e39a46964013800e386401f8d2d010201fc0528e231c3604147f940118012001c70c8017007e34b40688e1d03623fcc18c83ab001e020403f85f2801f001c70c801701a238740d8803f1a5a01840b44009800e386400b803f1a5a389c0de80091c4a034470e814700221cfc004c03f1a5a01840038e191c4e06f400490250dc2404c0098e21063a009c0078a228027004c0038e191c4e06f401f8d2d00c20024384868f00d638a403180350076387c032c215002e02c4056803f1a5a0034130857b1d4e38b41348e2b0f2238ca031c013000e386471381bd007e34b403080090e121a3c006809320021c4c70e826500c6387a004ce27000e386400b80ad001a0204041800b1c4638b40048e1f042e3d34714806b0d1e3ffc01382651c41002600480071c32389c0328e21063a229437186b914450196713803f1a5a00041398e330c2a106403a86970dee41a2009ce270026) (ReplayFast.packedGroup 6 0xa5e205829706da16cc232c5e3153d102e5ed85b317c10bae04f801108160bac22cc36d0bc62a82175c011013e0bac205836d08b2178c54a445986d60db400884590bc6290a22cc33f08f60db4215863b0bc62a742a680db0f0a195c1a8892e8857178c52e440b869a2b641bb843087e70d3c4ac42eb80222f6c14bc36d0bc62a6204fc011013e07f62f1847e813f004403dcbbd00d3178c1b98a66808b0da400bcc350b6630da008c01706ae119423b801708ea0114008809f06d230ca022cbd7013e2f7a00bc069002e2f4c1b685dd1521005e03483df008a102c1b28017232a10ac03d80ef8bba119a03dc07b232a143423d80ef199a107427a873b0bba1d9426240ef88f60f3c37f8391232a14342fa838d0bba0a5c077841d0a9a13d47a287390512297417e863b0ead03be2ee836d1539005e00a8365002e22bc6478ca91946152c2d4863902c2327c0d980cb0a3e07f41dd85451412139c1f98978802f0d9400b807b86da1774549401788f6005c6668cc70a9a03bc03d85e70afa0e342ee8b8d15420bf435a917280f7153420e807b1b6a14343b49189171a0bf4320875681df153423d83cf23160bac3a986350c9a1a0c17e8b8c802f005c2d485dd091d005e23d80ef079e330c2a586391fda058417e8cb1002e2e221b2c5dd06c9102e0228011008a01a4205846108f611648ca850d06d230cc20e84f50e761d942ee917314f913168b98aa088b30f3c1b48c37186630c416285a919ee21a420e910888171164022c06917b62f545eb8be3079e11ec5ef841d08162f742fa919509f614340228fbb09e9102e2d480ef8c960baa04fc41d079e11ec04f85a5062a132402287310e561d9439a8db5109e13d2034c4ed00d1027e1e7841d1ad2213c884406980d2320c6458bd31912321c6408c8508f615342d9836906d6309c582833f16fe18ec06d876e80d3027c5ea8c8f192e32646498c9b083a03bc64a8369185215341b78a07098a179c034840a898b326482e8360881713e469b850d07763242034c8ab18520dbc503836d152605e4034836188da3242077cc990fd63fba04fc0ef013e0da40668c3485d710741e78360819b0dac1a68b12813f0f7c04f80ef019a0bac4578ca90b660da41b5836f18562c24504833f170618ec0b08c9f06bf147c0bd42eb87be027c07780cd06d20bac1b6836b06de0d7c1a6826286bf0f3c324835f083a0d866b4840b22110d7e00a8649117a333454e813314220cfc5c4863b02c232c405f80691df238dc05781cf1c750bae1e78c33186e10742d991091ad2179c2869192819b0da4617836b069a2c32034c015017e07e41d48069034e3bf406683b282f700543249193017e19cc16788fc81df2f7c5ed8bd717c22f8c20e83cf08f616cc88488390bce13ea04fc0030b9a144407783cf013e329c6658cd1198a1074162910910d21e6204fc3cf013e32a40118ca2813f0f3c0bd847b013e330c6638d691072133428684c906de32bc8068a0e813f11ec1e7866307720d7c771809f031e3b120bdc36106d230ac1b48c33083a1312077cca1197632fc65e8cb908f610742f482510a9e0bac07784c90d5a1354286817b195a25f47308a0c8a232f7c5ed8bd717c22f7420e83cf098b17a4884409f8eb61ccc3a9873508f6011427b849f037e027c35e8707098914161b48c348a03231c3b644fba0ba3a3a276c35709870d4c2b7435f8a96471c1af875286c30da4618435f86c20d7c3418f610c7219041c78b8c897b14341dd44bb97b62f8c5ae8bd90c76058224bc36b161912465f0836d153d123e1b68a9a88fb11f423fc36d06d229f223eca6706e62ef2232c46517a511de2308bd488eb11645ed446786da2a52232c369184d11861b48c2888b30da461744579ef23dcc2798ee288ab326c6cc8cbe88a7146c29f44518a3619ba226c3cf1851111e325910d1d56457a21bc4c9043510c62f18a66884f3b2c0d5441f802a045474443bd876a0f4200ac3bd002a0d3440b44158a1a4032205c50d0acd101608c88cd0c6212b21f8c11907e223321fac3f1062d0fce26a80fd05790fc631884aa87df046425643eb8bd233220b4c5ad02d10f6e28c915e878708f446641698c7217a40b443bd8f9e00541b4886e8773152c2d38564875307d471e438b80b6344a1c1c12b1ed50d961b68a9882fb0b1c0e2412982fa04a4704436386c62f4c2368be086c711a42378bee867717a416443399ed63d9c2e78f3e8197032c77e831a866b183c30a8f5a866730842da8be2866323ac68c87d31a4d0cbe1b58a6a865b0dac60c41959de2395c0ca8edc863f194c26185850c620c7a157c41d055d0c7e6a28e4485ef1244247803285d7153c2f4807a853f19643c2876702d20a7c2e942d98c722e6a109c7ed06e2084a16bc36f06d6272a13cc3791689097e13c825f13e10b2621985d0858b16a431c88dc85833e447ca87a2857f1e6c87889de825f13442668a9680e319c477f8672807300e40a68070825704bc09542398c621214243823911990af61e787fb004d0ac6315862f0b350ab62d5854b09d50aae22f842885530e54784429585162f92149c1c71f9d064e76c8e49032638fa148c08505750a3672087f084f3097c83e4237846e08fc019425f84be280c1c489d084eb28cc2da8a3884df0e1c1c18ac084db3adc57642679e5e))))) (q (q (q (ReplayFast.packedGroup 6 0xda44ac4513823217742ed8591090212b47c0857d1a650b4e2338512818303041b7837905a62b622cbce7b0ce1030606082d308ce2782169c34d05a516561e3913e8b2712042ac42d3818207f20cac2d30329082616d82e7018d07f610481fd1779161e05882cd00f20a120e8c52d018d03060e883570181121e88284ab090e109a0f4c0d30a7103e61b5893c81830044240864b0b2600440e881e9034e030407c8111021615f429491891d56131a0f4c64b0022074406080f902ce07ac0fa810b0232045c2f190a303d212a41ea85870a5a0e3c0bf8033018e01c47e98f091b6d0e3e1c784210a71161e8c48159098107a600881d1018203e486981e90232164c08884a70b0e14b42228fab0ea20d0c81545938022074406080f9090202642f19005033e0214088864b0b0e14bc29684650a7219c416183b28b0f192c8c48673098e0e4c84a45859d523f542c0c5250ce505be8bc80990776148c29280c70a720b7c81a40f9a30603e42568443087a192c0d481ab1c9a07d40f58ecb225e18cc7dc80bd018e14e478440bd8c9614b405e40f981f218a42418487084e110c257816f03e2164c0d24427884e06a207cc1f91dae069422184ad01f20eea060c0c10bc9062e88284ab095e121c24283e30b02015c21340c18c9600442c381110b0a07440c584830fd214a4726901b23120304155418b802212040c545939d5203e4339418b8022161c2c281d10b260b940c5805e8afb3aa47e78fd48317004408581d10316069c2b9cea90765062e0e8834303a207ac264801102224254263852d03a207ac0fa801102161bec1d680c703163c2415d8003044e01642be902b1a9615242b984968b27161c0e8808500c2025c15b83b32092403c29c45878c9600442c38011045a164c0d481ab1f023b2a2c9c58503a2026c1f183431efd164608c85879c9a406c22f843a8b0b0d340e845838722130a2adcf7f07c50746008855b1d9a07442b7458187160f8a262c4c514cd07460e8855b0022046423e823d06a2160418b417b82f62f8a2c0cb97039e14a489741d18b0215ba060c117021640ac2638559212a030406181d10c0a19d22c0c3410022156c1a881190472192c263857f9d56241a205c40b17c515f65ed8be31ad62f7a2b9c2430acf13e45f141ef8d960adc14240b5816a03040f7455ba336004218fc2cf03de01b2065c8f30366032a00ac015063d0bde00a82f680b3005402c4239802a08e2038c01500e108de00a8236830300540c042f3802a0bca032c01500c9035e00a80d68ab300542ad4093802a024a171c01505c5032e00a80ca8aab00542aa453f802a38ea12bc01504ad0b7600a82dc8a73005477e4537802a3c020d7c015035d14d600a8ea68a430054740450b802a32da280c0151cfd130e00a8e3681b3005406c447f802a3afa0f6c01503d9119600a8ea4818f00540634033802a00ca22cc0151f19114e1e78974888f0dd4508414f829e27cc1bd8a7c86c3086c4f9837915dd086e1b883751379081661b83751429005e61b837116290046008801700d314a40344017802e0044244864b0a5246247088e9922be08040b2813c83fb0da41b789f280d3192c102821a802f005c03485dd08fd033600a864d0bf5005e00b8357019907be00a80c311f90336261801780d2005c066845882f70da461b40cd802e01a4066836d08c9033600b844700d200440bd80cd0a5200540fe84c909b2086c325850b114238ec04c81ef06d615da0fed18906da07f431d842a83fb0db42d986570f0a1d9c2f1842b153a153406d84790a06106c80d85e71b6905ee00880eb019b005c0fe8068802f033464c8c8106c2033464d8c99088e320400b80690022146c229918909922e0431d85b30cae1e143b388ab06de281c64b817b0a9a237419d8c94819b1404066834f991633442368cb4819b140400b844700d20044066852109b20dac1a785768a4316cc1b58461160a0cfc5bf863b190e195c3c28767203639342f390168a03005c03485010199141630e863b004e2dfa280c0110a36005c223806906de14041dd8a148a0313b428d846107762812230c5b30a01005e0348461088e01a42828369184e30dc67b8017058a30b2282c0690a0a0044223806922f6146c1b4836f184e005c4f983cf1866462c3a9875d02f630c46a890d488c7043c88e444780d2125c0348369069a30ba03dc621004d01a60348357098601a603485db00222f6c034807b17c62f545e9852101d7146c8c48463088d01ee5f180eb00f62f4a075cbd5079e03ac290cbd91d1e0b142d48bdd0bea406a162c3cf02c2187430f878f0ac903ae28d8453232a13245ee82c517bd01a65f18bdb00222f8420580eb00d110de3c58f29076503ae2f18a6717be03ac357406980d22f8c2058bd500222f4c21b84bb8a52462221bcbe317b612ec5ae851b0c761454264900d086d145646385d680d315bc5de806917aa2f4c1a085148a2f1354280451597b60f3c5f1840b16ba18ec46a8bde8a270bac4f0409f86aa1362008c0110bb6027a288c35512b113ee1b78a1489f30dac58a42c78536390c163867089eb0dc458644ed8992432214bc36f142503fe1b680fe813f0a5c1ab809e898b0ddc56c448fa25e0692233c36b0fa90bae1bc8ad8852f004414b8bd506da178c549429780220bac14b845917c5) (q (ReplayFast.packedGroup 6 0x102a230c46106e211d61b48ae888cf0dac6044461979a0dac57f445b961a0dac5ed44318a3222b2215c10d0065098e13189c506d627a220acb4907e70dac60a43f1851e27ea1b3c3710d410d963d48b2885db0d04176832383f62d1217cc5ff0bfa031a176c3410b72195424b840a85d70dc41b48ae2852f2b8c1b68a4c84f309e45e34295913e27ea147c37506f22be2145cc69221631ba13cc36b15f1098e1b7837915c507ee1b58c10837f09e451841bd96d60dc456240f981f22daa0c5c48b0ab1058e70b86cb1cc903fe1e788d481f30dd44e9406b808a2f8c054834d09f1011607c804506de01aa07cc013008a27841a6846681df0f1c04fc4df218d01ae1bc834d15b101160fe80138152004c022806b013e132407784db01fe03e408885db031503e626d84c921f6046407c40ff9f7e2562077cbd9116606f204fc163013e03bc1b281fb01fe17742d440ff87123f1c3c18f931dde0bf437e86370642092c29e8d5308b63b4c0df850d0f0a1c0407f85dd06da037c54e81790bde182c1b340ff8bce1d5431b8ca50a9a17bc06d80ff194507ee17e8fc70f061bf431b83890642092c6a985e70f0a1d54658854d0bde036c65780ff037b0dac58540ff88f204642b484ad044e0f1c46688dd0b4a0ac2077c34d0bba131204fcb5d06da177452e406b808a02a404f80130152011407f8163037a0d5429e850d1f8e1e0c7c981fb09de0e246a982fd16d2049c29e850d1f8e1e0c7c9878500d6098c1c48eef01dd098e31d8cb10a9a17bc06d8caf08f2193c26041fb871232b4777806b194106f600980a9008a03fc0b1863b03f63f9c1be835517b23f1c3c18f93093a3bbc0de41fb97b22f547e3878d0e9e075c0f888df220e06f6286806b17ad03fe02280a9002600445c78b5d01fe0df41b68a5d05da075c0f88e971f8e1e343a78637170a2e0446f91070a1a2e0c035c06b221903fe0088b8f1d2e2e1424e850d0a1e2e0c886835500d50116054801303f201140b180ff04c6127428684df201901160548013008a058c0de81f903f6098e264854683f712f429e41bd81fe2f540de84d50a2106f625e849c82c700445f2834d06d62c5a022c0a9008a2d7207fc37d05e240d2022c36b00890306143823881531664009406b89de3aac25f4013802600d65f1836906d630dc1a68b148027004c1698013069a07f2009c0a90026004401a856f0b5201ac1b58b17161a2c4c1c482630182132407f8175161604446ca40c187120302035c0350b5215bc054801117c22f94205816300d505d60c5809d090d058e1be8be105ca178c5e9903508da2f62035d0370f063e4c31d910b17bd00d600980a90c7604640b181bd00d60da41b6803509920fc4257818b090e089c1e3809d227e2a7a01ac035069a30d201ac38905fa0a1c08c830b0b66461c3cb86c90f0a1e0c28687550e023e4c0fd828b0906037c87b84ad02f20efc1e383670ad605d4107828f0a421bb401a86d685170d3461541fb9dde23241a68c2c80d7004c0548163037a18ec0088be1081607ec2648297069a01aa0fdc11907e212bc1138594837b046465e8bdb071243ec2648d530bd632ea0b1c01117ca0da41a68c3881532d741b4836b16d601161a68ac48027004c2b38013002215bc022846706d62c5c5868b13158a098c1c480a901831b2409940a9899203fc2bb4045802616a42b7801117b62f545ae8ad917ca102c31f8379206e27843c280c117ae011426480a91d1d011628a8044818311ec34e83cf008b178c5e94013808a030402281bd00220114175829503fa004c0b1836f140e284c14584c9099a1354505819d0a3207ea145c3890d9228420b1c1fd17b62f545f089e105f211841bd843117a501160228be306d20d3461b40a98a324032022c0a9069a0112054c01300220c8c1b4828b09920fcc0548163071203fc1a884d88153132467b837f01510fce2648c3905ea2cba145c36d07e610541458b8119320e243648c96851718dc1b68515051610ac54f85e3191110ae1c491870f0a440c1b686c9119e178c54e428b88560a2a20accbd170e0e243648cba87e700446608cd3193a2a8c23085e319190c8e0088bdb17aa0c8c26484d51d1e25641bfc1f30a321512191cb5d0c762f945f0851517a62f7c3668430852f1b245ef41bd881606f414b42f997aa13541f942eb97ca0dbc50b429585d62d720bdcb8109aa25420b1c4c905ea2b3a07fc4150e09004e1a681fd008a004c1a880a988ee02a426a817a815316444b3401388fa0044035839b015208f478c847508ee05ec32e80130f0a03dc3aa9103062e158424a82f906061dec213809d0a0902a6008806b073603fc05440138cba1e143968823002503fe2e6835104e609f4277801100d611f423a85e301fe11dc0bd865d0f0a1e0c39687370dfa0a2c31d816301ee3f446cb910282c718ec32783170c620be43178323024e131c7cd858f0a1a32740b18caa85172e045c5846116fd0116205804508e901ae145806b16d502a62e68273050609f42bd8f2d1bde02a478b406b851601ac5de40ff92ee260407f897c85170a541bf828b171d03fe4c1846112e9030627d8be28023004428980ff0bba0302175c36f13a5004600889e105d6144e1a685a08023030400885dd14ce0ddc2898ad88b5303fc26245a1818216662ee847c8b23) (ReplayFast.packedGroup 6 0x76430584d50bff17fc1ba83691231182e0ec85e103960d0402a86550cba182c3c246298682188e327917f0902137c071461b92360dec496461993a20dec52d4615a302004a307c36900aa301c2c282c50bc62fb2305d181008918265ad836f13a117fe48d836f12ad17ee4fc836f1789142e143850a8beb17d4544836d179517d61b9836914e916ee620836917d916165fc83691899107e20f8bbf06de27d221ac43517960dbc4fe4429885215b428a8bef06d2310a2b6cbfb06d2313a214c5050a2a10a41b48b5f048e2fca282c50518a616ec5b7450586d22ffc1238b60897f074c145910b0a09117660e836918ed10d61ba836913d510a662385bb16d9107e1ba836913c504967b28df307fa3d82012c63106260092031c0630852030c092845c87c30f341e589868783030c25f414b8bbe17643278585010e3aac1f083c10296131a1f0cbb30532015478283e1062e015c318841f0b1e0e6c32a856d09de3c847b48f4b1cc60a9c21a45f18bea186a2e8c05512fe174426884dd0a9a13ac4c345d589a213744cb4387879a0f2c5f342418482397c1c3836916c101de03b87732161046e31880259b020c0408d80250a41171e26b84dd12b916ee31d86570f0a1d9c6b8854d0d9236847d883891f050a2e0e9828a8a7b2cb41b58bfa865f0c6c296853885830b04523836d15b90b061bb832e84b711b458e41cb8582072a0b8c25b1dd205c447442c186d214f2123c5eb0581044e089917e8477046420284ad048e08ea2d9cd171a2234742d8c5ef058116b628c83a2830f061c75d45a1a17a22e482e459b8f7a2bea2c0c58115c515661b5837117910a5631d863917510a3e1478294898b13142ac452b8c7622c227fcb7506ea275a27dc4ff09f5124652b911685e70bcc1b6836b147911665e88a8e874704142448e1111d10b8e2e38296815f02c405780b303ea0e8c1714347868e0dcc1b48a58868f2d6c1b68a5a836b0d1c0da8ec314811056540836d1781079e1e78c4680ab195402a84150006178402a841503ce11642d6849088b32a6c1b68458882b14ac20a81990caa1764009452b8a5610542ee834d029d15a628c90f28a57066432a85b30a561784035452b80aa16e42d8852b16960dac2b4452b8bba16ca22cc5690b5a2f720d9c5a10b75015602a85e10a5501560f381b30332195403584590b66091402a44598baa166a11dc23b08b1015602a85a50a1631222eac34d0b67079c2d4459b83ce053a295c1e70ba912be3f78bb883cf079c2f084af082a166a257c34d0b7210542ca41e7882a16e42db8217082a16e42db8c11082a16e42db81e6882b177420a4095812a10042068df6892b2b541bb8a62882b176420a44878902140c28484af0a56437220ac5ff069a12520d9c1b30bc21054243847c882b121c20a859b8b72158a2c2c38b1a660c4c86541858b0a061428d806c8ac7158c1b4837314ed158e545836d1799121e1a684868917143473044878b5210542dc859488ef0c3c34444158bb206ca191c32306da0dbc1b589aa86470c8c51f8379135d0c8e1bd837713710bce560837714b1079e1a6836b168906ce0f380110b7216dc0d985dd06460d3410b41b383ce00442dc85b70be206cc55b834d228506ce0f380550b4a06cc2fa91950a5e0bca157c101055d079e0f38415033219542fd806b06a2174220ac6090b66066432a806b0bf6079c304864f033216e43078bad047a3e443c186fd03322eb431b80550b4a304417e83891aa60c842f3824b0562166c18b834d01263e3a188d03b0509079e0f3860b090e122c23b8415033216dc5c7863b0202135432d83110f0a158c396904c8c17079c30581e70c12066432a85fb1f8e1e1439685dd00d616e44cf8b4519de178c82683c919c116ce2d98cc10b72177468e45b38b6616dc2ee8cd28c23312c2688c2e83cf066432a85fb06aa183c03585b903cd183e2ee86088c173fec2ea45118a223f22304c5f1069a066432a80450bff16dc7e481990caa01142db851186e614422fdc1990be719542db806a8be3066432a849500d517560cc85d38caa01122e8c4dd09a2264224ac5b70b8e29341b684948b8f0dac1bb8a708b030da457c4569983216c45f0432d86860d1a176c51f0a850666196858105da0d040cc85c70b5a26ea196c32d0b7216b417681990ad10cb619685b10b020dac5f0432d8b020cb40cc82ec85ef0bdc28145c7969616c458945bb949e0db457245a186ee0dac53945958b2a1666529836d15d116561bb8e668623196c3c2872d0df2188c18845818bb20bb21cbc64d072e16022c8c5b1161915a61b58bdc84f30bac13c456195f60dac5e44559950e0db45e445479f722e722a2c375124514f61b789fa8a270de44f4451186da2f1a282c369182913ee4cc84cd132113e61b883410f7913161b4837314e5028e00d80a289831204263445d81be117403141058912041225fd1011f3a037a031c48300c512be241863288570da456e40bb81760dd41bd836f14c90cde3188337098d046e08d842a883f107c0d544979f6a12aa176c34306820bb424b836909290bb617685dd068d0bce179861a893b06c426f83e3218d125e4018af8892b2b642db8ae289172c5c2db8b48890f32742db8cf288ef268c2db898485db0d0c176440b86f227fa176c2ed0b6616dc32a8c3506d2))) (q (q (ReplayFast.packedGroup 6 0x27544ed86390a9e0ee4107844e82c3011406184150e462b0a061c045068e0a842428161002601142f08055053a030c6d287831f2608ec54288c906d22d942f18428847721344288b7904a22df20b0c045068e08ec0228485002601542f0816106d22d945b08b63054a178c5af416196ea18e42f18b7116de2dcc0b08b6c84770114242801300aa08ec1cf83c70542174c16a865d0f0a1e2c3aa868723160fac5b942d5873e0f1c143823b0786009432e87850eaa462c5d1846917210a8602285dd068d091e1238ac284a3368436486f111ed091e1b58b5a83973ee43f241578bc63102022c04502ae17d20c2ccf519ae0ab464b415782ae011421a415782ae015431d80450bc2061400985e306d2072c122cbf9181e14545f641cb873e0f1c6078023182d06160ab80452089055e0228435008a055c00987e682af01142f08c6900aa18ec32b87850eaa31c42a584850bc63104463856507de3132022c157008a02ea0abc5e102ad01160ab8045090a17840e580130309072e02a81570396011424280130bc218ec32b878b0d0e030c2b1837306d229bc2378244808b015431d81cb0cae1e2c343878502ae1214009823b0bc201142b184c5057e05a422c82a11eae2992022c0550c76158c02284c50a9e17a412882bf0c2e106c1508e4d14ca2a0c23d80da839717640abc157039614420c2c36906e613142d88a7a82af06140e582d5002617740ab85b3048e345412885e308360b64236841d1a12435467f41578bba0b5400981cb02ae124c02a86550b9a141428580c3a17a147c2d080c32139142e277820302963c0a282c505031b42f428f818d0a8514162ee8011039606142f1850b06d230442368c0485b333942d88cde85ab072c0c283710b01083e02485e905b2162c10782d5029106160e582790026319c02a863b0cae1e0c7c9818518de17bc0e9914a830b004c63381850b810d7e62e835f185d061612885e3083630fc7268184883f407c2e9428b8a2a08c680f8c268397055c31d80550cae1e143aa88570ba5055e0ab8045090a055c0098055039608c4145836917ed0a2e31d88dd0bc60da41c34231992a16c41b241cb8c76312c32b87850eaa16ea0abc48502ae02ec02a863b02ae195c3c28755073e0f1c8c5851082af055c0e5823100aa18ec32b87850eaa08f41cf8287119a23241e385d3004a0a2a0abc055046218ec32b87850eaa462c1e3809f073e055c2e9423180aa18ec11e80130616107c633850509be466c2ee8c6f008e31ac2f682311e45141662e8505185d17062ee8c6a883f015432b87850eaa462c1e3839f03fa1e7c2f1841e8b77178c2c2cc3b0f3e30a22b6c79f0425142e67084bf88de336a0e8c52f03a112e61b58bbe890b19541ad440b88162bfa122c24517b90d960088c9c84730d941b88239160d0fae5d68a5f07d62ea216ac22f0db61c5a118c54f05b217a40b4820f053e0b54379823088fb0dd41b489ce88930dd41b989ac882b0dc41ba89b687df0f1c1cfc0c107dd0cde1ba83731225091653383eb17c108ee122823a8297052c3ee86a518b905462f48150858b18ac19b42a5899a0b1211dc50b050e08ea14cc4851b0100de01b844882bb191c0ae40a5803a0292097c12f097108e63cf901f0bc62c620c2c41d18a9052e4fd892303c2289a097ce87025e135c556401386a21954009814b030a132405d88b3070201141b9836d099a2f120c2c34100260d1c31d80130296061402a85f50472011432a84ef08fa3f2c28885c10aa609142ef85d91a8e3c845d9856305323d2c237846b054a2a9a11cc3411d9a046411c8347095a18ec1e388dd0a220914285414b8026052c0c288c9063f24bc1b9821d843a13542688966843b25a426e8c28830b004c05d414b802601542fa814b044e09146b585108297004c05d88c9008a193c02a8341068e18ec32b87850e5a087428885c10aa6177c6a383c7094203dc18b8d33060606140a5421d8682157c30a4045882a0dcc1cf40138caa004c10e84d900260d042f0831f097e31742f08655008a14162ee846f18d512fe18f821d0682178402a8655008a1db402a8755230216143cf85e318750c7e00983410bc20da418f8c050bc21954022845d8bba11bc608431f80aa0d041b4865d0f0a1d5410e80130c1e01548c585e10caa01142f18386843b08740098341047a178402a86551d9a0f0c08c840521f60f1c0128045099219743c287550516177418f8c5d06bf11a461f431f80aa462c2dd846b08b90a2e1b4828b231630142348bea85170da460384690b7508762ff821d03b21354305421d886a17840e58013068201540fe81570bf611bc2ee8f8e82af17fc26e837506d208744e7865d0c761e3446e86bf078e103c11680f702ad004e1a085e10caa177431486350516132418f801306d201542c2856d16de432433c8c52863f195418f801389a2004a18fc65512b61374009428b8c6a18a42ee83410bc212fc18f8b73113631ac31d8f910f063e4c1af828a863f01541a085050bc2193c30a831e8a0b1e1432b91870c76214c1af8b7c863f01542c2856d0a0a225c18f44bf8c6a18a42ee83410bc201541b4865d0f0a1e0c7c98649181e2d94608887f0c760d7c25f46498682178432780550c92185632a86148c9301542c2856d0a0a21dc18fd0bd20ba147c18f46358c52) (ReplayFast.packedGroup 6 0xf241e68ce288530f2c1e68cd8869f33741a7428d80ce0a320eec9a512c6269c49a8f411351076e0ee81db18c50a8e79f8f51054639720efc99d03be25c219ac3350b7216dc4cf442586d2258a10dc4d9043607f21b3c3671bdd0ff6058841c84af37bc1fe8f6282e328ec1b78c2480cb019412b864f004305c40104337820a0cdc0d741fd83fa2afa20ecf1f057510561fb8f7a80eb33740f98074881714741dd43f195720db46094075974a34346858d0f00ea341a1f7c3cb079a2a921f5cab90b6a2afa199c33318250efe7c284031c2d0dfe32780d70b45009645b84ef004a0c5a1b3c40f1ebd094e2798e0e829b094c0a681471cd50d861b0833b881e0cea1b0cde908063d720eac3df03a904b6096818b00650a2e20784031ea50756145835e816b075405a435f8ba60d3a145c28b081a103c70943479b4e35fa19dc3f71bd50bae175899b08d6262219bc425018d0c7e6e5840f063d0cd64d385b513410c7e1fb8d768263018415d4129825204c2175c46908de263216cccdd19ce11a4686428b9eea10646fd424780b60f92109c2130ffd047e017801f023d08ee6d983f71b61084e20784031e6105566ef83f71bc104a60aa8212812b025409442399ba638042e78df884630834020824e84370cd47c486131eb1084e3a58cd2841f28cc1b78c1283fb0db461041f388d2339a0dec0c50d6d063e3fd83b8826304c4667417b8b4e152c15e40cd8a3e03320bbc5550a02463a0afc47b1071055e32684508187120c06183bf0a11053e0088b1682270dac09940df859a19c2009c0df0026091c1b483711581043e23e860881ff2d845b18b65054a2d7a025cac915960a945634013809617d4025843500260d4407f804b208903fe025801301fe043c10787e6821f178402580131f7e31346208c6906a20f3c025863b00aa04cc32c87850eaa01ee03d869c81ff012c2ee8c7718be11b40ab404b80260d440da85e30026053c07f81130176139c0f9810f035606940258177031e139c1bf411381fe207c009814f01fe044c0f98f0709ce18ec02a88c5112608c432c411381fe207c0a780ff0026139c31d805503e63c1c2a0850d022619643c18f93087e2312089c5d91f7e18ec53f817b107903fe2f0801306a20154009814f01fe18ec32c878502be177427390c9037a0dc431d86590f063e4c0898b2519f62c82089c63b0cb21e0c7c987850eaa40640898cfb1689057e3aa8fbf068d044e31d86590f0a1d5480c8d5c81ff037c0af8113042603fc1f883610bb211ac20540ff8d3e18ec02a80fe82bf004c1a8814f022618ec009805503fa176432c84e703e6459c3c2872d0ece086c11c8231188e314c62d815f187108e66278c351886057c62b42318f063e4c24586668437146424487a121aa11846a8856083fb044c31d81fd187e08c461d41fd829e004c08984e70c7601541ef817b18962be43088c2f07923dd423b827d1e3905ee46a83cb0899044e0a7809f078e004c7df811300aa27042f083f0829f037c0bd814f03fa0cec26b821a83fb05ec0a782d909ae0d820bdc01306a2053c0098fbf02f619547a141bd86d20dc456e417b829e004c7df8af2829f004c1a881b501be06f40a7817b06e20cec109846d0bb21b120bdc17b037b004c1a881bd029e0dc40fe41bd8bb2053c1b880131f7e3e443c287550c76015411c81bd0c76145417541bd837a2c7211ccfbf0471053e0098351036a17840a7421d8f662bd20a7c0df00aa087431d86570f0a1d540a7828b06bd08760098fbf02f718ec02a817a841f07cc231417d8c56390c0be867083fb0da41b18ae0837b18ec2e9901f085506762a6856511de1a0a0bdc6570f0a1d541b0856d051d053e2c28c4a81f30e2436440df86a2004a061c4831d36037a009c0c3002625fc061814f12de004c26480f906ea24920a7c17b002613740618447029d05ee061801309aa05ec26e8c9682f7004c26e80c3099222cc0998371029f030c61940f991664112061c0f90186004c0a7895309a225420a7c0c301f2253c0a78375122d053e07c80c30026253c26488b3126d03e60a7801309ba030c07c414f80261374061817b0026132406184dd116606f2061c0c3029e0c7c009414f829e030c009819d066e1324459837306e224a20cec0c3029e24b400984c906ee24ec459861a829f030c00984c909ba06741b48371029e22cc56c419d802613740618a7d06da2ef2061c0130caa083c0fe80c3043a0dd40ce421d80260874061c5e1047607f4107863b00aa030c32c87850eaa027c1e3918b0a89030e11d81fd0c760154061423b83fa083c009823b06ea248426b891c83fb004c26e820f03f90d1e04f83c723160d9a19dc375100d0b6640289f8841f178431d80550cb21e143aa80130992083c45985d30bc6174216ac941099a250a150c9f71285083e10781e48187030c4b6423b92d6135c4b3420f8bc2004c0b0c4dd0ba5030e07788d4808b2c9c28a8b1a802701140618b7713b2011406182a116ee05840098bb1041e1784530420f8c722edc02a865d0f0a1d545d583b9078e0e7c5cc85151726178c5304161808a2b44061c04502c2030c11d41618bc201142ee81610026030c02a830b053a083c5b98b7516f2153431c879b11ba1e143b385e306762db211dc4490c31083e32e87850f161d543b0837509fe)) (q (ReplayFast.packedGroup 6 0xbf434540b798122fbc60882a517f501de02a8244804b07a41d9400786a60d041a68025000e052c0aa8077016e17842f1810882ab465437f852f05c20e620a5c007069a42f428f9063038e150a012c3530049050e1458154804b00942f180b6823f0254008410985b20042060c46b097d02b61e08f81015902ee2148454815711cc68f406988de11ac50c403b83a2131a012c341000e192c1a880250a520e8c012834100d2001a012c07706a602ec1a0800702120d441a680250bc2063412480c106060c4c2ee80ab0286047c01d8435084a0da460d8bf1183e300c5fe84e90b4e057a0a1c303060208f4003864b084e025c365814109820b6c0e840c1869a0d44012835300ee0d0400380bb031a08f42f08317119a177408f80f7086a109401d80c106d213a20a0c0df0509047e636897116f631d46228c51179e316463183cf0a96190417e847b099e189208dc48d039504563258f2a8003065c738800081bf098407a80de818303041b48c1b17e205ec5fe41098212177405d410f9fbe419c2ae410981760d4c07ec5e10b9903661cc8596804b0d4c03b834d004902de1a680b6818331b463a8c4502f6314205dc34d06a602de03b825e815704f48188fce81530da460b40a589ce4322049c2ad0ba501de1a68341002501d631d851480cb16e42e94007800e0d341a980130bba097a020c1db00820784515404192e2076c5004039910e103c3ed4007800e0d341a985e1007100ee1b48c128073004c12f4025804a0da41b78a00804b27bc1ba8bce800f0d4c1a6800701f9008675581a4800f00941a88353069a15ec00382830d9609fc13d82710042004c01c81ab062e0e6c05483e703ee06ec03c82bb00a200ec1f5840d054d00ee7978f511e3208c472e4039809a01e40558eeb01263792010c00704f609fc1a886cb0506008401d8039101d00ee1a6835306a2001c141827f04f609c4009802107ce0e6c10286cb062e0c0c1588ee91dd643740ff813d1c7201d413a8e931d82050477b402186a2001c1418271009a01e4775859c800f009400388c900760084327807680430094003803b00ca0f7c8c1804106a218c43158303014a14840108144814b015c213843d21a90196020803b000e0d4408c81150212091c0528064808300ec012800706a209f41398041062e0c0c317862b0c62168c774813d0b5a163c24740418626046408a8109048e00ac0c5403b869a0d4c009839b01520f9c1b0403983760c5a003c34d06a601041028025000e00e401d917f094e041a03ac33500e900ee012809f000f001c01d83de800f0d341cd835306a2010410280070072049203ac927134e25c40ca893480830d340094039807201048bf802480730d341a9835104fa09cc01c804100260c5c31780a9000e0e6c26485a50fb20cec2f38007041e0764087910302e218fc1ce4041807200941a6835306a2137c08f839b0152001c1b0403984fa0d341a9835100720fd4054839b000e02ec1ef81d2807300941a88353069a188c08f839b0152001c0e9402586a600941a680fc806f077c493402586a20d4c1a68025050609fc13d8271006e00e411988cc80731b2c01c8317056206ac7748cb2807313bc26c819101520e6c365804d02ce01e401c82d9016e0e0c7908f031eb23e84731403989de178c0098eeb043500de1a6835306a20094141827b04e200dc1cd916100720c5c3188301028a004c1f3828d006601442564039806e4584026831300f202ac2c94037840602a41cd84d909de001c77a8f69029602dc020402586a60d341a8803700720e6c054807502320e7c14380c1116615fc327801307ce00947c08fdf0bca0f0c0dd80d9035206ac4078e510386082206cc23d06a2026c0f78021006500961a9834d06a2193c0608287073e04642bd8557004a046c2f1843d0886036413b82651d6206ac0c182071dd607740ea833106660fac1448e8b1d6a050c6e841d5867209020a6c14d068e358a05bc5b90b6e085a03ac34d06a600ec13340418b6a082a01dc34d017500e601b8353069a0d4426c84ef03aa0e6c05485e300260fc41f381fd0b6a0e0a01bc57b06a60d341a8828104fa09cc03a80b709b213bc185839b015200e40c8801307ce3cb47a78f171bde00dc72d844306cd00e61cd8203000e3cb47a78ef51e2e37bc106803b049e1b7c7ff80410daa1a3c72d822f0072413c14e8e91028e3f7484a8ebc816f02ec20288b30bc602da05dc5e3017502de05b802480eb0d4c1a8807509de0f7c0c4806a80eb09f42d28353069a0d441518119080a23341e3862b0152004c2bf84c10a1a01d2151c353069a099e054801319ba3e3a12fc37309450496092825f1bd210247ae425f88260fec6f5425792ee114c4be411f823e091a0e9c25f03a6095a07ec04700260e6c07e425f9eba37a42038f5e816f004c05b80b9087d0906151826683a710441fc8dea800f097c120800703a50e0e27784d91ed103f61f38382800f03f400343c1885a1d141e0843a854f3cf478982a71cb10dce1b68373179d10fe303843e80cb00ac032443f81120e6c484880b111a244448683e71e8110d663d83691841054e3c686bf02a510ae6f984031ec90e0e2e680030705074e0e983e7048210d42db83cd09421cc439987590f1a195c30e8564885310a42158cf0886b0f9c26882408857) (ReplayFast.packedGroup 6 0x440b480ef0992192c02f40ef85e618ec32b87850eaa03bc1bb81850f3e2aca077c1330f3e076a065c5dd0abe19540e080a301de1bec1aa86630022136427780cb1fca06cc2e182f30c76195c3c28755037a0ddc1f7918b030906f63aa8133049e460458c41b38abe0f7c7ba8f4b07de08bc1c383cd0512335a065c2f1019503be0e080ef0145061655d82ad155103be178903505c24172051c5dd0922157c05182f10ba603bc1798f0d0bce235c786836b02660db442a40efa06e1e143aa80af06ee29d43cf8a68815f2b842348ada8147177407781c105e240d48bc80af040a07342b480a281df17741aa82f1037a03bc2af85d30caa136481b82f30f0a06cc78685e711ae06120d9c6370abe01dc1c388d4830b1d548c081b30bde06120dec1c106aa0bc48bc9035045602bc0de8205039a031c16782cb0422170c2ce4211950a0842115c1c105e240d41be84bd0e0903be11880ee8423157c153818d0bad082e5d384d7171d081e2db855f0ba5074e8c085d28383072c2f1800e837f40dc3c2875522fa15343b38a77147e34fc7d8822b0dd5067681b87850eaa0ddc099854d22fa166431b85eb053d065e1e7849e801f001c2b881d5001e05520a8c5c70021003e1aa8007001e054433584db04ea09120a8c05502a2001c0ea80110cba15d43c2854d0eaa13ac120836b040d05a617885c30be10556003826282a3054400381d504c505460a8816909ae07540aa83450ba505560a8816909b609d40aa416982aa003c1d283790cfd05560a8800702aa135c2a84155800e003c335415180aa05441458151000e27341b78aec82a3003c1d2815506d60de433f815113c611b40e9415182aa0de41bb81510bba26d20aac007048205548c38785000e091a0aac00702a217740cb4151800e003c0ea83430cd604d623485d281df2cfc59882a5164901d64c58991079225f2032c3e104ad003e1a1800700ea0b640ea800f04ce01945a24075801e07542f9400f80ea06b403a8623001d01d61aa800703aa098c077836b06f205540ce860300ea278a077c0070482091428b86008127252c59885171649003e09a8355000e07540498169001e06fc32c87850ece07041bc80ef145e28b450d8ced144903be1bc81bf0cb21e143aa8783099203bc0a8917c81df28d407780228383024c0b481bf0cb21e143b381d5000e0d54007813303822d0458e8ced166507060b480070266024c16c81bf0cb21e148cd854d038223520dfd19b150905a609a8355000e05a40cec60309aa09d20b4c24509aa1802049c00705b2075425786590f0a024c0df413583960a7400382d9074a075409a82950cae1e2c3b081bf033a0dac1bc8a2d145e17a40b4419d8cae1e2c3b08b41138a04cc2f4836f02d3153c15f81690b1a0844375413585b207540e5823d053a001c32e87850126466c32e878b0ec21e143aa8007074a082c1bc81350ba50546186819c826b2a1409a88d502a21e7c50e413588d604d2105ca850cba1e0c7c9878b0ec21e143b38755026623548778a850ba60ac40a8883304a107063b382410382082a049c75505de0de451b809314410bbe5a58093164108f600381d504c6001c32e87850e5a0bbc1bc836b0c0608f44f142ef8c021cb411e824085bf0bbc16f86fb018d0b862fc866d084214dc2a142d98bba072a117c55f045d002e6d1800a844700ac19b417d844605f206ac00701a907be15c81ee85930b0c2c34269800e428a10ac26904290a9e3aa82b106ee0a9a158cb25169e0ab40a742a7957a2a8c1568aaa8547069c0d580e51d510a866808d1108da337a146cc05182211b45f5424984922c82145c37906d627c2143c36b17d107fe81b878500f602b61b58bf4801f120c00780ad03fd01ee3aa807a84eb0de4340426786d6144a12fcfb7034d093e3cf9019160d062e593818b1285091e3aa8133231615343b3879f048e2c4a124cb3b054a2cb20e0c7670382091e2f582c8848b24541b78938848326fc1b78ada84630ddc118423d879e392c28a4231956a2aac1528ab080f70f3c03d422f879e0f2c1b2421b879e15aa097c6550aee0ddc09740a38146081210bd02b1729022e043808b0a0d083e29a82f6841b195458741d583aa001c2f081b484173f645a7420986d22bc2103c37913c5078e32983db03c610c20bbc3dd07ae05da00dc01b022e109a051cea901461f320eec1dd026508160fc916a83b3076409941ff801e4402096c12d0c62131a0eac34303a907f67df82a083ab075400385e105e507de00382f283ab17840ea80070bb216540fb836b06ee368c2368a6883ef002c23681da83c3001c0da41d583aa078426482f5002507862f081d5002607e417681e083bb0ddc0ee41e986da2b7a0f0c1d5002607e41d280550c76195c3c186fd1f261764003859503c20bec048836b06ee0fa4248825114e9078609988ed0921077e1b58a6c83bb0dac53a41db948a0db456d41d9965a23b4598400b8016292a0aac37906d6273a031c64b02a9003e007806283ab17840e541d3800e07020cbc197137d072e0038322837709440994135826a287a0cbc37b1ed90656003857083230594263418d8baa327426a89848317135428a41838b12047a0b8d06702e105ee326833d096e19ca0b8c219219d057e32585290745055611282c682970e4478441098c76)))) (q (q (q (ReplayFast.packedGroup 6 0x166209ec34300890476099805511a900265a2800906861182004c00908c1046e09e80ed0235014e02980e5033e0472056c007015a2c9a0a7c1ed0a361144167867282970cbc84c414989e210ba031c0070239010e0a480430872018a09fc007165104d660d836b000e2d32091c16d01eb129c63f409981de0e62016c007013200b4298409980aa18dc003802d049619643c587610026048c00384f915f500b61a18099004a0384016409986ae001c0488357000e2d341a18ad30c82092c2ee85e10bc62d5c0168b230266152c04c85e90b1a1d7c3aa82ad162900b61a18f8b06ae0d54135827104ca09cc125800716822d1c4a28acd0a5604d40a88b450cb21e0c37e813f024e03d40168255043e08840a7814b149a2d2415d864b121e35542cb83ad0299053e14e814e82a30d0c00385dd029f00941714135800e0d0c012813482973d5c57140f5804a2d04125826101ea0b3418d8b49206e1e2c3b08123824604ca09fc32505fa2b8a09ac591168104be20a8f84822b01547cc411180aa34fa033cecd00cd02fe05f83970552031a084c1ab034e03947b740ff8b86207207cc0550cb103be0e381c90d2103a620c84011bd503862ef81d481b7003c0494069941601a451440cf846e0aea05ec5e303a902de05b872115d502de1b4836b160102be08b838b0959028e1e68b1881332d5c2d38b4c81270b5c575837913dd02460488a5506da2baa048c37701d102261a78d0d03e63342031c70b0779018604d801a809302241484045804a004a01dc5590b3500960038009840e0022010c64b090200ea004c0090bc600242ed81c1009207e401080630f0a1d5401283c723160772012c025045a00940e08021009212040b3815902161bec048864f03020184022855f0ba61f6426085e70a1a0c7c1b082130d760c7424a4091809219542af85d30b9a059c04a4049804a070406580090bb60084031804900c30df4248819d1f3207742f58f9680930774248819d1f2e17ac21b4045819e18ca010c009038200840fc816f07763bcc29287cc8043070401280090df6176c32a855f004207c40fa80450c96120418d86730aae09a40e8814b0b9a0b22022c1c1004207d40f881eb004a1bec2af83910a72192c0e880910981008600485db00420ecc325831b1f9e0b0c73d85fd05bd00860e08025001219542af83910726011401085d3009202f42e3838f08ca197404c878503561d9c085857d1c9a406c20d85e71b6a0772024c481072601142ed81150b9a01840248ea9021606aa030c1a708861b2c04a404988862392022c11111a606942218ecf0959009600485e30092070401281f100c2075c02280930c9619cc28680a30c760bca051c74d0015024e1d68024812304f407680a2804b024c1d580248043425c0104025808a024c1c981c100120d54012809908820e3c04881c10abe02bc6ab91a1014502be2af8ea9225e028e05e811a812302642108391035d00961aa8421072606ac0d380e51ede31fc7ea80910049024e024855f07660a041aa827f0caa174c27781068123108c2224063a06e197432c863b0415011600485e300c601240e083a503e207740308045092216540ce81bf01f20bca031c04503ba1654031837d15ee1242031c049025e01142ca81dd0cba10dc2f5849080c319541c0837705aa135426d8b26809707a45244049801201240e083bb0a36148c29282df206a0e3c04c87cc809300242f18045074a01241bb836b14ea06fc53d40498382157c02281f90b7a04cc20f81d8808b176c004c009008a07041aa84c905ea157c0a84045808a002405181c1009201dc143836b0abe2fbc23780108093011400480a30cba1e14024806108da0dac3c287550abe012c60340618eaa0dac2af8c1d00971e7c008404980ee0702022c0090cba1e143aa804500960b94099854d22fa462c0488ac70c760f1c0248227053a01f43c186fd0f0a2b6c17e80db08f20edc256806107660df4084832101c219da030c06100c60aea048c0090cba1e143aa81330cc6157c3cf814e8097076c051804b0b3202442368a4a8123028c025859906da11b4570404b8012466c022c0090cc6157c0e080a30cba1e1403b804b0c760114124846d163246140a7407783f20bb2004c0770012024459240098146024c03b80af016e11b4051809300ee002405740b786d6308a057cb3f08da2d62048c36b17e501de03b80910abe11bc2e9409181460244590836b17dd024603b855f026901de03b80af0126024405b81c10abe13242e9817509ba04447eb40b78382058409f81fc8123024c05b82870146024c05b846701221f2205bc093014640dc3c18f93015e0a741d28b3b104e20ac0dd4091a06e1e143b38637138501de07780af0146024c1aa807702d2136c266836b12b501de1d2829d02d240dc3c186fd1f2618dc2af836b016e03fc17d809108da21d4128807682d307fc14340ef8146024c1aa863701de05a426d82d482d3092431b80ef206e1e142af846d03a62c62057c093015d05862af8161128502be2af85d3001611a40578377156502be057836d148903be0c58b1a8127024c0e080cb89be0bd2049c1c101960b9481a83550125023e824808f0349024e2af85d306fa07041dd850d0e0a0634049865d0f0a46041b58bfe8197028c2af85e48147157c06580a30bba) (ReplayFast.packedGroup 6 0x6400a85e1001a194c2408171001a0d2c2f08015069209f4003809f037609ec113918f0a9202540d780170332090a00cc015047e178c240800d224a194c00a83490bc20d2c24e83e3095a06ec00c805900c60d0c48540198bc200348c78549002a089c1a5810d02160d0c3be819904860a3a00ac1370bc60d0c00a8481095a003401191250bc20f8c02b831722fe0d2c3298019035606a436781c301a21072011c5e3002a178400686530902463c08784ac802b17841a5800d0ca612042ee918f002a3f4c01185cd0aba0f14833803704e2025201bc0030b9a004401e8129008e3e1c2198f7a8047097400ac5e30bba1784240800d004644945b38037002a16747758793012a463c003828505b6181c05c818105a500de01185e3001a0d2c8c78281000e01240c08343003100562f185e109020034892849d16ce463c1a5865300220aa401b811f03060e341408049083a060481f800f002900de02680790d960b9c20e40238bc6177401185e100220034329834b000e173424081ef00be029c0bd8095072a09fc20e40238bc20034329834b0bc6177400380030b9a151c07b8481008e00dc0f7828500be0aec03781230992137c11280231d4604a4095833d0cba0bac0938152806f1784329834b0bc6177400382b7008e000c2e6827f00be029c015c0950252008e0218e6480370ec40684019801e1df200ac037007100361a583490036003417f802b022e005400c80b100f2081200cc0190056005413b8023012e09ec0694023803200ac00d8117002a120415c8305060e45c401982230045005600d802b022e0c14183801922e200cc00a86530902013c16d82e704460102027c04f0d960ff403c404f86520a12020c02b0902006400a8023065207ba011c135034d006e006822c802b0bfc006801906320a741958329064e0d0c140828304fa00542b7803906c2050c10988a51f5e405200ac56f00720d8418f823b0eee084a006c34300360c14183805b010a00cc09b83d502ee0bfc329806705fe0c1c02d808502ee00341a582e900ba006c1828033026e1b2c1ea8535078e00643178653002a121c0828e4d19d6149c04b84c902b2031c07f8259064e010414285a5016e19743c28755009e008c13c404f809e462c0548c70809f06bc680846919bd01061a5827d03ca01040a640158032120409a81a505fe15c2006c2ff0ae2017400d8305060e016c04281370902013c09d81051caa005400684a7172d013e02d809700360c14183808500660f540bb805d026e14d417f862f0ca6120403880531faa12ac0558e4d0116088c264850d04b207bc2e68089009e14c2038c01b060a0c1c02d808500660f5409b817700320bfc32981a500cf029c02f405d80360c14183805b010a00cc1ea81770ca6137c02f405b8ca6120411a8019094e06ac270802b85fe178c06d401b80320bfc2f1805b00ae019c27081ab01b500661828653005600640d8806709c6177400d813900ba015c1638293057601c41d780d0803700ac2f1801b00ae049200dc02b0bc6023403384e10bc2173427181b10902236409c8051025e006c08281e90686034209cc5e302490236015806709c606c4317812500ae023410a83430fb239443678606811b08cc0468139058904be015806709c20bfc06d41258056019c27082ff090207fc25640678902125a015c3070ca6178c015806709be027c0bb805e80cf120403381c91ca9019e182802b068604dc10186530bc2178c367805f1f4613240ae82ff064e0ca419585dd038a3944183803303ae11fc06882bb04fa051400186050b2e15bc033915f0a1a0efc0fe812a80cf0bfc26480030ade0c1c21380a7064e049409782ff025614c433281fc805700ac1a18066805700ac2f1917f013e17845b34205868609f404a856e83ff045c06d4135860e003472a8fd48157194c24084e1046901060cc81350156159a01bc041006d07f632e878d0e9e14ec0ce86d883e7009427d4197804e18840cb41ed84be0aea0f4c3110575078e7638e01028e3bea055c5a50b5602ac07441638902038a077c0ef1965010e2498f7b00863e1201ec011000604a402385cd1f0a3dec22590b5076a1c44810870d0e4e11c429981e309260f44021803d02c5078e27784d91f1105a6003816902dd076e003835a82df258c00381db02de257a0eec1990cb1076e4b1800702c20ddc05e892a83b30dac4af41d382c20dac4b041d18bc60dc41ab892c838f0e2433441bf8e8e162a021c3f7008506f60048b56825b193c0964191832213ba045c08b041d06ee47184d88367066481b41af835e30bc1a6845a835f001c27a419d86d6055a0c2c19d0db22cf40d78025030a2cda0d7c3430db106761ab86d8830b1784005417580aa0024099882f04a1055e0ba8c0b01c2001c570815702ea302c0038c05068606120c5c10105790616570802502ad05d61ab8bc5000e0dc4570415786e22f120a7c14f1efa28b20a7c5ab0b5e28c2075cef322f603ac3268157029e078a0abc0eb02ae117c86a40eba17a071c075905d059e0e620b6c36b000e058649e817502da05844a3417582d225240b785df128905b62ec894502de05b44a4416f82de00940f2416f868607920b6c93906d20d5c49d416986ae07920b0c46b127d056625b90da82a31b2c08440e981d210aa004c0090bc2)) (q (ReplayFast.packedGroup 6 0xd5c01a4049800e15ba01ac00705a6017c0248035008a002c3c2875500aa01748c580070b52178c001805880bf012401a804500161e1402a800706d616a42f1800300bd017600387d10265012600385a90bc206ba021c05d0309004602185e10022011400a8017800e09e2009c0070025004600885e1008500460218011002a001c2f1801904f2066436982a50027018c1b884b88023010c00b85e10026004200bc0150caa02940ed4013814a005c00380430bc203ac009908507be31fc04e84268027004c00b80430bc21954003807101d60e5c02480bf0b9a147c86480950e7a1b2c0db842680e345a46ce4043802a0782009c0130bba001c0bf80cd002f00540ca40138026005600a85df03aa00561a1802500e201f41a18025002a005c003804300aa02040eb81f100fe192c339850d00061c742f1818519f2336c4cc8d03055e02b2040c3d9008700541a1807d008607c40038025002e177404280830bc60dac04040858006005203fc00303e5010e03e8343004a0054003807f013a1774021808181020612041cb6515c630045fb895f0c761e9a040c25b001101fe00a8017054501f600a801722f207e403e807f0776148c16e8583076501fe1c983a080fb0d0c03c406f804a055200ac0070686005200bc52901d6195400b864b091206441004017802e01bc8c48079804a01c600382e280df12ec80d8e4d0bbe192c0038217055501ae2ee81e080cf143c0ab406384122b6a005c0630016466c0cc9037000e0034248400b80c6003403380070015019e0cc865d09ae018c00680070b51018e0cc865d00c60d0c003820c80c7018c0cc84ed0cb9018e0cc865d206e0d240c6402380460942030c36302ad017e5e9807b17a901764f287aa80b731bc0f38c5280b302841e580a280af07340e7869080a713948644051800e1f02025cc03000e06e2020c0410095013e599836b18010136003821c809302c405984c280830ddc0ef403f82ca40c407684b2806f059475540338c9e4692016c16d02dd00ae0b681688053110c0d381ab01ca03d2011c023000e01f2011c371005a008c015803f004a217431d802901f100b6003802d0bb220fc2f08384805b008c014802d03ba19642dc85d3004600a401686590b72001c40c85e107a500b6011802d005601fc04180810c3e18ec31b8037008206640038825108e0e348c485e70a1a00cc0994041800e203201bc0230c760dac424836b0056008c0cc86370c3e00b403f80830102223c43c8885071a46242f3850d00671e1c27e402d800e01f4011802b005a009401985e107d100b60038029004606cc02084bb005500a60148785000e00b43b390ef006d00a600385e10052001c3fb837710210106423836b111d00fe1a1802a807b11b40ab403386d621f2011c023006500de08988848067001c1f6881506d22042016c87d06d620ba015c86b06d6001c40a402386ae222c1ab836b004500a61b5836d0fe5008e00388428043001c58c401d800e1b4a00cc19d0309000e0068fbf003a076c1a680030c9e006401181a9013a120425680af001a17842ad40038032008c0d48097013a3efc24084ab015e12b401081a522fe007400b800d018600a41a687d70bc2177402385cd00060d7c0f783bf01d202242ad8025005a12d401f8ff923760dac2878c1480473efc00e800d03b61774240802b09523efc00c80af0046046400e800d00663dfc1eb864f00d61734083403389020064057810b00561d2401984a90bc617847ef402b894e137c2648fbf0032120405780230232042c00e8017001a0a74015839b074a17742f185e105ca1d2401e864f006e164c15c83091fa60a142d28089004a19743c18f930082010e1b5828c808320b40ba8b48807b01ac2e680948057129c7df8019090202bc01181190216007400680290bba178403582e5076606843a4802b006f0034240864f0b260c248158225019d00ae07e809480533efc00e800d03b5008e0b380790192069a00ecfbf001a1204270864701c6358200cc0191f7e00340ed80cb1f7e00340ed801d033e178417285dd0216021c00b80230bc6033c15d826504f609f40a280030052129c083835e8053011c01540239f7e00340ed801d05ca066c00b8fb7076500762ee801c8043422c03c80c90355007624084ad003a0f5c14c80211ac245fc006835f011200940608d0508d2338200ec481095a35848bf85e3003a0f8c2ec81d50111007600680210bc60b9424084ad095613246b0917f002e007404d88d907ba014403081ab0bba0aec03581d7053603140f489010b4a140c2868089008a19743c6874f00461c1429d8f54804733942348d08804300346b08fbf03b5005e00b80198bc617840ae40178042178c007800d0042004c7df815f002e01840114017801a008400985e10bba178c7df815f056a00648b88016803301148cd8fbf0ba6004c0eb81f503d60064473846911950066022919b0ba6004c325814b05f20a8408d80190a7e143479980c11a09008e01185e11f7e1774325800d05ca012400b81f503d6052c03c82f90b9a0502011c5e10bc6192c2408029043208947ef84ad05ca04c400bcfbf0766023c2f185e10c96001c0068481076601842ad84ad0216005c1d480190a7100862f1919b0bba022200cc0c50041005e7658572802b0094131400d8686) (ReplayFast.packedGroup 6 0x12600480130d96111400380488067000c003809b01ce021a018c17d057500be0268099010601da00fc007003e17bc099401f86e217bc2f68089061600562ee80b0801f00340298173001e0284049400f80a602840018033001e02441ef400f80a605cc00781c9005d003e003805302e6003c05c801f002a070c017c0ab00250056003800f014e455c00a401f806a00c4017801f1fea015200ac08b002a1b2c0d4400f8006029c00787c722ae022c0078167002900ce01a805302e601e40048065015a016c87a85df000612c401980131f66035203cc0530142014c0b980a70aa6176404e89c8802701e403f8012813f015c03540918bc6008a026c059009a025a046c3710121018607980f10c65017e02f806100fa37aa02ec05d04da023202fcdef00be3d8a034c069009a01645104053813a027a011c0070161004601180108013014c00440c380461f9a02bc0570011030601186ce80cb008c03280088077008c01d40bf83a2002205ec15b0011016e011805b001102ee01180d88173008c2fb40b7804615c205ac02304f102ce01184608163008c0da406d804601b2057c0230a6102b62df80088157008c65940a99e1e0022053c0231ca1029618a80088147008c25240a189ca002204fc6610011027632280088137190c0044099804630f204bc02318850256011839a8127008c1014091804625ca047c02315fd02360118b028113008c63b4085804631ca03fc65f001101ee0118a8a80ef008c6304075804631f2038c02318c9019e0118b5a80c7008c5e3400f8046003a02ec02304de264a01ec359001100d61a58008803b0074011c3570011000600080dd00ee064c73a40218102063a00bc5c90011004e009805d00f600d46fb4013802637fc0318e08802b005400b805d00f6021200bc05d00f637f200ac07f00e2115a009c07100be3dc2008c89306e21784635400f8336080a006c5c50013001c00b80090019002e2f581c700ce199a004c0090bc60c2c00b400980160dac003802d0022001c00480070112003c00a8184801f0dac005c089004201d4007802d007a002a006c0070045000e003800d002e000c009800d9ac2191c270800d06b2058a006c0070696003400b4011802206f203ac00706ae005600a8012804b009403a408b808200e2044c007002d01fe70a82531b2500d6200803480f7103401a407787f600d2039c4d3006901be265803480d713c47ea404189120102032c05301dd016e367809880ab035c09640258abe0192011c023004a06f2011c01300120054011401188da0042027c007009d00b603583570059013e7bf83e48097172c01640459fa6037a016c0070049009e2948040804b177400b4021800e002600480b6802f002404840138012024a008c0091645003e0048bf080173084004c1c101c2004c0058009000e0092004c0090bc2004c00b400980120c64025400980120cb40fb40098012003c003800b04c5003e2f081cb0013001c00880090042178424840098042178400382c1004e00840078007001204cc01684d1006900b67e387831f2618dc2f080070222442c168837d206a06d2013c007001e0024011c059030900860088007001e0024005813f00fe20b40108185099a005c1d28ae31f8e1e0c7c9800700aa04cc1b68022802f002c00b40218022003c005807f000e002400581330bd6044408a82d106fa40d41d38af8801f003c009c3430095003e003800b001e1764571400f800e002c1b48af90bc20db4520400b801600b400181c0801701140cc802100b6002c28b834902d1002e005804f0025002e010800b0f0a1cb43aa8199001e065c1e7802704361874187833f0239003e02d806f009e00b41d2800b0f063e4c0cc8011053a003c00a824d17da2fbc439802317e5016e010806f00161e0c7c987850ece013c03b805b0c6e01ec04483691886442c1ae807281130da4620407b80161e140cc83cf00f6001c08e405b80ee004402d836918f1016e03b804f0022066400587850eaa157c8c5836900b501de03b833f022501de010800b0f0a1d5442b8034804301dc0278be706d6008203bc06f000e14f401680770da6005423680ac80ef001c313406f8bba00b2027c5e3005900e62818040805b04f40f040158bc2000c1aa81f905ca40d404783570686001c2f19179006a00541ef8151005a02ec2ee806f016a01dc0f6809701360acc2058fa9018e078c17a83bb059604ac25a82130af61f641bf8143063e00e43178147030e1d44027408782d63dba042cd8b09e637e203cc189006901be15c8ec880a3053c01a404f9ba608e48168db0809b11a401a404b81c200560228014804b000c41e4015802e0d3401282e300960054012836b02ae117401a401580de015400a81f905ca40d41be88990e0900560258015004a0fca025c025002a0d341d28035105a2b345a4863b00962d142dc804d0f2a1e0c7c98079053a008c099404d89ba135c2688161030a06b4594404b869a00942ee829680830104025804c80830d5c020404b86e20142020c04b0082001c3e08af480971eec020c0070082013c09e804a8083012c05e80070081020e235803481030f3401a407f800e2d2203ec3ff006901c6207803480c70fdc01a4061882e00d202fc4030069017620c803480b311bc01a404980860dac03040358092))) (q (q (ReplayFast.packedGroup 4 0x1c2002c003003a0014395807300060074054830b209a020400580590031002e1858010800b02a418580b106e20dac18580b301861d747c9800b0bd6199c020850d0072106c2f08db500c5000601e8007016e000c00080a5006a026c002800f1dda013c2ef8003006a026c02785e1000e03ec5da400f80060024149801b00ca003c00080a5006a001c04d806d1efe12c402282850e52177c85940058012004c002800f0182015c01a809b0175004e02b80350136009c0364005814a000400380290006015c0008fb300d50006003801300ca1b2c0188001000a068c05b40058006001c04d869b010d000601880130d9601940d38003000a0024013852d0062004c3658065000e026c090800100d211145ca8148806300140528013006a001c04d8179006e00c431684c70066039401f85e1016100fe00180a5004e143436580650992001c01f847b09ee1ce4397849b093202040d58102807f000c3658065000e04243134033813e009a018c057013618cc030806b00810016052801304e209ec365827f013618c431785790b3e00c40198049007e009c026831b04520014030809e800b09ec365827f00ca001c00081a300a200147d3404d814a18c4317803f002600cc13f86cb04f600d4003803100ca028c0d18322807f026c87a803f098d) (ReplayFast.packedGroup 3 0x66002800b007a0ddc05f4005800a003c009800b0202008405a40098026002c004800f0169005e1b8800a8013000c00e808107721d6c399904d002e01640044017807a0232009c04b007a002c002807300de0044009808d001300f40048fd68027001403985a5001e00f40ec801f0c7a02042a583b90ea601f40df4011807a074a005c00b0cc600d402e801100fe0254141805e8017002c0c28009015d002e008804b0015004605885dd0001003e2ec8017000300f4000802a8017016423a808e800302a4000400580060072000c001000e008c2f1804280030dc4000803506d6019a000c371000a02a4000807500b2)) (q (ReplayFast.packedGroup 2 0xc01d40058006001405e8001001a0212002c015005d000e001802d0001000e002804b0016000c1b883770bc601ea001c00b000a012c00781fb00060024002801300961694005854b002e00740c58096801300140258010800b004c025807f0af60024331801f000a0064001800f007a0f7c01280471eed) (ReplayFast.packedGroup 0 0x3800b06e200042f180b0800300143068001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26512 : (runProg 6 (evenMask 217) (s26512,get4 s26512 0) p26512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h40 h64 h84 h92 h93 h99 h100 h104 h107 h117 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have good : Claims4 f s26512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4232,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z806,Z4989,Z806,Z806⟩,⟨(R u40 Z1824 40),(R Z5560 u93 93),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2872 u117 117),Z6862,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5237,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5653 u100 100),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3326,Z7078,Z3326,Z3326⟩⟩,⟨⟨Z456,Z4702,Z456,Z456⟩,⟨(R u121 Z1270 121),Z5350,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,Z5838,Z2336,Z2336⟩,⟨Z3591,(R Z7472 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z625,(R Z4846 u100 100),Z625,Z625⟩,⟨Z1556,(R Z5444 u100 100),Z1556,Z1556⟩,⟨Z2620,Z6764,Z2620,Z2620⟩,⟨Z3854,(R Z7829 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4274,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z5009,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R Z5584 u93 93),Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6888,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,Z4460,Z295,Z295⟩,⟨(R u30 Z1078 30),(R Z5256 u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5681 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3382,Z7179,Z3382,Z3382⟩⟩,⟨⟨Z489,Z4744,Z489,Z489⟩,⟨(R Z1363 u28 28),Z5370,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2434 107),(R Z5864 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3671,Z7562,Z3671,Z3671⟩⟩,⟨⟨Z689,Z4892,Z689,Z689⟩,⟨Z1604,Z5485,Z1604,Z1604⟩,⟨(R Z2664 u99 99),Z6787,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3895⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4304,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),Z5195,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u118 Z1960 118),(R Z5604 u117 117),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u57 Z3033 57),Z6937,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4508 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5313 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2238 107),(R Z5697 u100 100),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3441,Z7263,Z3441,Z3441⟩⟩,⟨⟨Z547,Z4789,Z547,Z547⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5403,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6724 u99 99),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3753,Z7659,Z3753,Z3753⟩⟩,⟨⟨(R u7 Z725 7),Z4942,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5511 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2696 84),Z6810,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4352,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z5218 u117 117),Z969,Z969⟩,⟨(R u71 Z2023 71),Z5635,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7018 u99 99),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4644,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1215 84),(R Z5333 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2271 107),Z5740,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3501,(R Z7370 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u92 Z580 92),(R Z4823 u93 93),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u30 Z1453 30),(R Z5421 u93 93),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2570,Z6745,Z2570,Z2570⟩,⟨Z3789,Z7774,Z3789,Z3789⟩⟩,⟨⟨Z777,(R (R Z4967 u93 93) u100 100),Z777,Z777⟩,⟨(R Z1760 u100 100),(R (R Z5529 u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z6832 u99 99),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4244,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z810,(R Z4994 u100 100),Z810,Z810⟩,⟨Z1828,(R Z5569 u93 93),Z1828,Z1828⟩,⟨Z2876,(R Z6867 u99 99),Z2876,Z2876⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4412 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R Z5243 u117 117),Z1032,Z1032⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5660 u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3337,(R Z7100 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z472,(R Z4716 u117 117),Z472,Z472⟩,⟨(R Z1282 u93 93),(R Z5355 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5842,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3620,Z7506,Z3620,Z3620⟩⟩,⟨⟨(R Z646 u93 93),Z4852,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1566,(R (R Z5450 u100 100) u117 117),Z1566,Z1566⟩,⟨Z2633,Z6770,Z2633,Z2633⟩,⟨Z3861,Z7851,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4286,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z869,Z5039,Z869,Z869⟩,⟨(R Z1920 u117 117),(R Z5588 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),Z6893,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z4474 u100 100),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R u30 Z1087 30),(R Z5264 u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5685 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3388,(R Z7195 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z496,Z4768,Z496,Z496⟩,⟨(R u92 Z1369 92),Z5376,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u107 Z2439 107),(R Z5871 u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3696,(R Z7581 u99 99),Z3696,Z3696⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4903,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1614,Z5494,Z1614,Z1614⟩,⟨Z2668,Z6792,Z2668,Z2668⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4315 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,Z5200,Z915,Z915⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5610,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z3055 121),Z6944,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4530,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5317,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R Z5701 u100 100),Z2242,Z2242⟩,⟨Z3447,(R Z7272 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z553,Z4797,Z553,Z553⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5407,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2507,Z6730,Z2507,Z2507⟩,⟨Z3758,(R Z7672 u99 99),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z740 71),Z4949,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R Z5516 u93 93),Z1723,Z1723⟩,⟨(R u84 Z2707 84),Z6815,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4366,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1000 84),(R Z5224 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u40 Z2041 40),(R Z5639 u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7046 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4654,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1221 84),(R Z5337 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2278 107),Z5768,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3517,(R Z7404 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u92 Z584 92),Z4828,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5429 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6749,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3805,Z7792,Z3805,Z3805⟩⟩,⟨⟨(R Z784 u8 8),(R Z4973 u93 93),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R Z1764 u100 100),(R Z5535 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2826,Z6848,Z2826,Z2826⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4259 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R Z4998 u100 100) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R Z5574 u93 93),Z1833,Z1833⟩,⟨Z2885,Z6878,Z2885,Z2885⟩⟩,⟨⟨(R Z269 u8 8),(R Z4420 u93 93),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1049 u23 23),(R Z5247 u100 100),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2128 121),(R Z5665 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z7141,Z3352,Z3352⟩⟩,⟨⟨Z479,Z4732,Z479,Z479⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5359 u100 100) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2423 u43 43),Z5854,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3644,Z7520,Z3644,Z3644⟩⟩,⟨⟨Z652,Z4862,Z652,Z652⟩,⟨Z1588,Z5458,Z1588,Z1588⟩,⟨Z2643,Z6776,Z2643,Z2643⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4292,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z886 u20 20),Z5044,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1924,(R Z5593 u100 100),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z6898,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4486 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u118 Z1109 118),Z5276,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u107 Z2216 107),(R (R Z5689 u100 100) u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3417,(R Z7208 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R Z518 u43 43),Z4774,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u92 Z1375 92),Z5381,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2451,Z6715,Z2451,Z2451⟩,⟨Z3712,(R Z7605 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z710 7),Z4924,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1649 92),(R Z5499 u117 117),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2674,Z6798,Z2674,Z2674⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5204 u117 117),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u7 Z1990 7),Z5615,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z6964 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4548,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5323 u117 117),Z1182,Z1182⟩,⟨Z2256,(R Z5705 u100 100),Z2256,Z2256⟩,⟨Z3472,Z7290,Z3472,Z3472⟩⟩,⟨⟨Z564,(R Z4801 u100 100),Z564,Z564⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5412 u117 117),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u57 Z2521 57),Z6734,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3763,Z7703,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z748 71),Z4953,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,(R Z5520 u93 93),Z1734,Z1734⟩,⟨(R (R Z2740 u54 54) u61 61),Z6820,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4026⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4376 u93 93) u100 100),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5229 u93 93),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u40 (R Z2052 u8 8) 40),(R Z5643 u117 117),(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7060,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4676,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),Z5341,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2295,Z5777,Z2295,Z2295⟩,⟨Z3545,Z7442,Z3545,Z3545⟩⟩,⟨⟨Z590,Z4836,Z590,Z590⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5436,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u118 Z2598 118),Z6753,(R u118 Z2598 118),(R u118 Z2598 118)⟩,⟨Z3824,(R Z7801 u99 99),Z3824,Z3824⟩⟩,⟨⟨Z796,(R Z4978 u93 93),Z796,Z796⟩,⟨Z1788,(R Z5540 u93 93),Z1788,Z1788⟩,⟨(R Z2848 u23 23),Z6853,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4267 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z5005,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1837 40),(R Z5578 u93 93),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u118 Z2905 118),Z6884,(R u118 Z2905 118),(R u118 Z2905 118)⟩⟩,⟨⟨Z288,Z4442,Z288,Z288⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5252 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5669 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3359,(R Z7154 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z485,(R Z4737 u93 93),Z485,Z485⟩,⟨Z1341,Z5363,Z1341,Z1341⟩,⟨(R u107 Z2428 107),(R Z5858 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3651,Z7537,Z3651,Z3651⟩⟩,⟨⟨Z663,Z4883,Z663,Z663⟩,⟨(R Z1600 u93 93),(R Z5469 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2660 u99 99),Z6782,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4299 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),Z5054,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u40 Z1937 40),(R Z5597 u100 100),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3020 57),Z6923,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4495 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u118 Z1121 118),Z5301,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u107 Z2225 107),(R Z5693 u100 100),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3427,(R Z7241 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u107 Z535 107),(R Z4785 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1384,(R Z5399 u117 117),Z1384,Z1384⟩,⟨(R u40 Z2472 40),Z6719,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3737,(R Z7616 u99 99),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z719 7),(R Z4938 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5507,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2683,Z6804,Z2683,Z2683⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4338,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),(R Z5208 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1996 7),Z5630,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7001,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4582,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R Z5328 u93 93) u100 100),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2260,Z5715,Z2260,Z2260⟩,⟨Z3493,Z7305,Z3493,Z3493⟩⟩,⟨⟨Z573,(R (R Z4814 u93 93) u100 100),Z573,Z573⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5416,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u121 Z2547 121),Z6740,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,Z7728,Z3780,Z3780⟩⟩,⟨⟨Z765,(R Z4962 u117 117),Z765,Z765⟩,⟨Z1755,(R (R Z5525 u93 93) u100 100),Z1755,Z1755⟩,⟨(R u126 (R u118 Z2809 118) 126),Z6826,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩,Z4042⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4391 u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1008 84),(R Z5233 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2083,(R Z5649 u117 117),Z2083,Z2083⟩,⟨Z3318,Z7073,Z3318,Z3318⟩⟩,⟨⟨Z446,Z4688,Z446,Z446⟩,⟨Z1235,Z5346,Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),Z5817,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3564,(R Z7461 u99 99),Z3564,Z3564⟩⟩,⟨⟨Z599,(R Z4841 u100 100),Z599,Z599⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5440,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2610 u122 122),Z6758,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3833,Z7815,Z3833,Z3833⟩⟩,⟨⟨Z800,Z4984,Z800,Z800⟩,⟨Z1820,(R (R Z5547 u93 93) u117 117),Z1820,Z1820⟩,⟨Z2859,Z6857,Z2859,Z2859⟩,(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4235,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z807,Z4990,Z807,Z807⟩,⟨(R u40 Z1825 40),(R Z5564 u93 93),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2873 u117 117),(R Z6863 u99 99),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4404 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5239,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u121 Z2115 121),(R Z5655 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3327,Z7079,Z3327,Z3327⟩⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨(R u121 Z1271 121),Z5351,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5839 u117 117),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3606,Z7484,Z3606,Z3606⟩⟩,⟨⟨Z626,(R Z4847 u100 100),Z626,Z626⟩,⟨Z1557,(R Z5446 u100 100),Z1557,Z1557⟩,⟨Z2623,Z6766,Z2623,Z2623⟩,⟨Z3858,(R Z7830 u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4276,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z5015,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R Z5585 u93 93),Z1899,Z1899⟩,⟨(R u57 Z2947 57),Z6889,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z296,Z4464,Z296,Z296⟩,⟨Z1079,(R Z5257 u100 100),Z1079,Z1079⟩,⟨Z2164,(R Z5682 u100 100),Z2164,Z2164⟩,⟨Z3384,(R Z7181 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z490,Z4745,Z490,Z490⟩,⟨(R Z1364 u28 28),Z5371,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2435,Z5866,Z2435,Z2435⟩,⟨Z3677,Z7563,Z3677,Z3677⟩⟩,⟨⟨(R Z699 u94 94),Z4893,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1605 u93 93),Z5488,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2665 u99 99),Z6789,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3915⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4307,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),(R Z5196 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u118 Z1969 118),Z5605,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u121 Z3045 121),Z6938,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4510 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z5314,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R (R Z5698 u100 100) u117 117),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3443,(R Z7265 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z548,Z4792,Z548,Z548⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5404 u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6725,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3754,(R Z7660 u99 99),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z733 71),Z4945,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z5513 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2699 84),(R Z6811 u99 99),(R u84 Z2699 84),(R u84 Z2699 84)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4358,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),Z5221,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z2031 40),Z5636,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3211,Z7032,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z415 65),Z4646,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,(R Z5334 u93 93),Z1217,Z1217⟩,⟨(R u107 Z2272 107),Z5741,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3503,Z7375,Z3503,Z3503⟩⟩,⟨⟨Z581,(R Z4824 u93 93),Z581,Z581⟩,⟨(R u30 Z1455 30),(R Z5424 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2576,Z6746,Z2576,Z2576⟩,⟨Z3799,(R Z7778 u99 99),Z3799,Z3799⟩⟩,⟨⟨(R Z779 u8 8),(R Z4968 u93 93),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R Z1761 u100 100),(R (R Z5530 u93 93) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u118 Z2818 118) 126),Z6833,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4248,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R Z4995 u100 100),Z811,Z811⟩,⟨(R u40 Z1829 40),(R Z5570 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2877 u117 117),(R Z6868 u99 99),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4415 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,Z5244,Z1041,Z1041⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5661 u100 100),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3339,Z7109,Z3339,Z3339⟩⟩,⟨⟨Z473,Z4722,Z473,Z473⟩,⟨Z1288,(R Z5356 u100 100),Z1288,Z1288⟩,⟨(R Z2347 u125 125),(R Z5848 u117 117),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3632,Z7510,Z3632,Z3632⟩⟩,⟨⟨Z647,Z4853,Z647,Z647⟩,⟨(R Z1577 u23 23),(R Z5451 u100 100),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2634,Z6771,Z2634,Z2634⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4287,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,Z5040,Z873,Z873⟩,⟨(R Z1921 u117 117),(R Z5590 u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2957 121),(R Z6894 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4476 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,Z5267,Z1088,Z1088⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5686 u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3390,Z7198,Z3390,Z3390⟩⟩,⟨⟨Z499,(R Z4770 u93 93),Z499,Z499⟩,⟨(R u92 Z1370 92),(R Z5378 u117 117),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u107 Z2440 107),Z5872,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3707,(R Z7598 u99 99),Z3707,Z3707⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4921,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u92 Z1637 92),(R Z5495 u117 117),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2669,Z6794,Z2669,Z2669⟩,Z3963⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4316 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z5201,Z917,Z917⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5611,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6950,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4532,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5320,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2253,(R (R Z5702 u100 100) u117 117),Z2253,Z2253⟩,⟨Z3469,(R Z7274 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z555,Z4798,Z555,Z555⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5409,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u57 Z2509 57),Z6731,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,Z7683,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z742 71),Z4950,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R (R Z5517 u93 93) u117 117),Z1724,Z1724⟩,⟨(R u84 Z2710 84),Z6816,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4371 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5225 u93 93),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u40 Z2042 40),Z5640,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7051,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4662,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R Z5338 u93 93),Z1222,Z1222⟩,⟨Z2280,Z5772,Z2280,Z2280⟩,⟨Z3519,(R Z7416 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u92 Z586 92),Z4831,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5431 u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6750,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3806,Z7796,Z3806,Z3806⟩⟩,⟨⟨Z787,(R (R Z4975 u93 93) u117 117),Z787,Z787⟩,⟨Z1768,(R Z5536 u93 93),Z1768,Z1768⟩,⟨Z2827,(R Z6849 u99 99),Z2827,Z2827⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4260 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R Z4999 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1834,(R Z5575 u93 93),Z1834,Z1834⟩,⟨(R u40 Z2888 40),Z6879,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4422 u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1070 u93 93),(R Z5248 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2136,(R Z5666 u100 100),Z2136,Z2136⟩,⟨Z3353,Z7143,Z3353,Z3353⟩⟩,⟨⟨Z482,Z4734,Z482,Z482⟩,⟨(R u92 Z1317 92),(R Z5360 u100 100),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2425,Z5855,Z2425,Z2425⟩,⟨Z3645,Z7531,Z3645,Z3645⟩⟩,⟨⟨Z653,(R Z4864 u117 117),Z653,Z653⟩,⟨Z1589,(R Z5460 u117 117),Z1589,Z1589⟩,⟨Z2644,Z6777,Z2644,Z2644⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4293,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),Z5045,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1925 40),(R (R Z5594 u100 100) u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6899,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4490 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u118 Z1112 118),Z5296,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u107 Z2219 107),(R Z5690 u100 100),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3422,(R Z7220 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R Z519 u43 43),Z4777,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u92 Z1376 92),Z5391,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2454,Z6716,Z2454,Z2454⟩,⟨Z3713,(R Z7612 u99 99),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z713 7),(R Z4925 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5500,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2677,(R Z6799 u99 99),Z2677,Z2677⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4320,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z943 u23 23),Z5205,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1992 7),Z5616,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6980,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4562,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1197,Z5325,Z1197,Z1197⟩,⟨Z2257,(R Z5706 u100 100),Z2257,Z2257⟩,⟨Z3488,Z7298,Z3488,Z3488⟩⟩,⟨⟨(R Z570 u28 28),Z4803,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5413 u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u121 Z2535 121),Z6735,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3775,(R Z7705 u99 99),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z749 71),(R Z4954 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,(R (R Z5521 u93 93) u100 100),Z1735,Z1735⟩,⟨(R (R Z2741 u54 54) u61 61),Z6821,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4030⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4377 u93 93),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z5230 u93 93),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u40 (R Z2053 u8 8) 40),Z5644,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7061 u99 99),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4682,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),Z5342,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2310,Z5778,Z2310,Z2310⟩,⟨Z3546,(R Z7454 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u92 Z591 92),Z4837,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5437,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u118 Z2599 118),Z6755,(R u118 Z2599 118),(R u118 Z2599 118)⟩,⟨Z3827,Z7806,Z3827,Z3827⟩⟩,⟨⟨Z797,(R Z4979 u100 100),Z797,Z797⟩,⟨(R Z1790 u43 43),(R Z5541 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2850 u23 23),Z6854,(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4268 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5006,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5579 u93 93),Z1871,Z1871⟩,⟨(R (R Z2929 u104 104) u128 128),Z6885,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z290,Z4448,Z290,Z290⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5253 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5670 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3372,(R Z7155 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z486,Z4738,Z486,Z486⟩,⟨Z1355,Z5366,Z1355,Z1355⟩,⟨Z2430,Z5860,Z2430,Z2430⟩,⟨Z3663,(R Z7539 u99 99),Z3663,Z3663⟩⟩,⟨⟨Z679,Z4886,Z679,Z679⟩,⟨(R Z1601 u93 93),Z5470,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2661,Z6784,Z2661,Z2661⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4300 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,Z5056,Z899,Z899⟩,⟨(R (R Z1949 u46 46) u54 54),Z5598,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z6924,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4496 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),(R Z5303 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z5694 u100 100) u117 117),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3428,(R Z7258 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u107 Z538 107),Z4786,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1385,Z5400,Z1385,Z1385⟩,⟨(R (R Z2477 u46 46) u64 64),Z6720,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3738,Z7641,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z720 7),Z4939,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),Z5508,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2689 u20 20),Z6805,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4342,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),Z5209,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1997 7),Z5631,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7005,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4584,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1209 84),(R Z5329 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2261,Z5732,Z2261,Z2261⟩,⟨Z3495,(R Z7325 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u92 Z575 92),(R Z4816 u93 93),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1443 92),(R Z5418 u93 93),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u121 Z2548 121),(R Z6741 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3782,Z7729,Z3782,Z3782⟩⟩,⟨⟨Z770,Z4963,Z770,Z770⟩,⟨Z1756,(R (R Z5526 u93 93) u100 100),Z1756,Z1756⟩,⟨(R u126 (R u118 Z2812 118) 126),Z6828,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩,Z4046⟩⟩,⟨⟨⟨Z194,(R Z4396 u93 93),Z194,Z194⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5234 u93 93),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u57 Z2089 57),Z5650,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z7074,Z3319,Z3319⟩⟩,⟨⟨Z452,(R Z4696 u117 117),Z452,Z452⟩,⟨(R u57 Z1239 57),Z5347,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5823,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3570,Z7467,Z3570,Z3570⟩⟩,⟨⟨Z609,(R Z4842 u100 100),Z609,Z609⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5441,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2613,Z6760,Z2613,Z2613⟩,⟨Z3835,Z7817,Z3835,Z3835⟩⟩,⟨⟨Z803,Z4985,Z803,Z803⟩,⟨Z1821,(R Z5548 u93 93),Z1821,Z1821⟩,⟨Z2860,Z6859,Z2860,Z2860⟩,(R Z4207 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4242,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z808,(R Z4991 u100 100),Z808,Z808⟩,⟨Z1826,(R Z5566 u93 93),Z1826,Z1826⟩,⟨(R Z2874 u117 117),(R Z6865 u99 99),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4407 u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1019 84),Z5241,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 Z2117 121),(R Z5657 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z7080,Z3328,Z3328⟩⟩,⟨⟨Z462,Z4708,Z462,Z462⟩,⟨(R u121 Z1276 121),(R Z5352 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5840,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3610,(R Z7494 u99 99),Z3610,Z3610⟩⟩,⟨⟨Z629,(R Z4848 u100 100),Z629,Z629⟩,⟨Z1559,(R Z5447 u100 100),Z1559,Z1559⟩,⟨Z2629,Z6767,Z2629,Z2629⟩,⟨Z3859,(R Z7832 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4283,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z5030,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,(R Z5586 u93 93),Z1908,Z1908⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6890,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4470 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u30 Z1081 30),Z5258,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2166,(R (R Z5683 u100 100) u117 117),Z2166,Z2166⟩,⟨Z3385,Z7185,Z3385,Z3385⟩⟩,⟨⟨Z492,(R Z4747 u117 117),Z492,Z492⟩,⟨(R Z1365 u28 28),Z5372,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2437,Z5868,Z2437,Z2437⟩,⟨Z3689,Z7572,Z3689,Z3689⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4899 u117 117),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨Z2666,Z6790,Z2666,Z2666⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4308,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z905 84),Z5197,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5606,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z3046 121),(R Z6939 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4514,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5315 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z5699 u100 100),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3445,Z7270,Z3445,Z3445⟩⟩,⟨⟨Z550,Z4793,Z550,Z550⟩,⟨(R u92 Z1426 92),Z5405,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6728,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3756,Z7661,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z736 71),Z4946,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z5514 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2701 84),Z6812,(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4004 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4360,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5222 u93 93),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u40 Z2035 40),Z5637,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3231,Z7036,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z418 65),Z4650,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),(R Z5335 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2274 107),Z5742,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3505,(R Z7377 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u92 Z582 92),(R Z4825 u93 93),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1461,(R Z5425 u93 93),Z1461,Z1461⟩,⟨(R (R Z2581 u54 54) u58 58),Z6747,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3801,(R Z7780 u99 99),Z3801,Z3801⟩⟩,⟨⟨(R Z780 u8 8),(R Z4969 u93 93),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R Z1762 u100 100),(R (R Z5531 u93 93) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u118 (R Z2821 u117 117) 118),Z6837,(R u118 (R Z2821 u117 117) 118),(R u118 (R Z2821 u117 117) 118)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4255,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4996 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1830 40),(R Z5571 u93 93),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2878,Z6871,Z2878,Z2878⟩⟩,⟨⟨Z265,(R Z4416 u93 93),Z265,Z265⟩,⟨(R Z1044 u23 23),Z5245,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5662 u100 100),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3341,(R Z7121 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z476,Z4724,Z476,Z476⟩,⟨(R u30 Z1293 30),(R Z5357 u100 100),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2401,Z5850,Z2401,Z2401⟩,⟨Z3633,Z7513,Z3633,Z3633⟩⟩,⟨⟨(R Z650 u93 93),Z4856,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1578 u23 23),(R Z5452 u100 100),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2635,(R Z6772 u99 99),Z2635,Z2635⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4289,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z881,Z5042,Z881,Z881⟩,⟨(R Z1922 u117 117),(R Z5591 u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4482 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z5270,Z1103,Z1103⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5687 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3412,Z7199,Z3412,Z3412⟩⟩,⟨⟨Z514,Z4771,Z514,Z514⟩,⟨(R u92 Z1372 92),Z5379,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u107 Z2444 107),Z6713,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3708,Z7601,Z3708,Z3708⟩⟩,⟨⟨Z705,Z4922,Z705,Z705⟩,⟨(R u92 Z1638 92),Z5496,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2671,Z6795,Z2671,Z2671⟩,Z3966⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4317,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z938 u20 20) u23 23),Z5202,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5613 u117 117),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z3057 121),Z6953,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4535,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5321,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,(R (R Z5703 u100 100) u117 117),Z2254,Z2254⟩,⟨Z3470,(R Z7275 u99 99),Z3470,Z3470⟩⟩,⟨⟨Z557,(R Z4799 u93 93),Z557,Z557⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5410,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u57 Z2512 57),Z6732,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3760,(R Z7698 u99 99),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z745 71),Z4951,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R Z5518 u93 93),Z1726,Z1726⟩,⟨(R Z2713 u100 100),Z6817,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4372 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5227 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u40 Z2044 40),Z5641,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3257,Z7053,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z427 65),Z4666,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,(R Z5339 u93 93),Z1223,Z1223⟩,⟨Z2281,Z5773,Z2281,Z2281⟩,⟨Z3521,(R Z7427 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z587,Z4832,Z587,Z587⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5432,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u118 Z2587 118),Z6751,(R u118 Z2587 118),(R u118 Z2587 118)⟩,⟨Z3808,(R Z7799 u99 99),Z3808,Z3808⟩⟩,⟨⟨Z788,(R Z4976 u93 93),Z788,Z788⟩,⟨Z1771,(R (R Z5538 u93 93) u117 117),Z1771,Z1771⟩,⟨Z2830,Z6850,Z2830,Z2830⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4263,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z5000 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1835 40),(R Z5576 u93 93),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u40 Z2897 40),Z6881,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4424 u100 100),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R Z1072 u117 117),(R Z5250 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2145,(R Z5667 u100 100),Z2145,Z2145⟩,⟨Z3355,(R Z7145 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z483,Z4735,Z483,Z483⟩,⟨(R u92 Z1328 92),(R Z5361 u100 100),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2426 u43 43),Z5856,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3647,(R Z7532 u99 99),Z3647,Z3647⟩⟩,⟨⟨Z654,Z4866,Z654,Z654⟩,⟨Z1597,Z5461,Z1597,Z1597⟩,⟨Z2652,Z6779,Z2652,Z2652⟩,Z3875⟩⟩,⟨⟨⟨Z35,Z4296,Z35,Z35⟩,⟨(R Z888 u20 20),(R Z5047 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z1928 40),(R Z5595 u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3018,Z6900,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),(R Z4492 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u118 Z1115 118),Z5297,(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R u107 Z2221 107),(R Z5691 u100 100),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3424,Z7229,Z3424,Z3424⟩⟩,⟨⟨(R u107 Z526 107),Z4782,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1378,Z5395,Z1378,Z1378⟩,⟨(R u40 Z2459 40),Z6717,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3733,(R Z7614 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z714 7),Z4926,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5502,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,Z6800,Z2678,Z2678⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4322 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z944 84),Z5206,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1993 7),Z5626,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z6983,Z3071,Z3071⟩⟩,⟨⟨Z387,Z4566,Z387,Z387⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5326,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2258,(R Z5707 u100 100),Z2258,Z2258⟩,⟨Z3489,Z7299,Z3489,Z3489⟩⟩,⟨⟨(R Z571 u28 28),Z4812,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5414 u117 117),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u121 Z2541 121),Z6737,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,(R Z7714 u99 99),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z751 71),Z4960,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,(R (R Z5522 u93 93) u100 100),Z1743,Z1743⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6822 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4034 u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4379 u93 93),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1006 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u40 (R Z2054 u8 8) 40),Z5645,(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨(R Z3263 u125 125),Z7066,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z436,Z4684,Z436,Z436⟩,⟨Z1228,Z5344,Z1228,Z1228⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5779 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3547,Z7457,Z3547,Z3547⟩⟩,⟨⟨(R u92 Z592 92),(R Z4838 u100 100),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5438,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2602,Z6756,Z2602,Z2602⟩,⟨Z3829,Z7813,Z3829,Z3829⟩⟩,⟨⟨Z798,Z4980,Z798,Z798⟩,⟨(R Z1791 u43 43),(R Z5544 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2856,Z6855,Z2856,Z2856⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4270,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z5007,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R (R Z5581 u93 93) u117 117),Z1879,Z1879⟩,⟨(R u57 Z2939 57),Z6886,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z293,Z4452,Z293,Z293⟩,⟨Z1076,(R (R Z5254 u100 100) u117 117),Z1076,Z1076⟩,⟨(R Z2160 u58 58),(R Z5671 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3373,(R Z7156 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z487,(R Z4739 u100 100),Z487,Z487⟩,⟨Z1358,Z5367,Z1358,Z1358⟩,⟨(R u107 Z2432 107),Z5861,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3665,Z7542,Z3665,Z3665⟩⟩,⟨⟨Z680,Z4887,Z680,Z680⟩,⟨(R Z1602 u93 93),Z5471,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2662 u99 99),Z6785,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4302,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),Z5193,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u118 Z1956 118),Z5601,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u57 Z3029 57),(R Z6925 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4500 u100 100) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z5306,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z5695 u100 100),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3430,Z7261,Z3430,Z3430⟩⟩,⟨⟨Z540,(R Z4787 u100 100),Z540,Z540⟩,⟨Z1393,Z5401,Z1393,Z1393⟩,⟨Z2487,Z6722,Z2487,Z2487⟩,⟨Z3739,Z7652,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z722 7),(R Z4940 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R (R Z5509 u93 93) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2693,Z6806,Z2693,Z2693⟩,(R Z3994 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4347,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),(R Z5210 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2018 71),Z5632,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7007,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4586,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z5330 u93 93),Z1210,Z1210⟩,⟨Z2262,Z5736,Z2262,Z2262⟩,⟨Z3498,Z7351,Z3498,Z3498⟩⟩,⟨⟨Z577,(R Z4819 u93 93),Z577,Z577⟩,⟨(R u30 Z1449 30),(R (R Z5419 u93 93) u100 100),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2556 u117 117),Z6742,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3784,(R Z7769 u99 99),Z3784,Z3784⟩⟩,⟨⟨Z771,Z4965,Z771,Z771⟩,⟨Z1758,(R (R Z5527 u93 93) u100 100),Z1758,Z1758⟩,⟨(R u126 (R u118 Z2813 118) 126),Z6830,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩,Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5235 u100 100),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u57 Z2091 57),Z5651,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3322,(R Z7075 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z453,Z4699,Z453,Z453⟩,⟨(R u57 Z1248 57),(R Z5348 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2321 u61 61),(R Z5824 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3572,(R Z7470 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z620,(R Z4843 u100 100),Z620,Z620⟩,⟨Z1553,Z5442,Z1553,Z1553⟩,⟨Z2618,Z6761,Z2618,Z2618⟩,⟨Z3837,(R Z7827 u99 99),Z3837,Z3837⟩⟩,⟨⟨Z804,(R Z4987 u117 117),Z804,Z804⟩,⟨Z1822,(R Z5549 u93 93),Z1822,Z1822⟩,⟨Z2868,Z6860,Z2868,Z2868⟩,(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4243,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z809,(R Z4992 u100 100),Z809,Z809⟩,⟨Z1827,(R (R Z5568 u93 93) u117 117),Z1827,Z1827⟩,⟨(R Z2875 u117 117),(R Z6866 u99 99),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4410 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5242,Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R (R Z5659 u100 100) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3335,(R Z7088 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z465,(R Z4710 u117 117),Z465,Z465⟩,⟨(R u121 Z1277 121),(R Z5353 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5841,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3613,(R Z7505 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z632,Z4849,Z632,Z632⟩,⟨Z1560,(R Z5448 u100 100),Z1560,Z1560⟩,⟨Z2632,Z6768,Z2632,Z2632⟩,⟨Z3860,Z7842,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4285,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,Z5036,Z864,Z864⟩,⟨Z1919,(R Z5587 u100 100),Z1919,Z1919⟩,⟨(R u121 Z2955 121),Z6892,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4472 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,Z5261,Z1082,Z1082⟩,⟨Z2177,(R Z5684 u100 100),Z2177,Z2177⟩,⟨Z3386,Z7189,Z3386,Z3386⟩⟩,⟨⟨Z493,Z4749,Z493,Z493⟩,⟨(R u92 Z1368 92),Z5375,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u107 Z2438 107),(R Z5869 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3691,Z7577,Z3691,Z3691⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4901,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u30 Z1608 30),Z5493,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2667,Z6791,Z2667,Z2667⟩,Z3931⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4311,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,Z5198,Z910,Z910⟩,⟨Z1977,Z5607,Z1977,Z1977⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6940,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4526,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z5316,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5700 u100 100),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3446,Z7271,Z3446,Z3446⟩⟩,⟨⟨Z551,Z4796,Z551,Z551⟩,⟨(R u92 Z1427 92),Z5406,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6729,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3757,(R Z7667 u99 99),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z739 71),(R Z4948 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z5515 u93 93),Z1712,Z1712⟩,⟨(R u84 Z2705 84),Z6814,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4364,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5223 u93 93) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u40 Z2036 40),Z5638,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7037,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4652,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),(R (R Z5336 u93 93) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2275 107),Z5750,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3506,(R Z7379 u99 99),Z3506,Z3506⟩⟩,⟨⟨Z583,(R Z4826 u100 100),Z583,Z583⟩,⟨(R Z1473 u61 61),(R Z5428 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6748,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3803,Z7785,Z3803,Z3803⟩⟩,⟨⟨(R Z783 u8 8),(R Z4972 u93 93),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1763,(R Z5532 u93 93),Z1763,Z1763⟩,⟨Z2825,Z6838,Z2825,Z2825⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4256,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z4997 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1831 40),(R (R Z5573 u93 93) u117 117),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u40 Z2884 40),Z6872,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4419 u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1046 u23 23),Z5246,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2126 121),(R Z5664 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z7138 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z478,Z4726,Z478,Z478⟩,⟨(R u30 Z1305 30),(R Z5358 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2404,Z5852,Z2404,Z2404⟩,⟨Z3642,Z7516,Z3642,Z3642⟩⟩,⟨⟨(R Z651 u93 93),Z4861,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1586,(R Z5453 u100 100),Z1586,Z1586⟩,⟨Z2640,Z6773,Z2640,Z2640⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4291,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R Z5043 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1923 u117 117),(R Z5592 u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),Z6897,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4484 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,Z5275,Z1105,Z1105⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5688 u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3413,Z7200,Z3413,Z3413⟩⟩,⟨⟨(R Z515 u43 43),(R Z4772 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u92 Z1373 92),Z5380,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u107 Z2446 107),Z6714,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3710,Z7603,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z707 7),(R Z4923 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z5498,Z1640,Z1640⟩,⟨Z2672,Z6797,Z2672,Z2672⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z940 u20 20) u23 23),Z5203,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5614,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6957,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4542,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5322,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2255,(R (R Z5704 u100 100) u117 117),Z2255,Z2255⟩,⟨Z3471,(R Z7276 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z561,Z4800,Z561,Z561⟩,⟨(R u92 Z1432 92),Z5411,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u57 Z2518 57),Z6733,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3762,Z7701,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z746 71),(R Z4952 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z5519 u93 93),Z1729,Z1729⟩,⟨Z2735,Z6818,Z2735,Z2735⟩,Z4022⟩⟩,⟨⟨⟨Z141,(R (R Z4374 u93 93) u100 100),Z141,Z141⟩,⟨(R u84 Z1003 84),(R Z5228 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u40 Z2047 40),Z5642,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7059,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4670,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),(R Z5340 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2294 u100 100),Z5776,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3524,(R Z7437 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u92 Z588 92),(R Z4834 u117 117),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5433,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2589,Z6752,Z2589,Z2589⟩,⟨Z3823,(R Z7800 u99 99),Z3823,Z3823⟩⟩,⟨⟨Z795,(R Z4977 u93 93),Z795,Z795⟩,⟨(R Z1787 u43 43),(R Z5539 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2836,Z6852,Z2836,Z2836⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4266 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z5001 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1836 40),(R (R Z5577 u93 93) u117 117),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6883,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z287,Z4432,Z287,Z287⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5251 u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2151,(R (R Z5668 u100 100) u117 117),Z2151,Z2151⟩,⟨Z3357,(R Z7152 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z484,Z4736,Z484,Z484⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5362 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2427 u43 43),(R Z5857 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3649,Z7535,Z3649,Z3649⟩⟩,⟨⟨Z657,Z4867,Z657,Z657⟩,⟨Z1598,Z5466,Z1598,Z1598⟩,⟨Z2657,Z6780,Z2657,Z2657⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4298 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z5048,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1931,(R Z5596 u100 100),Z1931,Z1931⟩,⟨(R u57 Z3019 57),(R Z6910 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4494 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u118 Z1118 118),Z5300,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u107 Z2222 107),(R Z5692 u100 100),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3425,(R Z7231 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u107 Z529 107),Z4784,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1381,Z5397,Z1381,Z1381⟩,⟨(R u40 Z2463 40),Z6718,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3735,(R Z7615 u99 99),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z716 7),Z4937,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R Z5503 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2680,Z6802,Z2680,Z2680⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4330,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),Z5207,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1995 7),Z5629,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6990,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4578,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5327 u93 93),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2259,(R Z5713 u117 117),Z2259,Z2259⟩,⟨Z3491,(R Z7300 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R Z572 u28 28),(R Z4813 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5415,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u121 Z2542 121),Z6739,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,(R Z7715 u99 99),Z3778,Z3778⟩⟩,⟨⟨Z758,Z4961,Z758,Z758⟩,⟨Z1746,(R (R Z5524 u93 93) u100 100),Z1746,Z1746⟩,⟨(R (R Z2744 u54 54) u61 61),Z6823,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4038⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4384 u93 93),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5232 u93 93),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u40 (R Z2055 u8 8) 40),(R Z5647 u117 117),(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨Z3317,Z7069,Z3317,Z3317⟩⟩,⟨⟨Z440,Z4686,Z440,Z440⟩,⟨Z1232,Z5345,Z1232,Z1232⟩,⟨(R (R Z2318 u46 46) u61 61),Z5788,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3550,Z7459,Z3550,Z3550⟩⟩,⟨⟨Z594,(R Z4839 u100 100),Z594,Z594⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5439 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u118 Z2605 118),(R Z6757 u99 99),(R u118 Z2605 118),(R u118 Z2605 118)⟩,⟨Z3830,Z7814,Z3830,Z3830⟩⟩,⟨⟨Z799,Z4981,Z799,Z799⟩,⟨(R u40 Z1819 40),(R Z5545 u93 93),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2858,(R Z6856 u99 99),Z2858,Z2858⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4271,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z5008 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R (R Z5582 u93 93) u117 117),Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6887,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z294,Z4458,Z294,Z294⟩,⟨Z1077,(R Z5255 u100 100),Z1077,Z1077⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5680 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,Z7173,Z3375,Z3375⟩⟩,⟨⟨Z488,Z4741,Z488,Z488⟩,⟨Z1361,(R Z5369 u117 117),Z1361,Z1361⟩,⟨(R u107 Z2433 107),Z5862,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3670,(R Z7548 u99 99),Z3670,Z3670⟩⟩,⟨⟨Z683,Z4891,Z683,Z683⟩,⟨(R Z1603 u93 93),Z5472,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2663 u99 99),(R Z6786 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4303,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R Z5194 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1957,Z5602,Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z6930,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4504 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z5310,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z5696 u100 100),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3437,Z7262,Z3437,Z3437⟩⟩,⟨⟨Z546,Z4788,Z546,Z546⟩,⟨(R u92 Z1421 92),Z5402,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6723,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3752,Z7658,Z3752,Z3752⟩⟩,⟨⟨(R u7 Z723 7),Z4941,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5510 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,Z6809,Z2694,Z2694⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨Z88,Z4348,Z88,Z88⟩,⟨Z961,Z5216,Z961,Z961⟩,⟨(R u71 Z2019 71),(R Z5634 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u92 Z3117 92),(R Z7009 u99 99),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u1 Z401 1),Z4638,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1213 84),(R Z5332 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2269 107),Z5738,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3500,Z7367,Z3500,Z3500⟩⟩,⟨⟨(R u92 Z578 92),(R Z4820 u93 93),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u30 Z1450 30),(R Z5420 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2560,Z6744,Z2560,Z2560⟩,⟨Z3786,Z7772,Z3786,Z3786⟩⟩,⟨⟨Z774,(R Z4966 u93 93),Z774,Z774⟩,⟨(R Z1759 u100 100),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 (R u118 Z2815 118) 126),Z6831,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩,Z4060⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4400 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5236,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u57 Z2093 57),Z5652,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3325,Z7076,Z3325,Z3325⟩⟩,⟨⟨Z455,Z4700,Z455,Z455⟩,⟨(R u121 Z1265 121),Z5349,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2334,Z5827,Z2334,Z2334⟩,⟨Z3579,(R Z7471 u99 99),Z3579,Z3579⟩⟩,⟨⟨Z621,(R (R Z4845 u100 100) u117 117),Z621,Z621⟩,⟨Z1554,(R Z5443 u100 100),Z1554,Z1554⟩,⟨Z2619,Z6762,Z2619,Z2619⟩,⟨Z3840,(R Z7828 u99 99),Z3840,Z3840⟩⟩,⟨⟨Z805,Z4988,Z805,Z805⟩,⟨(R u40 Z1823 40),(R Z5550 u93 93),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2869,Z6861,Z2869,Z2869⟩,Z4210⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26512 ok26512)
