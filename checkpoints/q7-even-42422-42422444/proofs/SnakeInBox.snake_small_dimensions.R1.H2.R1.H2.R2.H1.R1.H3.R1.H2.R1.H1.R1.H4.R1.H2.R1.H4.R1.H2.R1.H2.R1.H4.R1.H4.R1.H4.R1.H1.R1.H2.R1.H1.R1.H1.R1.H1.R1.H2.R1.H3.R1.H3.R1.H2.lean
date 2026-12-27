import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s36153 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522845) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 117656804851798) (lf 15235063971) (lf 15235063971)) (node (lf 1144019870952112286) (lf 1035926877187407924) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 15101321423) (lf 909804098797781004) (lf 15101321423) (lf 15101321423))) (node (node (lf 1400971) (lf 3359063) (lf 1400971) (lf 1400971)) (node (lf 335881) (lf 7822239228152575868956) (lf 335881) (lf 335881)) (node (lf 48933166964745) (lf 918834387595395126) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720617126) (lf 7231889363602151653384) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10403094675) (lf 85771236081692) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 837761897721184296) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 8633995066380284166208) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090831) (lf 7453277316283856453644) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12550627475) (lf 1144013270459334708) (lf 12550627475) (lf 12550627475)) (node (lf 12282388631) (lf 954857684640268332) (lf 12282388631) (lf 12282388631)) (node (lf 122610110882003) (lf 954875279242330188) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523817079) (lf 7453223284083444187168) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1138823) (lf 3522861) (lf 1138823) (lf 1138823)) (node (lf 95119098552483) (lf 9329115236) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161584323) (lf 954862085102796852) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1103489672657010736) (lf 1843297) (lf 1843297))) (node (node (lf 7527046280383705464964) (lf 3539301) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 918820090991411228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328513094792527882) (lf 100063612010550) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 6778593321) (lf 8191246156226359771144) (lf 6778593321) (lf 6778593321))) (node (node (lf 46731190509573) (lf 1080956277062172683) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030849709) (lf 954855488033030184) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298487312) (lf 9371999937318829768768) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9372026984762097385646) (lf 7674584206371291693076) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 720662262378037388) (lf 1144014370239397942) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 532533) (lf 8634031084182186917932) (lf 532533) (lf 532533)) (node (lf 9076770979996205891734) (lf 1008922872817385556) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991351) (lf 7674728330355460833316) (lf 991351) (lf 991351)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 139647037456504) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 117111747289283) (lf 1144013269855141940) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709555343520) (lf 7453151213295266594824) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1433745) (lf 3375473) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 8634085118581622439964) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 102261292859450) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900137643) (lf 7969660049559096819724) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5838921751) (lf 1035922479140667399) (lf 5838921751) (lf 5838921751)) (node (lf 8855234388183685070992) (lf 810742495758942252) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5704933443) (lf 1053958868151468104) (lf 5704933443) (lf 5704933443)) (node (lf 974965) (lf 7305631311597431685142) (lf 974965) (lf 974965))) (node (node (lf 10671579287) (lf 105562445381696) (lf 10671579287) (lf 10671579287)) (node (lf 12550824107) (lf 7084369478396991160372) (lf 12550824107) (lf 12550824107)) (node (lf 6510288981) (lf 1080981566367072342) (lf 6510288981) (lf 6510288981)) (node (lf 17114718431) (lf 8781623053369664536624) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1630343) (lf 3375437) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 8486276978811053899804) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 8633941017687197483062) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927719) (lf 7305631303900850290696) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288604689) (lf 3539325) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 6715425583125804515368) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 9371999934020294885434) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1080994218401956012) (lf 8781343810401557757964) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 2214764553) (lf 954862086109429812) (lf 2214764553) (lf 2214764553)) (node (lf 12550824083) (lf 8855256905078282829868) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486509076) (lf 128649974808648) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007219) (lf 7674728322658879438870) (lf 2007219) (lf 2007219))) (node (node (lf 123705863938193) (lf 8053653515) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953542815) (lf 864790089333997620) (lf 12953542815) (lf 12953542815)) (node (lf 14967005339) (lf 1080990362460094566) (lf 14967005339) (lf 14967005339)) (lf 3326217)))) (node (node (node (node (lf 286727) (lf 3211559) (lf 286727) (lf 286727)) (node (lf 12013887651) (lf 123154362990688) (lf 12013887651) (lf 12013887651)) (node (lf 1581121) (lf 1144013269854912564) (lf 1581121) (lf 1581121)) (node (lf 140202833862871) (lf 972858891627593748) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 42334217805837) (lf 3277151) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121808009) (lf 7084387479601361141788) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 954863184614424630) (lf 44535120437257) (lf 44535120437257)) (node (lf 6913040457) (lf 8781415865796572561416) (lf 6913040457) (lf 6913040457))) (node (node (lf 12013723795) (lf 819747500218302504) (lf 12013723795) (lf 12013723795)) (node (lf 1433767) (lf 864783495485456424) (lf 1433767) (lf 1433767)) (node (lf 16040714443) (lf 8634031095177303195712) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058031) (lf 7969876222341210996748) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143888236557) (lf 954863185621057590) (lf 18143888236557) (lf 18143888236557)) (node (lf 16577388695) (lf 1053936877918814252) (lf 16577388695) (lf 16577388695)) (node (lf 135804653084887) (lf 1053954470105088076) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800663) (lf 8781532972581023940640) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 1080990363735162982) (lf 95119098552453) (lf 95119098552453)) (node (lf 15235342531) (lf 8634040095779488186420) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 6124949611188743929864) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 253969) (lf 3342697) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 85768618442780) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758980291) (lf 9371999931821271629878) (lf 13758980291) (lf 13758980291)) (node (lf 8120770601) (lf 8191327221019652587528) (lf 8120770601) (lf 8120770601))) (node (node (lf 117110136283283) (lf 810742500255236140) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766697) (lf 8486466136592473571368) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353743) (lf 963882476215304264) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584210993) (lf 7453250299084138692628) (lf 7584210993) (lf 7584210993))) (node (node (lf 87971467526284) (lf 102263642062906) (lf 87971467526284) (lf 87971467526284)) (node (lf 991285) (lf 963864886311043116) (lf 991285) (lf 991285)) (node (lf 53332287348821) (lf 1035944470581657684) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 7969876236634862157862) (lf 1007675) (lf 1007675)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 100617059377319) (lf 756690504137375772) (lf 100617059377319) (lf 100617059377319)) (node (lf 112163408068740) (lf 8855491096656953032756) (lf 112163408068740) (lf 112163408068740)) (node (lf 7181492323) (lf 6124994647185017716744) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695883) (lf 3424627) (lf 1695883) (lf 1695883)) (node (lf 33538124849165) (lf 8634112140179386712092) (lf 33538124849165) (lf 33538124849165)) (node (lf 1495239061920055308) (lf 102262635036730) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 129207851638955) (lf 6051207673089068548108) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 819742003734659206) (lf 94567329103916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466419) (lf 810742497637990444) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 1008923970718318664) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 6272631657866327261206) (lf 974931) (lf 974931))) (node (node (lf 14966579351) (lf 123154362794056) (lf 14966579351) (lf 14966579351)) (node (lf 4362575931) (lf 7896026217641687826484) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769417) (lf 1035951067651424352) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 8191327254005001420868) (lf 3227907) (lf 3227907)))) (node (node (node (lf 756683911430455428) (lf 3490125) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663433) (lf 6715425576528734748700) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035941177349128326) (lf 954863182198407222) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 65427854647335) (lf 8781370829800298774536) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (node (lf 1062944631225090188) (lf 810740298614734888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 954868679756546112) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574823) (lf 8781370831999322030092) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 270345) (lf 98962757812231) (lf 270345) (lf 270345)) (node (lf 4094074901) (lf 837764095402262572) (lf 4094074901) (lf 4094074901)) (node (lf 119311307415701) (lf 1053968763756265544) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859795) (lf 7674755344256643710998) (lf 1859795) (lf 1859795))) (node (node (lf 1008894837821505680) (lf 1080976068271767563) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 17114341559) (lf 8265006135112823734324) (lf 17114341559) (lf 17114341559)) (node (lf 14899888282) (lf 1144046255204139120) (lf 14899888282) (lf 14899888282)) (lf 3244303)))) (node (node (node (node (lf 286739) (lf 3326247) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 126453166162020) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953460897) (lf 8486421107193269551156) (lf 12953460897) (lf 12953460897)) (node (lf 14967038159) (lf 972859990736568342) (lf 14967038159) (lf 14967038159))) (node (node (lf 95118293082253) (lf 3408225) (lf 95118293082253) (lf 95118293082253)) (node (lf 92919873962120) (lf 7527136358968959959068) (lf 92919873962120) (lf 92919873962120)) (node (lf 5973352521) (lf 1008906378800791606) (lf 5973352521) (lf 5973352521)) (node (lf 8121016393) (lf 7305793433487435923464) (lf 8121016393) (lf 8121016393))) (node (node (lf 7748434236364146507923) (lf 92368037019688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605713) (lf 92365688209448) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125297862) (lf 1008911876358930496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407411994831) (lf 5903633724897170210836) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10478020867438799962132) (lf 1008906381418037302) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8120623157) (lf 918828888695078956) (lf 8120623157) (lf 8120623157)) (node (lf 122609976631495) (lf 1053954471044661324) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 8191327234213792120864) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 774711505958748292) (lf 1080992560946429963) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 8634085131775761973300) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 7674476113383164837896) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 385031) (lf 3457387) (lf 385031) (lf 385031)) (node (lf 8633859947400709554314) (lf 8633995046589074866204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509461699) (lf 7822284280641524072506) (lf 129206509461699) (lf 129206509461699)) (node (lf 1925227) (lf 6051198665889813790732) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283269) (lf 94562832187403) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607917) (lf 1080956277062664232) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353681) (lf 1053954470104891464) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107217) (lf 7305793440084505690132) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6375612447) (lf 954868683179196480) (lf 6375612447) (lf 6375612447)) (node (lf 991273) (lf 94566053871660) (lf 991273) (lf 991273)) (node (lf 53332287348809) (lf 1144030862041350228) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089087) (lf 7453367404769078444074) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 6641602571436743295004) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 9372026952319524274228) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 7674521149379438624776) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 1080949680529866780) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 8634031091878768312378) (lf 130305886871749) (lf 130305886871749)) (node (lf 1062978719843958954) (lf 7305586270103599759372) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7896026205551422750854) (lf 819754097556504628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282405043) (lf 9371756731943835041836) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1080981565829988424) (lf 14430134419) (lf 14430134419)) (node (lf 1007667) (lf 6494019608349008805910) (lf 1007667) (lf 1007667))) (node (node (lf 4362346525) (lf 126452897726536) (lf 4362346525) (lf 4362346525)) (node (lf 4362575925) (lf 8633895980591412068404) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509781) (lf 1080990361923141732) (lf 123709622509781) (lf 123709622509781)) (lf 3350935))) (node (node (node (lf 92368641532038) (lf 3244369) (lf 92368641532038) (lf 92368641532038)) (node (lf 2751782921) (lf 7822230220953321111580) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 1035927976699035702) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 6272640657369000624136) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456905) (lf 810733703893778460) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 810740299956912168) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1035933474257174592) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332567834702) (lf 7453232280287582666764) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1269787) (lf 1035926879670681652) (lf 1269787) (lf 1269787)) (node (lf 134152566751396) (lf 7822284272944942678060) (lf 134152566751396) (lf 134152566751396)) (node (lf 1098997070629994644) (lf 1080992560946430024) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007157) (lf 7453223280784909303834) (lf 2007157) (lf 2007157))) (node (node (lf 1008911880453062800) (lf 1008922871206674443) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12550856863) (lf 8855301945472603127860) (lf 12550856863) (lf 12550856863)) (node (lf 1826911) (lf 675614719150833672) (lf 1826911) (lf 1826911)) (lf 3277079)))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 131948912345099) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 7896161325630509187124) (lf 5033730115) (lf 5033730115)) (node (lf 17114587295) (lf 972865488697360416) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093893) (lf 3375461) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827026571307) (lf 864776897073512476) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663051) (lf 1008906380142968886) (lf 1663051) (lf 1663051)) (node (lf 7584129097) (lf 8781532959386884407304) (lf 7584129097) (lf 7584129097))) (node (node (lf 5704491029) (lf 1035920282332479528) (lf 5704491029) (lf 5704491029)) (node (lf 91882494649641645491159056) (lf 7822338313941447966760) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62128917192781) (lf 1053947873035321408) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452495) (lf 6272586620770541846548) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88521223397525) (lf 1080963975187660854) (lf 88521223397525) (lf 88521223397525)) (node (lf 450601) (lf 9371864818334892130348) (lf 450601) (lf 450601)) (node (lf 135804653068439) (lf 8265105231896812109908) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 7969759141945038684196) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 128652189565034) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 1035926877187637300) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709958062288) (lf 6272559592575707807752) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 81605370723245044590002182) (lf 3244399) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 954848890963263516) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 864793391090106426) (lf 1679437) (lf 1679437)) (node (lf 13355992209000575352874) (lf 7231790286609372577804) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 954862087049461892) (lf 954857684640038923) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030800529) (lf 1080956277599633448) (lf 132503030800529) (lf 132503030800529)) (node (lf 1080987069898670224) (lf 963886874261880904) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124990128) (lf 7674755343157132083220) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805829787) (lf 1035933476740448320) (lf 10805829787) (lf 10805829787)) (node (lf 32439015923739) (lf 1053936878858616876) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401673) (lf 117655798054998) (lf 5973401673) (lf 5973401673)) (node (lf 1720444884832075870) (lf 8191264189316566958122) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (node (lf 8486322024707362447494) (lf 774704902646890524) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 98531217821732469624815622) (lf 864791188845625398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 6272586614173472079880) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 774711499716657192) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 1008908579166224442) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726061) (lf 6125012663782550487052) (lf 15906726061) (lf 15906726061))) (node (node (lf 5972959255) (lf 98965106786356) (lf 5972959255) (lf 5972959255)) (node (lf 12550856883) (lf 7822239236948668891180) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486623812) (lf 1053965465221333064) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 111830139851395718072385586) (lf 7231916392896497319958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 106113677910173) (lf 128652189450312) (lf 106113677910173) (lf 106113677910173)) (node (lf 4094074909) (lf 7084387492795500675124) (lf 4094074909) (lf 4094074909)) (node (lf 14564376788) (lf 1144042956669141092) (lf 14564376788) (lf 14564376788)) (lf 3178761))) (node (node (node (lf 352267) (lf 3391829) (lf 352267) (lf 352267)) (node (lf 2751766537) (lf 810733702887145500) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852103) (lf 1144014369366540342) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720846534) (lf 7453232278088559411208) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14027202705) (lf 954848891969896476) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 819747497869492264) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 1144019866924679232) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 7674611223571009454092) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 102814874558611) (lf 1080962874132037643) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 8855301941074556616748) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1144046255204073544) (lf 52232641470535) (lf 52232641470535)) (node (lf 958517) (lf 7305676349792728727578) (lf 958517) (lf 958517))) (node (node (lf 2886000675) (lf 1053958868151468043) (lf 2886000675) (lf 2886000675)) (node (lf 17114259631) (lf 954862082686779444) (lf 17114259631) (lf 17114259631)) (node (lf 12913153249393488019486) (lf 1103463281961631756) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3277083))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 123154362826848) (lf 11476983971) (lf 11476983971)) (node (lf 1144019870952046750) (lf 1053941275965325364) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 17114603743) (lf 1103472078591655956) (lf 17114603743) (lf 17114603743))) (node (node (lf 1663115) (lf 3424599) (lf 1663115) (lf 1663115)) (node (lf 97318121824421) (lf 819740900799725596) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528713) (lf 8265096208204882935862) (lf 4899528713) (lf 4899528713)) (node (lf 9076870067985174806694) (lf 7305676339897124077576) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 774711497837576203) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 864783492264230952) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 918839885153534016) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090799) (lf 7969786150348663422988) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6862900449933387776138) (lf 837769595577647158) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 100617327796375) (lf 963864884029227052) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 963882478497087564) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 7453232291282698944544) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 139646433263627) (lf 99517145063587) (lf 99517145063587)) (node (lf 15235326147) (lf 9371900851529957670964) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 1103500669115629636) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7527046286980976582794) (lf 3178857) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267569981440010) (lf 954848888547246108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 1144014369366769718) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121098313) (lf 8781541966586139164680) (lf 8121098313) (lf 8121098313))) (node (node (lf 46732801187861) (lf 1080956278874701864) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783081) (lf 9371900844932887904296) (lf 106114751783081) (lf 106114751783081)) (node (lf 101553901350691461298454544) (lf 1080969471739166784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9372022478413690945710) (lf 7453232284685629177876) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 87971467575444) (lf 864793392365174842) (lf 87971467575444) (lf 87971467575444)) (node (lf 8120705077) (lf 954857687056285740) (lf 8120705077) (lf 8120705077)) (node (lf 9076798002144061472918) (lf 1053958868151599188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 991321) (lf 7969786164642314584102) (lf 991321) (lf 991321)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 6641584557038233780252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 8634112153373526245428) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 7674512142180183867400) (lf 1859683) (lf 1859683))) (node (node (lf 1695889) (lf 3457393) (lf 1695889) (lf 1695889)) (node (lf 33538124898317) (lf 1008892086491807772) (lf 33538124898317) (lf 33538124898317)) (node (lf 1495239061920104516) (lf 1035930175722291258) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411962059) (lf 8191020978444014092300) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84023517546408279781031942) (lf 1053936877918584843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 7527082324569524437036) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5704933395) (lf 1080980466318344264) (lf 5704933395) (lf 5704933395)) (node (lf 958563) (lf 7674566193072293806102) (lf 958563) (lf 958563))) (node (node (lf 1302683) (lf 112155286896651) (lf 1302683) (lf 1302683)) (node (lf 12550824091) (lf 819754093060210740) (lf 12550824091) (lf 12550824091)) (node (lf 66526426865737) (lf 1144031961552978006) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204243271902) (lf 7674737355146901635140) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 4899282953) (lf 3391821) (lf 4899282953) (lf 4899282953)) (node (lf 22542605918217) (lf 8633850931400998748188) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044291) (lf 8855301946572114755638) (lf 127008023044291) (lf 127008023044291)) (node (lf 6912794663) (lf 7674566185375712411656) (lf 6912794663) (lf 6912794663))) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 7084360464600666636328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062962225558880396) (lf 1080966173204283450) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 6272613637970259607564) (lf 1957999) (lf 1957999))) (node (node (lf 270357) (lf 954862086377865268) (lf 270357) (lf 270357)) (node (lf 6863008549520194945170) (lf 819749698234925100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307530437) (lf 131948912345160) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023651) (lf 7969876227838769135638) (lf 2023651) (lf 2023651))) (node (node (lf 123708011454621) (lf 9329115208) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114341563) (lf 7527136372163099492404) (lf 17114341563) (lf 17114341563)) (node (lf 14966939803) (lf 1144040757646000230) (lf 14966939803) (lf 14966939803)) (lf 3293453)))) (node (node (node (node (lf 155659) (lf 3227943) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 123154631426144) (lf 15235113123) (lf 15235113123)) (node (lf 4362575921) (lf 7822338320538517733428) (lf 4362575921) (lf 4362575921)) (node (lf 123710025162911) (lf 720658411603361814) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792726454291169416) (lf 837755297430192156) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5973286981) (lf 8265105215404137693238) (lf 5973286981) (lf 5973286981)) (node (lf 6913040425) (lf 7453277314084833198088) (lf 6913040425) (lf 6913040425))) (node (node (lf 14161207443) (lf 819747500486737960) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 918826688061177896) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 954868682172563520) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735759) (lf 7453376395475658784780) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 15944730714125) (lf 954863185889493046) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107986125593821334) (lf 1080958476085690412) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610110881943) (lf 112158239916108) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 7969885240535582031904) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335435) (lf 3326257) (lf 1335435) (lf 1335435)) (node (lf 99517145063557) (lf 126452897874022) (lf 99517145063557) (lf 99517145063557)) (node (lf 14161633475) (lf 963869284357554228) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315920) (lf 6272523563778688778248) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 385041) (lf 3359083) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 1035913683047874588) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206375243971) (lf 1080963974181027894) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282160192310947151912) (lf 5534689831825006821388) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 99516339626117) (lf 819749699509993516) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318390276241) (lf 963862687287787560) (lf 97318390276241) (lf 97318390276241)) (node (lf 132506252353741) (lf 1008918473160097864) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 7674611227969055965204) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302559) (lf 102263910498362) (lf 1302559) (lf 1302559)) (node (lf 532521) (lf 1008900882584829996) (lf 532521) (lf 532521)) (node (lf 48934106603593) (lf 1053958869091172436) (lf 48934106603593) (lf 48934106603593)) (node (lf 208915397509180) (lf 7674737338654227218470) (lf 208915397509180) (lf 208915397509180)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 127005338443943) (lf 7822176177757792567324) (lf 127005338443943) (lf 127005338443943)) (node (lf 116561454579844) (lf 1053941276905127988) (lf 116561454579844) (lf 116561454579844)) (node (lf 15772475619) (lf 6493929528659879837704) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302663) (lf 3506547) (lf 1302663) (lf 1302663)) (node (lf 11068316686594672508940) (lf 1035913684256079900) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912724082885) (lf 1144016568389795898) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071986469458690250) (lf 6272568601973985820684) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 963857191810515078) (lf 1144008871808172039) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3691421747) (lf 8633886968994110799916) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 117654455763016) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 6493992586751244533782) (lf 974899) (lf 974899))) (node (node (lf 1826975) (lf 123154631229512) (lf 1826975) (lf 1826975)) (node (lf 4094124085) (lf 8264961099116549947444) (lf 4094124085) (lf 4094124085)) (node (lf 6510288969) (lf 1053965466160939104) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 7969930297422576746566) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79174032212100) (lf 3539277) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288670247) (lf 7084360458003596869660) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575395639430) (lf 963870381587365942) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526599) (lf 6125057697579801018376) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 3473791) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 8486313014205142695976) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 963875879145504832) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 6272631652368769122316) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5972959241) (lf 98965107015732) (lf 5972959241) (lf 5972959241)) (node (lf 3557072917) (lf 837764096744439852) (lf 3557072917) (lf 3557072917)) (node (lf 1098997070630109380) (lf 1080990361923141704) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1859763) (lf 8191327228716233981974) (lf 1859763) (lf 1859763))) (node (node (lf 1008911880453079196) (lf 112159246712908) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114341551) (lf 864790091213045812) (lf 17114341551) (lf 17114341551)) (node (lf 14899822746) (lf 134703328747588) (lf 14899822746) (lf 14899822746)) (lf 3260687)))) (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 128649974808587) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953452704) (lf 8633995059783214399540) (lf 12953452704) (lf 12953452704)) (node (lf 17114587351) (lf 747685507328426016) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479126669) (lf 3440993) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768366002312) (lf 7822284264148849655836) (lf 96768366002312) (lf 96768366002312)) (node (lf 48933703852041) (lf 8486511180285328752694) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121016361) (lf 7453367386077380771848) (lf 8121016361) (lf 8121016361))) (node (node (lf 1220629) (lf 92368305455144) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 1035920280117641256) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 8634085138372831739968) (lf 1712209) (lf 1712209)) (node (lf 131407411994799) (lf 6272568606372032331796) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10478020867438799962124) (lf 100064618643510) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362526761) (lf 8486421102795223040044) (lf 4362526761) (lf 4362526761)) (node (lf 118211661586583) (lf 9371999943915899535436) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 6494001601647080685604) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597603) (lf 3506485) (lf 1597603) (lf 1597603)) (node (lf 810740302977712260) (lf 1080992562758418538) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 46734412128323) (lf 8855446060660679245876) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025179297) (lf 7969624018563054534664) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 385055) (lf 3506539) (lf 385055) (lf 385055)) (node (lf 8633913991695816810634) (lf 918820093944234012) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772278987) (lf 8265006138411358617658) (lf 15772278987) (lf 15772278987)) (node (lf 61030076604459) (lf 6124985642184786214924) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 810733704834072708) (lf 94567328710700) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030833297) (lf 92367030616104) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898670284) (lf 1080976068271767624) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107185) (lf 7674728321559367811092) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080595991) (lf 105562176782400) (lf 2080595991) (lf 2080595991)) (node (lf 11511308769138041061416) (lf 1144008871808630828) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 66526963769431) (lf 1008923970986836054) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529118) (lf 7674728333653995716650) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 73735) (lf 3260743) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 6715389547731715719196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 56630687899719) (lf 1144013269855305780) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442787) (lf 7969669054559328321544) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 1144000075715772444) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 954865383637680186) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071985919098699946) (lf 7453160222693544607756) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 188437) (lf 837768496066019380) (lf 188437) (lf 188437)) (node (lf 12550840499) (lf 7084369473998944649260) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 117655797940296) (lf 1728707) (lf 1728707)) (node (lf 811091) (lf 7231889371298733047830) (lf 811091) (lf 811091))) (node (node (lf 6509830173) (lf 126450682888203) (lf 6509830173) (lf 6509830173)) (node (lf 4362575917) (lf 8855256909476329340980) (lf 4362575917) (lf 4362575917)) (node (lf 123159866687700) (lf 126451891093604) (lf 123159866687700) (lf 123159866687700)) (lf 3416479))) (node (node (node (lf 1138699) (lf 3293521) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 8264952078723155656732) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964805) (lf 1053942375476953142) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 6494001586253917896712) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14026940553) (lf 810733704162213916) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 7084369471799921393704) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1053947873035092032) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332567834670) (lf 7231889365801174908940) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 32437673631771) (lf 1053941277911760948) (lf 32437673631771) (lf 32437673631771)) (node (lf 134152566751380) (lf 7896071249239915102252) (lf 134152566751380) (lf 134152566751380)) (node (lf 1761367) (lf 128650914381896) (lf 1761367) (lf 1761367)) (node (lf 991349) (lf 7453232287984164061210) (lf 991349) (lf 991349))) (node (node (lf 1335331) (lf 116557293060180) (lf 1335331) (lf 1335331)) (node (lf 17114292407) (lf 864790092555223092) (lf 17114292407) (lf 17114292407)) (node (lf 69825498701911) (lf 720650715021967368) (lf 69825498701911) (lf 69825498701911)) (lf 3162395)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 131950724382820) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5033746499) (lf 8265096207105371308084) (lf 5033746499) (lf 5033746499)) (node (lf 140202699579599) (lf 1071944680499691552) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 112711552966797) (lf 3424613) (lf 112711552966797) (lf 112711552966797)) (node (lf 58826892337187) (lf 8486367050803601473564) (lf 58826892337187) (lf 58826892337187)) (node (lf 12175202411205714526218) (lf 1035927976699265078) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7584129065) (lf 7453376393276635529224) (lf 7584129065) (lf 7584129065))) (node (node (lf 3556941829) (lf 1053934681110429736) (lf 3556941829) (lf 3556941829)) (node (lf 91882494649641645356941328) (lf 918826689671823400) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62128917192777) (lf 105561170149440) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 6272613642368306118676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521223397517) (lf 1080963975456096310) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120623145) (lf 7896161321232462676012) (lf 8120623145) (lf 8120623145)) (node (lf 9076798002144061571270) (lf 963886875201421396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 8191120070829955956772) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 131950456012912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 1053941275965554740) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958062240) (lf 6493920521460625080328) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1187979) (lf 3285391) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 8634040082585348653084) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 918836583665827898) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355992207350703931434) (lf 7305577262904345001996) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 7822230220957683957892) (lf 1008900880973791243) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607889) (lf 1144006672785539112) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069898653840) (lf 1008922871206674504) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367919390896) (lf 7969930269934786052116) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805829783) (lf 1053947874981527616) (lf 10805829783) (lf 10805829783)) (node (lf 11585104750433446281258) (lf 9371999926323713490988) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8120901719) (lf 8855473100950141190230) (lf 8120901719) (lf 8120901719)) (node (lf 140204310388959) (lf 7674728336952530599984) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 7527046286976412385308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848774) (lf 7527136373262611120182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134604253569890156580) (lf 6125039683181291503624) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 8264916056523206393896) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 102262635266106) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 6272586616372495335436) (lf 16175177933) (lf 16175177933))) (node (node (lf 188425) (lf 98960878764043) (lf 188425) (lf 188425)) (node (lf 12282388643) (lf 8264961094718503436332) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623764) (lf 1080987063388209224) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023669) (lf 8781442895090918227990) (lf 2023669) (lf 2023669))) (node (node (lf 123705863954589) (lf 131948912115723) (lf 123705863954589) (lf 123705863954589)) (node (lf 4094009373) (lf 837768491569725492) (lf 4094009373) (lf 4094009373)) (node (lf 15034163414) (lf 131949449314404) (lf 15034163414) (lf 15034163414)) (lf 3211529))) (node (node (node (lf 614411) (lf 3424597) (lf 614411) (lf 614411)) (node (lf 3288670217) (lf 7084369465202851627036) (lf 3288670217) (lf 3288670217)) (node (lf 5436416071) (lf 7822338321638029361206) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365720846502) (lf 7674593206973476683784) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7674638256168252833928) (lf 954848892238331932) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 819747499211669544) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 7822338327135587500096) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 7969759128750899150860) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10537361555) (lf 98965107179572) (lf 10537361555) (lf 10537361555)) (node (lf 3691405351) (lf 864785694508711980) (lf 3691405351) (lf 3691405351)) (node (lf 52232641372183) (lf 139646433427528) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007253) (lf 7453250302382673575962) (lf 2007253) (lf 2007253))) (node (node (lf 11208532131) (lf 116556286296071) (lf 11208532131) (lf 11208532131)) (node (lf 17114259615) (lf 963869282075738164) (lf 17114259615) (lf 17114259615)) (node (lf 12913288357932668928030) (lf 666609718919331852) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3326235))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 123152013983755) (lf 12013854883) (lf 12013854883)) (node (lf 1144019870683611294) (lf 1080962874132201524) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 15101321375) (lf 1103489670777962516) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 92919941079177) (lf 8633895967397272535068) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852101) (lf 954863183272247350) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584145509) (lf 7453250292487068925960) (lf 7584145509) (lf 7584145509))) (node (node (lf 14161191059) (lf 774711504212951080) (lf 14161191059) (lf 14161191059)) (node (lf 1433771) (lf 8265006128515753967656) (lf 1433771) (lf 1433771)) (node (lf 13893198023) (lf 8265096213702441074752) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735783) (lf 7453367388276404027404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1286173) (lf 100064618414134) (lf 1286173) (lf 1286173)) (node (lf 12282290327) (lf 94564711465004) (lf 12282290327) (lf 12282290327)) (node (lf 119311441748119) (lf 1008918474770874444) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 7453250305681208459296) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 1053968765970890854) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 8265105214304626065460) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 5460866824533992112136) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7527046286980775231620) (lf 3228009) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204361732267) (lf 963856087936204828) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893214411) (lf 1035927977907241014) (lf 13893214411) (lf 13893214411)) (node (lf 8121098281) (lf 7674755336560062316552) (lf 8121098281) (lf 8121098281))) (node (node (lf 99516339626131) (lf 92368037412904) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849705) (lf 8265105207707556298792) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709085573325) (lf 9372026958916594040896) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 7969741118750436147220) (lf 1974385) (lf 1974385))) (node (node (lf 87971467575436) (lf 102263910105146) (lf 87971467575436) (lf 87971467575436)) (node (lf 434217) (lf 963864884968865836) (lf 434217) (lf 434217)) (node (lf 9076798001593970114710) (lf 116556286427220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 7305793449980110340134) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707747) (lf 6715371533333206204444) (lf 100616656707747) (lf 100616656707747)) (node (lf 116561924366530) (lf 8855473082258443518004) (lf 116561924366530) (lf 116561924366530)) (node (lf 6913040483) (lf 7969660047360073564168) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302667) (lf 3482023) (lf 1302667) (lf 1302667)) (node (lf 33538393350181) (lf 1053928081826021404) (lf 33538393350181) (lf 33538393350181)) (node (lf 1495239061920104460) (lf 1053944574500208698) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411962027) (lf 8781316788803793485836) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 118209782145171) (lf 1080958476085461003) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855301943827497287824) (lf 7822230229749414133804) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430150867) (lf 116556286296136) (lf 14430150867) (lf 14430150867)) (node (lf 1007735) (lf 7969714098252183502870) (lf 1007735) (lf 1007735))) (node (node (lf 14966579355) (lf 112159514787912) (lf 14966579355) (lf 14966579355)) (node (lf 12550758555) (lf 7527091336166825705524) (lf 12550758555) (lf 12550758555)) (node (lf 5973385289) (lf 1053965465221365856) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 7969885260326791331908) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605864921497911300) (lf 3440973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751782949) (lf 774704905868115996) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 864791192066850870) (lf 127008023109831) (lf 127008023109831)) (node (lf 56631493189671) (lf 7969714090555602108424) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907620) (lf 810740296735686696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027648652) (lf 1144016568390189114) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856929895) (lf 7305631306099873546252) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 172041) (lf 963869285364187188) (lf 172041) (lf 172041)) (node (lf 1482805) (lf 7084387488397454164012) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 8053882952) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023635) (lf 7674737329858134196246) (lf 2023635) (lf 2023635))) (node (node (lf 123708011454609) (lf 112156897542155) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953510063) (lf 7822284277342989189172) (lf 12953510063) (lf 12953510063)) (node (lf 14161633435) (lf 1080992561483350122) (lf 14161633435) (lf 14161633435)) (lf 3162383)))) (node (node (node (node (lf 286731) (lf 3260711) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 126452897726564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362477601) (lf 8265060178308352278580) (lf 4362477601) (lf 4362477601)) (node (lf 140202833862863) (lf 1103469879702585366) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 81000834017446539126980612) (lf 3342687) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768366002340) (lf 837755300651417628) (lf 96768366002340) (lf 96768366002340)) (node (lf 48933166948361) (lf 963870382527004726) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121098343) (lf 7969786148149640167432) (lf 8121098343) (lf 8121098343))) (node (node (lf 12013756563) (lf 837761898996252712) (lf 12013756563) (lf 12013756563)) (node (lf 1958063) (lf 954855485617012776) (lf 1958063) (lf 1958063)) (node (lf 16040714439) (lf 9371900858127027437632) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735727) (lf 7969885229540465754124) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143888187405) (lf 963870385144250422) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362526773) (lf 94566053642284) (lf 4362526773) (lf 4362526773)) (node (lf 135804250415303) (lf 1144026463994675276) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 8781541979780278698016) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597579) (lf 3375413) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 126451891093515) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235375299) (lf 1008905279289163828) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315872) (lf 7231754255613330292744) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 385035) (lf 3391851) (lf 385035) (lf 385035)) (node (lf 129205167022243) (lf 1053928081825792028) (lf 129205167022243) (lf 129205167022243)) (node (lf 15772262603) (lf 1144014369366933558) (lf 15772262603) (lf 15772262603)) (node (lf 13282196221107966115880) (lf 5682263784414951669772) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 117108525670533) (lf 837764092583575563) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030833321) (lf 1008898683561574440) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085556881) (lf 112156897542216) (lf 123709085556881) (lf 123709085556881)) (node (lf 7583965233) (lf 7969759133148945661972) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214846491) (lf 105562176553024) (lf 2214846491) (lf 2214846491)) (node (lf 8120705065) (lf 1035922479141126188) (lf 8120705065) (lf 8120705065)) (node (lf 66526426882133) (lf 9371999948313946046548) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007277) (lf 7969930279830390702118) (lf 2007277) (lf 2007277)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 8264898035527627112476) (lf 127005875314855) (lf 127005875314855)) (node (lf 954875284410613892) (lf 9371999930721760002100) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007363) (lf 7231799291609604079624) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (node (lf 11068316684945203691532) (lf 1053928082765594652) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306155323595) (lf 8265096210403906191418) (lf 130306155323595) (lf 130306155323595)) (node (lf 1071986469458690218) (lf 6493929530858903093260) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 963870385950048390) (lf 1144008872412823596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3959857203) (lf 8855247897879028072492) (lf 3959857203) (lf 3959857203)) (node (lf 1761491) (lf 1035945568885194824) (lf 1761491) (lf 1761491)) (node (lf 1007715) (lf 7231862349700968775702) (lf 1007715) (lf 1007715))) (node (node (lf 1318945) (lf 6711476235) (lf 1318945) (lf 1318945)) (node (lf 4094124077) (lf 819754094939258932) (lf 4094124077) (lf 4094124077)) (node (lf 8120967257) (lf 1080987063925211232) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 8781623070961850581072) (lf 3293443) (lf 3293443)))) (node (node (node (lf 756683911430455428) (lf 3178833) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751782921) (lf 810733699665920028) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575865442438) (lf 1008906378532159542) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143526567) (lf 6493992579054663139336) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940557) (lf 3506559) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 8633886966795087544360) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1008911876090298432) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 7453223273088327909388) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 729121) (lf 98962757812235) (lf 729121) (lf 729121)) (node (lf 93091568025196665124454420) (lf 864785691287486508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098997070630109332) (lf 126451891093576) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1728691) (lf 6272613645666841002010) (lf 1728691) (lf 1728691))) (node (node (lf 8265006124671624773776) (lf 112158239719435) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 17114341535) (lf 8486367063997741006900) (lf 17114341535) (lf 17114341535)) (node (lf 14094516378) (lf 675614718748180488) (lf 14094516378) (lf 14094516378)) (lf 3293455)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 128652189450340) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 918833288083767348) (lf 1597507) (lf 1597507)) (node (lf 14967038111) (lf 1103489671583268896) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552868493) (lf 3490145) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768365985928) (lf 7896071240443822080028) (lf 96768365985928) (lf 96768365985928)) (node (lf 5436416009) (lf 8634085132875273601078) (lf 5436416009) (lf 5436416009)) (node (lf 6912811049) (lf 7674728314962298044424) (lf 6912811049) (lf 6912811049))) (node (node (lf 46731190509587) (lf 92365687947275) (lf 46731190509587) (lf 46731190509587)) (node (lf 91880723694654925561987088) (lf 1080956277062434856) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395977) (lf 1008911877701107776) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 7674521155976508391444) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10478020865789331144716) (lf 100064887078966) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 532535) (lf 8633995055385167888428) (lf 532535) (lf 532535)) (node (lf 135804653068487) (lf 1080976068808933452) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783959) (lf 7453250307880231714852) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 128651921129578) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 1008905280631341108) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025113761) (lf 5534689829625983565832) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647199) (lf 3539307) (lf 647199) (lf 647199)) (node (lf 8633913990596238000266) (lf 954848889621086236) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772246211) (lf 864793389747929146) (lf 15772246211) (lf 15772246211)) (node (lf 13355992209000575549514) (lf 6272559594774731063308) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 954848892909928580) (lf 918828887084204043) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751733905) (lf 1035920281325846568) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008921229322190992) (lf 112158239719496) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507057660081) (lf 7969876226739257507860) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6375596059) (lf 105559827677195) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 1035922480349102124) (lf 1531963) (lf 1531963)) (node (lf 6510288983) (lf 1008923972329013334) (lf 6510288983) (lf 6510288983)) (node (lf 1720444884832141422) (lf 7969876238833885413418) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 188423) (lf 3293511) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 6862963500321660567580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 837769591081353270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1053968771877191842) (lf 8191029983444245594120) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1695919) (lf 3375485) (lf 1695919) (lf 1695919)) (node (lf 130304007577771) (lf 6641602578033813061672) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 963872582892437562) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177963) (lf 7674521151578461880332) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214780937) (lf 864790093561856052) (lf 2214780937) (lf 2214780937)) (node (lf 12148170915) (lf 819749695013699628) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 123152013983816) (lf 1728659) (lf 1728659)) (node (lf 811059) (lf 7969759134248457289750) (lf 811059) (lf 811059))) (node (node (lf 53330676293661) (lf 126453166161992) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575901) (lf 819754096281436212) (lf 4362575901) (lf 4362575901)) (node (lf 123159866687700) (lf 1080992560946430052) (lf 123159866687700) (lf 123159866687700)) (lf 3482023))) (node (node (node (lf 106507) (lf 3342673) (lf 106507) (lf 106507)) (node (lf 3288670245) (lf 810733701544968220) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 1080963973643829302) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 7231871349203642138632) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587985) (lf 864776899422322716) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 819747495990444072) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1080969471201968192) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 7305676342096147333132) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10404224882845061103626) (lf 1053941275965161483) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1098977826827436180) (lf 864785693166534700) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232775721031) (lf 1144042956669141064) (lf 52232775721031) (lf 52232775721031)) (node (lf 958565) (lf 6494019610548032061466) (lf 958565) (lf 958565))) (node (node (lf 2617548835) (lf 116554944118795) (lf 2617548835) (lf 2617548835)) (node (lf 17114292399) (lf 9371810779537410097204) (lf 17114292399) (lf 17114292399)) (node (lf 53332690001951) (lf 1103469878763061256) (lf 53332690001951) (lf 53332690001951)) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 9060679780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 954862083760619572) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579551) (lf 1103500666968145956) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 6346382602072256233604) (lf 3457381) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827831877675) (lf 8633941003393546321948) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 1053942375477182518) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121000009) (lf 7674737322161552801800) (lf 8121000009) (lf 8121000009))) (node (node (lf 5704687637) (lf 1080956277062172679) (lf 5704687637) (lf 5704687637)) (node (lf 97318524526761) (lf 918826691014000680) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553310987325458780586000) (lf 1035933475465379904) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8855513644349823500462) (lf 7969714097152671875092) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86322065875085) (lf 100064618807350) (lf 86322065875085) (lf 86322065875085)) (node (lf 991287) (lf 8265096202707324796972) (lf 991287) (lf 991287)) (node (lf 8191327264458147414166) (lf 963886876543598676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 7453277329477995986980) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 131950724448368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 1080962874132430900) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709957996704) (lf 7231790284410349322248) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1187975) (lf 3309935) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 963856090218020892) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 954865381221662778) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407546245323) (lf 7453151215494289850380) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 954862087519248516) (lf 94564711235595) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7084346957107568115856) (lf 6715425585324827770924) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1728595) (lf 116554944118856) (lf 1728595) (lf 1728595)) (node (lf 132507124760752) (lf 6125039690877872898070) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1319071) (lf 1053947875249963072) (lf 1319071) (lf 1319071)) (node (lf 11585104750433446281242) (lf 1080958476622889004) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332287332425) (lf 1035945570093285462) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783983) (lf 7969876242132420296752) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 7822194192156302082076) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 7822284278442500816950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 6493974564656153624584) (lf 1892455) (lf 1892455))) (node (node (lf 3288473609) (lf 3473789) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577765) (lf 774711501595705384) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697860) (lf 1144016568390025274) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177901) (lf 7305604284502109274124) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972877321) (lf 98965375221812) (lf 5972877321) (lf 5972877321)) (node (lf 12282388627) (lf 819749696892747820) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 123153356161096) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007267) (lf 7305793441184017317910) (lf 2007267) (lf 2007267))) (node (node (lf 123708011454623) (lf 131950724382792) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953542839) (lf 837768493448773684) (lf 12953542839) (lf 12953542839)) (node (lf 15034163412) (lf 139646433427556) (lf 15034163412) (lf 15034163412)) (lf 3227913))) (node (node (node (lf 1155211) (lf 3473749) (lf 1155211) (lf 1155211)) (node (lf 401449) (lf 819740898920677404) (lf 401449) (lf 401449)) (node (lf 44535120453641) (lf 918834386253217846) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071983720075411622) (lf 7969741112153366380552) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1204243) (lf 1080949679992307723) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 9371765736944066543656) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 8265060184905422045248) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090855) (lf 8191120057635816423436) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12550643867) (lf 98964099989515) (lf 12550643867) (lf 12550643867)) (node (lf 3691307031) (lf 9371810775139363586092) (lf 3691307031) (lf 3691307031)) (node (lf 103367511432038939215151174) (lf 8634031101774372962380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 7674611231267590848538) (lf 2007221) (lf 2007221))) (node (node (lf 11476967587) (lf 116557293224020) (lf 11476967587) (lf 11476967587)) (node (lf 864793395251757214) (lf 1008905279020531764) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 105785658228184424395685918) (lf 720652914045222924) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440925))))) (node (node (node (node (node (lf 548869) (lf 3162407) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 1035951068658057312) (lf 15235080355) (lf 15235080355)) (node (lf 1144016572148727966) (lf 98964100153396) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 123710025162959) (lf 1103500665894404116) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 42333143932933) (lf 3162463) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318121824393) (lf 819740902141902876) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436416069) (lf 8634031089679745056822) (lf 5436416069) (lf 5436416069)) (node (lf 8121016421) (lf 7969759126551875895304) (lf 8121016421) (lf 8121016421))) (node (node (lf 10403111059) (lf 810740300963545128) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 864783494143279144) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 954868680830386240) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058063) (lf 7674728317161321299980) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 18143888236565) (lf 100064886849590) (lf 18143888236565) (lf 18143888236565)) (node (lf 16577388711) (lf 1035922479140896812) (lf 16577388711) (lf 16577388711)) (node (lf 122610110881991) (lf 1035940071327170636) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800679) (lf 7969876233336327274528) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597575) (lf 3244337) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 1080990363466727526) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 963869283015376948) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 5534653800828964536328) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 139275) (lf 3309929) (lf 139275) (lf 139275)) (node (lf 102815948431523) (lf 1008892084880998428) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206509478091) (lf 1053942376416755766) (lf 129206509478091) (lf 129206509478091)) (node (lf 7583899689) (lf 7969930263337716285448) (lf 7583899689) (lf 7583899689))) (node (node (lf 117108525670547) (lf 92368305848360) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 963862685945610280) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595533) (lf 1144019866925072448) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211025) (lf 7231889370199221420052) (lf 7584211025) (lf 7584211025))) (node (node (lf 86321998758028) (lf 102261292744715) (lf 86321998758028) (lf 86321998758028)) (node (lf 8120606761) (lf 8634040091381441675308) (lf 8120606761) (lf 8120606761)) (node (lf 1777753) (lf 1144030862041186388) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 7674728331454972461094) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 127004935774371) (lf 7084306414808068325404) (lf 127004935774371) (lf 127004935774371)) (node (lf 954875284410613892) (lf 1035926878395613236) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181475939) (lf 5903633718300100444168) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433739) (lf 3359091) (lf 1433739) (lf 1433739)) (node (lf 26941055082509) (lf 85769960849436) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 1080966172667084858) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411765419) (lf 5903633720499123699724) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 118209782210711) (lf 94567060668460) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855301943827363070096) (lf 7896017206044386557996) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1745107) (lf 1144030862041055304) (lf 1745107) (lf 1745107)) (node (lf 974947) (lf 8191075027137100775446) (lf 974947) (lf 974947))) (node (node (lf 1302679) (lf 116557561364552) (lf 1302679) (lf 1302679)) (node (lf 102816283967642) (lf 7822239241346715402292) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120901717) (lf 123153356193888) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 7969930296323065118788) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92918464454789) (lf 3457357) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288670247) (lf 9371720694350722990108) (lf 3288670247) (lf 3288670247)) (node (lf 963883583311200390) (lf 918834384642572342) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029808136231) (lf 8191075019440519381000) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 3408255) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 7896017203845363302440) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 918839882200711232) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 7969714092754625363980) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 729109) (lf 1008905281637974068) (lf 729109) (lf 729109)) (node (lf 4094074917) (lf 837764093523214380) (lf 4094074917) (lf 4094074917)) (node (lf 117112149942421) (lf 139646433263688) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023603) (lf 7969885235038023893014) (lf 2023603) (lf 2023603))) (node (node (lf 864779649745649808) (lf 1053954470104891403) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953510047) (lf 7896071253637961613364) (lf 12953510047) (lf 12953510047)) (node (lf 14899888330) (lf 1144042956669255786) (lf 14899888330) (lf 14899888330)) (lf 3211535)))) (node (node (node (node (lf 548875) (lf 3309863) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 126450683117579) (lf 1351717) (lf 1351717)) (node (lf 1441187618913386528) (lf 918833286741590068) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 140202833862815) (lf 720658412006014998) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 86321394720901) (lf 3375457) (lf 86321394720901) (lf 86321394720901)) (node (lf 792726454291169416) (lf 864776895194464284) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4899512329) (lf 963870383869182006) (lf 4899512329) (lf 4899512329)) (node (lf 7584145481) (lf 8781442887394336833544) (lf 7584145481) (lf 7584145481))) (node (node (lf 14161240211) (lf 864783496760524840) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 963862685005971496) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 963875881427320896) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485287) (lf 8781559983183671934988) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 33537319477261) (lf 1008906381149601846) (lf 33537319477261) (lf 33537319477261)) (node (lf 450613) (lf 1144008871808401452) (lf 450613) (lf 450613)) (node (lf 119311441649815) (lf 1035940072535146572) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 7969903254934091546656) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 810742502202319010) (lf 126453166309478) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8338874188302428700867) (lf 8486511179185817124916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401054597152) (lf 7453115184498247565320) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 647179) (lf 3441003) (lf 647179) (lf 647179)) (node (lf 6862972516324592599178) (lf 85769960620060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 864793387868880954) (lf 13893198019) (lf 13893198019)) (node (lf 13282196226605658472488) (lf 5903624713299868942348) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 117110136348821) (lf 864785695783780396) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766673) (lf 1035920280117870632) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579089) (lf 1035940071326974024) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792661942320) (lf 7969786154746709934100) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214846487) (lf 105562444988480) (lf 2214846487) (lf 2214846487)) (node (lf 991297) (lf 1053936877919043628) (lf 991297) (lf 991297)) (node (lf 5973401685) (lf 1080980466855444564) (lf 5973401685) (lf 5973401685)) (node (lf 1999084) (lf 7969786166841337839658) (lf 1999084) (lf 1999084)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 756690507358601244) (lf 127005875298467) (lf 127005875298467)) (node (lf 116561924366468) (lf 1080962874669400116) (lf 116561924366468) (lf 116561924366468)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 11068316686594672459788) (lf 9371999917527620468764) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724082829) (lf 954865382295502906) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469458493610) (lf 7231799293808627335180) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 963870386419851398) (lf 819754097288069172) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3959873587) (lf 810742498980167724) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1053959967663112264) (lf 14430134467) (lf 14430134467)) (node (lf 1007699) (lf 7969732112650693017622) (lf 1007699) (lf 1007699))) (node (node (lf 53330676293663) (lf 9328951368) (lf 53330676293663) (lf 53330676293663)) (node (lf 4094124061) (lf 8486322028001467220020) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 1144037459111116896) (lf 8120901705) (lf 8120901705)) (lf 3318163))) (node (node (node (lf 92368171745412) (lf 3211601) (lf 92368171745412) (lf 92368171745412)) (node (lf 335911) (lf 7527082315773431414812) (lf 335911) (lf 335911)) (node (lf 8486466157489704943750) (lf 100062269603894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 7453223270889304653832) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715081) (lf 774704900767711243) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 8855247895680004816936) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 105559827742784) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324271) (lf 7969732107153134878732) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 729097) (lf 98965375451188) (lf 729097) (lf 729097)) (node (lf 99517816152213) (lf 7527136367765052981292) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 1144040757645852744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1108019663920054450) (lf 6272631660065350516762) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1008911880453079184) (lf 112159515148364) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12550856879) (lf 8633941016587685855284) (lf 12550856879) (lf 12550856879)) (node (lf 122059885199514) (lf 1103464381204840456) (lf 122059885199514) (lf 122059885199514)) (lf 3326223)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 131950455947364) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 9371864822732938641460) (lf 4765294659) (lf 4765294659)) (node (lf 17114587343) (lf 891800695404544032) (lf 17114587343) (lf 17114587343))) (node (node (lf 95118293049477) (lf 3514795) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 5973286921) (lf 8855446061760190873654) (lf 5973286921) (lf 5973286921)) (node (lf 8121098341) (lf 7969876220142187741192) (lf 8121098341) (lf 8121098341))) (node (node (lf 3557007381) (lf 92368305684520) (lf 3557007381) (lf 3557007381)) (node (lf 91882494582086001678942224) (lf 92367030386728) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843418185) (lf 1035933474257403968) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 7969669061156398088212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478020867438799912972) (lf 1035927979182309430) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8120705079) (lf 918828890037256236) (lf 8120705079) (lf 8120705079)) (node (lf 122609976533143) (lf 1144026463994839116) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783927) (lf 7674611236765148987428) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1089541) (lf 3178809) (lf 1089541) (lf 1089541)) (node (lf 810742502202318980) (lf 128650914381835) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 55530505183301) (lf 9371954894725486215220) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709622460577) (lf 5903624711100845686792) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 647215) (lf 3162479) (lf 647215) (lf 647215)) (node (lf 8633913991695749628042) (lf 8634031075386093895708) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 8633941019886220738618) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13355992209000575549482) (lf 6493920523659648335884) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 954862087519248530) (lf 954857688062918700) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132504104607913) (lf 1053934679835361320) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080978823360118928) (lf 1144026463994478664) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507124990160) (lf 7674737328758622568468) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 6375596055) (lf 105562445217856) (lf 6375596055) (lf 6375596055)) (node (lf 33539064422427) (lf 9371981911925203976236) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426882121) (lf 1053959967663226966) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884832141406) (lf 7674755355251759988778) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 319495) (lf 3342663) (lf 319495) (lf 319495)) (node (lf 8486322021408760414342) (lf 7084324429206577840156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 837769594302578742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778806341) (lf 8781325793804024987656) (lf 6778806341) (lf 6778806341))) (node (node (lf 7600842271574581133446) (lf 3391869) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 6715389554328785485864) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 8634085135074296856634) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 7969669056758351577100) (lf 15906726093) (lf 15906726093))) (node (node (lf 270359) (lf 864790093830291508) (lf 270359) (lf 270359)) (node (lf 12148170899) (lf 7527091331768779194412) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 1035951066443415624) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 8781415873493153955862) (lf 679987) (lf 679987))) (node (node (lf 6510092321) (lf 128649974579211) (lf 6510092321) (lf 6510092321)) (node (lf 4094074925) (lf 9371765743541136310324) (lf 4094074925) (lf 4094074925)) (node (lf 123159866687700) (lf 128650914381924) (lf 123159866687700) (lf 123159866687700)) (lf 3383707))) (node (node (node (lf 221195) (lf 3375445) (lf 221195) (lf 221195)) (node (lf 335909) (lf 8633886960198017777692) (lf 335909) (lf 335909)) (node (lf 40136939708425) (lf 100063611781174) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 7305658325498614562824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027071633) (lf 864776899690758172) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 8264961092519480180776) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 105561169920064) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 7453250294686092181516) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10671595675) (lf 1053941278180196404) (lf 10671595675) (lf 10671595675)) (node (lf 134152566636692) (lf 8633941012189639344172) (lf 134152566636692) (lf 134152566636692)) (node (lf 48934106488855) (lf 131949449314376) (lf 48934106488855) (lf 48934106488855)) (node (lf 958549) (lf 7231889373497756303386) (lf 958549) (lf 958549))) (node (node (lf 2885984291) (lf 1053958870097805396) (lf 2885984291) (lf 2885984291)) (node (lf 17114292383) (lf 918833285130944564) (lf 17114292383) (lf 17114292383)) (node (lf 69825498701855) (lf 666609718516678668) (lf 69825498701855) (lf 69825498701855)) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 8053882891) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 8634031088580233429044) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918370892693662) (lf 1103500667370799146) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 7526974222789667537028) (lf 3506533) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 864776898415689756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328513094859710474) (lf 1080963973644058678) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8120999977) (lf 7969885227341442498568) (lf 8120999977) (lf 8120999977))) (node (node (lf 29139004465157) (lf 1080956278606266408) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751783085) (lf 954855486690852904) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901283135817486237712) (lf 1053947873974894656) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762365821102) (lf 7453223277486374420500) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88521223348365) (lf 100064887242806) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362510377) (lf 954857685714108460) (lf 4362510377) (lf 4362510377)) (node (lf 9076798002144061571222) (lf 8634085149367948017748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050110474928310) (lf 7969786163542802956324) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 1144046256076603504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 98964100382772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 7305577260705321746440) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1302673) (lf 3342703) (lf 1302673) (lf 1302673)) (node (lf 33538124898341) (lf 1008892085149630492) (lf 33538124898341) (lf 33538124898341)) (node (lf 42336231399437) (lf 1008908577555415098) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245291) (lf 7674512144379207122956) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1237015) (lf 94567328940076) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320616) (lf 7084360466799689891884) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839167571) (lf 1035944469373550664) (lf 5839167571) (lf 5839167571)) (node (lf 132506990543024) (lf 7231844335302459260950) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14966595743) (lf 105562176946240) (lf 14966595743) (lf 14966595743)) (node (lf 94905178115550791936065562) (lf 1144008871808794668) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769429) (lf 1053959968602800214) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783967) (lf 7969930285327948841008) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 774704904525938716) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393151171) (lf 864791190724673590) (lf 118211393151171) (lf 118211393151171)) (node (lf 7449927751) (lf 7231844327605877866504) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435957257) (lf 3506557) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 774711502937882664) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 1053944575440011322) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906480301) (lf 7453178237092054122508) (lf 15906480301) (lf 15906480301))) (node (node (lf 729111) (lf 918833285130780683) (lf 729111) (lf 729111)) (node (lf 12550824099) (lf 8633895976193365557292) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 126450683117640) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007251) (lf 7453367393773962166294) (lf 2007251) (lf 2007251))) (node (node (lf 106113677893777) (lf 9060679752) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953542831) (lf 837768494790950964) (lf 12953542831) (lf 12953542831)) (node (lf 14967005387) (lf 1053968764695822438) (lf 14967005387) (lf 14967005387)) (lf 3293449))) (node (node (node (lf 1269899) (lf 3490133) (lf 1269899) (lf 1269899)) (node (lf 3288670217) (lf 7527091322972686172188) (lf 3288670217) (lf 3288670217)) (node (lf 5973286983) (lf 8633995060882726027318) (lf 5973286983) (lf 5973286983)) (node (lf 1108012517094375590) (lf 8781397851398063046664) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10134659219) (lf 85770967646236) (lf 10134659219) (lf 10134659219)) (node (lf 1450159) (lf 837761894499958824) (lf 1450159) (lf 1450159)) (node (lf 14027448519) (lf 918839883811356736) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735787) (lf 8781415867995595816972) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12550660251) (lf 98965375615028) (lf 12550660251) (lf 12550660251)) (node (lf 12282388647) (lf 918828887084433452) (lf 12282388647) (lf 12282388647)) (node (lf 103367511432038939215151126) (lf 8855392030659290234956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 6272631663363885400096) (lf 2023543) (lf 2023543))) (node (node (lf 12013838499) (lf 116557561659476) (lf 12013838499) (lf 12013838499)) (node (lf 1144019870952112302) (lf 98962757976116) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 15101321431) (lf 720652914447876108) (lf 15101321431) (lf 15101321431)) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p36153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d623e4c8c70eb100563e48014a0d7015c83550ab80be42aa3dbc7a50f6d40b6040902ca04b020481250278102409a7f2c0611fc93fae0798fea9fef03dc7fb40a580fa0292050c07d01410dd63be837484a7017c12944b7810612da12dc05f04b5095e02f825684ab017c12a425980be096215bc081056d0abe04082ae8563020415842b381020aca7edc0811fb50ad604082b48adb1dec2b646bf81021afa234c06108d1052602e8148829f01740a7415180ba0542038c05b00e1027e03e809e813b01f404e40a380fa028a0a6c05d0299052e02e814a8ae31dec2b8456b8ef615aa2b7c77b0add0dce3be837286ef1df41bb418380fe060a235c06108d511b6030846c88cf0184233500b8efa402a801c425200543ee0228ffc9fa3017c7e850f9861a428a87bc1bb20ef017483b50f58ca200d2879c6d70f5d2076462881ca1e301740dd8148a1df010c7fe50ed8c6e14e2875c1bf0c6607a2237c06108dd43a630f90e78a9a17b2872c0f70a6d217e420885e8fe723443f9406d808601b2871c1bb01ad43860fd8230a12711ec8494fdd81023f7286fc0451fcd1fae0218fe681731fac05c50dd81f213fc06b50db81f2436628080d6a1af1cac28f50d58c661682869c84d0fb142ee20d90baa0cf419c05c506b85ea41aa868c0f9219d216e469885aa19f020417d80d68fcb014c05c87e511a21f64032800520d90cce19980d6a19b12544e250cb870a101a864c05f05fa035a863c0f50c81430e27480530836430a862c053218711f422b47e98fd202e2860c86d0a3d42fe29780d6a17b03b417547e98fd21f7403247ef8fde02e285dc6b309411f2e02987caa1731f9405c50b781721f9446890b5904642ce2068318a16315e47ef506da0da08f283dc6270a45419e83382408f8f005405c907b0f8d20664458818a15f01740e4858b0295212e466884a90af210442b47e78fce02e2461c05f1185420e17f8402853f01e414f47e39032222c3f142db80fa03ac16d90828f9f1f3c43a50ad822e047455b47cd9032005444587cca1570bf412948c385fa230a3f6c7ed017121e646c88788f6f1e242f987b6a153070c203419f833e104a853c03f01ce3fea41cc34f0779067e074819e8faf1f5c41c50a5808601ba851c50301ad4286020806e8fa3039c3e8481391a2204a84fc1cb01ad427620483189017233440547dd919a1f7284dc8e51071426607b863703dd20960698406902b20544128316a12f41a418b4fdf8eb21eac7ef88c6a12b238c3db508d8ee64154471c7ab1fbe238a46dc8db0f55420e024809ca0cf420c405480f83c6104a403c05721191f4603e803f01391f3e05c87d10fdd1f16403880f0f8a1f3c3ec885520cd21463f480b88f9702e43f287e90f8a1f2c3ec885120cf419c03250938172115c3f49091919a2142847c80f11162152846c1f90479422e20d857b08b942260208ffc904b234c41250878106421627e80d6a10723343f448298f9e20a2833c00708ad067e03e819f20cd1fe645d87f8a103101c0de8412a0eb41d4403507f881a0c5283ec8d1100d01a602d80688feb234c3fa484d91a2213283dc8d30fcd41e62088402a0ef03fc0a447f18fe222ec406507591a21f6211bc081046d41ce3e7880ea0e30c241c5506f91ce22b646c88aca0db203c05c87cf0fd908de18282b2845f08bc00e8236a0d707e411d50698172208c46887e4a0cf011c04e5065817e418e0608406a0c3017c18488c383f6094a037c05b00dd1f563ea88c29fd301147f444018a1618e21ffc40101a20ffa82fc205040e1dba82ec77b0f5d416e0e6862ca0a70cdc829505983a618b282bc09309c941563c09004a09b1df48265053839a104a3ebc7d711ab23543d5505191ae18aa827c78d08a615f2826c35106e5412e0eb90498c5a235e44887d38fa6235c3d5504783fe00d2822c62d0eee14fc449887b0ab5410e3c587b6a0830e5c5ba50058f4a1eda417c7ab200a20ba464c8c90eb140fe297873a90f7233c43d503d83c6190281dc57d207321dc440c8e5110140de818876ea06b233c417503386760c9c06b5031805e00c432a502f812607840d2502d84160c1c158502b83be024c0d250298eba1eba813c305055d409618182b091831b5c25684dc8a77238c47288c08a6714cc061853aa0471ddc2d5853f0ab1408600d8031088d407e1e3901d810207f418282b0a037165c2c8811086e31df41b8501981fe04ca80bd0171d4e11ec74f5017892211fc74e5015862e201c4688822a027030c06981e8a0230184234879908cd403e429900d91761fc2805c35306e1402606480cf0069401e3d5889b200b233c46d41ff83fe08043b7459d8f321674030850508d1400e030850508cd01ae02d80f700d5400628780d69fff1d8c3b4859e9ffb03bc7fdc05b00d5221e468888683e303fc09a41ed817a032c0f641eb83e202fc0f54ff98dbe1eba7fbc6351feb140429c406d80b603c4144806c9fe72134468886c8b47168c3b2859c9fe3167c2ce87991fdf13fc7f6c061083a11a27f5c4ff0a713fa602d80f300d93f9e02d80f300d53f9627f84669fc71b7c7f0c75f0f5d3f7e47288d48d7f1afc7eec30705653f6e10182ae9fb31eac40e88c511b93f5e47288e29fab15242a580349fa71ea41a783c907753f46101830304b53f3e28b851b1b09) (ReplayFast.packedGroup 6 0x7040838150a46f161c91ac50b08d9484e2829212a467070c1e2830507f948c61e29026a45f0b7c07580a0868f068c31985e8867f0d1c060833ea45b026c0d44aef95de48b4578869b187d48b6352869715d12bbe6278aef0d3e30f2915c2ff080d48a620990db0c8141162d49044a44f14fc2d4855aa43f14fc90f52258b52488e2f987b7244318b444a88eca43f16a43db855b10f623a290ec54d0bd104f60808182826f04f400d8136a4371b9c3da5219860a101290bc601096d485636a87aea427109423452118a8e15aa907c89b115d113e0278448888b111400f844ea41b03b40504a2d90fe232a4e9c9d31459482e43384c4a413219c26352078a8e15b2902c20f06ed480e1a983c6a403151c2b751ff86a60dd28fec35306e547ee4318890a3f3235445586b8a3ef1e742d251f5866e1ce28f9cfd9059947c646388b10d7547be2a2856ca3db0d441ba51eb9156206a8f4c77d0f5d479e15483c6a3cb1b9c35c51e3895a179a8f0c8ab10c1283e0be85e893a7274c34e8a0ea3bf21ec2ad51dd8efa46728edc337082547661828402a3af20043d551d5909221ba8e9c22722b94746096856ea39f22ac46a51cd8a8e179a8e5c7650bcd0cce1908332a3931f0c8e3c75b0f5d4716386870b01ae46fc8e1c5310c79470638680d6a37f07840ed80d6a37b073431e51bb825e0dd28dcc313059546de8cb863ca36b048c0ca51b390420b328d8c331082546be46a834d21360efa8d6c3310e7546ae1a683bea35301ec03c91a0a34f04bc1bb51a583aa064a8d1c5010a62035a8d0c6470d75467e097856ca33b1b643d750a9860a0f14854519b80ae2154848907310a2003411e519980f613d444b519780fa03a406b51958836120c8c9c45721a7434c0325191837e03dc86c518f80aa15ec466900f0285463601d80dd04fe123c032518b8c961b2a8c4cf0f0cce3c2a8c3c03f013d43c608390f0a30b18448c1c54d0bcd46060e08107030545fe36f84e2a2fb030c06091130c961c7a8bdc7270cbe1bd28bcc10d06a6060a8bbc54d0bfe179a8bac101037206640c15173845e08c41aa8372a2e312443d186aea21f060c08785e6902b0aec0fb8814a1eb013c88746538ca643d2338c66b0ce21dba8b7c597029545b63cb87c2884f10a4213876ea2d7215c22a516981e2234a83ad0750479459e136906aa2cb4234223516389fe11a2882c2df2209458638587c2a2bf1434234508fa11e08fa8aec35106e120be417836ca2b701740e380d6a2b307240a451578dae1b428aac6d522a71bfc367481980323fea151c2f503f201e402b88510fda202c40c82a2a2a3097403450e380ba438a39ac7350f5d453e31a81eea29b072c1fe514b837a079a8a4c403080a0d641e3514787c2035a86dc2ff0396436a800c1cb2001451609a813d02060dc28a1c7210e3e450632586d0a27f03c47fd513d8e02035a89dc573029544e60e3805d21f144de32e8468a26b052c0188466a267423422547d78fae0eea898c23d0026115a891c50f224544be20e8466a25b0de4120512b87120e043b7512985e2198439486f4a0030c34800508fa11e116a893c64b0cfd44962858466a2471f048895121869a0eea88fc59708cd447627f8534a23710742c38466a23300cc224511783fe08c280ac2f10cc21ca480a823ca22b15ec0a150c1912e4302889c30d0e41442688483fca2231074237408b8fc6022a151c23b05460de41da83fca21f15a4225510d83fe08d2885c7dd00c9442618687c2a20f105c22b510589b20282881c1c720ed440642287aaa1ff0c3487ec50d01ad43762458d44902b0bbc40a82a0a18b00bc0848373046942ee20e844aa1731b641735095808601a2846c42308421dba170c04905c2136c050508b89b61eba83dc3fd07fe0c34402c7950c121f0a10dc21b100a205a836c8e30f65419e44a862aa08703dc29a48e590d2232a470c0431ff5237e02b906c91bb015c83348d98f4a4252469c0411ff51f1602c87c48b3b16742cf48d189da41ea467c07b21752336279908a91931e9484648c580c2437245fc4eb218920e63d48838917b1e94821406580a6019235cc7a70d711aee3d386ba8d6f1e9c35b46b58f4e1ad232dc7750cb508ee02b823a811b01d404642a180f20a820bac07702e9116602c845888af016422b408b80ea022a24ec07b0939115602c845488bb016422e445b80b2116a11fc057047d090e02b8242847b015c11e424180ae09020a1c0550285126e03d849a893f01ec24f48bb8a32130a1b6c77906d915763bb855c8ac31ddc2b0455f8eee157a2adc7770ab50a8e03c82a2894301ec25047b38f4a1eca1ddc7a907750efe3d483be877b1ea41de45598eee15623dac7a50f691ee63d287b8916f233c4644883919e220a44dc8cf1135218e46c8862802b233400a48a5919a2292402c8cd1009225e46890b890b3234445b484791a22162422c847108920fe423883e906b211c41a4821908e2082400c8471001225644b8894910b225c442487f912e21fa434c89710d11ffe44b87fe916323144584867918a219a44ec8c511391f2647287c8915723944554841908222fa454c84111512236420888c90eb210443a488b911622f2453c88b114d222645d88889093234c424480391a6200a3d5c8e10f55232e46f87aa918f23743d547599196)) (q (ReplayFast.packedGroup 6 0x3aaa989c7810f654c4625686caa61f1b7c04d84e4a61b009c00b86db08914bf63c992fca617033c01393098db61b5425b5193a612263a827c013000a464a798c53f209d38fe0308e3f08fa12247984e3f80c2016c71f84711c793c4602e805b1e214c2628d8998a60f009c00b844aa60b14fc2ac49c98b6a16e44e44ea983d23c72750c06100ba016c7548e550aee3a82981c15f1c8d3c463f88f1102c64c060ab8e349e2301743f8805b1c6f391c0a98e368fe305a40b2815b1e21090e12187f102854bfe06780bd0a72419e36d853491db401483388eca5fb018402f87050d014bee1988230a5f3017c02e83510715264e4c289890872264a7a1c05d00b63d0c72881571cc53d0e0b4815b1e85087e0fa884f10aa200c83988a7043e08fc1c886aca5ef0a1c034801d04a54bd636386c90cf14bce17888de8f8b1f1411e52f18ed21db410652ef8b1e052a976c41708e61152975c1f522170be411e484b8a3a126e8858870887b13a425d849b087a212c42e52e9a01211a2973c64b0da54b9606980c303dd432e18490caa5c7417c12952e180aa06dc3f652df8a9e4b76216876ea5b7040c00e835502654b6605e80bb083e013c01a52d7894a461296ac3ab07422bc2969c77d1ff14b461d78c62a59f0794966c52d0c794b2e28486c3085a12da964c171258f12642f552c5a37e18f2961c8c711621ad2960c4990d694aee95d8117023a2ad295dca750232307247cd2bb11e2047447c52bb8232045c4b0515380ba052c01480d69b0f191c3248d86a2831c147ddc7930f853ece2a28fa18f3a1dba783c54d0bce484c2d24ed5837a4942767c6b520de1eca2abc7530aae196a4f7c3db13dd28fe0d281a3008e028251cc4ad09c528ce434889e93df0224264c8c710ce13224d5c79d0b3523961ab812906e922ee47288ba93431b7c04d82e69337012c052498d810602048a04923888e4adc4c68a3d13360e6c491498d931a1a5c3528916931b249c34d8a20930701f404083291257089c1714447888e26ac1ce8982921721dc440857e8f1f020c03e802d00322632223c447018e03140c58406888f258c2234643871e25fa223c90b12920f34495834f0f5227fc3bb84471342190c95e8a388c87020c04086d70da2190c3258fdf0f1e28ba4d0c08300fe14f42f649978eee4af2223c90b129224ac94789ef13fe282c06480c7017601f40168019010200ac4f184470a6a145421a89971f663c1c12982bd05823eec1418fa0932f145421a8fa706fa3d824c8c9911daa12ec7674991897a12fc7b0498d8896137a4c5c341082524ae4cf890b8f52020c03f877312560f34485839d1322258c4c59177031617ac2f6898d134217c429e87650ed21e0c2d692bb11aa22147eb857d0f66114432f86e30cf2265a514c6d522a5289621d8a158eb2284643f8558932b020c03f85ea9217242c1ce89631315261e36886d30daa1c82485c92b0b7e4aec43f890b0e921e142ac89950872261a485c5bf2576225406380c51422265434f86970d0e242c4cd8a3f132d28463b980c7018a020c0408a25257a28549608a1b0d1a284432586d30e1e101a512c39b0b7e4aec44a83cd0ee61ea406380c511aa3f5c95e86970d0e28a448d8a33144a28fe19b8413080e0734382862f0a261cf2514d2c101060204514864b0da61b8c38787b5147d4b0606380c50daa454c20352bf8dfa1ce295ec34f25014aee1e687730f52232a95cc5f10bdd24ae1ce892a9e331b6c78c52b780fa020419892a6a56301f403f92b0a56b044c0d352b38ba247ba78dc7ab1002065278cc08300fa14ac270418b810601fc30185ea8313020478c92b30312062c78d52b39e3201f40408eb5030e3b8a958c1e30349258e041807f255123ee47d8119022e258a47dc8f3023a23ea957c53f0b5e156a81cc791028216bc08c857f2072156a956c07d255701fc0d252a98a8e17b2953c6dd05cd4a96458883c9edb1a644f14f1980fa020403f8edb1eda063478c52a391621ada8cac4f123294a868e786b6a53f238c3da52818f520f3494047d5918e1f54397529d810601fc2a686130bdd454e041808122a54a6e3d49280a533089c174529780da104a94ac6090c754a4e29c84e0a523020c03f90e6a51f00a40628148a51b22dc474528b819202ec29c51dfa3be236a944ca2d0ab14a1e181820304a94a1617e81fb05060952941c04b01412c6658f8b19086e2c32940c29d0fad0826104820b0edd49fe3b7820b078d49f627a841b0cce117293dc07b09e6225a2fec6230bf90b4e07582d3014149e60e183c5030549de3c387b4a4eb03d4939c1bd01ad49c607a81bf01ad49be286846ca4db0bec16881fd055d49ae0de82ff08220ff2934c03124923f5409a4d6b8d3a1a5c6b552678d1a1a443438d628853153c2ca84290edd49962a68a0ea4c717448cfc545233d4986323865aa4bf494406b807f078d497625e84bb1d71496e760815d1d55496628687c2a4af03dc0748ebea1a713ac23e90d308b519ae2c384290f8619ac23448158d66205292ac04d0271494e33a825aa4a3020418280d6a49f1b5c366524d80a200d2925c1f705820a7a924c64d0f361dba923c0c301821f0438f5245865e1b7c921c09505cd0a8617781f705760a82920c4f90cbe115a91fc0d50186095491ec01d00d148ee3958318a473) (q (ReplayFast.packedGroup 6 0x18f407380eb018209cc51b8935097201ec03a80790336023c1478fb91f6e3e14313893b12fa2812147c0c104e6409415882b303fa4794147419b814e000403d80791336029400e804905623ee47ca8fb11d0a3edc7c282130912126c468416184e628dc49a84b90142011c01f80a300ee01ec03c89151ef63a14794819b02c23e1248ac4b90142011c024803f003a028c81282b105f624f41098914927b01dc03d8f711cde3c7c0cd81611f01240e0be85ea91fb256c4f0807304e624d425c8903018603b425b8033003e107c21585e911fa19f4052819d0ade256c49a84b9014a27c44968235127923f63bc86dd012223f41ec91ce920724d425c89432506028c050801d003e012448184b701aa13f415889f1125a24f24f8c17d13db17a43b683c6927b24d403b807913da24f47b78f9b1f2e066c31e8f7f0c4e281421d89f0927b24f44e6843513e924f610b8a1e84270854109893c93db01dc03d807500f2131c7bb886110d605f484d882113ae27b24a1ca3704e724d403d807500f2250c1eb827293af01dc03c91aa9207011c900467d8182030c1588033096d01ce4f0895b126a01ec03a807923ca01cc4a182739426085c166881f10d2131c21b89d680e7256c4f091e50ef201d403c87a704e601cc33e820f0f5646cc700467d80f201ec7ca80751dee1de449a91cf0972240c05280470cf9240e03d807900ee3dec03a8ef7033a19f61b58f2880e709cc4ad89e124161de48f291cf00f601d4812807301820ac4159801d03fa0a3c19c80eb1de23bb41328f22851f01dc03d8075051e0f1476f428f926a12e403b807b01ce029472c819d120501ce4ad877913c247948e7902504e6482c00680ad00f601d47458ef1051e3c04039822f03fa097411a82b1008601441838e2f1e0a3c3c8c6866120e90a3e03b807500f63b7c0e290251de21ccc17d8f0f05621984012820b13a6433c285867c80e701d403d8eed00ee3b7c0e28ef100e63c0412f8f23051e016c7b9873d0a0249427b9c50f060e035a745d025126a12e403b807b0146028400e803f0092011c15882fb120639667b98f711d1624561478f22920701ec03a807903363964745828f122a240c4bc8f23922a085c4814e8b9d1639bc1348f9c9d17097c1318e8a9cb33c8c7c181611cf109ce4ad89e10ef224d48f291cf0f4e12e4053800f000202bc03b807b00ea01e428384b70066007c20f84250bc608d49be8edb1ede3ddc7bc80a1241a48bc0738f7d1eea3964238827300ca1f6442684570c9247c29bec30505614abe333868313a5482e3bc893523ca473c25c86e0a237142c88d51cf8f4e1b7450c91cf235147961eb89431c0324d403d8075146e24f48d488b310d2131c21b8930946f24d403d80750dba28c650c91a91166276e43484c7086e276a4a1ca310dba250a511c5190c55287e21d8938925b0f2c1eb892c93db01d403c89a713ca24b24f4c77900f601d40518e01118e23be1ec83d711dd279e1eb89e5842e0b324f0c9e50d321a5c4f049e5939a1a8c50f49c383c618f24dac17d26b125d63bc91ce92db482c4634935926a1de403a807913ca1b7c36d86d7127a286450983d70f4e25b41658313136a473c3d3807700f601e48f286bb14461d5446a909b077e0f8c4d3496d8f4e3f6249ac07500f225b44ba89350db61b5c518894512fb46a410b83d7236622d249ac97500ea01e44f489350daa085c1eb89e712f30b348f591a892eb1b7436f89e892db1a644ba896d0dbe270a4bac07900ea085c1eb82cd103622ac8d48697146e1b5c4f6496d8d3224c24afc11d255d256e03d807512fa25e436a86db12ea257c4b691a9116621a44ad84c692fb25b434b897c92b710dc4ad425783f6095a827d04f047d4dee3b5867ea6f30df44c253778eda0e2a461c28311854dd607680a28f8b413c3e253738f2a1534309859aa6e3184c90e536f887649829b6c3d907b62d3a722c7f11ca6054c7224e3582ce38d29b1c69926c54c6e34c868f0d46374a80bd31b202d4dae1e382d1203d4da61d783a917c14d9e5ff8d3d02462aa298dc48326354d963ce859707151a969b18d650d4a2c429b1c6a70d462cca585c43b08722c2a9b0cda90876363a9afc6850d321a5c6b6535d9aca499c6af518781ce461a9adc1fd04614d662a385e8a6af071409e53558ede42349a9c64f00694d4620e8fe4a69f0f1c2035025840640929a6c0ef00e110fe01e84870cb210fa8b6c40322da0ff29a5c6d70ca212ac365433d867a1b741a2534981ea0cf49908344a68f4d1c68285ad1a294d1e2d485b31a154d160e38404a68707ec12d53418096027299fce4502b63c5a99ec5af0b6a4cee2dd8da0a67301147fd533787a20d2c7ef510b8cce442a996c05d265a11dc23e8f60a63f07d498f5335804e005c268844891af235c3174ef180ea01ec7785333891e12547e153318bba176c997c5450add398e72f8e6308e23982996c05d00b6393498cc4711ca1221e23d93188f9f221c2fc45218f9e1482995c29d1fa54ca63b687670b494c9e23f848b1d214c9624784971f894c8e0fc88de900f0bd4403530d819e02f426b930d0a6d4c8636e87aea63f097c9794ea58046005c3be877b027138c675284bf1c614c762668536a637125424b8fcaa63311d474a53178ed21d8c2d046818d021d8c33e5315835e) (ReplayFast.packedGroup 6 0x20c25484a5013641fc81681772196440417d90cf01ea03e491684e5022632dc21881710ef20a5c24c916d0dc61ae472c8cb08d731de472c877919a228141e886b9196622bc43d918899a31de466d8f1b197132de2188171052e3c2c65b83cb19ae46ac41d887b19a246262df8560996f0e8c65b4aef810612a404d907f15de40b28bdc2eb05f6433c8df92cca05b069c2f4855522f60bac0fe804d205945ee17d82b7220b007409c4aef999e41fc880809b094a05dc1829251056e07f4175832b15dd434e0fe82b7205a030486950cba0fe026c252808321953c2e3bc8cdf07963c2a865d101060a432c0e181d90349440601280cd056d434e0288539261d432e15b80d703fa0cbc17550ad87a241d6880840e943328644aa4ccf81361294041907f215a41d2658c779199e3c6c65850ad82ee42b4862c305056d42b601281fd06660baa83fc17d20eb3f8c2f44e6f9cde405281cc5130e7540b615b80cd00691f5e1a687d6a02b3f842f44fdb872229ea7dcc3a31a0d3ede68d838d19413ece51b8f9a9f630e8c54e4a37874628da7cdcd1f1f2f0e346534f85953a0e5c5424f83871610127c0c8eb0f6d30a662687b718513dfe45888eb0f693df609d8f1100693dee1cb8bcc9ef33c8c6844f778b4e42b42b04f7593760e8c51a4f738a56176431c4f718ee61ddc61046e98dd249da700cda10746341266bc7791c02335a64acdcb072232527b7c7a723e13ca60ea88d69e470e8c6d54f1f8b7a16fc6b24f1b87a238aa787c3d907a22a72785ce0119bd3c165f583d514e93c0678083d907a22a4a780ca7107aa2f9277fc7751c553bf653b83d517dd23d60ea819091e323d44aa83d511e123d61ec83d111e939be1e284a51cdd3be61c88a829def346c779c39118bd3b8e53c839714d139be7718e6e9de32f845f5869d17e53bae1018303056d3b8e06080bf056e00bc0c14ee19b560e446434edf8b7a16fc2d48d529dbb2fbc6258edb872e2f4276ccab907222a02745cac5155a1a745664e8587462a4a737c083060a49e40e1802301ad33463bc8cd11cb30f2c7004e2b8f4e191c8f84e018f5246ba6b5c9b307462872630c77707b2048c78d4a3787223182518c3a31a31287e2df85a9185528661cb894e94271a5c5f84a058f4e47e24fcc7a50f4e31324facbc3072e301a425c0df109519ae2c6866a93d303fc862443d883210f24f0c0e5247517f627685fc93b7037c86949d781c241fa4e6c1b7231d269e27c917a92fb09ac80a497981e6234a4bac2fd25ed221e241888692db120c992495b836a05d24a2c3af25a9250e3bd8fb2927b1a1c6b5493b85fe49d249cc53f2071234607188d0919f13c446748cd80b2233249ac1c7219524c61859252925b03b488248ef8d8a40b240fc3031fb51afe35f807500f227e449c897913e91afe49c821713e909ce0288448814f1b7436a86db011e029c06189f10145029e36e86d50db6023c25b89f1003e0292047c67d122a0282000c0010daa278450c895b126a01d403d80790db225141eb8217059a276c40f4073809208d2000c9e112b609cc000807500f628c449a4001811e01dc03a807b00023b7c03c8ef70dba01cc06a88ee80e701cc047800100ea01e403d8ef70dba4094778895b13c209cc49a87ad014e0034498892d0d7e144c3988735098a3c3c780886104d6426c45590152352240c1eb893c925b01d403c807b125924c6047800100ea01ec36e895b126a12e449886bf0a26131443389e8926301d4047807900f60004496cef70dba01dc76f80c111df0f1415946bf80ea01ec4778f0b00c201d403c807b1dee01dc76f86bf0e7a070c86748ef80ea01e403d8ef70dba40942288ef100f601d435f91890d02274a35fc6dd00ee01d403d8edf00f23bdc1e286be8003256c4f089350972250c00086e0842712dc2a380af883e15ba000c95b13c201cc4a1808f126a12e4053800f000201d403c80af11de084c49684fd0a12141477c8eff1dea24c477589751c5611f403287d9109a4902498c07500f23be403b8edb1dfa0dac75a81991dc618f4313893b042e2812496c08f00f201d44ad8935097201cc4f08943015e23bc03d84b713e200cc00f841f084a24b411a8ef31dea3bac4988513098a218432c909b127b275c4d3493180ea01e44988ef891df01dc03a902503360354284850505620acc105817d0bd23b647708edd0eca4aba0cdc4b7006610ac50782b4815f256c4f0894311de256c4f082730f4e24d43bc807b00ea066c057851312d902be4ad808f13c201cc4a1821300ea01e477e893509723be449e801f096e141477a80af1c56010c0208eeb06d63ad249ec08f00ea01e477c895b13c201cc4a1821300ee3b6c77e8935097224f428485051dea02bc71589751dd60dac75a8101026525d611782890e7902be053800108fa02bc032493d80ea01e477c895b096e00cc20f8425046a3bcc77a8eeb126311c44e682171261084e03a807904ba084c1178eea815f029c057807500f21f8443a852311a218848098ee2922b007400f88fd8562035425b419b92b627844a1902504e624d425c88fd01aa0c1c25b8425033523f6812893509720ac401984b70a1214140cdc7a700f601e434089d312ea066a147c7c30eca0f142f4419b8c921aea0b0c6670f89023e4ad89e100e623f40b080ed01d2)))) (q (q (ReplayFast.packedGroup 6 0xccc29891b705cd26ee19093ad07c645040f68499137629cc1d493f51a2929ce5f98beb0d0e2fb24ddc3e307e6450424c89bb07464fd41c68c9893770f549f88973872e2f343438bce86434eb40f6832114e625cc0f686b9275a33f477e8777010612645f78d211376340468987a513da05fc68c843b11964f0c43f83331eee4e9a4b9c6b919fa3bf43bb849912e60e8c6eb8de71b2210ec3d293c3065a32ca4b9c77713f230ec6258c1308764f0c196897294e707b435c93ad19fa027c80a849914e62bac54f87af13da1d6c3ae817f1532101434f8687148e2a6c126867e95d71e9c3bb8aeb07a2232c4638869113a0e8c5638ab308764f8a575d3f314f129ce3d381ed0d724eb467e877701062bac53989ed02e205fc778812307b235aa575c7a703da4eb43bb808307aa29cc3d789ed0eb61d740b8817f15d6048c6b5c7ab18c22004042819105ce35ac0e68fb095d71e9c3bb901509324fc49de878111aa3f5c3da86e30dd60eb439c8679065a2baa9dec7a70eee020c24c8c17130231049f6843b039a4f0c7d8c63d09fa0cca539c1ed0d724eb467e8a72864307b435c93ad19fa3ec204fc0c101aa0c8425b82e7003e027a67ec33105ca0b9c024809f181b03b439f4a73a75a07b435c84991f6229cc6e58d13074630c254bc7570abd29ce3bb87a714e634546e38ac31b0a0f549f04a73981a2a5c1d18a72981b1e9c3bb8c0d17d234449fc8cfc981b0f541d18c0ca31305c46304c0d8f4e1ddc61693e118193ec63bb81ed0d724ef477e8fb11bae379c6258d91159a1e94091843b119621fc2e085609f633bf48c48fb114ed46263bb93f717de34646908d0102461e9421d88cb10fe46229fbc3a3276630ea9dec777275a07b435c84990f4e4ef49fa8a79158e2acc54f843b07a24fda9fac7a70eee4fd468d8d0317e64fe621d83d927ef232c4638869113a4f8a9fac7a70eee0f540ea93f10f56048c4228801032e02149f582e6a7e31e9c3bb8c3f182a4f8646588c7087621a444e84c727c249829ded3ad03da1ae49de93f307462a6434f93f1148d4fce53a869f14864fc619682e505ce1cfc11480ed013d4ef69de83a927df2fac9f4c69d17c14ef61d181d507aa16fc3d3877709324fa40ea83d50f4e235c1d68513277a2ba29f6c7a70eee305c620843b0f564f0c42293eb861e103a9f4d2c311ae1b8c9f3c5130e6d4f9643f8560a7c74dbc26393e1841e021417453dfa6de28cc2634c11981e304437592c2a7bb10b432a4f799ef2307a9edcd03071a320262dc39118b52f165f1839717894f662ee89aaa7af05c490e53d587462a42577c4fd15dd494e2aa81810bd12aee2d385ad24a62aea9e9c3dd27a30e4453f53cf886a35829e6c3dd1df14f2e34e8bf8a79313f425b52538a9a494a9e3cc15278b1a745fb53c3919621a426185130e7d20ce419883510fe1eac3a7855e9eeb1ddc9e18eff1ee94f0e61d90cf18714f061d18d00a77f0e8c67f53bd865a1cfa516ca2d0ac14eee29f91dea77334641d18dd6a76f10ec98253b58eee38ac5028c410dc61bac33c8c38a7671a7460153b18f3219e24b9c9731875490e2f99048a02b109428284b69f071e9c3e94f7d987e46ac77f8c4a8d7305f480a41ed8d7227c40f64aed871a3222478c38d150d1dc63c087871ba507b635c89ed02fe1294041877111e22bb40f64d6b802e009417382e9065a08ca576c52b0f5e1d843ad8aed00ba017c0668f8295db0ccc921830d0e7507b635c88f113da0604254808315da009400b81ed1ef92bb635c8083094a27b40bf833324860b9c18684cf0e7925ce34f8aec91e30cc417384cf0e7d1dc625286b9010612641fb83f50f5e0f8c3b8875b0f861b8c92188f112e64b0c6b5896aa5871e9c32392c2a4870ccc92180d6a75f0cc439f53ad878a40529d5c7950edd2cbe3548691165d4ea63cc8682a74f13f431c53a5879e29b29d1c0831faa15ac2b6841f024e00d29d0c6970d3a30129cfc89b24c12f5e1ce8bd6a73b074c46b40af810600d409980aea7370e8468d4f0f83a62a6277ecf0f1df94e6634b86991ae54e4e9c98bdb07922f828e8c44323a14e5e1c88c9ea72b1dcc3ba8c3ea7270f441e58caea7230e5c6374f759db62fba4b9cf7512e54e3e0e18402a71b0e8c686538b87464e261c88c5c9de70e8c779538782e206929c2c3a11a4d4e0e29f88b6a7030ca4175537f8742347a992c54f00690dae2b0855906d6155a97bc78b0f694b566108bc797ca0e5c5e34f7b9ef62faa966d1b317d14abe09c81a6a4eb0ebc5f552538f32166a91dc87f113d482e3c98682a3f30e8c6904d5b8b7e170c6ad51f18ed21d8c2cd51e58eae156a631c39118c5473e07b8538a38f0e5c5e751b3872e2f2a5e9c39717a53e6e1f98f9aa35f0f641e88a9ea35729e41ea8bf2a31f142438f517b90f60da42ad5101a3ae065a869c51b11ad433e3248f6ea19707a4209507f81f20d12622c6e70dd631122bec5590afa11c4315502d8aa21dba78dc1e70c793c2e8e391609cdf03fc1c54e598aa205148fb4cd780a2112a643c38d190d33460ea9048999f0e346474cb781ca4302659c39f07462cda658c52715df142439d46b9810612a42528e6f013641fc81681770d72440404d808322f607f486246b9810612a4252809b20fe40b40bd8ccf0d72434c17546b995de) (ReplayFast.packedGroup 6 0x294453b8a7514d610ec1e9829a968727c4785819a967b04541f183f3013e2cf45a18b5e9467131c519865a96bf048c1ec849916be34045bb88331a312d7e09183d9093233fc63f838d16be20ce044883298ff0e3463f4cff871a3272621c43b011221925a1c09f022a2cf41f183f309322d0c3d383d90eee232c4348c4312d24f6a621cc0318860224263843519de0e346374c4396ba0e345ba4c0398fa0e3467f4b438f4e048c1ec87770f56232c41a887f07222d0c6088ef2967b0f8c8a08b3d167f30ec621868918052cf61f983b5093204847008c1512d230fa090c8f107b62f140908f7a94970e5c5f548f1967a0e5c59f4115a75a27c404f811511e229c452e8ab509322adc3bc83d725861b8c55c869f149647d474248f1813e04544788ba11afa02246d68c1f0932368c3d2877907ae232c43484c7086e3502478c115013e23c2609c049014923c624c88f118421de41ec84990f4e2e8c46588690f5620846d2821725861b8c6c080891593131456482ce91e31dcc3d388f107b21eac465882110d2304c6c783dd18f6022426285131ad636ce1c88c8498f70e4463d4d8f8f4e1dcc1ec88cb10d21eac4108cfb011213142898fb91ad7085c96182cf14871b8c5214cfb874633ea609c3a316e20f741c88b589593144c521c30f0e7904569d689f1202a027c08a8a4318262ac45678a63158a2aee1eb821708762b343d287771196236c43f889b0d0e196c564875315761562609c09f275a27c408a8a430932304c5218a6507ae1e9c24c8ab3172a2b1a609c9f10f4e304c1eb8cb307ba4f445ca8ef899671e9c1eb93d5172a0e8c54c4c1393e20e8c529ca5707ba294a521ca51093227e453b8a7914de29d421d8647172a0f4c535869f14860cdc8fa873f0dc6144c35a91e109852e5621d87771196236c71588691136131c160936e940b0e445af4115813e0454502901509322e5409183d90eee12645dc8d91011220cc6ec87a5119621a49e784c690671ddc10b843b1066131c1b688670ea2231a5ddc4b7174f10ac96e4b9582460f643bb8b4b172a02245d387a5119621a41c884c7087632741ee93b8974f048c6ec843b1eee0f748fc4b959b123de41ee93c09697048c1ec8777172a2ebc5dd843b0f4a232c1c8887f16be15842af85a70b5a14f44d58ba6940b1ddc24c89f918262d2c1ed8089119621a42638435180521ae46388b10865045608a93ad013e2812432c12307b2131c432886b10f620042af91b50a7a05c42f44a05940a32cc3d383d9024635ac3bb87a7118e22c43d58835202a12646cb84331b16085c961836d0dc60d2c39b84fd096e10b46c78c810f3619e2659c3d909322e5c5d889698eee25a25a1c777168528163bb87a707b21eac41a81230722232c43f8499140a304465983dd18fa35ae4f68089231132ce1ec81230eee1e9c3d58835119621fc6088869100212649df808918c213140cb81710a2607342f4921d0c7a14f42ad8c178b5a16fc6d94c11842e0db43ab8ee2940b1ddc1ec8391140a0f745a1cb5d12d22d5a502c3d90eee28141d1896916e928161d18b6e92d310ec14d47c7872e2cf2219c6490dd61ad214dc7a711964b0c43486e327ce130a08ac115013e4db43d387770932232c4348c3f182a2d3c21d821b8112131a0c7c8cb10d2131c21a8bfe82431ddc10d8e2a822b4eb480a809f076a12645028cb30f5e27b40b881150c8e1d743ad81210876086c1ed8b510f020a6c26384c3031e144c21987b520de1ad2219c6e30e7610442228e1485371e044308fd70f6a1a7c37191f515a904863bb8b43182e0f6c60892c30dc619e208ac0790f4e1ddc6208c0f169225a43c083db05320a6c04488d90f56232c3e9880110d2239c0c98195098e13143da81b101c6048408a843309de1f1a659c499202a28143d383b5196635ac10d8e0187b60f5459f421b88761e9c3bb88cb11b64b0c434889b05ee131c9b78089010e07dc925869f043535ae3d38cb3093240543bb80831686305c1ed8c1125861b8c39b86810e7213f407c84b7219210ac0bf85e8996706143bb849917d6303c5a48f0501121eac465880110d213142898cb302e217a421584b70a121cda659d1a5032646f46164a05940a1ebc700875b0eba0f6c9da4a058f4e1ddc65983d51c5628143d588cb181e2d24371882110d2022416584c5061e40e247ec8fd122a023c6b54f9b91364dba529c39114a53dde1ec8bbb1eee022490488309eef2eec7bb8ca89ef32e546c98c7f042e20be3d2834b105d3dde10b834b06d93bf628480d69dc7171c2ad4aeb96960f6c5754e0196922d0c21d91a1116621a4261869f0a261cfc19b8ad49ad705f49574cfd811247ca659cb3f17de2fac1ed8e2a95d71ddc57548fd805e00c447e4aeb969630ec609843b137702244658869098d07b67008c1a813f027c0f683f307c626ec6108a9b95da342a4ddd38b178d07b604f81ed0d724eb467e8f7903da1ae404f93ad19fa3c0480a849913761de454d8db10f5e1d6c3ae8da525861b8c37586791b512a6e1d18a979a0e1a7467449bb984223c69e58c1c86432a5c1b6409f86420fcc1f1809f1dba28dc7cd409f83da4eb435c809f06420fdc54d83e307e626ec4788a9f1fb629aa478c1ed275a1ae404f832107ee2a6c4dd83f31dc60e8c4784a9b81063c2c25b802701ae)) (q (ReplayFast.packedGroup 6 0x26244f9d0bf0c8e085c35a920f1eed25a6376829907c625a24b9cb7b12c30e445a94845871a0e8c5b146ed85321ae41f183f3013e1bb44228a6f14ed21168e486e30d720f8c1f98499108a1ddc4b0897314ae0f5c96149738eee0f44961496195060e3454c484594a229ac1e98a750eee126496146ed8532045404f86ed09320f8c42283f31f6521168e486e307e621141ec877725863bda422c3d90eee4b0c1d18fb68ddb0f8c1f98edd07c638041f9914109321bb42958ef107e6450424c877712e630fc53f92c28ddb29cc3d38e010eee25cc61f8c2f25851afe61f829b8d12311a14cc2990536045404f84990d7e14ac35c8a5d156e29c455a83d710891afe24c829b05321bb435f86b9126f2ae4549839107ba2a0235fc49905360a643768f2309320a6c14c86ed07462ae46d88da51b4249944f886471b3a0a5c35f86ba8ddb307c5388c23183a306c93289f118320a5c8d086bf91623e0214cc29b022a129404f82990a5618f404184990d7e25841ec893713e6085c37689f71c2a3422376c52b09321bb24f9c52b0c7a27cc70a8d06926f14ac31e89371c2a2dc24b0c52b0c7a258470a8be48d7f0f5435f8f231f620e8c6d28845842e1bb63238f0b1eed1afe60f8c1d0c8e3de2188c51311ad0a6624c809f022a0a6c591829906220f6435f8da31b561a746a046bf8ef2129404184990d7e36944fe8d011a151afe1c886bf0d3a33a41ee8c688d7f32141ee8d068623126404f811505362c8c14c84a501062d144b08c1f183a2f947b883db0f5e1d7c96185e90dc605fc1ef9033207e035a14cc8451e460f543bc829906221e94463889d0746369410b90dd24c10c465d18b9d0b922e0214cc4b90e4a3c8c1ea8fb10ef21e9435f88cb118e225444e83a31b4a27ec6d082171c564b0c0ea862d24c20a6437688d70bee121c860831121593ec61d18ba2908b0f5460f8c1d183630847b881d5258621142e48bf8908b1b8c3d288cb112a1eac422862f0a264fac39e4b23984636b46d3877907b24b0c3718db10d3e2c8c8fa938c910b075c46b457d912a221443f87890af93a2e2f988d88afb14fc2f9857c93570d64450c79b071522662a689aa85370a6c08a84a50952027c7458fb10a5618f435c91e11fb629e453283d7042e2b3429580830932191c7bb8899114222ac41086b50dc61cec18782cf010a1394225801720722a7a8f0c3a114f146f606881e6a36b1ddc944495f8eee257c4654fb19d160a6c08a809f1f6246d435c8acca36b1ae47ed84a514f229941eb87770106126447f8a9f1a031ebc3af92c30bd21b8c6804fdb8d722b1a7d8ce8b05361ddc04f8fb1159a49946df8bb91bce312c6e587890be60f5c46c4fb19d160a6c04f84991f623f6c93289f1052e468445888eb23120f4477f5189986a30ac3db8c529fb729e4532821707a21e9c3bb88c7113a498421c8aae9f631ddc56392651b72371c61f8ddd0f1217cc1e888d89d170a6c7d886b91d153ec68c48fb10536027c35c91b51fb60f5c5294fdb893246f47ed877725861b8c34e869f23ea29228dec69d07ba2a3a8dbc33901ad46d635c93cd153146261d18fb185363ec281cc1dd20653ec635c8fb11f731a745364fb18d7229d27bcc1cd0e6e1cfc371830f0d6a22d4422840e9eef191c930843109ca1cdc39f80850dc60c3c35a91eb059d3c2e44c88ab0d6a29fe3718736905f024c957429b822a027c14d8a7f02460f643bb83a91e16375c5dc82171bce20bc6534f0b87420f7468f4f05a3ca0db270ad2cf1c29257e43f895e9c2b07746b5c3df01ad29fe3d3809f022a0a6c09183d90eee126453f8d6b1e0a4b0c46d86e3206a226c43d8e15042e49841b68439069631da70ac1231c293c166b58ef9871e3282771c52b0c7935ae3d383d90eee12646b588db11360f747718b7b042e498421c8cf69dc71e9c1ec87770f56200446d887b113640d496186e30246385410b926106da10e43ab87370ab614ac6ae88f527ae3b7a70acb8d087215842de87370a562eaa6b5cd6b07ba346a6b5c3d902461e9c3bb84a50106236c3d5887b100228746b5852b0e7e24ec31e4d6b9b8e489c47a93d71b7131fe819841294ff027c08a83a905370a6c4b5cc3b2766312a14dc9f909320a6c53f896b0eee1294041849918fe4db471592c3052e1b8c5f989ed12f634060bf90330e7131fe63f83db19ff1a745a04c7f8eee126496186e30d3a2f845e1839b23ea2b9262ec52b0c7125ae24c8a7f0eee12940418c4112d62d245e68beb07b61e2c3d7875f0bd205fc3e9903311ce1ce437187b494ff31741ea877725861b8c53f8b43185f1b8c9f38c2e94ff1b8c53f8b43236531765e68397187d2d7e19c832501ad0a6e4fc829b16be31741ee8bf298bb0f749f44b5f87ba2faa14dc49905362d7c1ea877725861b8c39b85130a5630be1ea8777180e30d40ea85bd11ad2d7e1ea877725861b8c53f8b3d168714ac39b4b3d8d3a2ff2542cc370dd630ba53fc3d50eee16fc0ea93e711ad0a6e1d78c3e822b045414d8a7f07c60fcc5428a9198ba0e446854a8587e60e8c5764a7f822a0f8c14d896987e64b5214dc09f022a2d0c1f183f3167a0a6c4b48a6f950a0e3454e496989320fcc1f18b43152229bc1e88ac712d20e3453f4a91874629be54c8a5715220f5c4b4429b8eee2d0c1f1849914de) (q (ReplayFast.packedGroup 6 0x2fcc0b880af182a30d404488cb0ffe4692518c7990edd28960f380f50e7d27de1d489f694231a749b4444f8ad6481c20f844e93f7232c04487ff10d226224fccfb914e927de1d793ee93e70e745e040af93e612dc0198027003e02ba4f9c0c309fa3c6a4d8c0891313131c0ca89758862044c2b74973981e02245a449698dba417400049618f4e1de41e888cb0ffe045c47a494b8f364d524a0c54700a201342b74937866e0a3248ac6dd235923c635a906f2625227e19682ea886710cc837811490d70d2c5124865872e2fba422ca11113d20ce10b8b96902f380452883d314d51f361e883d907ae295a377c3a91bad1bb61c88ca28c4b10ec21c8d308a87195c7ef4541887646d214fca3118750a662de84390ab10a3e1d78bf48433107c66b41158dd61e1c3d940a787222d6a04fc3d31195021e04481968003126404f86dd0db6000404383f302760f8c08a80a71db229c208acee1183d029e96a8a9b1b1e2d641cb8b70810f000404f86db0dba126408a8087014e36b46be87a5156e2e840448da3042e0f5c3bc88c71196207443387ff059a0b3c2628297061e144c4f681710326073431e8d9f234a104c68440a7810e027c36e86db022a00040538ab91d0a102449b4215903a219c45882cf098a1ad418785130dc61cf2090c57b1d85029e053808707b21e9c3bc809f000212646d28121042e086436d8d8082431b745d140a7810e000404f83d90f4e1de436d86dd0932029c0908217042a086604488c72586207443386e31591085667d83dd18f5048636e86db014e1a745c040a789322e7c6c783dd1b65021e04f86dd0db604540008b4513f2302c53883db011230743ba86db181612644638867098e10dc5fc400981e225d2000c09f0db61b7424c800922820fcc1f1813b00022cfc0438f851599021e51b8d911bae310c5dc4001813e1b7436d800902760f8c0008087014e0f5c36d849902422b1c0cd8ab282430f5c36d849902424f540cdc7a7172904ee4f8819b0a120a3a090c3f31de5029e8a087770dba12640538a65176a2dec4f883d1052e433a053c3f30dba0e8c4b0408787c61b6c1f991410dba126404387a7014e305461f86ed17e5029e3d380a7178a2e541e982c914d6468414b89f0814f29d45f589f107a60a5c7ba408791e22d3a000c1850f4e027c00483f322821ddc36d80a700021b7424c808702460f6446588db10fe40d4090813b1b0e3dbc14b89ed02e20f8c6308c03058230441b6818f86963202090c3f307c621144b940878f4e0fcc36d86dd010e0f6c0908b95182a0f8c5e2412187e60ed41f18121187d021e36e8b4f0dba0fcc1f188f08013027c36d90150dba126408a8009010e2b3c5628a7714c62aec55840878db61b743bb8087031e048c1ec8215042e08646c987a51196236c43f903506da1d5c2ad87a31b2108661ec8123106508565a58bb8831f27e457540878eee36246ec8c3b175e02243d2812307b2318446388cb02e2219c3ff887f243a13140cb8db70a260734913863d1b89002624c87a7031e00241eb8087172a027c36e86db022a08540c78009158e12649e68cb2842b021c0c78009013e1b7436d8115014e000409d4211914e215209dc08902460f5c3d3877724a6126446388cb18c2207443387ff02e213140cb85e913da06b4071842b052e409448a84b7219e0b2c166813b09ce4c7c7594087831e027c36e86db022a021c36d8ab30db64f4c9ea4087831e002404f86db0932021c108821702460f5c3d387771c56232c46d82970ffe21fc81a89ed18220db40b887570e9606442ad81cd0b4e18ec46c86251b0908466c5839118fa0f749df40878db6363409183d70f4e1ddc6cb88cb11b621fc81a8c108013063c04f86dd0db604542a085430012299c04f86dd010e2992045d3e5113d021e04f86dd09320ed404383d114a5021e21d87a70eee4b0c4638e2b0dde2274433936f098e130c10c924b01b6022a004c5410a8610ec04f86dd0db604540c782990cba000439283b50932048c1ec8865010e1f3421d87a70eee4b0c4638e2b11960844377889d10ce21fc004829f26de130c2b08817042a22948b847cd8a86126404f85410876063c432808707b2048c36e8001076a252c108c43b0f4e1ddc96188c71c56232c17b889d10fe08422a1c541013e1b7436d8115031e296c1ec81230f4e1ddc24c8e2b11960a5c3ff89ed02e206442a183dd16ae0e445cb454383a22dba2a0c09f0dba063c2a083dd16ba0e445d8454197620e8c5ba429980021b7424c829910d61504530868914b1150621d86dd076a126409183d910ca021c4b4843b0f4e1ddc96188c71c56232c37786eb113a21fc4a08211a6de157c108924b0a82150c3e649698dba2edc3448b8e90d71ddc36d86dd17262e6452d86eb07b24b0a14cc7a70eee1b745d98a5f175a0f64435418f8f4e027c36e86db022a126414c818f12d210ec5ca82c923420b0c15f93de859310ec45788b3113621a49b782c9098d25a636d93c6831f303c53a83db01121ddc0c746ed87a62e5214cc09f0dba2d3c04f86dd19fe2d2208ac8fd13e1027e08a829907ee25a435c83e30dda3c048e4870d0dc6129404f8083093226246838d0916e226c44f94989822a0a644b486ed07e6027c64383f70d720f8c78091c90e1a1b8c1f984a5071a020c24c8b59190a) (ReplayFast.packedGroup 6 0x85c5304ee18c8e3f7a76fcf7f1dbb191c35b4ed987a20f5c5ba4ec7a4fe205a47ec17d11fa17aa742c17d141e17b40e58bac977305f480f900b1771369e6d38d9b1c2b1e247454e0189522ac25a8cb51243e2d1a6f3c4d503493186463864725452a461b2877902fa31845dc85ed141e0d8426a85f11b1e069c0e68113152241241e883d7208a2dca548c3a1152133ee0be8cfa9bb337545c98817078e0074012802f060a08241fb80d70a8e20ba6eac617094a17aa6e2cbb906c2363c0e6876d0bda283c26a85f1034e044c96a8777209241145ad4bb99772205a6dbc06121f936ce7cd88da9b5b0f441e98b409b4714fc6754b9d88762e726cfc7911fbd3666213846e9b2700740178cb29b1f068c0d280470271363618592e29b13030c30f4cff82fa33fa6c3cbbf243e2ea204fc7a7013d36162e58d449afb034c29a4d0982160532683c54f27551f5618983d30fa934162a7876e999f21ec6674d018f020f4c46c4ccf999e156a67fc35319f7407c8054ccf82260dca659c139181531860be8c609947229c3564c878ab6297c8244c7ba4320f1a5dcc01d005e2ee2630c76d0aaa205c00e8bb8989b0f4c5f94c438dce1e2c3d94c2f8b52333a612c7a50f4e379a60fc507096d306e2a68a6a981f17c44814bd397a62fc2605c1a3034e03a40504c038c2649925f6c98917e60f4c5a74be78b8217146ae4bc1a1ee3fc25d9cbb31a092ee609c8ace976f301c61a85bd18412ece2e48ce8975f4da460383a119ed2eb6283861e974301f404180bb01924a4a5cec53f23692e66012820d0556035a5c7cb8f1dbe173499e8d9c971f2e745cc8b8e973b4cec6cc4b998b5a170c6a44b9588ce1a025c9c07f0056205a5c7cd5d0b5636d25bec05b00be0a4a5adcb4707a62f9a575caeb186a16d46154b5997aa0e545f94b578cfe19e4125871e96970d4c59fc12f06e52c8e5fa83d316a125461ce895095d717342dd8c24959f2a04564c1bd03452b162ed856a957702ec06281ef25592ade0bc8816956b16ec2e78d4895630d7c1b08034953701fc03e81a695270e841d4838f18c92a060d181a701d207ba53fc38f133929de1e883d716f922162e5888494eb1bac93b4a73898647ec3154a718be61e248364a6f8a0614e2535c67f0cf6299e28684668e8f1b9c35a87470f69023e0d381a3011e12948cb4a638106141480a882f01ad29863bc88db118e40d440e836d059a021495a4a5f822629760e681a294a717cc82c4a5194a21a5c3518d6094a3375434e8d708ffb1e043c28ca8832b05242d2408d80021dec99085470bd205c44da808d12d606541d48acc832b06541d48bb8832b11fc377821707b21ff4044811703291ff61d48d90832b1de40ca87518ffa200481a87ab0ea20db2512c3a3189927ee1eb88b3842e22ca4fcc1411d8d26c61eb8a6493130f441eb8b7a92eb1e6c327876e92e703ac04e49698f32176a4b0c3a924e922d640b87670cf121a68e38bec833b06742b74817a6fa0f1a23fc77b089f1b6c3d7418f8922122c23f8fc2811b1e9c000877b0932151c4da85e902e21ebc36e86db089e02349ca8a79182a2d3c9b689fa811b113c0008547011a1dec3d786dd136a1e9c3bc818f14ca2b1c1eb82170c8e236c434834b07ba2a1a0c7c44f000202340c7877b0f5e1b741ee838f16c508563448bb4831f0004046844f0ef61ebc36d881707b21de424c8217042a191c3bc85470f4e236c43483dd031d22ce46d8869a06a226c1b689750cb5205e1ee8ef88fc722d4459880110d21f8a3e6c38f1901113e00089b50f9a27e43e680010a8e17a43bd87af0db61b740b887a70932113c67f849900021e9c2a385e902e21dec3d786dd0db6113c3b983db118e1eac4338801278a1f8e1ed89b0889f1dcc5a48973181e0f6c22747cd811a00043e689b5279a0f7434e839114f91f36046800107b21dcc3bd87af0db61b742a385e902e21e9c24c88c70f56219c400839107ba1f343f182150d3a2d523f1c69d18cd1f365ae89b118f908561ec87a7118e191c04482170429113e46387ab10ce20044c4411f8a8e113a057c0892349023600089b512d2151c92985e902fe27dc40b87cd0ef21e9c52880af144a02345618a9f14ca2abc10b88db113649842458487110902364da85470bd205fc51287cd0ef21e9c0468d1516f633dc10b88db1136498424584872739023624c89b50a8e17a40bf8a2509721f343bc81710f4e0ed40468bab042e236c08f889b14a615aa08fcd5d0ef2126496186e30d121a841c68dc9165a326412686812006163c4d5408d8ef21e9c46d88cb25863bfc44d87ff05ee469447a8113023e15b42b785a708623ca493080db042e492c3f1808c815f294400089b512d2151c92985e902fe27dc40b87cd0ef21e9c0578ab314ca085c46d889b24c210dc55740af8002151c4da92530bd205fc528864712d227dc40b8499015e340c5bd8089042e28cc21b8cf6815f00042a389b524a617a40bf80af14a2191c4b489f7102e12644b08bab1b0a085c0448a33086e35724b0c5470bd205c44b04a5b871a2d8a528c001136a25a42a392530bd205fc4fb939b102f05c43d38499272a2d3c40b8a5114b6289636d852b144a18f252dca79187e2fcc9ca87a7186a236c4658f7d03aa226c3ff81910326044c160856f14a710c49304a5194f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2dd451284d512921ec467d8ab702fa3a1440b83c70a7a1d943b483ef07e200740129025000223a42d985bf173523a61d18b7116e617cc3db88c922f623a2000c3d702fa1e043d287750fa6236447385f10be61ed42f586870d2e1b8c0008a630d0636ea512ca7516ea1ec44a48cfb02fa28945a38b450b66488c52f8b50944b05f41e38297144a2d6e3d887a50eea1f4c46388c911ce22c42f88c29258e4682512c3d316b63c6c5f244d596ee1ec447e8a7509a923f60be8a2524c913565bb87b119f605f474283c718f61d7c0e581bd0bd623f40d284d50f5d2dde0f68b75136a05f46018a2496eb29d40f64b2395262d6253bc5f12091296e52d8b7a9293252453b8a5d972605f480f8817078e409452e494983361dec591894902fa066c3d88c7b039626d24a4cb7519f62a4c0cd8c5302fa4dc44a44b7583361dec591ca770a8a1e74576c17d1d8d29de0cd8a7582fa2522512c61518f525263bd8547136a3a143df8ec6926f088c115803490c7407c0cc837283db066c04f81ed19fe0f7434e8c09072231e23d9d025126d07b60cd809f02fa407c0f68d21201628920f6c19b013e07b42df817d078e0a5c3b987a719f61ecc46d8e2b10f612642f689030a7a17c464347b394ee2c8a0f6c17d203e343480583a31845066e04f8c25033637745d88da50eee07b43b687610ed60d4c1af8359187e0f5c3e988e719421e2c6eb817d141e17b42f8811518861ecc6e98ddb0dc60b262279015116907b60cd809f184a37746e381ed1a3636943bb8bb1144205f467f83dd078e407c40b8c3f1942409452e83d70f163a2c6dc41ed9b4a1ddc6eb8bb107a61f4c4738a751ba62adc50e817d078e205c00e80330f6e36e4932854d0f32072c30885ed1d8e494425b877d105d066e0cd8bab19fe30d410b83d71b96027c0f68775184a231c44e8aec833707b404f8b7503360b243b6835916c62efc0be8e85141e17b42f881cb0c2212644a4894707be22f406b88e72056077c4318b97034a10ec04284c6859325240be83c7203e205c81282c914bb05f41e3820b00660f84932854d0c2217b45cc902b096d0b265df8d871752044c52e922483372dd40f68cff013e0b241a4876d0eea30940cd83d7042e0afe3d58835023a0db20cdcc4b0c8e05f47428a0f0bda072c30884990696305421d82bf03350d2e4bd897f205635aa164cb7519fe027c3ba8c2502fa0f741e3829716ee0b246258ca7042e0d2a164c17d078e0a5c3ba864705920f5c3e98ef11c56239c3a58499181e4012164c17d078e409440b901f1726364c0be83dd17aa0f1c105829707c240ac5cc84a50bda240c3af85f1089e0b246274b7798a632b41eb8f7e96eb33fc5dc8b6f82fa027c3b6835906c23a145078615080a03047c04b5393123132576d26108723572548c6db09c9298621d808b26dd28de2a7924883db027c5d181ed19fe308451b83dd191128de6d88c25042e1dd41a549ed91d21eda1a5c17d0f160d2c1eb8a6111b20a5c2f889ec85931b9c621906f0d6d07b66858cff0742308204fc1ed0592027c1f183af1a210b261f1809f03da0b241f98b75072e2d72164c09f03da0b2451b8a9107e60e5c1d18bcc95232fac1c883f318bd28de51b8d19072e0fcc64e4a378b7e28dc3b987a707a6236c1a98ff10a7a333a51bc3f3073a317a164c39d07e6321204fc1ed1b4a0f8c04f8c3f07e63eda04fc3e31762375c6e387771a36027c43f835302fa300c80f8db906ea044c91341ed980607b2161c70522821ce486d8736857f0b2435d82bf0585220e1ca8cf690d7039439582f3212d1f1e64483951a1507b61f18cff0f8e07b4435888307460fcc67f87c703da21ac8d988839b9636d461a888307e63262441c53f0c8e1e9c3ba8791266d21ae68a8be907e628da3e3ccff110621ac54883a307e616fc76d83f30f4e1f1c1f983d3072e2f2434b853f17a646d4576843b17892a46435888319fe0fcc5a98f9719fe220c4358b5307e630bc67f888310d62d4c4c483f30eea1e9c32388db11362a4410b8ba91eee2d8a548c7a707e621ac4418cff26de0e345488c8096a70fcc3ba8b4f17aa30ac50f8c4b07a61e4429f87a70c8e46d47ef843b069240e460a4a3787221a7462c486b87e6220c5e385bf19fe1dd46318aed27d228dc5b98b7716a62dbc3c1853f0f4e191c4354a37842e0f5c62d8a370eea1e9c6d94c6387e6284c34b8c62978f220c67f87751a1e347c5bd8bf3268e14fc3d3864707ae46d446d843b1efa340c632835920712bb622787612071220e67f888315da0fcc5e34a9182fa40e43b685ed141e18641b0835f07e63e046c78acf012603dc96c84e5152237125e3c3a3178d40e60be8dd517262adc80f83c7102e40941fb801d041620bc5cc4aed98420fcc57648839a162f941f993888aff220c2bf4ff182fa0d4c3be8ec71fb71efc5074fb9893246827d9c43b087234ca7cdc43b1f353ec62ac923b24c137660be85471bb217b48e88e009f3710e469542c3858628ca55bc02f156d3e1604c81a89f0307bc6c74f7f842e0d2c5304f7d86963de63c888b69eef0d2c3c893829eeb17c446c4f71a4424012791d239029a00bc1b0881695cf2b840a08ae68b5316a49db4f1ba44a297c90f4a738a2a10dc5394f0b86e601348704f018a32235a207c313081d3bde3738edc9de3) (ReplayFast.packedGroup 6 0x1ff60be8d8e8f430d4c1b0876d000205f450785ed0c0212dc00f8cb28ddb1bb400046ef803204e454d46ed8c06283a2aed28d25ed14b637087ae859317fc93242ab8556297460182c885972adc40b9105034d0aae15582ca85a700040f18817078e069400e82d30825134e0be8d93102d0b2e0be901f102e0dc46c942ab811e0e9c1658d1f02fa205c1e382ab03360fc41ca8ca685970b2c219c6db000205f42698025102d0b2e21982cb000205f41e38297060a066c30281db07e2283c48181a30a7a126408991a1115e22c443d88eb0aba10e426a87b50dce35da26ac7890f16323a165cba31a1636bc1e982ca88672efc6e18db10a7e10cc36d91e918a6085c6bd84391f61134e0be86b9078e40bc300860524a110ce5df8d2707a637a4165c313000205f41e38297060a066c30281db1206069424c8085234247ac16543a787be0f840cd429f8dce4a7a0cdcb93000205f440b902f004a035c2528601120504ee21c8d34814f47143e1409f8a5a149406b408f80022e4c0be8603102e0fdc48183f5004a04ec8178dd501ad0006000808f1b8e33fc6168391074632441ee8d10811f0004047809f0dde30ea04fcb4b0002023c04f80a7193a0d6451240a78002023c6eb8cff014d027e04f8359011e00046eb8cfb07ba0a7a04fc08f0002327404f8dd71d0a1db467d80a7872230ea047c001011e029c1ac83530695023e04783dd0336029c000834a83372cfc0cd434b873a0ea45e6419b811e297400080a7074e027c047817d1d0a0f7429e8cff03360d2c21983d7173e2e948bd89ec886723241c885f319190d2e60e8f1b184d066e3768c40811f029c000834b14ea023c0cd82c982fa153447e882f102e0f1c3ce877d0411023e53a817d102e009416483f107de066c742853d078e000405383a70ee61e9c67d84331db2232c6d3887f0ab6044c0d1808f039a29dc48144338ee631045a48beb184e17cc68042c98002029c67d82c8874f305c2d98d9a8337066c00080a706970d641a982c99de63dea0cdc3f315260fcc05380011ef62cfc04f40a78002029c61f894906b2000477c40a786a61352000c00106a60d641a580a7192a30c2053c19b014e0d2c000835906a6297c966419b8752029e1a5800106a630d43b680a717560d2457540a783360d2c000835906920b2405386470f4e1dd410b83d70722232c46388d511b6320c3d0887f113a1f2481a855718210b260cd834b00020d4c1ac8bcb0f0a027c61b864706be1dac3b0876d02fa283c2f685f109321a5c7678c330dc60b24542434b874e0ea41d3834b00020d641c78ca6874f00041a9834b09a6312c219876d1d0a0e9c52d44d3869600041a9835918962f441f18864886700041a5819b013e10cc3b68a0f0be20d6450287fd0eea0f5c1c888d9195110ce00083530696066c1ac8bd1072e2fbc1a983a6869721a41a58001111e0ea43b692650c2205f42f684d3093217c49488c030c8e0d641a98bd711e210cc371839d06b20d4c4a78a73179d223e000886924ca184430a85f12522300c4aa834b131217340be835306c2363c0e681df143218b44478fd707be41544a680d694331e9c3ba83d7209126261a585cd02fa000443492650be2300c1a5835906a60d846c7905b111e3f5c82a8bd692ab0d2c000835915260d641a981ec90d300043b6898900020d6454980010eda21a474248b5875e2552434c00106a62dbc3b6817d141e17b44b1834b06b20d7c3b587670ec228646ec90150f8222d4343886894e70d841af876b0ece04b401a84630cf122ce34c8c0686972b3c459819b00020d4c1b0835f06921db44da817d0bda17c430a861109a604b41a584990be2258c5758947274600d42d384a9171a29cc5cb4aeb8c8e1e9c4fdc77513f50d2e24c897b27460d2c2d38c1514e6301a567c00106b22a4c5674ae78e5a425a567c00106b20d4c5ac4a5b95760d641b0835f0eda26d40be85ed180618545678405025a0334060803503de12a405081a4916700043b688b313130f8c74248b395ce00041ac8a5b15ce26240cd86470f4e00041a4876d0eea22ca269c56f034e134c1094ae783361e9c00083530eea2d3c5f98b53136a17c4575904a80032cf45738af7000127ce3b4854914d500064f98001074234525a2c7990ede2b56326935294eb26d453a861315a92cf60cd8af7875227ca576c64f048e19fa573ca5d14e92b5e4ba803495ab1dec2a3817d14ea3b1c3ce88fc94bf0e741ee8bca905f20bc47e49f394be000459e89f294bf27cc0008a5f07ba0dc41b9901f03321a7c34b8a6323b60e7464b4a63873a2bda52fc9f300021a741d78cec943f11042b749f38002135461a48e980a211243d9c0330461135659f819a874f0e741ee8bd0858b1a7457241ed875e27ca000c4d514ba29d426a894903da33ec55b817d203e205c1e3801d004a0b1400083dd07220e9c56b86970f662d82000d02507c20f7c04f8e850ed21d9400042c582fa0f741f08151013e3a143af9025052e23a434f82c515aa1a5c3d98b4c91d316cc50f8c18858b2d6c34f88e9058a196400e81391b1e175c6c981a70822422c7de48e99b1e175c2088f4f051a2b9a26ac4d511d21e7452f877b0a8a2bb252fc8e909aa289667d882f956e05f42a69265102e17b430a861107de00740128033096e20bc92f48e994ea)) (q (ReplayFast.packedGroup 6 0x3b6e3cd92f89db3413411948f587aa23d2767d1af2355278617989e098631b546184ec7813645fa51cc6d7147130ce3d28c329d171de49ca4e85806649a210fc277043d38ae02190469c031dd43e94de98f521ddc1e48a2c863f0cbc18f80d69bcf013c8b24de18232477a6ecc04f204204d26eac6810cf619342334dc5844e0dc26e1c0f9082536ee1ab83729b6703dc8514da783ca3612207c3d3081d367e3d483cf0fa51c2e38591c09b27089c8054d8fa21e17aa6c3c30124e136161f683eb01ad35f6301863c9ad707543164d258182030c38f4d218d9a207c3414d0d80fa020c2714d0580fe020c2f64b9f92da2e7c74b4cfb828a1684670cba90b3d33364da8b589967119438393b099531d943b38110992f01fc04080c5018e4522073c79b049a29aa050c0e701412c8e0f191da944b28945914c958ce61dba646c1e30351321e0e584029907179c2f69185038a035a631c79b0cfd316e0ef841298a306a40d2810124a92e4e9488b93006931360de81a0989702f4067853495c7153c21749e58f3a34124a2c9e5128a2b8a624c3b115e70e745794c29835206940928c28988b0d449244c3b8e061b3261bc5ff243930ce3d487a719c130c637e86cc8f6f1edc6154c2f8f3240b2614c07f0069307660e8fb4984f01fc04083c698473bb47ce82bd1f2930767de82bd1e1124ce482806312652f4e0418bd29837306c7d78f0305823e7a60dcc1b05760b1c77d4c1b9dde0af47cc4c19a1ce17ac280861e982f1d9460d4c118d0207b4801488f82f6223a607c54d1f412e560f68b94981343a42f54bf585f60aba5f8c0bf1af907060e0814a97df0e7462c4beb83fa0ad25f4c399074a2f525f3d33f02ca054c7294be58382041c0a44bd3883e00d22e4c5c9197e170c66645c98b7e17225e8c0d5055d2f3e1e5912097930cc486282e4978f01740e3810b264a05425e2c56f0eda0dca5dcc38b038e052a5dac52b24192b8e1d483b115c52eb65d685ec97670c343914ba98a1611a25d2c3511f412e7e23a8e9e9737458c8af873c972715540bd8b931733307c2f64b938bce17a425b817b20112de60bb85e8967f1cfc59f873896ef1e6c4da876e96eb107459e4ab58b9a2ad22e4c5c919792dce1c58b7182161dba5b7c0c1017e100a5b0cbdf053a312a5adcb4116da0e8c5c64b598f3a40b25a9c6d10e060aba5a8c12500692cf61aa8357006926d61ad8b3c819b03344da4b4d81a611a25a3c0c101861c8a59fc5030a692cf61ae803495ef140429a4aeb8e461cf2567c30b04a92ade2e385cd1a752a4e5f38d851b412a163ce855106ba1dba53bcfd5006a049c2b648f181361382147ca77051e23c253bcd2707522fd2147c3a3051d29d653a8cf71a1616f468a4a759766170c2df8cec94e71e7c3b749e593ca25141d28b0894bf297c1ca83ab15f5297e6328399161129760a391f694b70a0413e826f1ce527b608181050edd13563c084d48ffb14543fe49b58196100a4c4c0910349223e2aa85e890c7182c0a385a48ffb10d42de8fc688670f7c8a3435f90c60dc21a3ca0f12060b162a984b6811f023c2e285af1aa507b63cc867a811f36742dc8d4480e7023c3bd843303da1ebc03983470dc20ea400081e323b61a7c16243478002023c0f681e30ef61ebc2a387fc80e707b41ee81ed011e1dec3d78073068e1b8400081e306bd0e9e7b08e4d08fa3d721afd1db071e0e9457d434787ba29fc1d34073811e1dec0f687af0866223c370834700e60d644c443478002078c3208735082501ce0f68001011e1dec3d78433111e1b8495881e30ba23c8c5a7897b18562f546038c15028210dc2a3817d136a0d1c4c48601143228fc0d281cb0ad20d7c819867d00e63d347ac82bb1ea5223e4bd83a7911e0e9a47ec5a122b2166a447c76d23a205f447e41ed93da223c21983a906b207b24f6c08f13da2622512c3a903d9253634b8b8a911f10cc4a6888e943305f42f6488f811e1dec447844f1311223e447808f14271b8482e49898002151c0be8988940b4dfc625488f811e223c1ac89ed800205f44da8817078e40bc0e58601004a49420edc1db033231ea4c4c817006626224f2c94517e526264da92170bd90d1e0be834692ab030405f8404929b0d645914949976a085c62348fd8eda258c70085ec91e34e14629488f88662c8a434c41d08d52196294853124bd1e864598c4e8ddb191c35a44d38526238414644339696023a169c6891bc10aae34e869f0d2e2c52047c001011e0aac3b687610f5e1e84000808f05561d843d7876d03c61ff437042ab811e05f41d382d2811f023c376808f06b20d4c155843307461a5c5e94433811e0d4c15588651425023e0478cfb0866134a165d14105960fd48d142cba2821c14306873d07ea46da047ccfb055605f40478817078e0b2c1058297204a021434b8869111e0e8c62487811dbe2f4c3718c45115f1e6c33d488f87463142434c77517e234945bc83d713ca1e947ec42c9926e0dc2155c2ab0dda0b2209dc43b02751e860be85ed26164ac40f18a0f0c0a180463f46ed8ec2113c3d0455d8c124502164c2ab00020b24376855c8ffb05f46f385ec8ddb00040f1835306c21ff22aec35906a60d243b686ed0aba21961ac8a928abb30943ba8c211896313c6158bd518a6191c373853f0f121572417c6471b3d) (q (ReplayFast.packedGroup 6 0x3c840e989008043258c010807d005a00a400c802b18512706505896313fe17040628021017601f40168029003200ac4e081ef03ae3c84614c135185204e2790c07d00fe068478e81191201260e4b1808300fe175c2c185870bdd249e4c192b7124d302606480c5010601fc604474781760064034808300fa137c7908747219a206299ec39f019200b403f8c3708cd4b0e3ba92c2a6673d844c18446a5cf020c04092e6a54f1d9c3b58678a40709341495093a1363f4a7c9c07d01024a9a720c483266538f6138827f04f23e4a71dc07d00320204015823305c5238e3318ea29033020c03e80811c72390471d8e2511c638f21cfc819073d3db606380c5088e0ff2795c76726f5206605d88189e4301f492e8746945f3ac432c8eb88e8f020c03e84df01023c847958ebf0e8e3cca1cfc39f145d261e06480c7010602044c34a3d9ce21acc73f439f873e031c0628083010201fc2f687650ed21db433f934f049a480c51049279442249c34d8a3c81b7016406d90929237424422b439f818e03141cf897f1ec23db448d83fc9edb28841f48f6d0e0a1a041269203924e1a844f14f6d86a2031c05d8a3d0d36249c1268dc506860a4a1cfca211eda267c99e868107d209344e0839f124d3db61bc838d123627027b0c08100fe480a48dca2107c6111c95b8f6c921b246c7b0829d121947263c9864b2391190e321899ea67b1c147b6cf6d147928be5178a210d12278a99dc02d0032258c22653378a9a17ba989c1571cc14c2e019803106c54c06126832d05194bde0188553038b17b40e285e6894b129430085e6a5bb089c17252d987b61f4a95ad2b518414b561ce8c74a59b4adc22352c78ef6176295ac43b18294abe0f1863aa54734ec0918aa698771d743d68c3aa5271dec3be8d45180e4a360918aaea5130e8c5fd470b8e16201293fc61b22c149de6d28f1f1b8d49d655c811d14f149c66d786851b5149a60a4802f04b5492e3868738a4771d6c3af805d00c21682124c32504920a4a912c11d188d488e08e8c06a4431c246d9506981ca41a290cc32b05d5485e34191fb06fe1dba907c30920c2094c1028370a413161c80151fb86124b8a8fcc3fb029547ce4f68034a3d71dec1c581c716e6250c0a551e58bda4d5c2f351e184120ac281dc451207547263878678a233007488c50d7808e0292666cccd0069361e2878d86867f1e4c387867a8143037413f872d21ad00fe01f80a085ab0b5419f51c7a56617448e2c04f0ad540ee982853f207547061a783baa36f143c7294c318c9630c2267c4cf008e48328d9c101020a17a28d7c6fd231546b66de85af1b512e46331906e95db1e645768fbd006923ae184825282c313e40b048e3897e0af45c84747858212fc5c84743860e0ada3a0c7a70e8222c435a87470e86238a3a0c8eb118e1d043da51ab89fe11b28d2c24d051945ee31c80f70c75459e3bb87d2a24f1c7c8938720a2cb1a846ed4e53861a1c7a0b6c15702d205b47295163805e409a8acc209055d45261049026a28f1ebc26b873501f214da890c0bf01a614da88ac4990bcd44160c190dd803643720e2c1c5030543f60e4814ea1d3058c0e687f1260141a6179906913c1360e6c18141190143760188448a1b300cc01883632119435e17783188607080c1818252a19f03c417e834495032a040dd81a28383041c0e0501980824062860c041027142fe07781eea15b1414212846ea13f08bc870908b86a201341b9508581f20a1c03450798cc24bac40888a90d55087e331821f08ad41be8cd845720db003c00988de952b075c0e98a94a0b7107c60f504ba14e0a2a81cc4ad0bd940b630185e8a04303fc0a64259861609627f8c601274e179a7edc7050cf13f66274851e972f014411a4b9197222e5a7dec64d08c619fa5c8cb910d3a2dfa7dbc12f20993ec6107915c885b1da42f485ed085a307a7d7c7950c261f0a7d0c76d0ece167a7cfc12f240d31163be8c449f3b09343cd8c630cf614341f2871e9f33192c33d470195de1c043654f978a5e427a7cac4b50bcd3e467e8828c9f0301445e94f7f8c26460a630c77518c13df60dc807f01ee42127bdc1b903053dde07290d69ed706f483c47e980a61fa27b0c08100fa0b8c482443f897610fa7aec37d22cd3d66275857725d93d4e079805b039643627a7c4f108361152105c2b3055e082c3654f4d836e4452791c6ff0e7129fe02f805b002e009419b8a7e9e37191c4fd4a7f846a0a2a4b2c6ff0d99253e4b28a7f1e36253c1f488b5916a25ea78dc96514fe0e744bd4a7f9e360ea453f4f1b87d23bc61d483a1137d3a8606e80649393146c7a149658bb625924c0c1711df525964b3805d00b625944c08a010b6a2f9a4c0c05d00b617345f3496592ca26041d48a4092cb008c00b8139019e032c30f8ef112ca3a842a385e912ce01747a68f1b11fe27240cc8f231ed53d3675085b30a8e17a402e8f6b0046005c09981991e4705547c8496592ca0ea45004f1b8046005c78d4ef192ce17cc77889649e3706140994ef187523bc2781c7651fb522d61d488b49df70d341e583bc9df31ac438e4ef388220a4a778ca410be62802777ca7f12f528263ce92f8940f017c02e8a038ed61d8c1c5498f8f520d343e4496794120e741d4898f12ce4be43cd8a030d0e281a776c29705c93b7e36e83310e71) (ReplayFast.packedGroup 6 0x42443ee924100ca3aec712886b1d8613ec0da85b290d70184182850b03963d4c9288ebf01de13bc43581ad1d5d1bce394866104d6062417891290de613e427784fb0f623aec75f8ec300c2072c680800503f23ad418291911ea63abc71289e100ca09043ef8379105242742024d018e52198413582f11bee25f411e8811101622a441386af1a020c624f0c80b104e42ca464c7290cc209ac17885b300f201dc0068eb51d5a25f411e83c5060a0ae440882b310821ac437a45b385e2015c46f87ed212e07cc0fc888b05723ad437a9231204e1ac41e08816847309ac0d580b50472144c2ef92571d5e06b40d885b28bbf141403087290cc209ac17892511d6a07e4403897d102241f415d88410fb23ac437a86b1202a132c75c918d11c2389211cc7290cc202d40d582f11d7e073c75d80610a0a109411c92511d6a201c408887510823ddc37a84b90d6212da2d9c5b31d8508e675f81cf1d761094030830f0e52198405a81ab03120bc46fc82391d5a06cc0da8eab1d86165c2ef90ad0296053c00d837916ee09043258811085a21d425c8f768473198405a82390bc63b0c0db81b11d563abc08388c924f23ad4403881110ea210429185f70df1232607781df17ca0a4c8268944914b19740df850b00c219d475982f104d60624186919101ae3afc0778e25092a22e44528ebc917301ec27487e4914b142c0df806103120c3406b80ef1c4a400c2cb85f582b63aaa2d9c5e31d59073e71e81cf04fa27820e7c27d1c7a197c23d82f30e56039427580591bee37ec18b83d3039e115c42a9091114e222c43886ab0d5e269c37c85231c02235447388ab235221442fb9054839f1cac17980e51c7a0c5c1e9865f08f613ac02c800f039e116c42a9091114e222c43888510d5e1be429185f71191073e007872b05e6039471e831707a6197c23d84eb00b237dc0e788711172214429186f90bea1e2446c41cf882e3ae40098007001e1cac17980e51c7a0c5c1e982b90cbe11ec27580591bee37ec3ee880b114a019411e86af1c4a3acc0228e651d620aec75a90250d62269c42088590fde21b429181cf0bea16cc8244e65850a438271ec65f08f60bcc39580e509d6209c411882b2122216443a924108b6269c37c8f770a46105420d85f30d6212e475e8c1f1d8538ee42a87df2482001c0324e39875e1aba71bc319081a3aba706c1c7029e05242c5801b1d8211e42408ebf1fce3892130c06d04c23ac26fac1890e4e1ca475f8eb71bdf0bfc4624dbda1aa1692665c09103512ade55b8e9708fa3f1a55bc47108ee3a9a549ca930b9e2ada64bc371209a30a6026813497c72f8c1d483a11a052f8e5f183af1829309e6138df502b63832613c16902ae37ba611c29d18c1302636e832d25b916562c685830edd16462c8859520bd2ca65828e6502b63d12582c16f26050b0658282c105763b32582cec9057a3d2a545c147149b1e742cf4a478cea49ba50dc16902b63cfa505ca0b1e7212fc75f4a0b898212ec75e449b81be126c4d149ff84ee2c424e0d3611ba526f6275862908f2148a4dcc01f08d121be25d89a30d6621bc42d849c934712ec7ec49838eb61d841c549779b7a1a7c5944971808a01a24a9c32d0662254a4abc41f0895254e3be894492a30f54794493f8dfa3e62499c277050239aa497c76b0d8a4d3a494c92903ae074c5234929960a0744526410d821a060a493c9291c7a249c4948e3d1cd924a613a827904ca39ca493c26b1cd5248e1ea83c91515243e3d287a9199524361e983d514b11fc63f890e91c6d241607893389203121c7e548fb8a8a28c247bc337052923ce0978a9a90330f241a7929a8f1f0e8c4ae46ef8ed21d947ed46358a3218ba1cfc53f0b5a156a0c4c189073e18d434e869713b918d61cf818914361a8c4e741898c6a01f403f8189004206820c4c63510320e7c04080210dde23cc0c483af12ae4adc494878f12a60a744bb8c3112de1a1c4b846ef873e18d401083af0dde23dc47d81888ddf413437748fb9ec2268c040890111f62414618829d137924061cf92b71202243c34f89b6920b0e7c49f892f0d3e476c482490180fa020436e929891f70e7c4db8687137120661d4839e8f1f0e7c1ee83a912a11d1e1e490748ddf3d844804635810600a400c807f12c61bbc09a85ed0eda0dcc06280bb0dde079c03f808303d217b43b68c270ed21d943af85eb0c6a43ac0148c370296062c1cf80c900fa00b404087470f5e4adc36c84111c760b8c3c78f9d071611bc14289268f1f031c06284068e8f258c37788fb018a02ec0f3807f010607a42f6876d184e1d7c2f5863521d600a461b818b003204d4016802b0f5e1e3c78c86d5046a113420884470192031c05d808300fa0064040873d0e4646940348923103224343a38279184624ca491c0c50052052c0408f2d1e26057471c478f81761bbc06281e703d201fc04185eb005230dc0a585ed0ebe1d943b68c27088e1ebc4b187690c6a43ac0c5838b0f1e0e7c05d80830032020437089870da6093433a80691245249e80b926713a91bbe37781e30316325a491d0170556273a377c07f010617b43b680c50052258c05d81ef1812309c37783e912034ccc491439f818a02ec014839f267a282c4b18983138224040f48c090dde3d8449383e9088d24064b189ff0b8201f403f80210342)))) (q (q (ReplayFast.packedGroup 6 0x1ae87d8eb31d8a198417c934d04ba3ae419e85771d82122c03582891d6e1e8c35788a320fa216411e824310d61ac437945779d8a0cf475c8eb3269a0974877806b090e3afc31b9330867b3ae47598661269a097407787250e4e1ca475f8eb705123ac451792eb1022215c454833d1d822b6c31b8ec31fd613ec75d8475082e361a19ec48b0f461ab2035ceb1145e41e201ec0ef1a6601a46998309037a03bc02d825d050a3ac40c4833d01ae3aec03585031d7e00f4732406b8aee01ac75f4d33861206f402d8019008601147588eb91a6609741438eb7067a3aec20b803d1d7e36cc7628729119d34ce0228eb900863ac419e8a2f04ee3aec23a8b10867b016c07781bd03120c2406b84ff1d7e143476287270a0a3af419e873d21f63ae426f925d090e34ca19ec05b01de06f40c4830901ae143427f8411050e0cf439b90ce827f016c2f8813f1bf243ec0368eb9031228bc0de82ff1276104484c93491d7e0a1c00484871d76143463789ab22d942ce9098ebca13b11a420e8eb8a11f056c71250758a1a03bc02d8ed4a0ab007c5334fdb8312198c3308ebb21fe3b12121c26701ca3afc055823d03ea1fac758400d82b23b02005c00b001a090a65bc72b196d05767558ec10182057479ccffb1c49204e022925b1c491f6e0d782a1870a3aaa0fbc0790cea3aec02c80d9018602fc06080bb03ee389407980ef1e323afc7578eb709d61cb417782bb04ea425c18b81b110563b0c43a81ab137a3b020fbc1f7041e19d475d865d01b2030c01c848304f201948ca87d90fb61f7c75e88131e72200c4148eb705de0aec150821d062e1ac4517872d083e3afc26584b69e7303e475f8f3909d613bc75d86751d893ce607a8eaf01f23afc06c80bf0072197403c8df91e723aec4ed85731fb60bdc762866d0ce62dc47f3c1551d552dc61c2815102122dc27edc05302aa225c75581ad1d5a0e1491c4f3981ea3abc07c8ebf01b2030c01c805300f219d476282f7092a055444b8ca31d5606c479c865d041e1f643ef907d114e3f6c75986751d8a09e424a87270d5644bc5174fdb83ee0bd4131823c9fb303c471280f502aa3aba7cec15502923aaa10fc5730af6087a7acc1b7036a06c47558ead21e23aba7a5c3850be93cfe0b78ec09e73165c7614f298d8e17b2790c6b1056d3c6602d80f101ad3c4e1c28ed982ae3aaa766c47d09023afc3188ec09ce70bc417a8eb721a23ad2736d08d2499361e22b92410cba198c7628eb3050e48f45674adba1f618cc99841ab835606bc0d68eab1d5a162c083814a8c7f0e1475945918cc6115a22ac0392329087e0a88eaa840f07ec758923d040b37e400e8033040e081410f8203041e030c07780f301e23adc17182031d6a0aec7608ebf1d5e18a40198df908ce164431f827515b5087e2ca8467018601a2108c1fb050a0952090c3b5080d00f620b8e6b09d606242bb80090cb23adc072872d0422198c759830b007a115409085091d7a268c8ea843e824303bc02d90e301ae3aac0df8120807b196401e8417109e212421f8ebd10ae1f8442a88a71cd6328c71285770012142475b872d043e1aaa651c0df00c9087e32f8ec50cc63acc185805f10ae1f840c4918d1c4a03bc93942118422115a004c57721f63ae420b80ef1cd613ac0368eb1145e00f413b821f1d660a1c004806923da0074567865d08ae2ba442a83a9194515de87d8eb9082e3b140e787271d6e01b46c38eb08aeb03bc02d85771d72105c7368ecd1d6e010c75885751d8a1c9c6c3c277119d15d65178eb11d72105c22885a7031239ac27583011b0e3b0c2ba8455109e212421f8ebd0a12438c2d18d4a8aef062407780451d9a106c75e85771ce6142476c86631d660c2c871815f1d553b660778e6b00b613ac22d857520023b0a2bbc0450b4e39ac27584511d8a073c32f8eb70f463b6422d85730aee3aac0dd806f02960a1c085856d0d0246b276cc7270cbe03bc42a88a722a245c2766ce6b1d9a3b140e7865f24821c9c75b8855114e45c412e826f04ee3acc75888c303f63b62766c0ef1cd613ac739845708aa198c2b985770aea3acc7558ec3061606ec28791529ce706240778e6b00b613ac42a909120e621c47668f131d6e39cc7644f1380b624ea766d09110e221548398853111203bc73584eb01aa143c76185750c463b2475b815f00da01a47558eb104ba0a1c759866303ea423c11e8379016610449a287b10bf93b26072872d0a4539b60e78ec50e5a39ac0728e6d0a1e14247618ebd0aea268c7f98f4e9cdb073c762872d031203bc735805b01ca13ac7368855212241cc43885231ce7188c76181bf01ae0bb4183830b1d6a3acc0fc866304d608f2736c41701de39ac2758f5925da115c75585730cc606ec8a9830b1d6539ae23e84711c4a399687d8eb884bf0aec12f8316919f197c75c8a2f08ea4904108c2110d55217620d88cf10ba4244920847509063ae486f8e249c7b01e49914d0181ca0be4134847d02c1332e07081b1119127862658eb88deb278475a88071022210437a86b30bc63af24f0c50b0396016c6fc830524a20f1407785e11d5e06bc7558597230248e41c48ccb22b108e6054866104d6201c40888410de61acc11c8ebc90d71ca4330826b03120bc402b81f3001a004c00281f91d6a0c1415882b705720f1418b8ead104e) (q (ReplayFast.packedGroup 6 0x3aec12d82531186197412e8ae91d62115471242d185e63adc17b8eb50dc6098c75d80b1002a0bb4014802f10b2050c12d8253118609745748eb11c4a472497a851f080a42a46548ebf066a090c8ad403d82b600f2158c255050e423a131c0b1002a37e41318ebd05620b4476242b1806200bc49886750d860d7415842d180520bb4011885904c63af428280d7002a00bc17b82f31d6a3adc168825306560cd473282ae85a3098c75e850501620bdc75a86c9006237e41ae86f084c70054087826285632d643564263893202c400a82ed0062006c0118029005e21646fc825b04a624c4325918b0cee097476286d30dae1b6417982af1d6e2ac46fa88c511860a1c3b78ebf1d6238947ea84950072126c2268eb88163005417680fd004600a4017885901623b1417b82f31d6a3adc7759025078a0ed41688ead1d62050c129825d06560a1c06b8e250a3e00e475f84950486328c75d87d90a161fcc4ad8ec282870054087c3851d563c4c0ad8860816f098c0a140b1802a0bb407e802f0162140c286850f0a123afc75d8ec31d7a02dc12d837908f6043c755857b1e9a098e8078f4e821f00bc00a82ed016e0e1412d40b78162143475d85091d7a106c2878ec30a063afc00a80b701fa00c400d8023005237e432e847b08ae213c3fa8263076a2ac44ad80ad021e3ab2131c0b10e3219742848ebd0a1e3b0c2868ebb002a0bb407e8859080e24d41bc81f7939a3aaa058c01505da008c014802f10b2035c05882b71d6a0bbc75b8f191c4a098c0fb8eb11e96230a131c71d06720952058c02905da008c00a8031003600bc6fc8ab10aaa02b412d83f30e4502b63368c94802b0bb4018801b004600a401788591d660be417882f51d8a3adc75a8e731d7e005449d80d71e323abc71280b115620f142fd82b126d60ccc75892470e3e1c7401c82631d861ef431380ad0cba02dc0558df90ede19c475d847d232a212c75e84b9259517ee75982f51d6a02c41e282f91d8a16462aa8f2881633acc1788eb710b200a417680151e323894011893b1d5e035c17a8eb505f23b140178df9056e409c19783fd23b20d7431f80ad82163f9a00aceb305ea3ad41788eb705f23b14176802f10b237e400a80ad080e3dac15b835d1d5e1b145b983891db102b617c8ec50a123af42868ebb0836143c76180231ce63afc17a8eb5016e03f41da83c51d5a256c3fb909108f6164200ac2f91d8a142475e850d1d76106c2878ec3004639cc75f82f51d6a0bc475b80b7016602c405682ed01fa00bc3d8871505620adc16883b5078a3ac475681f512b61fdc3fd8015111a00e42fd8e250c4e276a739c2f91d8a21642818e728c7f1ef4362876e8bef198417c8271047a204443a88410bed015602a80570c7e3aaa750d0c9043b03d410e4e65a3fa2892424c2691d41203628688590602062478c443f85e203840d781f5047a202440690731092222421f8ec309da4b84313807b1d7a400c2b985f8887f14342c392092236119c75e8eb9082a10fa4dec0df1d663aec0fa910b102221d40048eaf0e4e26f26c3c301214534ce0b78e2495d30a1c3404adb80f20aec84b426590b20bb41798f191d6d0566132826b1d6201b475b40e382b23aba06fc0df01c621824edc0091d5d233e13687c4807b00f471248a984120ada451c2b7076a05d242cc8a31d5e00240dd88589147055c0e38eaa90d7034c05f853881bb038406e88619d5e002471246f385e61bca2baceab0aea423a42cd08f1d55200e13e8eb689eb13e427d84f51d761f7e76192091d791be627d82871d6e0bcc39480e1081a4b8441483188de71ca418c46f196b2119a2efd12f1d7108e6030818901ae4944176830905fe3ad47598eb700f207e47ed823d01ba4bcc4088239108212548948ebf0d66177c75e45f785f209c4273850b09fe141437c8ec31d7e3af424a80df117217dc29146af80d23892355c2031d6a15cc019802b004a0bdc76286ab20023b0c2bd8ebb0cea1ab6286846e8d570bbc7ec8eb68a3f06243558eb501560bb407c90c9118a140c27e8ebb1d8a3af432f851f1c4a3d2c18188c304ba1154758451f850e0c0c28f85748d570bbc17b8eb71d8a03e428190c88aef120c1388663209d15d601e8eaa8a3f0a1c7f48383210a010c7588a2f06ea09dc263cae907522cca17ec0f521c5090e2758039092a328c3f088750fbe229c3ec8859109a037c1218ec50e4e197c92085230a3e1aac4ed90c3082e3af4263850710c23b0c45585f30de21be417b91a08487034c01c849519461f6442682fd0a12143c75e8ec321863d3c2bd865d1d560e14934421d82d23aba09fceb9082e233a072c287039e3ada01ec00902ae3aba004c03d001101ae84a8eb0801303bc759934d04ba01ac1218ec121f62b6c76180091d7641d47fe88e11d6a007c01b8eb1145e07e48af8a670cba163c4038eab1012200c10e82bb1d6e0df409f400984863b0456d8ec321f63ae4035934d04ba3acc0c480ef00b6198c23a841709ee115c42a909120e621c44038eb5060e15d475581bb21c636cc2848ebf1d7a002475b80e50e5a268a2baceb3269a097433182431d8243ec75c8475082e2b6c76184f708ae21548398853201a0df411f80111e99090e03582431d7e062402d833d861a06f46d9424380d60624077805b0aea3aec2869273061a) (ReplayFast.packedGroup 6 0x3ae401d84251d7a48dc76084930a16037c032849b0e563b1418582d48657216475042fd9d8242bc76142f585e2005442c87dd1016041c92d82ed86f20522090ceb90076124c1348121093642ca16ac7e110ea1f6442384e91fda3ae492e803b093610647bb849d0e4a3be476242d1802a216489d426390b2036406f8ebf0312037475b8d871d8a231406b8ebb09fa098c20d8ebc856f052c755426389064902130c0f91b0d08e67dd90a88287466c836845c821313fc75f4015821238940048eaf002a3b62090c7250e56448c7624109802a17d2071c00901c500f601e8064820f09a4424803d800a08ea00ac03d002a03961868ec4802b00f400a80e185fe3ada00ac03d002a02a61848eb2802b00f4060801b002a097413486ae802b0374054803d01aa041c7568077002a00c40708ec309f6039471281091d7644dc06e8e3d02170c1475a410981ba199c98f8eb1039e03f63f58ebe81cb02a402b81071d5a01dc00a885121221fb4839885901ca3aec333910b11ba004c1bc845d0ae6053a072c0a9020e3ab403b8015007a035442c80e5226a163c24b8ec081cb1f943f4865d00764272070c03101c213bc27c8ebf01fa3aea070c0a901ba2322054c03d01aa03040838ead021600540118029015202d40da81ad1d863abc800800912760c247628e251d6e3acc13480b91d76058468084771d9a3afc75c8af7099617b205cc859047100f60838ead006203840848ebb007a06d488f8ec2807b00a4011885901c2035c05c8eaf24ae039476282fd1d6e1cac277826101b200f475981071d5a01dc13185b2817303947628143017103f62cb8fe48173041c75681ad04c6039476282610052008c42c80e101ae036401e8eb300ae01dc00a80fd005e02e43f687f91116048471e86fb1d6a1ac4451426382123aec0708031226d04860838ead035a03840848ebb00621ec489b803d1d66015c0838ead00ee0054014802310b2038406b80d901721fe413080fd11ba0de4090410981ca3b1413080290046216407080d701b200f475981071d5a042c00a866709f2042475781ad05da17a2090c12102e9042606c800924ae39ac0b08e2481cb0984014802310b2038406b803d1d66041c0858109006237e416882f506563af416a80e504c61dbc362892f1d6a0de40a2906b1012216c15b40e590b2041c08482f50b22039216acdf910b2041c084810b05ea0cac75e82d10cba19c416a8eba86571b0c36380e50edd0bd616880e1021604240188df917661c7c32e86711d760b5475e93090f5d0b5613080290046216407080d701b200f475981071d5a005407e84f105aa3b0c17681ad1d5e002492b8e6b0f8a3892176c07711ba41bc1bc8e0c85ab015c03b81b511ba02e41bc87f9080e0ed44ad42d1820e042c3e085e8856f1ac432584a10d5a106c75d42618052038401e82b11d6503963de8389269d038601e8eb304c200f475980e101ca3ad42738057020e3ab403b8015056e3aec28585050a1a3b0c75e8ec5036a1acc3f7885f05a10ade15b8ebf007a3acc07080e51d6a07e42738057020e3ab403b801501fa37dc6fd82d51d8a143c2848ec31d7a06d423d80b910a2237c3fc90910cca19a44ad8f4f076e0ee485842d583f2139c0838ead002a006c8858667102238f442b81b505aa3b0c20d85071d790ade07080e51d6a139c061803d1d66041c7568015005213fc89c85011d763b147618667036a38f2070c1070216037c070426184d63adc13682611c490396273803d1d66041c756801501ca06d40d68ec31d5e143c285850100123b1475d8ebf1c4a199c73588ce81cb139c01e8eb300ae041c7568077002a02e43f687ef0ff2222c42f80e51d8a0adc28284fd1d763afc17686b1134d0bb607e802f11450b5606188bf1e710ade0838ead00ee0054273803d1d66015c05c87f90fde217c0728ec510a2424406180fd003600bc75e82d5056e0ed44ad8ec30a16140475d8ebf0cce430c79c42d59d7a139c03b801500ae1fbc42f86b105a3139c018801b0942127c20c84b908923ae2072c4e701fa00bc286850f0a123aec7618ebd12b6106c07242b190b209ac1388eb71e323892131c2631d8613dc75d921d0d59098e42c8df905623aec2758ebf04c613c475e426384c614bc2988c1f25961bfc3b785990c3d0ac62cb86ac84c71c7439086c30f761dba0a1c109020e00c427d84ef09f23b0c75f8ebb20363f9201ec3850079038675f84fd0a0217ba01ec10b021200bc6fc825b007a3aec055c66f0cee1dba01ecdf902160424017825b015a3b1432e8253020e3ab400a80ab01c2389401e84f901fa00bc06f8ebf09fa140475e8ec30836120c22b885d109e3ad43fa885b12b6039625083b51e4100f66fc80ad01c2389412e803c81c33b1427c805908a2097403b800915d23abc75b81ad081a03843f688290de502ae6fc810b021200bc12d80ad1d8a094c011802910b2035c0558e2501ca03cc75f40ab8052008c42c80d701b2042c084802f04b6094c12e81071d5a005401ecdf9015a3b1427c865d00ee21640a784830f9606d4761858b1e7d00560178df905da00540558ec50286096c01e8eab0212042c05640b19d5e055471240ab84c602c400a80ab05da00bc37182f705e63ad475b82d11d7a0bd41c28eab0562462c12686d50db20b541ee82ae85eb))) (q (ReplayFast.packedGroup 6 0x2ce17e931520dd01de02b8ebb00d23acc33180551d8a06240048eaf00b6216403b803d1d6e098418084511d7e035c75e84eb08f6143c20d8ec308ae3fcc468403d9d66015c02a8ec50312016c42c826b0166035c281803d1d7d02ce02a80e480ef015c75d80691d66198c02a8ec50312016c42c806b1d6e1cb487c8ebe80d7015c75d80551d8a002c0c480091d5e016c42c82610602114475f80d71d7a037c275847b0a1e106c76184570c4e4244438806b0a3901a602a8ec500160024757830b04b24a1c56782110fb63ad400e8eb100d201e402b8ebb00b2036407880f31d6e3afc17782bb04ea13ac573405780aa3b140058057016601dc75880e11d66081456740e180aa3b144068eb700ae03cc75f872d00ee3ac413a80e110e620a4438880b0166030406e850d10b237e417881f504be0c6418b823b1d6a102415c837911de25541fe846d08d20f04683407781660154762880d1d6e015c0798ebf0e5a03041088eb305e209ac0708873105201da070c0b300aa3b144068eb700ae03cc75f872d01ba1434070846881670154762880d1d6e015c0798ebf0e5a03740c4805b002a197433a8eb305e209ac05988271056202c43a823d03e607d47588043006a038620e84251d723af424389a281670154762880d1d6e19d4759826b05e2015c0798ebf0e5a01da02bc0551d8a14340c4805b10b210fa02ac00b00aa1974330865f1d663aec0598eb10422030402b40b380aa197c75d86611d66197400580b30182081412a40b38016015432e865f1d761984759805780d248fc4dc405580ae3afc02a8ebb001602a67f48eb908ea002c7f480f3212a3ac451789fe80af015475d81cf1d6e03c4393800b00da25c47588277027d01560058055018613fc2828ebf1d7a015c75b806d12e23ae426f925d145e121c696405780aa141475e807b00123abc2858ec3036213fc75f86270e4e037c27380c30dc6002c18782f30e7a015c48e852100d725c492e40578186002c13a806a80ab015440180550312216407890c902b23aca02ac18910b2015c75980551d6e03c486440558016015c759820701663b0c394830f0dc6002c0c480091d5e0c247a982531d7e1cf43ed805509de02a2059c729061e0624371800b00123abc02d885909f606c418480d704a603cc02a8ebf0e7a02a6490840d20d1015e02b8ec309f606240048eaf10b2332c0708eb680af062413280091d5e216402b80b5035a3ab46fa86f480af062413280a91d6e0374394807700ae062402d8015104e208c4059199047a4bac75e81f31d62109402180348153062442c80e08017062442c800b1d6e02a406f8ebf1bde002c75b8859031202cc070c2ff1e3102ce75d825d00163adc1448eb1050e3acc42c818900b602a406f8ebf04c23b1433092eb1022215c00a84fd0a023af4761927d119a15cc15b40a980163adc1448eb1050e3acc0fa80f104ba06240048eaf00b6005442c80a91e32139c07080b31ce60be475f8ec5101a11442878fdb1d763af4761847b0836189c22b885310aa2224839823f06f2087c2fc40e1831221640058eb701523c6427382871d6609740048eaf00b603847628261101a143c75f8ebb1d8611ec33181b120dd03860c4885900163adc0548f1909ce0a1c759805705123ac412e80091d5e1984975880b01c221440d88ec30a0206ac2858ebf137a3b02070ceb30cc21b8c03d89d31d7a141434040a981c2002e0058ebf01e6238407e8ec50312016c0058ebf01e6216411c84ff01ae3ac405480dd03ea25f415d810a81fb062402d800b1d7e03cc42c823909fe035c187830b01fa0a3211cc00b1d7e03cc0c4805b10b208e487c8ec4887f0c3406b42399d76002c75f825d0e5203f486f813e81fb03f4005c0091d5e3b640058eb301c7005442c83850291002e396825d00123abc00a885905e2002c75582fd001a3aec03b882b10ea4bbc760849111a245bc761407781ba002471b400d85e213ac23d86631d9221c4848880b2261002e17880dd04ba002475781af00163aec275847b1721002e0048eaf035e0bc402b872d01ba097400580e31d8242dc27484ed0fbd002e0048eaf001a01ec75e8505084a01dc75680791d6a002475781af05e2062402d80151bf248248019213202215cc2c1865d1c56002c7588379087e08e2228c50906023c62226c01510b2052a17ec0091d5e0054313862905f90bb62758471220d0b460048eaf09d6143c761847b0c4e3b2201ecebb1d660bc406f84e7039e3b14284850f1d7a3b0c23d8b91002a21640d881b71d5e3aac00482d11c4a3d3c42a885720e61f84176803c882b06c475742039d8a143c761805901be139c0fd82031d623ad417784150e5a2b6a20ac3b71eb10ee675b872d01ba14342828ec51d7a0ee40fd82031d623ad413a88148773141475e807b0a163b0c2868ec501ba005412d825504ba0edc1c48e2500123abc37c82a0871312541c443b7836e0a821c4c05300f60bcc2738cb70fd2497401b841d20110b5616a8ec309da037c9428eb100720e2428685051d8a3af424a82790e4e019424d87e11d7221d420e85230c463b04235858f0be90b5628582d50713062419542d5a46e142c75b82d508de165c92d42d5a46e3b0424980df0066105420e84251d723af427482d504ba4a1c5678eb51d8a1cac43742d5883a) (q (ReplayFast.packedGroup 6 0x6cc0db8ead1d8601fc2c380d71026057203bc01100d23afc01c8ebb0012389400580031d6600ec75581b71d86161c7608fed024100ee0348ebf006e00e475d80031d66002c0048e250b1e165c7608ec30926188c17a88711d9100460348ebf006e00e475d80610016000c75982f10012389413480dd10b201dc75a80111d7200ec24480790fd1004603b8eb5006e00e475d80610016000c75982f10012389406e805310b21074008885100f301ec75e850524a1004603b8eb500723aec030885924a2202c0348ebf006e00e475d80091c4a002c0018eb304d2037428685051d8a3af4395807b002211ac32e85b28023002471280530016037401b80031d660bc401c8ebb0a0a3af403d87e70fea09a42858ec324f6208c0348ebf0a1a3b1439583190812035403b8eb510b201e43d8840523b20de41da83c504763ab4008817480f315cc00580031d660bc406e80091c4a014c01b80391d76141475e807b0fde2104446826900d23afc2868ec50e56425c15c850b1d86035403b8eb51bf217f437b8ec10d62160c2c691e080ef01a475f803700723aec00580031d660bc40048e2504d20374029885900f238f4428865d0fba01ac75c841d2426457c2348ebd1d8a0354359906908120a8a035c03b0912328a034c06900723aec03084ff10b2062421f40699d8a00e475d84ff006e002c0018eb30012389413480b880b33b040048d32806f0024712803724b600dc75584e700723aec03080091c4a216427a8ec500b23b0c27684f31d7e3af4843921302aa1c248768eae80b313d476280371d5602d401c8ebb00160374004858701622294937403780723aec03080091c4a002c0018eb304d2005442c8df90292052c1bc85930b1e165c7608ec309da13ec2798ebf1d8a3af40c48425210e125c1838eb520d641f43ec8849231a00dc75c89b512963fba01cc01510b200e405a805880730024712800b01ba000c75982f104d2198c01c40598aea44ec2ba805d00d213c427b8ebd00b23b0a034c00b00063acc17880091c4a09a406e80658cc6050a02cc0591d7e14040048e2510b2421c03284771d9a278429a40658016000c75982f10012389413480dd02c23b1418386631d6a201c408907d10ae1f6422c80071091016600580031d660bc40048e2504d2037423e84eb0cc61f12001c3090016002471280031d7609ec02c400380063afc02f885909fe062406b40598012389424180031d7e017c00580dd0012389442c818901ae140c762865f0e5238ec41488a71c721bca001c05f00160c3c0048e2510b2062413f849501ae01641dc8ebb039e3b14101850f0a12096c7618ebd06f20edc150857b016e3d3c00188570fc200f202cc0091c4a1254005872d04fe144c06e830f002a21640328ebb0cea142c28284651d8a1cf47618ebd162a0934123815100b20e22032c65d09ce0024712849500161cb413f80dd10b2073c762850f0a121c447618ebd21862154848882910e23b2446886211d5e07bc20480a106363ad415c90248017002c75b4059836e3aaa02acff90a6d00f623e8ca2801b144c2448a0b0936106465186e50fb2211c24e400b8012389442c81890016197401e800d1d66017c19592851d62016475d865f1d8a098402a40598012389416a8108801b002c0c488590cc2198c7628ebb060236da005c00b001238940308ebb09062744005806100be017479588a10016018402f80091c4a3aec2418eb300ba4de4755400b80123894140800b1d8a062442c80591d66003417f80d680b30024712801510b2043c0a485f480af417c12a405584863afa006c2f903120024712885901aa139c00680391d76231428585051d7e3b0c75e8727092a22e42fb81b503f23ab475a83c524da07d4758403989061f12006c0091c4a005442c85f504c62154839912d0291002e0c480091c4a216413083011d7e035c06f84e70a1a142475d8ebd21862154839800d007a465401c8eb1250a3acc403800b1d6a1c5493683c507824daa01ec0091c4a09c413c8eb3250a3ac2006c8590312098475f80091c4a142475e850d1d76430c42b87e110aa41cc2878ec309ce125406f83010e32002c7598673001a0a04032400d8012389400a8df9000600ec01c8eb91d62230c0fd8e6d06f20e0c0fb400b8012389400a88590aee0de47ce840508223aba004c0690cba0024005806b1d6d002e02b8ebb001600340548ebe801b0024034865d00ae3aec02a8ec50312016c42c84eb08f600f418580d70a120b4475e88710836246a004c0f11d6e09f403480551d8a003475986730cda03c475b80f31d7e015c75d847b09d6197442c8df900123aac17e8ec910e2424422d857316e100260068eb301e23adc0798ebf00ae3aec23d84eb01b201a432e805900123abc02d8015035e01dc764887110da424422b82ed08b6003c20d8eb9112e3af402286ab17a501de03480551d8a0034759866d01e63afc0788eb701b2030c32e80571d76002c0048eaf10b237e431086271d8601dc1778eb506061f041bf8c0f0c3d01de0d7847b09d6016403b884d112e003c22b40778e5a42d2006c0571d7603cc75f847b09d603c475b80d901860304034865d0312002475782b105e202cc006406980ae3aec0c480091d5e01a4759866300ee030406180d901e203cc1588eb71d7e003417884eb08f6) (ReplayFast.packedGroup 6 0x23ea276c4a925ed06fe0df914e89d71b5438044738ed211ca274c7c1236d0cfe325833e89971e647de44b98daa2592250c79524fd127e36a91ae893b15148e3449b805a3a12249c05b1c55123636e8bc8890b1ddc50a44838a9a320a240c35d16e511e636a8b52815f0f4c05744738aa6305a1afc35306bd0b0e97e82c288df006c4f4445d8efa2e9215dc79d10c5023e15d808e88b70d6c4ba44598d3a2cba22bc6db19611156026904688a304cc09b804f242111360268234887f1d949bb40a981522adc240847908e63a52054c0a9087e12342428e9c887f3f0c2498e90815302a47e2441b825a049c56a441983e6450220ac1d303ae2a72206c7a90e8d0f062f988ec87733fe400043b7866a316a1dac1df18fd0e2630b9160816306fc058438383ae1704316437f810a4e1a195c77723bd0c6e36f905c8633143c38f43178f6a14ec39743038eee378217ec0dd08910ac6158856a85f3111479a42f587b6236a179c41f261102a60548fca85df151c4a0911685db45ec29b863885af18640e185ea85ab035c30b87150bd6179c887876907c60fcc91986d285a7320c25980d705a318545bc42c78f2e47e41c542c18eea1ddc69e42bf8da21b2c18387208577173c2dd85c71a710ade31b904283f307e41608eca856318e45e0863a8547168407f88fc85430d341e5836c851305f440b405787160c2402b4287851609fe184825a84f3070c20242778282382a072c0e50d9909d6309854d23c509c62de843906d509ae01b8769207109a63bc88c70f563f7c44e88350aae0db2130c7790b8204741308779057d09863ab91de84b3162c0e0423f8a1e072c0d2807f04b2098463f9123047e1d743ad87610f5a098412c830d0f82069403f850f04d2178c8a1817d2152104c0e5831f103e4d946314269a24601fc3e081cb061a143c2f1817d2286104c18f881f246200cc535423f861a072c3e081a5047e097a132c6971af5090e7d98d43086e35fa11fc261047e072c3e081a504b206a4080807f0a1e178412a87af0f36090c3b7837f06a231fc209833501e20c7c117826502b22ce41558b3084cb08bc0ac93630d4a0aac58b4263808201da130c1a504b206a4030805f0f82072c186850f1d4a0954209823d224e1e6c12fc17d080d096618681cb0f8206940be840284ab1f042879123242a2eca121cad522fa0104398873301f508fe9559000847b1ccc3d7423b8b1643f211cc547095a47942b7421f8f26183438c87c2843b087452b83c914a908761e983cd151108461ed83cf16d5081e0308b74840b1ddc51642039d2a12f474941b793223d7a0d9c1b3036e2c6a0fcc08505823d241638f5083ef109c23341f5803a00bc09a41f3861245320f7c0c12379073e5ff8bf708762fe20dbcb19036610d458841b58256049456a41b396162c62074c0e9014506c60d28047034506b60268049034d06ae082932483431adc95283ba82eb0d446228ad682d71b7482e415984de24ca003c0072636056434e86911ba1056698d81591bb5059667b8c77071a301a0b0c60516f1057636b931082b34c6c169415580660abc15a8307269505462569154828700bc00d8230827f1b6415482e882431b74114889e81cf15142a480e6821f0c94925410b8dba4eba084c7032279041e221856e81fb422c8ae40e5852e0eea071c7490e8a477a070c0430469037e36f82ea81bb00c400f81328173020c02f830b1df902de5688117189d02d605a8f1502ca394205ac15302b6390a059c0b31e8e056c73340b382d2055c72a40b1a026187a054cab709123a7a050cb55072a2db203dc1d51c32254203ccdfd1bfe440203bc16d165101ae1ed89ba80d30f6c67e406582f20f1c16b81a080b316b49db40538bb615b201ec329082500ee00d8125181500e6098894123fd00de2569156802b08b40988374802700d47ea8a1e80231b7c478400f97ce057c0b78e34801b0c34939400b83863132004c6df09c9001e9ae893d26be35da002c6d72315000e2ba80030012389410e844d000a3aec2c78ec1001238940058493000e3afa005c44d000a3aec2cb8ec30b1e3b040048e251d6e038c75982f510e2001c75f84ed0c463b22003c44d000a3aec2c78ec10012389400180f702d63aba002ceb701c63acc17880091c4a09a42268573000e1f64426907d000a198c11e801308b1001600387d91d6e038c75982f1089a15cc0048e2509023b04331858b000a3b0a003c01510b2052475b80e31d6611342b98379000e3b0c2c58058800f0bc40048e2504d2000c27b800b03623abc92b8e6b007a041c003916b1021002e00180d900c9001627b884d000603640048e2500a6116c22e847d001e495c20a88968007005442c80391d760044001850b1d8606dc755814b002200e475d80030a163b0c0db803b1d55000e01c8ebb001238940018eb3000a3aac42c806124a23ad403587d920fa3d72002c07700d23afc01b80391d76018400580031d660bc40048e2504d2005442c815106f201ac3ec907d20d608ec1208eb5000a197404090ad2222035c75e8eb9060e0034762406b80ee01a475f80391d760024712800b00063acc134806b0bbd01de01c8ebb0012389403b858f1e7d01de0048e250016000c759826900d23afc42c80391d7601849288eb500ee1974403907d0fb201ac75c80111d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232449247878f0e08cc01280cd019e02f4407894f0a72312c91d8ff914fd1e1e119805d00b6008c00b8133001d173e97f905c84672df4012823325fe47a2119c873004a2494066877d00c2016c48884130f5e18dc98685cf173d02d636b91e8804b21cc02f805b004a22fc5be88c9073a41344844025804a03344398023002e2df4492880f02660e74484915d1db624643468233123d009e030805d00b64cb41d388711ec9009645a887300be016c3c3885b10ea151405a88c90516009c00b80250ade2e5c18d844891930ea448340b5919241340138017089202d446648c9819a032c05e884b219502d6826805d00b602d41ce8897232521d63c3805d00b6176c007485b8f0e22d44ef885592ce017402d80b50a36145451d847f13d51e1e4b388b510e6033406580bd00be016c46489df124a0a2c10787871dde04bc0f491db1e86146c51d4849819602f402e805b129e04bc0f488488f0f044c3c3894f1db6176c42d4787819a017c1ee89a907d22904503806110aa28242f8897b054220b47eb90050f721e1c3718874919322d4439805f00b623241d48293120d232606680cb017a2322468d1931e8523361ce8984919304bc86548b5916a033401180171192203c09a48c990e6017c02d88c905262442464c06100b622e245ac8b500ba016c2ee800e916b232402e805b116a003c46688cf8752256245ac06100b622d498380a8916b033440788cd11f24c1c45a48cd819a018402e837308261db43b38dbd0bb12326439805f00b622fe149892491734c1c2ee80a8916b018402d8e3f1e6e3ccc23b8e4290e7097443983b113be1a9c51d486190c20dd2453c12f10c246ea436c12f10da46ea119c017004a08cc4268230914b033400b802523d2104c16e82309147018402e9328913f485400048978db647a2119c017004a08ca446c05f00ba260a445c41100ed222609a837490eb4ea45154873819a017c02d8017004a296c97d815890e31224727486f80c2017402d88510c6e0e9a436c76d0ad9218e097856e90c31db42b7485f8bfe3c1a42ec12f0ae121663468a0c90af1a1451540df8136037a2a1c54323692156030805f00ba10fc8fb484b825e2f12066c84b10ae216442a884b019602f4030805f00ba016c21f8a0725f2117476d8797019a47f41d789df140228ac22985d9025e079c47f81d11cc2056c7a0485990aa212c02f805d10b210fc503845d1db60ebc42dc06100ba016c4ef8a01145616e42298e9f02b63d9a42cc84b10af0ebc1ca899c90ab3bc445a485380c2017402d8e4708ee3d02428c05d00b6286c726884f82ae397a426c6dd23d1212e4d689bf0d3a26ca424c5db00ed211e0ef8988855b1db43f382ad078d2106149867f066e001a41ac61726b120ae3c88d528d2b20ac34a8dd30d4235b234ac6950d163592415cb1716661a2459a482980a245ca411c76b0ece1db433f8d8d254d20561e683cf14b1204e6b092811709204608582aa901b2bfc1cd8c5484d3048c134472d8e4e1cb47e0480999c61a6466448078d2e0e4463a480397fe1fee1c88c6e8ff329446eb93991bc91a96077841285571fe415586a51ac61aa459847f98ff235dc8b28b388ff34d8c352869b162d1fde3e184068feb11d44804285850a42923f9c0c51ec2100a3a0c6e70e811fbe3ce85a1262e1db43f547ed8eea1ddc6d247eb93ca33323f4c76f0fcf15542a9803487270e4c6508af9075a317a1c9c7e716660e4c68d47e787360e5c583442b885631120dbc991036e3b4c2608f688fcb17c451147e18c760cf431c47df986a0a8466c47dd8a621cea3edcd230742313a3ecc7a50f5233923e5c5db023d1f161d48c3c8f770aa485c47b5844e0dda170c2e1035104460c0855502210f0e0e183c302191d466368c9308a6322a046c08d23991d2602d804123e51d1e1c2827e8e8b15342cf4743a3fa41341ff47299f9a1ca47df473396c60e3c5a7472f87fe2ac463d472b8c0217aa390c0f90a711c762b98ab50b6a3572381cda708251c06295873f09c203ac37846fb8ef21d440cb46f9a3ae23d237bc76d0a92152c49b91ba8deb2ad46a985cb1b691bce3b3876b0cf51bc6270934109b91b9628484b68d8f12b400245bf8eea367a134c5bf0ee6191c10280e30cb209a2362c08505c51ac62f88d6a8d5f0b0c60046ad8f2a182494a86ab837a442233ac60b151518661d786188ce71a7c3548cee8cdb2c1c34e8b028cd31c4c8c5463f818e26d431f4665844208a401a463f8f3a41c2314c5450ad5189e8bd81e70c75188e93a8119022e308230cc3a117bd17f61d08c3489934e843d0418da2ce22443bb84350a2a16f4102862f031a13222fdc10d206e060a2fcc4ad09c117de6e685c11b5d17d6295873e8b2315342c885e68bbf153430993710f2a46042cf45b3875e345a2cec1c32211166686e856e882b105468981d11581165e54781d7154d16462a6921d230216722c5d2cb0bcd160e783857d8b16460490e457792c214722baccef17fe0e8c6b2453b8b46167c21285052021148e2a686131f5e4dc43ca91cd23021694783870f2029148637f8fae8a3f0ea4616451d9a360e8461f450d8ece1d843b688a889f74e5c61e44f98c36496227bc76b0ece1db41048eeb0e8619ea26ac4d50f2232b227ad28919d50ee687983b889e716ac2be44f18ef6) (ReplayFast.packedGroup 6 0x12e2490c3a9073a2f0a48fc061209217c448ec687228234fa48dc0612282246c5c38d690dc6308a48dd1410f861e5c63849199e3e3552488cff912a6037c4d081fd218a005c7fc89531f2626843ae875b0db61bfc27582a50e763e5c3e1490f8be24504484c68719e1241e3258d208b8f171c181490180c241242f885a18d0e168247fc3cd07962d0247dc3cb2749039603083e918de0d3c45288130f561b5c387864b107e039247cc38f18ed20ae1a780610776068441d86e3116e201441548f5879a0f2c5c692d3180d23c681a82a091df0ea45e148ed879a0f2c5c292d317fd0ba636f809b05d113a646f8cee840735848e98b85053a13a410148df875e359246ec39718a9234663a869718ed233e67a869719ed23363ab928091930d3c1f48c66917f1b5437f89cf0fba1cdc9c880170f2e436c3e148b9802e0fb46c2831f18b522d61d18bf68987231c96188670e4e130a457c2ab114b089c1948377052a422420948a3873a31ba446c3a917fd21d61e591e917f121ce1e683c916d91c0e00b8d85066a1c0a24fc64b0e1e1b4a132cc0718021a1c5ff40618f4a01843d38d75093e0994438c77b2429127e03087a50f4e35d41328871095a127c6b78d670d0e35ea438c44500c21e946a38d671a6e10ec6f587a70f4a01846ba921504c921be36b84ad006e1b3c325912284cb1e940308d791ace1e94030826490b7083c08991fe8277351409d8d6490b3005c3f38f9500691b0630187690ec6179c361837a8d73240c35c86c113e1215e30985da90ab0e8c5ff421b8932086a429c963109310b4329c0170ca51e1e00b860303161f841bd4345a51a3512164c017059101861a283f30f0e21240304851802e088c49b86510fd121261a2880d87e6017a38ec4b305a91bd638e86f48fbb1b54791478787c60d12333c5d90f2a48745f28f068b43450466143458f52243c1a28caf19920fa440687a90b420d1465790530ccd16863d48cc70b423322333c7a90cce33223aac6d71fc2478a35bc1411c1d199e00b890f0f520d1465787a7198a269435b852107d21bfc36a87550ec61e4c25c815d0d96330c7e884b32006361419d873b0fba410c70b8e1b0cce384a3aac0170f521e9c662890f068a32bc35b86d5134a0e241f690331e451ade3d485798af2331a2e7c7950c263ebc2ef857d0e1e3c1a2d0c7a90af31a5c66043658c0618ea1a2c7a9075e332218bcb7922110b86309859e8467005c4f88a0f054e1f9a101c7930f861b8c1dd87550d6d04e63878fba81eb33b43018cf8819f11042b540cd802e04ac5a840cb81ea0bec1a240bd849e22ba059c05f00c32fbc67b405f875e0e5463b405d86ca0e8c0b2405b81fe052a013c2031c59009623b8fa68047055c72b4017819a02cc05e80230ef6016c0f187af002e04bc42582e106ed005e00b80cd0166016c0f1802300be009c46740178166016c06680230ef61ebc0128233066e033c05e80170a6e24b42668c8d00ba18c42b285e680bb008c3bd8025019e451c908405b804a033c0668233066e1c8401180610822009e02e805b00ee3c442b4802680c3009406680b30046017c2088f11025e233a011c025019a017402d80230bba222a011c0b300be03340f1805d00b6008c00b8f1100ee04e42ec8a09260e21441ce899280bf02cc066805d00b6017c03080cb025e173c2ec81e300ed032e02f80b3019a017402d800f1e22078c2ed406180be280401280cd04660cdc51d89df01660c3c06780bd00ba016c0118017129e3bbc0f1888d07d215e43d78077148204e42b48789004e144c29b83170dae1b9c51a402790a2018402d8f43004e11c4244931280bf00940668233066e277c067806100be0174011801701963bbc21f879d0af210442d081390ad217444288721090e3d0a065c9df0166033406589fd0b9e078c9838851087228722e7c9df004a03341198337019e018402d87211171032e4ef80b3004a03341198337019e498c097872110a902ce01280cd04660cdc067805d00b6008c00b80b30b9e212451d87870196277c09a80770ba2259c39089c8909308cc06685cf016628240128337019e017402d8023002e1e1c09a80cb00ee174439088cd073a2342065c0b30046005c2e78233019a1e1c09a8545004a0cdc06580bd00c201740f48dbd0f32001a3c3c0bd00ba016c1b9800f1e2243ac45145cf802e008c09985788167173c02e8017004602cc099805b0bb2003a2e7c5470166017400b802302663c4402d800f0ef61ebc05e90eb0ade4cd42f34579804a03342088f10816700940668233066e018402f80b306e63cac3c38025046602cc02f806106e63cac2e740b381663b6c2bc8025019a08cc19b87879476215c50e4579816608cc0128edb0b9d0dee30187c2816702cc1ce8025019a08cc19b89990d462612059c023002e04d411980cd004a0ca44a388ff140226741ed8849082203344ef8791028200941198337019e02f4030805f00ba016c03b856910de009c42985370c6205a405a80b31c92393c6f88ded146a28742bc837b1dc108ce4398925004a0334119839d1212457420888a48b9f033419b87870b9e21643c3c6870d2e289a2e7c0cd066e285a119c87310b5009601280cd04661e1c40785cf0bb91e1e01282330f0e032c05e863703d11e1e20980cc846708cc439878710b7)) (q (ReplayFast.packedGroup 6 0x1dfc3cb8fdf00ba368a22ec60306f61b8c37692c907790c5e3ca85830bbd02860d080a10f2e17643c3431190e6180c0308d611abe2e14324829d25423dbc371849923960dea176c5a104860c5c274863508ba0bb42a687950e950bb643982c1171e0bb4188445d8a8615343ca86131f5e3dfc5bc92cb08ba44222a1c317171e090c31a85a110e60b04274806111b621ec207875f0a860d449408757199d1d7e5c68b7f00b22e0a31ac0e304860c5c27486dd109a1ebc3af875b0c6a1d2e3098f7f16f24054393d3d9221118d62228b8f0ba60bb471143178486038c2d082c10c06062c18b8635264216fc05086c1802e1e5c1fd80a68b7f005c0c586030a9a1e542df4635802e062c301875f0eb616fe0b080a6814321cc050854380c2236c46a887b2136150c6738cf70ab301646754543881e0a747e98c7718ce0164635440f9a6235cc02c8d4e862f090c2d082c100c235946778d610792235484d885501c61684409884d18de4cac5c24243888a038c29081a1171e174c121827505da388c90a431196b6018446d91b5040a226c29f8557042e2fea176c13b0876073c1d18ce684eb1df490a42439aca22fc67741a18dfe0dec36087650f2e12e4919902c830f01845c48b8316aa191c29f834f1ef1039600b80d322424b12071c5a105820184072824305da35146bb80e311ea061c2f886030c2635745c78d53209214fc3e981cd23be46d444884310c56144c4608d7303422e3414e872718c106860898ff9245a4a4a0c3c18707d231dc1a788f51a8a01840d08ff9171a09d45c78d530a7e1e442a141a18ebe1d6c8f185e70f861a346b94187802e278c96787fb0cce14946c240e39aee35140308cf70792038c6ae87d311b61eac448887b1042061c2f88613171e354c824862b1ad6489c98281cd0a262abc08984310352230491680851ae62e3414e91b8830f0f246a28d5d030e31dc54981a1171a09d41888d5284eb153413a85e71ae6126414e8efe86230f2403088d52136236c43d87d31086489c089840f062207545574311881e073482681a31302301a0d0cd45030e31dc1e4806111aa426c46d887b0622354c9b88171077a1d5c2ac855b08620682188c0611a8a236c43d9227260a044c2188317245a4c3c0e683108343044c1fc81a1062f0d148268c068343005c04d922d261e3b1c7be81a6830f0f2403088d521360d3c41c8fd302e20a5c9b885e904d6354c29e882f1ae5038e67b83c91a8a01840d08aaf0b7e23543f2884321361dfc3a58787077a061c2d380e2830f048c60392d3030e103c5c641a1802e180c6a289e30c6a33dc1e48c77069e0c5c5c688b71ae6191c14e882b034214fc37188051aa522de30184ad0d8217ac91980369057191c14e882a862f180c7fc8fe30eb60c5a3f2c01719ee0f244f180610fa6236c46a884321361f9463b879706f60c341fd809f1afa07345d7840f25a62e323f2c3c900c20d3c41c8fd302e20a5c816826b0a7a35cc32388b685db090c07285a1058201841768d430fca23b430186131ab6354449a893b07d231d249dc7830a7e0d3c2a14935879a0f2c5c592d3180923b63f282ed0486168416083e918ea0d3c1c88007180a04e49698d7125022e2a3f2c2ed0fc91a36371868c8ccf180c1f486670c711a3624c92c2898721cc96993928487090c6a28d4305db1a5c0724243888a0bb429982431a6a35dc09d8d5d0a3217745498fc684870bb434680e50b420b0403086970486356c26188db040a46d444d887b0226155c1b5820f06ee3012176c68d05da35dc46ec3e925a9130e1e683cb171622bc60242ed85da169c30180e50582237434b8d350276018434291b51ada14f409c85e71ae6126426142ed8c060bb246ec68d01ca16841e683cb0d2e2e344578c068d1b03943468d430d2e3512176c78705da1d947f848138efa1e5c1a8837b0f0e17648bb92cb181d1a3607285a10582018434688cf0792204c6bb82431ab637a48da88db02261d4c44d83970cb60e8c63a820f23da1322409c5a107920b0403088db10f61a5c69a813b1aba22ec2d484991efe354a346c68d1aee1f961d78cf48d1b03942d082030d2e180c16080611a6a04ec34288db1ada21ec3c981390f0e35cc2d384c3276e12648bb8d5284070f2446740e58b420b0410184e91aca358c3f288ed0d1a357c1f48c6f0736039458847fb802e087c6c246358f2e1e1c1fc83fb013e4b1496b85d88407359469e85a10582080c67786350fcb2ffc1f487fa8c6b0b042d08d3d040633bc6968d6300c20fa4637834f0c6a355448c82ab000e22945c283cd0fa6204c44887e5027118d616085a11a7a080c677877d0c061ebc1558007114a04e437042039a5a359442a8d6300c20f243e9889111aa22ac84d82031aaa24640eb863484070f246b286030556001c09c8fbb072e080c63745a1998233242bc88dd0b421b6c8f48bdb072224ce1f48c548b93180c8a083e90cce31722d0c017198215e446e8cc9197a26942228cbb087616842e486870d3e330c57f87930e0a0b0c19b83891f5e3b7c1f586d50e7a36142e98b67056603b460e45a18b42332246eccc911ba1e5c1c486870d3e330c57f8705049a3ebc6ea49318efa0d440fb45a18c06168246ec8dd195d15e62bc8cc8925f14647e3492da3d22fe41c883e918d124963b58355204e) (q (ReplayFast.packedGroup 6 0x2a54694843b1f0d0d1e29f8347075e34d21a3c1eb00c210ec8da8f8707aa165a0f0c3f303c20ebc6a941e186a60fdc0a781e11a6a34ac633815103ae0504449862d1e8a17c497286b9068d078621d93b71ec621e444881e10be20ebc1c18d5c83c33f242bd8fc52006240a053c2d500b207846778cf7014e2a3c1c68ceb0aba24221c6c68719e245042f883f312723162053c9af014d0e261d183f313e90c5e990921500e507860f08bae814f005c3018f0307ee029a0f0c2d500b21df422788df03c20c5c160806111961ffc43f83af02762abc08c81d10abe064429e817120590c5e1ea83af155d078600b8f610efa4c841fb827500e6169c047929503c21c2a188c3f327210c16030904923be17c429e85e885af0f441ea8a6c85ab0b544678cee85ab203402c42c5875e33ba134c38d07e631da0e7cd771a6a04ec4978d5c82a314fc2d68cce81c7243454783db16d9028667b83d1180d01a60e181830aaa17ea02ec603205a0b142f5405980ba038c02c8d450db647a45fc83a3125a33a202ec0e301420c440718059014201a436d805d23d217242d082c100c2073c0a88d531aba35cc5578c070a7e191c1a68123244e21dc3e48791030f0fa463b4151971e0b5413481510312061a0a8c8fb256e018446d88d510f61a1c0a8426991f601845528d4f17f60d3413442d580c235246ac8bfd0a7e1e0c323834d25461d6443f839e839f038c02c805d0b922e3c36d91e90b42028447d82c100c2352c9b393ba8143005c02e80e300b21b6c7f087af1a0a1d6c1c480a10c263dfc6c291410952484c29781df0126415c9b990f50351028602c80e300ba1b6c7f08d050f5e0bb448891e90b9216841608b8f0ba602840c38d73180e2e3414e82171c3e2fac70e418791fe018446d88d510f61a1c0a882c31a9905469828657030d028647f80610e96352a02ec0e300ba0c44071805900ba01a40e785a109861b6c1608061171e0c140508d530a7e477c94987ae81431b6c03080a10fa62244343815105ae062416a42d799d62a94358871c85ab0184343893b123617c4161904915560754678415193960b0c6ab40a18db6018496980a080d3005c36d86ff145212b40a885a900d20b5c1528333207e0b52182c0e300b201740e78b8f0b42130c36d82c100c235946778d551552352c2ba853f12a246d48ef83970a2610c40898c6f09ca1cfc16d91ec839f180c8a08c5d062e176202ec5a100b2038c26186db058224448f4805d00d215d418281cf171a35cc603834d25010c162a687950c263dfc5bc914124261c9a0e7c0610143235434380a10c8e13d40c4818780c214fc3c187c9069a1aba050d3f719e501a636d86ff095a0544182820a80bb180c2df8f7280b3038c2d082c100b234f46a2805d00d22a8c1e780a1039e184c48e40a1802e271c30180a080d3017412182ed1a82061c03481cf9a8a34ec5c7891f0d3e07348ed8b0c830f0f3443a86dd1701017602e8ce880d33ebc3468f7e80bb0ebc6a2405981c6073c188840f076a073c02e80e30b420b0402c8815030e20545c782c100c234b45548d4b1ac22e1429f829d23be01a4089920526cd016636e8331090a016425c8d351ae6160c43e889d26de042c59f820f217912e695b86dd0971016603083cf155e2a845528aad07d214fc02c87830c8e29f443b834f0f9112160308d651552352c1e7853f0b8d103e00b805d01c6180c0c580a1a282028433343b5839e017422280e30b420b0437f86d5145214842d483b5171e174c2078485102a133c25c8d3502762e3455780891e11133e9ba80a301d61cea25cc06111b61a1c43d82c30a85121600b8a290dfe24545f8904318fd103e29083e900c235945548d4b18de0f3c29f840f0722477c5ff8113124a0dca207c6ff1dbd0ed600b8a290dfe180c7dd86670a6236120e7c01700ba038c0e7854d0c264a742508b79076a36120e7c0e300ba0bb412185a105822e3c26781cf090a061e1f4806111b621ec0c3840f257a12e2242c061079a2e345bf8b8917060fa421d86470a7e1e0c5aa834f0909073e071805d05da0b042d08243171e133c2e9844500c21b7442687af1c4604ec312843b039e191c69488c9079614fc3c18fde899f0bb40308d4b1ac214fc2678b85079a236c2ac8ccf0e97257c5ff455986924a02267c9cf0dba1ebc3ad838911710bb600b86ff0daa28a490a875b0eba0e243e186cb1b0a178c19d81df0346211c0d284cf0e75090e00b86030316270c050c5310a52361202ec0e30b420b04176805d0142090c18885588e3b1a1c1cb891a8ddb1a1c34f8b128ab3018431a87d31122236c43d8b8f081e160c3438543228217c42ac871d0bbe46d498286ed0eae4a045c1471d88761c747cd45598ab2339a376c3970972474c3768d2b0e3b35ac55046ed80b21a7c587463587920f3c54745df80c2236c8da887b0a7e13d42c145a9802e035406180d30e39160e69a8d530b5235722a1cd2f1aae16a46a644b998ce31b42d48c6a88bb1bfc3e187650ec61e5c2f49233097102866b28cef123202846a583118c26450418b40a18a7e0e8c5ff83c900c2236c667839706a231ba02ec2ed01c6168416086030342450418b805d109a0284188405d85da180c0719141062e15d49c981a10b420b04030826511b623541a6887b213622ac207864708ba) (ReplayFast.packedGroup 6 0x35b2362c3e306251af634b86268d5f0e7435741978652089c1b887b508260d2408981cd0776065c14b86c48d5f0ec457a466b8c6a0f3c189866b07c6332233ccb17073231da335c635079e0c4c1f18665873a24ca31ac06f155e0c4c1f4839d14f9189e6b283130c4b0fa4451461b87ee180c31346178a8a1572307c24d000d17262e487c289a346cc22843138626134467b84e9873a0fcc62c44d1901a0c4a260c7930aea1dba25dc1c326b10c4e27484bb01662ebc46787750c4a0aac2bc869723a62e340e88313081912ee03783ed955e0ebc54743838a8e40b21b1c56f10c2152c2a4822d044a00d20f3c9230c6a32ba0b2c38302c9053e0dd814e836f030c06981e6824f186c06b406f8c1e0f8c03740fb8ca61b4a013c1b702b6009c71884bb098238ba037c0590a8e1b941f680590c1e0d8c0d286650cd604bc95681270d7a04b43bd87af1ff2443426886131efe05dc96b83e90d5e133426183eb006a417c07d865700dd03ee07d833502b22b941d48b1689a301643bd860f0cca19ac0968363255a049c35e87af158a1104268803520be473430b84670f82001c2ba920a86c71b9402c860f0cca19ac0ef877b1ff219e41b1870b0c361c561f48f6d09851c2e1f490f70b3d0d8e02c860f0cca19ac33c877b025e077c1f681270ad20d8c30d8ff709be020c261467980b21dec30786650cd645d435e87af158a13442f643ed80b2183c332866b0d7a01f404983ed0eca1da4385860f09861f042858679000d1c2e3e184c30e32001a1f6c77b0f5e136c049807d025e049c562856b06c6186c26143638f2a0fa41b183ed20ed1af63bd87af03c6180c6be84cd239919ae3bd87af0cd6151c2b7805309a23dfa335c1e3191a068c26d84d90ade17844e1466580b21dec3d7866b0dc21af402c85470e160164335877b0f5e1b8438a85db025e1c9c37286648e4f0fa43074715a40e176c3bd87af0d7b3dfc35e8fae8cd719ac372c793000d19ae02c87150e4e183c3bd87af0db21c2c2a3866b0c263dfc7d783e90d5e1b92335c0590a8e1c9c385860f0bb60fa433243638b4a13e43358595098600ac1b1471580b21dec3d786d90e161c54903472780b21dec3d786d90e161c760978f9f0e2b176c7bf8faf0a12084a385c60f00b2078c3018d7d239a13f429b80f9101d1c0e1e583d716cd03b638a80ec8dff087c38144a389461c82307c60f00b22d2c5d746658ef615b42b5812d21b21122307c0590c1e26bc4f188f30f1d0e0e1c18c5907222f82307cbaf00b204bc332860f06e61db442b856c8def33041e48cee8d73047c8e642e785ce301a332c665175d1ac6148913f05191abe3bd90d92616109c56291030b491a361488905051919963078059025e212c826837306ee01443b68767040e15b433285a50bb5199e05f92828ccb2f94540460f8c1e2eba073c76901cd195e1468f1905210b9e10b8b8c81db15ec17380d701da06a2072c0c501a2034c0e181bd01ca15ec26c81a48c7f070c564460f8c06183a312c3af1aed183e02c812f209a0164479812f06e61db43b386250c1e1f0a312c12f0ade23cc50f8443078a0dca307c7bd061a0394884437583ea0dd216ac4a109850b2e1ec8302814f201c264405980b20f8c05342ada282183c16540e381d6028a057c0891dcd029e053805919d235141cb83f318d1029e5d780af014e29d467b8cef05aa0164160877d01c6113c67340e3935e018421d868719e20b0c36a86dd19e60004071864711b6226c102885b0cb502be0538a93015d005e00b82ac8bf7005c3f745ef802e1fa22efc0170fcd172600b87e08b8f005c3f54455802e11522dfc0170ded16b600b86648b53005c31f45a1802e1cba20dc01708350b4e00b82d2867b005c19e4597802e48a22c1c01716bd06ae00b81aa8af7005c9624575802e2b522aec017168906d600b81b482eb005c0ba4109802e04222acc017210d150e00b8e6c8a43005c7c0400d802e0032009c017002513d600b8b7689cb005c57644cf802e488218fc017063d130e00b8d848973005c6d9449b802e2e4a241c0170905121600b8bd28867005c219440f802e29da165c01705950f1600b8b3c813f005c04f43b5802e21921cfc01713690e3600b8c7e8713005c49b4345802e3b52199c01709350c4600b9250860b005c8cb42e7802e46fa16bc017234509a600b919084cb005c86d41e1802e40ca06bc01701ad00d600b803483ab005c7ea40af815e07840538059058209946ae8c0718062abc1a281d507a2018437c81710609099605782d503c2029c02c82c110aa300c16b8268815f0994057426980c21f4c44883970d0e0ccc2f882691ad60fcc53e426987e631b2057c0a71526029c0f082d500b20b04030826906220b9c07187ab0fa620044488389171a357469a813b155e01ac05785411ad612640b8853d25710e2634383970c260cce8a083f318e10b9e00b8f6106a61df41fa84a10dba184c2a68faf27560fdc92f92cb066617bc1e28c0d05cd0c4602c83111ac909a602c8c0303c301640f0838904d2301a1c1c3a313e907860f08265912e0b520f0c0a7171e0b5416088df03c209946948bfb08760f442ef42658a7e099445a8d3484cb2e3c030854107a236b44ae834704c9078646f80a7088a174c5c781e100b10d1e36e82c283c307840f583471a92)))) (q (q (ReplayFast.packedGroup 6 0x12dc7bd85ea8667007c199472f87160d440a580ff06e50b5e0c482d701ae431c39e46bb82621aea393d1c301ad1c761ea821c8cdb13241d7866c8e271da433785a48e231b6c5a1470b825215d2339d1c50ad919b6339866c899311cc12684c9066e0a3490190ef08251326239870b13ee09341a884c90e0a45049b286808b271da42c98c628e1711cc37e870b13ee1326126879b09911c2e19b91a524061c0e87791da8dfb09343cd870522821bde33d86810c9a4492313c3d519a1189634e89608b2f151c31344c986a218941c58b6f038e420c2694473800e0aac1d4824d0f36165c0c4847309911b963d292428d8b325c0fa81450bf5172630485c88d7b17fc44c4597800e165c3cd8189055609341d4847318791aee09480348b2f165c00343038a7e0c0a2cbc2ab0f361a8c0c4824d07522ffc239c59708e63112349c3af160d19ae2ec82088ccb18042f384a5138612bc25993c88c6b0f9c0a54629875230e2313c77b12824432312d00b0456474c3be835903121e6c126838b08de0b242ba842718c5165e1a8904d1cde165a2fac4811771165e1c4915c875b0eb462c839b16050eb61cb83ad15e9086629580df00220864987453ba3fa0d4c1b882230456364c3be81ab0a7615740da864b02520bca2bcc4a5097d14ee0d58a308a47090c80f44e98a9e157225fcf610866127e0f2845d866a104a179c35306e208ac80f91fd0487040409a4013802609ac63b8cc91aca090c1a7877505e6351413a8d7302d64a045c642f384ea21346b9899717190bb619b91f50e7a1b6c821426b816609ac009805905da0bca1dfc6fd23e90bce35791db037a418c0f442ed802602cc02c86af066e476c0ee81e5080e0c2426942e78db617d2158c54505610b362e8862885634acc2e882b0858b17fc3a2426b873a004c059826b00b24b3447786af025e212c8ed837706e618fc0ef840711c208ac3b3876b0612081c420426b80b2004c05981b115260e7402c801301660b140d88c6d0f021abc8ed81cd1ee217c413542c5873a31e20d8c1e3101e46c491581cb0386270c77181a503624832135c5f318d648742a6826b23050b0625a86ca84d717745f2853a806f026c0d2401380b2018401b82031af6359463b8cc90eea004c55783cf05822352009c20318ee33246bb803704d60aac00380b3048635943ba89e300c204bc45285bf10960dcc2b6837706ae0d542d380510026081c69a8c0b1e562f944618285101e43a47808d5c85833f5c84d88bd0be220e40b8935884d731dc1e683cb171a301c09787b507322c5a0cbc29d1ded029e194904b270100de01b80a711f2301a053c037014e200a01bc2c100b2065c1018d7b1aca35dc63b8cc91a8a1e2c135883f107205c401b808f1eea4872135c0610f5500de3c58839238205c414b806111b2235446585f11fae21fc90e85e92436354c3b48d73276e00dc69a4203873a080a0cbc19719920f241e68cf7115e2e320cbc2ab0af2065c1e688a5129a2e12104c1e32562165c957420391a231ba0d0c7110e26035a0cbc57904061bda0c3c209056901e638188ff17b501be044807880b3017c1f18197030e2abc1768b8d19923594037805908fe34d40d08c0705ce09ac4388d7284d70d3404483cd0c8e0a74166826b10360efc45581710d76126495441a1830e06842748058830f065c1768b8d034233246b2805f00de01643bd905d08fe485469a8d730b9e301c1738187053a09ac1e6834f077e05c42a39371106a17b41798ac484d7191c41d883d11362074458865b13ce12fc35d41a1832e33246b2805f00de01643bd83e9264231dc5c6834f04d60f343bd92151ae60a741df883d0c0622c40d04243871e301a0cbc05f07c6017c1f482c50486065c176806f00b211741ce849e89d3151c29185db240e047c09481c4893f0f3c3bd806118da38042e6921511224164343862688bb1dcc65f8b6707b617340e9890085db01bc0b58058832f01bc02f82c500b2065c1ce816b00c2315453e8bc316aa0bb42a3834d1e3631ca0cbc243073a017c03780590b9e065a1f6c0f70719090e162824307da01643bd806f00be4c841f4844f242a11741ce819718ce31cc14e85470c0640b48e6817109321f8c8d0445d873a2d521f6c66500bd090e037824300bd0b16312805e830b05ac0c241e780a207520c2c77b113d03d62ed920680d31a4c6af405f81ea0fb40c2806f00b2127c1f6818503ce017c1628d651aba018467b81d10eea01bc02c877b0dea41241ca85f118ee45049ac845d0f2e01a2162c2c50ee60fb40c281e700be01bc03083af19da074c2e6890f2091127e23f852283433ee48e6405f80be03d607a880d19ed03d61d784e880bf0fb40c2805900de1dec07a8cf700be1e5c0d08547205a180c31a40f587da061402c862100de1dec3d8839d093e0ebc3cb81a10a8e03d48168635a28201a2313c5f11235173e3bd82750f5e1b6c38e43ed87da0e7444143ed975e016424f8fb707d9127e02f8c588707085c1504313866a0c8c06b426b82e20e0a0cbc3e914f901be0378d7711ba0c4a037c627062601bc34b8c07071e061a037c0610c4e1dd433587ab1002235484d8635062601bc02c86bd07d231dc3628cc9069e0e6458b8197171a1b9441c83bb250205c414b8d73093e151c81685cf04d61f2a372c6270d0a) (ReplayFast.packedGroup 6 0x8c444448038786070c09e83728f5b1aa411582230c2d1e8e12392f0832b0b442a6888f03291e160e381cb0b491bbe3b6835711f91aa61b8837702560f12348c1cb038e168a312c81b17ba0f345a44617878a03341b9460583ba18122f0c39d075e29ea13cc353201609e480f44bf887627ba1bac37106e6050c61442ad86aa0dd20a8c4bf02a20e74156458b9812089c1968f9085eb022417a44bf8d221a740a88079073a326a1cdc5ff05610ab603c8c6f0d0e31c2135c7630b1505460a88079055a20ba0a8c2ad00f2054410141938eb6481a0a8c2ad02a201e4059415180f20ab41358151032620341a9833723b612fc42081dd076a1c1c39e4193855a204a0a8c7a3055a01e4059815104ba1a7c1cd882a82a30e74156807904d600040a8847f00b201843b98c7316aa200c53e8c6d18ce31e41ed80891f061eac448880123b607343169243032617c49eb8c6a86bf0e7496842ad86be0ab22dbc60b056113ee3bd861686bf0d7c2f085b709f61a7422645e18b6e18922e7c5f10119170e72088871d22121c74e45b78d260d7a267c3af15e50e5e1ce8396875b0f141d1c6bb06e50e5e1d48ae0872715142f385ed0eb21854086435f86be1a7441d435f86be0e4c591880c87270d7c0a8884700f200042e78393066e476c0ec884287271a741ce882a86bf211c0c4835f101a0cdc8ed81dd03ca210406b83918e0e14a439e435f82a201e40c4880d066e476c0de901305da003442084cf0e0a03bc203829306a6151c3a542f58232000a0bbc1770c064422161c1370005059639b93510d0105460a8805902ca0ab6351869d00f220d20b2c16502a201641af869d0f2601e40c482c30e0a450442a87ad0db61bdc2228309204a0e4c1cb8419055a174c00083ad05ea1a7403c839107450eb61a983c70bc202ac5cf828520150e4634e839087472d7464e8c5f18fa324454187a707a606321c9c18905861b6c3d6805906be1a74354807910562c7c3c28392872f062419b873d04d2476a1c9d1410f261c1437b83090be22c9c0d992e320761bba0a8c07902a2080c34e883882a31e8c0a8435f8d3a16dc2e18d9a85eb0e5c642415182a20bd4349807906be0e4c1c8435f80f220ac62f83a309f62f3217ac15105ea0eb450842f58d2605460a8883b05ea01e440691db066e06f4420840706be0bca3d8c3db24850bd6410815180f2059434e869f04d601cc40a82f300f209ac1a980610ee62b6458687b11492054417a485583120d1a0b2c16500b21a8c34e8079106a05943828fae908f1a74410c0790695059603c88211146208403c86a302ca20d241ed0a70529208603c869d104220be05980790d26080a0b2c82102ca0eb403c869307270e4c27dc77d044e364c60484f706e10eb603c869d040609ac3498d9307590596410816509f625821c8c391149513ee03c869304061a8c27d4165904201e434e82030d260592415c07915f21aa4637482190422034417882b0a77062429d483b80f20e7441e482b80f220ec41591db066e06f4421c4071083030412584d2905701e4415883d875e317a41dc07904d620e63518835873a327a417c07903121a7429d826a905741041cb807904d61a74415882e872f0e5c54b482b80f209ac34e882a905f0e5c68c482b872e265c65a482180f220541a5481b87960f5c5b448158d3a204e03c8920901b0ec41ce8802900f1c1c2328680900701e457a869d15f1162e3b486030b160dea3fdc9ed02691fbe024804d03511fae2a887008fd323c446d47e78c1218f23f2c1d50ad51f8e194880e8fc317c488a42658c76099432047c9817e0d023e0cd2514dd1c760db863c8c0b181431e46758a8a174433a42518f361c24128867a8e031e7467d4693a362042e0c48edf067a042a293c52f0a4e035a314d03113d916ce38886db0e021b8c96044c986a2325c239d031150911660b883db032101e61d784730d22116403c8cee88e7116426480790b65116626486870d3a01e41d78cf0889b0ec4349421d843a1c741e783db16c90fb6019801f046101e61ee84730992062403c83e507ce116419b8b2323b6079406b85290e8a1cf412a85091b1d01e623984c9031201e41f483e508b20cdc1f6904d23b645d419e873f0daa1c8c28785090bd50fb626487c10c521a44446407988e60fa41f283e708b20cdc209873d01ee156403c904d22ea306203cc47308b20f9c1f283370e7a0fb40c4851323ea104c13480f7039a0fa436a8c331dbe13242698385048a0e1c03c87c30bb6481c844844d05291f0e2a285a480f31dcc54987c10c521a4403c88d71aa91f06343869d075230023ded3590a0e1d6a376c1d902ee28fa168c54d05a11166264806988b21bb422c80691621082e10586ce8f632c3c34f8d4a87db062427f83ed01ad1e46900910526b119b61f280d6899319b41f384c88eb7151c8f244c988e619b426487b10f7a1d6c239879b0cda13243d887910f7b062476f84cf23611ec6239866d0992042c3d8875b8eb61e6c0c4877d06a2457407e8143213e15d41c5867b18c6164c33847b1899211cc336879b02161e463ad835122ba427c397478f83aa1dba3c0c54d0c2a29723afc0bf1b111d6e263869d0d3e0ea457244c78762131a3acc77b0a8e1dba3a5c74b0e791d5e1f783f101ad1d2e05687458f5a1cfa2aac5530aaa)) (q (ReplayFast.packedGroup 6 0x2ec217bc5d905ed100639f86db088a06cc20b416582164574013833b055a0ad404785d90026018c20090170912111420e88690db6299c0b24489a02e400c20b81b30db6137c39b90550139105e7e384951d2d10063be8734835f2e7c27f846d0de606ba031c6a102a2336c6eb8bb1053a018c74342f7927201da027c04f0895042e013810b0e0642920d7c80d1fc9042e0d7810b0bb2009c3be82f7066e08ac17982930612100439e8a47202e004c826836124060e1c81887fa880306f407b81e90a5219d406b840700520d8217bc1af0216176417b837506a60d541a882310026007c200901685ef042c2ec808f004e1df48f486db0e620dd4222876d0ece0d4c1a891fb00261bcc17b410b835e042c013440188ce100480942f7a3562e7a0d7c1af12721fc20d7c02723b60dbc8d8837480eb0a041378e5b1cee39d473f8e291c9239c473d841709de197c17b81af00e911c633088e2850f0dc41aa828684db09b473e427b809a445a136cfa909123eb2133c27b04ce09b4746427b9cfa09ec7d14027804e1fe2012c02508e11ece3d9844a804f0544013494d86e20ddc3b3876b00821fea4a5c41d202d251e018801f026924ee060893a927b209443590630a7124ee06881e8925b1df47b083530bdd13de3d7809f0dc1009e3d3892d22ba402c1bb8113228a17640478939003e013c020804700262e7c155800720063f9427b8026860303541808b94925b24b449ad0ef252d24b649c85d90f4e01dc0b6800f009a04d4014803108960aac003822705e624b424f81dd0dfe222c4209203104a035a496c773011e176449a892c927320bc1a888ee926f1934340918f085d23ee1188341006608040618a6b172a1e4c692421189fe1c82013c02709be36046ca88fb042124d680988df1267119c054492f87ce1cbe1a8879b0e5d24b66a98aaf00b22e346bd87b11ab924063be8900842336041088ab2924b0a0413789248e3318dc20944719cf639d42388e7688fb032441287191f76142c90b4025804a122423e8fa4804b00947d54925947a39e2359c27f052511d6359847512491ace7408e990d663a4a495c15b12460e9a492ce9b1d461acc741484f909e0e9a491c48908ee3d92490c04f00a20dda48fc639202e142c897491d8dc225cc26f491b91c23fec098837692330f0c9ac49158ad222de22088b69223172c2dc8db4921f14cc94582c98a9615ac2b6844102521c6c164490da14242941bb490981aa030c809898a920b230c855837125b60dda46ec77d1ec20d4c8fe88dd07471dac32683a2920341341b0879b13d923fe0a08ca091fb36740a08c888657373c0e98ad28423084419548fb8a7e1a646dc48f5853a2e8a153c2a711e1145628a8d9491e31c848e78412904b035441248ef86e20dcc02681f091db19bc1c548dfa026473a46ec5650edd20f641e83768f93104c91582ff0f911b0630486c091af0fec3cb83f30c060dec6c78509096e0174018818291a31e5c1bd48cf8a8e221c20f85ec919349242ba84f4917f037c17482fb115122f6254817b0069206e601881a85c315343ca82e090371e5440d48b9978e168a45bc71b06e5221e2a38b9926b120a633885a48fdb177447e47838bba1bba065c0df01960ba2314d1a7025e20a4425461d8c5204d2093c61d024d06e60dc85828e5b221c0e88f0f1a211c6e3b6872c8e2b062c38d47138ef2263a34ac7630e2517263ca85c88ceb0f8c38a4233932a08ca034c0690d2913563c184d48b6f19d42db40bd8c9e02f2295c52b152116fe47985be89f31e5427c41bf81ee06fa3b9c7730fd922d62a48a1e81b71e9c950407580ea036a0bac77d02e90d861a88c9685a7153416942ef8ef60bba032c36100c922963d38c60910f2a640eb8abe907704bc4798887164620ea41ec04f228920be8108dbb029915e63be857889ef364c1948dc5044e1df441784f68a1b1ed40988d9306521434775883c914721d48ae489f825e03d244cc6df012a4862444c5dd1ffd14366e282270516429c7fd892b018214323dec75b096e034c09e87bc8f23034c3c8478f8f261e3a41ec227107a24aa27bc29509ee461c49547198e32130a443c5bf143e1eb23a5c1e901de03dc3a582928def0cdc42143eb8e0a45041f582690e7915763be854525661274094855c8747193c1d144198e0a106437b47878bb21e1a3c7c5750f1d220e7b0835323fa04a427d47f38c9a341a063c0c70fe521e6948854d0ab921d61a8879b049a0e2c3be8145146e0e222bcc7af0af21b82439cffb00ed21963c983fb0e5d21863c987870c0617641a98f6100721d6492985748b3b151c301859d2059216e35d838906ed215e83d81c3186d1cb61aa86bb020e0f12385c7930a961df41b883730ede08ac385454b8eda152c2a482c88e530ca414a42478e5a1ca2106c247041920be36f882e8ddb02fc3764855843e017238dc6030e35211e0e5922a8e37087c7dd871b0af520ee407832910731b848f448358aea1d62417c77d044e0ca46c98dc509ee0b92415c031096d0a9e28085031f750836153820c8f0f1e4c3c34823a04201da38fc5030e3d20863b6876725c61bca090c097024105fe0bf85ec8ec31d84411438d89420b5405f81df0719206e16886132211205612a873c82230d840884813866e0a541498309268520360198031003e) (q (ReplayFast.packedGroup 6 0x18e7ee8062816b46ac27f911d03ee1e4c8324073802601cc0a88d64815b1524028847f0891018631b85c2804f009c030891b121a0cd43524061804e0184438816d00c2009c17b8307124202b4472915d06e2402c1bb829526660d5410383c500262fd42b48323066a110407d9016815b0c1c03080ad016a4cea056c16d004e0c1c111833d05060a4c49082f700c21df42a583ad0ca2107425886b3108247248408353015a1b4c91885ec896300c43be8351070e150a19ec9210106107c1d6428382da0cd4191828304460c1c4908061004e1df42589333075a00c420e8441067a12fc1a983e30f3e150a25fc16d004e0c1c2589333044624841d680310a96071207dd12101f50cf67958681067a0dcc0d08569202e0f8400944b1804e4134230c3dd0eb50c1e0b682f700c2009c183915d06e2402c1bb829505224ccc3b68355002604c41918335075a096c25f9003096212ac29b85c2860f05b403080270efa08ac11184610526138c359904d06a20c1c09480830a490c1e1498565005a01f405d80c908d60c1c29b85c30a511596826812906a21df4292c54b0ca60e1c3b744e382da118414982230456018417b802724062104999854b075a12d425fc64b0efa10bc0558677148e0d4c8ac86d288c30184230802702da088c1158083096a0eb2230c16d066a0c8c14182db044608ac17b8061004e1df418384bf2666152c1d68651085e11840cf8bf506a60f8c53944618ca210bc19e846101ae15ac30285da897f41341f4892f02520f74936863506a20e2c21f8763130e067c21783ac860f1b5c27142f7844e1ca20cfd00305ed05b6013806110e20aaa030c027060e067c8ae837106ee14b41aa813123d20eb403084410dc223dc0cf915d06ee009c183852d06e201840988355075a10743b0806880c3067c0b6829100c10c0625780d680c3009c030819f06e21db42b5837720160c04209917508cf18cc9ac4301833e0dc48ae877d05560c9c11e882100d105b6013819f06e21db48f4837702621d9c805915d060e0c042338295066e05b400944678efa47ea180c02700c2067c1b8876d0ad618c448c419f804e01841838301033e14b423383370a960a4c184d1db03ba0cdc111877d04fe0c2437f86f706a60ed413f80ad0e79119e1838301004e119c23f88e888cf009c908830100c20c1c013819f0efa119c1d3c6af0cf10df61be8273874e248c139446787da149425f85250b86119c295c50b2399067e1808027060e1df482680fd06a2067c2b3847f11d2112419b84230ede0e1c149419f804e48441808061004e067c8ed863307ba200c9ac419f804e01841808307209a067c29583ed07ba1ef2292c7350e310c06183860f0a5a009c03085250aca0c041648838860301442b2877d20c223a48b982310ace08048f481ff09ae247c02c82030f3e2c5c1808a5a8c1f009c292904d0ace04a415582230a420f740e24579849a24ba2b2c569209a14b448a88388a4b009c29292108a5b3d842234529939e277434289d48a4b001c01382ab044601845e281310a524ccc1d685250aca0dbc183870b0a5a0a4c1918937200624748f4452d8506092c20981dd0af2101a292c0270a5201845e2856506de18dc20988c3000e018420980f9060e0bfc1a09333004e2f14094870b067a0e8c38f8525182210cc0e2452985561436307892f000d067e16d819e80c30c1c013806122ba0dc4805837706aa111c09883ad0a1a107c3ad44719cc611c44274495923a067a238c15704e74c647274061804e01842ed847f04e608ac11191db066e24ec80981bd208607a405d854b075a143420e873d202e01642b6872306de1d2a139c061004e11fc18383ed04e6143203ac5c300ea2c4c24a847080c30184003416d897e2472030c307004e176c12982ab0456088c0a8890f0a5214349019333105e0eb420e901700c201646b28aaf1aa62e346ae8d7b02da1dd43d845298efa0a0c4979333059214b2129c2530de914362ed9211004d0c0611890e100660c0447d44bfa006170a183c693060d10062208ba10d750c1e013850d0555094e55a8910804f1df4013894d126a009e013877d242a094c00342af888a112c20f86d7269600c432886d1060e0aba129c40104a612fc14a44ef8db24e0225fc253011e009c32589010456088c11384ef097e01841018aaf1aa635145c683db060513be32584450896107c36b9157006219a4157c2af026a47f225fc4bf04a608ac2ec80270c96100449c877d01520a4c33b87fb001d12fe1298227004e192c4808773011e176428984ef016a127c222853709fe2e7c03082031aca2abc6a28b8d097e34d2277c40111be104a238c4711cee197c73f449582d2056c7a086631e7912262478a1a880324e42ec888a81f714dc2818559019203ea19ec53722422314281868085ef49bc36942ad9f9e36546d787fd1b99094e013877d242a0aaa0b2c307055d042e36686cf0106194a074c5c30025009e013810b01d205948ed81afa1120dda0b2c90d01d3042c01388f70216402c013810b22ba0ab417b848d01d20594493808f0bb2004c200810b22ba004c013810b22ba0ab417b848d01d24b3404785d9107a0cf40d74165804e042c8ae82ad05ee12340b280e9856a023c2ec90ab04a624ec00982e701d2306c2448adf0d3a2b72244c6a102a2) (ReplayFast.packedGroup 6 0x151480583710ed60d5438d8013085e1acc25185c2818b01d4999800f0a7613b42434075801e03143ce835101fa41348ae80750a661df4245842708de06642468ba90bba1fec4778ffe891b003c03a8533018a457482680fd091611bc0cc879d03ff0d443be87fb11de23b20ccc3510f3a1df42138545025207fc22a92e90102020c99d8199015619c4450858f03ee244c49289d888df0d44007879d0efa109c07e904d22ba474c111838525d22ea4094855108de1774526448b818a03f4826800f091a03140078351128603f482681290915123609a802904d9122e1ee880310a50e168ae8351209a003c12683dd10ea2284041875b11dd05b62ee9145003e2ea4234816d0b3d096e191825a818b031403a800684b70dc4148835504b503161c2933300ea14cc007853b018a118c24384450479121e1d184f106ae0d5442d40c5870a003c29d80750a660314210c44501d103161c29333018a003c1d184f106ae0d5442d801f0842230c2724421870a4ccc00783a309e21e64377853b00ea14cc1bb856901d10e1603a82aa847b0d8c00940c5818a01d42ee8a9301c9031600780c5047a0ddc111837306ae1dac3b391fd06ee48042908392847b031411e836f052908f609481312666003c1b884fb01f7088c35940c580ea14cc06288110a5a01a41b98761040e4802062c0c501f60d5400786bb00d2118c3b040fb80ea14cc40880fa818b02ec06290ca81f704a4098800f0a5a13ec0344075801e03ec19b833100ea45748268351047a0dd2136c3510efa1774362423d8f3a1df42a2827a81c743dc2ee85a280eb038c069807501f60cec00783310a5a0b5419b922b06a60dd20f8c7990aea1a0a071c07501f60cc4296833b064e003c06b81c701c60dcc0e585dd1f41038e07180fb064e0cec198852d01ae003c3be84330396070c99b854d084a0e14808914881c703ec193833b066214b406b807503e2003c0e581c3266e003c19883270a5a0cec06b854d0f0a1d9c1b8804d0866255c074407583e203ec19d800f066214b416a8327066e1df4482826d01a6404c915805123fa013483b888300ea1414295407581c601d4308823d0a2101d602685070a12168c141935b00e9081e4908206870b4054618921284db03ec1988327067614b406b81cb097507c607d877d04d903ee20981bd001e07a405d81f10bba03ec82680fd06a20f744a191750252212207dc00f01f6200c20981bd12764dc420340fb8826003c0f885dd2026410c49d877d07c647f4805804d110603ea0f8c413037a07a405d800f0efa10848ae904d01fa0d443ce83dd22ea11740f88145070a214c8f5445d8f3a0e2c0fd85fb0356109c0558b9a8843003c20981bd1276108420382e1084743dc6dd81488843104c8099043001e108429d88128843402c1a9873f0dba0dd44749210882f252c22542ed85da0d8e2ee81f684931cd412489c2860f190431d80f90e6a140429b42f78b0e40548e642ed8a8a218a141c5691bb109be06a80c3068109b639a85328493182c30381e083ef01cc24b848b09223a520f3cb9f12da4c9a0d9c64b035d0396299844501c906be61784e90069066632584f082db034c83b40fba42a2baa072c07301f502d61018b16804f43bc0d7400f804e003c49a8376804f003c013812b2112428422e8ffa80a3457480584068097072c072400f801e009c3be85db03c64ac440785d9025e212c0d489210f5e2454917400f804e02d40cc81cf03660144025844b005a00c4210800f02ea001a007c82f001e06cc05a80270332073c41780510896107c210816d00ed073e479812f116d06ce05a8921004e21b48ae900b0332112c009841d202e135c8f44199816a009c222933b223204bc43681e70ad905b60cc85ec82b3024c29c40fb840602b205ac027041202d4013885d011e012c3be83b902b201cc00980070af203ea0acc027016a1df41dc885d011e012c07d88f109fe2e7c286801281f7012c15540b989fe23c205ac027009602d40f192af207a14046e18536816b009c42e808f009614cc03980ad00f2080a056c533039d01ce20b8487091e3a9a031cd771a6a14646ae404b80c601cc01385d90bb604bc646804b016a112420e80ac816b23cc48a40ad96461df4056932111d102b60978c8d00961124211904d03c62c8c88c88eb0efa48548dd91ff0ece123482e8bb5245e18f433f881480e7018c0138073025e21b4056856c80e7018c44b844480c7018c3be9215004e17642ed883b11e604bc453856f03c632341b187650ed215243f78bb508fe47a4870863d245e29ac40a40638d26018c03980b5017203ec19b857924de1cf207dd09f07da24bc23540b9a35613fc3cd8930816b01cc03180271096023c8f486db0d261df490a8209000214b400980b50172476c19b881303b20fac42140b9882e41840d9826f04d902d636d8693242a000439a84ff0e6202d407d82ed082501ce01382091096023c8f486930efa48540008063173e0164009904d00e605648ed83370af2092414981d903be066439e80b90e46143c2f54159a13e24bc03440738db6082439a8bf10826077c0cc83e50ab23062031c0271096023c8f486db0d261df490a8209000245741b8807306aa2e7c0b6841711ee023c0d9815900c642ac39e416d8e6a0a5407dc6db2356447439880c11041))))) (q (q (q (ReplayFast.packedGroup 6 0x247db877d209a45742ee805521c209ec1c5859300d10156005800f06a203f4826915d0efa476c19b808304463bcc3a3845c809727144e789c714c2276200cc00b00123edc07e80190176032429c85dd0092278c4ee8697139d0066155800b001e457443a800680170024007800b24c6203c958877d0f5e0924025801900a24b4c006832f05ba0c7c805845f03321082028c77d2562203c12482ff0412078c1a080f901d6270c3f38c8d0b02162413d805080330024005880f05fe003c93192b10f5a127c018854f01ae0524303845f1386169404f85590ec61114571400b80162134457800a801b1aa4112822d0c2d002e2968009001e002c00c838d0826077c03a8825001a1ce4833873c803300243be801906e604bc02a8a930bba0ee40724055801200641b9812b025e002c00785dd0026012420991cf1fee13fc0714049882e07da00cc35306ae1d9c3b6852d0012003c00c87ed0026081c05c82ec80330d541a9876b0ece002c2968009001e212c314833d040e3dfc8c2829300322d5c0034019903e420418586d2801714b4004800f00aa01cc00c833700160dcc09587b30092004c03ac275000101263be873505d9002e004852d003201541b7833707da0f14024800b01a61dac3b3876d028601cc00781491966177467087ec8017002c0f040198a5a01540398009001e00641b9812b00ea1ecc07482ed074d01d6004837302560494007877d0f5a13a400340198a5a01cc1a98357003101ce004800f109618a449081cf0892107c1918335090501562968009001e469c1bb83710d5204943b6876700e60c9c19d80550fd901ce004837106ee0494296900b234e006600c800e80ab109424140198ece1db40098a930bba1fb4108820700e5002600c800f00120f7403e401980321a4c0048075082607943be8019089e02540ee80fb241e108c02a800f05aa0fb447482cd06ea1db43b3876b06a636f4203882508d20c345ca40fb801201d420981e50032015400780fb044608ac12b8373035608f212bc00f001201d407d841303ca006402a876d047b0c242694075801200640078337066214b403a81dd03c2181c158837522f230da0f6c92b08e101d600c833100120cdc04a800f0a5a08f419d82d506ea0d4c1b7825b2455006604a8019044e0aaa00cc0950012003c3be852d00ea104c0ee8423003247f41b9876d0ece1dac1ab83551b7a095c132906107da07b4234426589f220920f6c1e508fa00340f64257801e0e2423186b28033002403a852d012a003c1b7801907360dd200cc04d08260774211800f044606ac3598799003101d6296807504ae0dcc1ab82ff08220d0405f81490fe1095e0078009093e0c8c20891fd04ae066404f825b838e1fc212bc7e70c7a182c9154075812a14b4004800f06de01d42088375047b174413240758012003c2968095082201d4026813503e3040461b4199a24214dc2818805245503ee99983710ece1db41bb8413050e43dc00cc0191b79025604a8008816b2ec434c8bbc80eb003c3be85d1059201d204ac00f201601f64018c3680eb1744183400980fa1a4c004915d00fa089403a86df23a6003c3ce835101fa41343be8095174206ac05a88ef00ad02d63ce81ff04d902ae4c681b2812b00248ae807d23a6089403a86df001e1e741a880fd209a1df42a289430252100468680950ad60e8c02b93dd215e473203ec075112e01f400340958dae2e843294083a3b60934779407d80120d4407e915d001e1df41c290e1046222842c9845a801301d444b800880ab3d847c984468013015404a80750012066403e92130172020c1bb91fd06e6081c26f804909da0f12041c08303e2095c52d804d21760d8c05a408381f60a1a03ec0750332015404a808323fa0dcc103801300fa0d8a041c00f00aa119400480950106013485d88f106de013400c877d047a08940d585dd152602ac0fb8267016908f6870823114b6080405a859503ed020e805826f00fb0a9c49e40198efa0a54026836f044606bc33782928013015404a80750422006400491fd047a0dca004c075012a015410880190012484c0f882db009a096a00cc01900fa020c12dd0bb09bd07c600783710eda1d9c0b6400980aa025403a800f0efa1e64232872104b609bc16d804d06de07c4899800884df402c1b8823d840e08f212dc055001e1194191833501ae003c29d805508c602542ee86150b21015603a889700a907c61b7837481d309bc3904055812a01540f8800680ab1df400c802d017603247b08447259a015422580e883e3003c04a825b06e60dc402681f503e1096e00787990f0507c63cc81ab0bba0a8a062c31903e1025603a800f112e031412d819908aa484c245809506e6081c9974095801e115490988970efa04c4094809508d24ba41128908812b11041f6845f090e45fc04a805489170664007837706e204c4103871b08be23c4243c4dd09be1b7c36b849488ab118c22a41999ec20664223445587461c6c278425b818a01d400785450efa4ccc16489150b1a4cc4094846f04b611541b7842684b70dc41aa825b0d6511be2318486818b01d444b80c50555066636f8ba0818b01d444b800f26660b2448a9331025203140cc822307121acc191833505b611bc4358ff5029215643e1876315c511be25484de83334ccc1648915001e) (ReplayFast.packedGroup 6 0x99a064c2230bbe03241c442ed86a200243be80c710a10bae1b880090efa04e455d8850857f143c15f42e180f2073a16ec569047610ba09cc6030316223c3d68033003e216203ec00f00121e4c387864b25ce04e43d6868300661094813807c839f073c0a8413983e604e216dc6130f2a0b840e39108859b151c09791e48207151c00787930c961d641aa835702050b262ed87950c263c1a002c6d70f261c3c0029003120d0abe301925310b1073e3be9215039d005e781817d002e1dba13dc6d720b9073e1d78009039d074634e8202839f0d7c1ce81ce8327075c0e88ac2823f047c0c942119a3e2b3413d86f91b9503c6078821116f50ab66b986eb1ad90a9e31e91cd036e2eea139cca11b7235940a082728547484c8e68ba9085248d2108c0f104210a1e05d8a9e8507473430086310b061cf2106c64f0419046608c8ba282c3058406b41f783ee170c2ca85d884f7347c1ea8acc84f315b48f7876513e509b615681bb1f8d096e136825a817f484c05f8033029109be102824884cf04c43f2423ba46e46ac38e846c84272f9411d935883b732841ca8d1a83670e54640419599b60a745d840e3a0b61e44109400f801e0654071877d242a4c8467f4169884e40246cc4023836605a401141b39f123e3423b8e68832b001c133800f0012065407183531696402c8fe8dc52042076c1378279018217640d9426f81c6003c132cf6104ca1eb2136c3cd07a632e20cac00f0efa06541b883730456049443c4195801e099c3cc876d1a0a45dc2ff87ad084a0652133c00f01c63d841a987ad1b8a0004132c17d0aa612d42f6425b96d60f245bd42579b5636a43758db0849336ac47a8cd2847b1d943b1842e82ff231c10291b5113a155a0aac651012b055404a41498ca205fa010c0210292199c0d4421187aa29920c7c18f0fea3f1c23d8fc4804b0df401242079b5e1b9c6d841bd8d3237020ddc1bb037a36920f2c8db273e07920f8cddb1bba1ba46e941e59b5636445ce8dbe83c306ec34492611bbd059636b915702ca1b2a0dec4350872362a0ddc43708723602031cfcf00c5040e4b1819f10b503c61ed83d3153d02ee0e981d11a29012665583951a45003e0f080e306a647f4881900b045600240078049026a040463d81bd00ed0126071900b04460d4c6e280090efa02ec071900b04563d8411181d5001e47f435d80cf001215ac20e910300ee06dc87290170165003e07191fd201608ac0078049026a07c42ec404981c60d4c80582231b8a00243be80490177485413c83250526210413f4049801225548a580090166038c8fe8569001e17448818009009218c40e581ed080a48d417f8840809300244aa91fd0ad20d4c3be8049017607b41e387af0386101406a931d239902ee8fe856902523d8480582230d7608ac1a98dc50efa01240f687af239a12bc42c84cd0cfa14da024d1fd1ec2402c11186bb084a4732010c1bb0845003e00481eb009202ec0078021251e1fc2024c009009237141a983fe813b047c3ad40498092027417980e2813b002402481eb013a038c8fe82792206030448d8077001209e480580c112360c9411180f10d650276024800901c6402c8fe8279044608ac35d80c101aa075404e85390206033c50941038ad2040c2548a128207137c50940f192d22372074cba70eb5038e00483fe80171df400790a701e203040054049a3ba03a4081822b0092038c1b98135020a040481c40e386a60f140aa80e28367238403b40bf88d2457c90980d504150126081822b044603a41578009009206cc1e2803506e6040405985dd07fe31ec05f80d317e2238449941b3806204d43a14049820608ac07485dd0092088c004877d03ca0f1401a8373036604042d08b4d0d2107960188651026a0dcc8fe876702fe10943774049801202cc08180e9045614cc2ee804903c300244aa800e81d321c4074417f8daa11e436540e98206088c11583ad0062075400480e9033e47f40bf800f0ebe21620bfc031029a19440ea81eb096a05fc42c861f0a16143c217934b050601da0e7c69718bd067e01880c881d3040c111822b01d2220c00340e9875a03a41b987670ca212d41c9416d8bc22a1c1ca8a9e81d303a41d64103801207ac1bb83712016040c3b6876706aa067c8a28041039e1774411914500821fb40b6829517ea30c20e7c19f06ee4514020800906e2040c0e780bf029200240f581e0839f07ac0e781e18bba01da0e7c14901a20d0c14a419f86e20ddc805835501d21aea0ccc46d17a2067a07dce8f02b63d6a074c4b50eb503963be86131f5e177c99b84b50d860f149d540e38ed602541e240c9896a071205cc9870b8d02562559156810707543fd407d8ca21b4a03acbad0bd1015602a8bbe80e736a42e08dc880db12cc8c2405595a60cac6cb83db00dd014621d8dae80971a540d7402785a20c0424140198f523372007c8e11ff601041bb400b85c60bac36c88a88013002c004806d004e104a005c00906ee4224209800922d20dda004c00f0012002c00c83e507ce203c958835122ba1df43d7824905ba01443d6849f13ca035c328860709ee270a00cc0090016413400c884d024a044c8ae820f001e1e747db835101fa1df48998055005600b405d80c90462020c54985dd25d2225c13a85350152012a02ac00b001e1e7400c80fd06a2)) (q (ReplayFast.packedGroup 6 0x9401182e100120ddc8d3811304b60164549819480930094011877d0f5e01241a88797209a3edc8ae8de70dc204ac092822300a6201430486c10e6218f402c802d21de19540fb40538f2e0bcc0b4828503ce170c02c40498efa008c3d7802505c2002402486e100a604bc03788050c12128438687311eda15ea037c11317d6083c02ac445011e04ec2ec8fb5049203a4045833080a70c241b94049804600243be837706e2469c095876706aa09fc0bb8049065e1aac0df86ad088a016484492350151009601180090efa00940298055001e0d44826915d0256049411180b91576194a02ac0250f2a008c02a812b024a01bc1a882ea80df00940118009103501263d7804903490156011802506e60ddc1aa835704562a6c3098858804300841644053804a008c029800f209a45743ce812b024a0bb2012c02305c20024012805500de003c8e9904d22ba04ac0928223018e194c3d6807b096a052203dc4450a662e3c2ea8199031e02b2037c77d242a015401280ae80ab009401180090efa014c0078351209a457409581250446031c03d87ac80a704e40114049807e48bc1454025804600247db812f001e0dcc18480230b7e04bc029402380920d4c80591fd1b8a08ac0a6901f04860124012800f01a21e743be8353201608ac7b082230b8e053432a84271b8a40742398543203e05c49ee830107e247f40898c1305c2002413391cd04b207ac8c280e5071630940378bb30b060a1402a819300460ab424484751be60842011c0c9004603ec77482bd171905360248353004a003c805822b0efa3d8411180d10b8e1e744288181078e1b2487340d18092402c1a98dc5067a407c11591fd04860124012800f07e247f4004805b01a207ac3e585db00ee47343af891a81cb01241a98dc51425034619e804920160d4c6e2901f0302009400783ef07e247f47b083890456088c2ef80090efa284c0688ff10d722ecc16b40d187de0ed4151856904aa08f41c384af0bc61c9c2c19089052503267ab815b1d1101ee25a885110b2111491a823c80bf485400340258092402c11591fd0efa009402f87950c3a1e54115822306a63d843be88510302039202fc02500920d4c6e2900b045647f429182750092402c11582231ec20abc05780258092402c115822306a63d843be83ad004a1e5496f8f7e804b01248fe83531b8a402c1f9910318260b84004877d004a0a1c0c9827703d6094c2ed82a30f963d147c78ee71f1605b41ca8d83097a01ec3a8402585c201241a98dc5201647f411583f32206088c13f8f61075a177c10780090efa0abc30d87af04d6180c16e83f7047615a4370805f093212bc1fa8727076a3ff4012827316c62a1c6408ca50c8a022421b8a32813b479425b8c1f01a604f42f440498092003c04e80c9060e012400791d3013a09b408982e1019215343ec8009043a0534222813b0daa063405f8c37057604f2064c049001e1e741a8877d04da04a409880c90149027602482e10fb2002400791d3043a027404785d9088a04ec1538113128e11ac7e282051b3a36a42298d44813b0024024800f23a608741a882e10efa0a8c15390d7025204c43ad809d0f96032405287bd0efe00cc15a81bb0eea15a42a3810b018203440f78ffb027a016c2f485f10c62078480281ed11ce3e0c6b941e183da35ea0ddcd8b158e2ec46dc8dd301d2359404484531de903264b1800f01924572071c0e321ba07120c6c1e103190536170800f1f62053209dc1bb027505363b987d311ce07c40a689c100a31a1402842a7809209b6826800e809301243098803243907860f58a930bba064c7c341b78ee601640d9d00703c1063654f8d031a2a342c0c68cf6832b06ec3b98119061a08143448da880a301446ca414d9196231c43f889d0cb61d4c322855f1b51046668d8dd719b6328440c8bb081d306546eb40af85c201762228059171e174c299826c809301743be833d00920d443cb80a503ea002446b81eb0bae0bcc30e80410e8e01da052c0e90f7901768268049814a0b84004805d02322e3c2eb80490b1602ba024c2e100120c7c02440af83d6044c86b806f05ea0c940d98193015d0466052805d067a151c3de812902621d6c019848515890176052833d001201741b285d90a8e06da052c0090f6a0b8415381eb01ea2e3c2eb81190fa2029400d814c854f0cf4004805d06ca0a9c2ec43438616424c46a433d84ea001a0c5c26b031617ba19ac5450b310c263b6876706110cc632d92610c8a377a0f3c5d900b211148d581e6850f07ac5bd8a9f18ca340c6878287011227e217ac39516c506de81681c30279046617a81b3064a064c7738f1d0112046202ec603036e155402e85e710563dea197c6330d550bd65bd8a9f1a060bd4685406f83d603c4037432b91fe36e2192c395150d0a9e9008603054d04468ff811107110c7e0ed8685063334741ca8ca4861b1ea43d38cde854f038c8e6414d829a2e3c153430b87aa0f24546406f80de2dea184c177205909de0f587751b721cb413b8ca080df2a7c681828700dd0a9e2eb8e44835700d40d580ff0b3d0a0e3cd824d127d09565d382a704aa0a0a183c77d09910c0660793dd22ed0bce3cb82c7206217d2160c1090d99025632980950069042e9c78c870bd1020608580810ca60b0401a4267825204c43be8035211a) (q (ReplayFast.packedGroup 6 0x57636b80d5094e082c36b84a70a0613720a8c2d125ae0c4a0a6c4db033900460ef81d90dbe026c194938113420a9406b84a71d8e004425c934b19ad052636d9028827312b450c40ad8a8e02b207ac15101ea2b9200cc7a50031008603c8020825f1a245d741118c9613d2010c111025e008209ac08913cd04be08880051449046636a92be822301e407dc0fb039e0342082c3eb23b503ee03c80fb000a0d2a07dc69d0d0e0ea407d41038daa0efa07dc15100f2080c00280f58daa0efc600408b8c96022a03fd177242601fa076c749008a4802072c329093e0f7414a8329230e3fec27782e3003a4312071c337234903461d88396805b15b433982fd0ad5009e0168026819f151c0cf403180621faa065c57309a903262a480ce818f0f6437d40bb8b5e0c0a024c049221902e63c483c0815f134490340ada56219940b040538a8e014c071807a81531dec8ce40a59336435c900408b92c6151c27a4081981e15341c085a480ff1e7442f857d0d7901f60f18a3e80f7014c900406f835e00d43b684630b49015e2a291ef0ce6015a02ed2b3093a15142e8805781ba1c04099405583924d62029c0dd0f7900e61d48bd68057140c2878638805316d4529401787620e7457e401589d6035a006c02b002a00a400b8029001a225c02b80150f2e0d44002877d07d2014c01c81250256130402a8059824a0d443be8225019a150c2158ec680ab026c06580df05d2069417d907f0bca0042029c029002a015c3cb83510efa014c3f98055007204ac06684c1049e164c1c5405380ae0054014879706a200e4092812b0076093c5dc400d80560054014800d002f0fa455d400d802a015c01480170072049409583510efa13042a9800c802f00a400b80530052015c00a83510efa21e4095904c80a700a400a801706a2001402980390256016202ac01500521e5c00d81250aa201241bb402b802a1e5c1a8877d00564b4c029822d044a062a015c057043e00541fc83fb0052001402a8053005601fc04f8714805706b481782310056035a02ac77d0f5e457402a86e10c06450202cd0e1058d015e002806880ab1e5c1a880050efa1ebc36c814300aa04ac11890e1009200ac1c58bb90b0a172202ac3fb1536180c468871701d900ee2ef8174805300541f98039002a1e5c1a880050efa00ec029804d00aa04d44778029020a01241a3805680ab1e5c1a8877d08fe09d40524053a2ba0052024c0050efa445a01dc005055500e68268014806722e42cd400b80162cac2da8b2c804b297c010c3af1891005e0bd803a802b00240028a5f076200142674013802a0dc411283ac801f0ec4531400b8b9a16ec5924005801600147b08353001e1e6c12688a1209a457407f88751771003e00780170c26487400780170efa00141a9854d2756184c00587931ec22f940c080130042007c4444023914a36aa010c793100a182441440178016003c3c9800506a63d843be8023004206d409583f702fa005c2f783f504460834000819b10a90086019800905c203c4005800f0f26008c01c80530bae40845c7802503ea044c002835300aa012440b81710f56232c400887f004202ec0c8405580120b84078800b001e1e4c011803900a62e3c2eb81eb03ea408400283530efa192c387892d0ede0574023853d050e064c70c8f4511fa0cac2a08d8280a7002c4308004807300141a98f61001600e409488348067364c0024023a3fa0012009c00523fe08ac1118f61001624b43268110800b0014004801300464a7406340239146002a00fc13109f5004e00780050012215c16d85dd001e184c94e800b0f3211bc10987c2800b002c045800506a2002c1268864800b002c3c9807b05c200243be806f000a2aec3d680330062007c326855300aa004c1138053117e0172009c2e10012002c002807b15761eb4326805500fa0c3412d806f0f8e004c0ed400580de01ec0048005044e008c3da40538e1e1b6404040238bae07ac8a2902104c5001600587930012014c170806f000a0c3400480590ee6046401180138ee6236c43d80130872408c0de406f80f6227c4b1807b00de089c6e287b511ca0d5416680ad10b501be03d80f50efa151c00587930152061c4b1807b025204c4166806f078a02b627687ca8153040c005400580f6002c170800500b9022e045800e80f701ec005808b86a2093445081c70e5d01ee005800f0f0e002c007879300121672037c00b0aea1e4c3be878f0ede088c3d1405986162a7c1e78cb880ab1e4c8a0870503e619ea029c4192281002e005877d089e001a024c1eb0f4e36fc65384150d6d00963bb88fd1c21008e3b9830d19a6322468582490685008655c8abd244e2b0a005c00b06a63714805802304460a24011826500170094005800f23a6008c8ae8beb0446083c82681131f6e0d4417080090efa096c619813b088a015418085dd152609bc7da400b8046002401091d3044e37143b6876706aa002c13f828b23d20b7c18e83fd24d6070c0d24021804600848ae820f00920b847db904d004a0d443cb82370efa379c186800904b604ec54985dd1f6a06dc074402180120b840128053041e008402c877302320c3412d81b2804301bc0248023025e212c8cf8335004101be0298049041e0b84012830d0012096c0ed877500460b8412985db1f3e04ec0f240538092) (ReplayFast.packedGroup 6 0x3cea00ec77511b6081481a8439012900560798035003a0cdc90a83b707ce0f943ae8014803b01e401681af01e600b401a8005003900d60168b8f0bae001409b80790c46381c90a8034808f04ec17c4035805a2e3c2eb8005026e01e43118e0721e606ba016c0f307ba017c0798035008e00b41f4833707ca0f9c021816b0359012606e88b4805b0fa4023811f0a8a010c19b8005082600b48098bb3056e1cf2021c3370ef61e6c34980e32406039c0218048808f11fc023802787ce0edc1f280d702d6461480a8026808f0fa40274041866e001434980e324061c1c05e80e0806b017c0798075000e0fa403d80350a8a09343cd877b01020f941f3804d1142280c1ad835d00de110c0838047008205d4901868308ca0c4a026c035049a00140a2838101324cbc0999019009a0a4204cc44309f500d63cd802f049a176c06481cf03aa00d407f856c8103076c053407b800a01ec46791810182001a03ac05f01e60fa404c800701e60f9c02f80f307d201d404080af004d01d6126814900e9044661a8bab042e1f7a076c6d72226082c44c82850fe1033e36a80d702122bbc105405f81e604b402f85470ef61e6c12683dd0c96116c0678481022207144a084b301da0a2c1f3831281db1dec076412d81e601e41f483dd0fb21dd446a909b025a017e3bd805e825b0f9c1f283dd07d21e6c126864b23d60d2409683b705a504b63ec8005033e01d40b886e3033a0ef46728a7119a9030612683c31141024e168815125ae093433680052056077c049817b03523144860828a80eb093403a879b01821a0a03ac7691406070403a40c1a00604b406041499ca6143c28480c18bce223c0a5843e80bb001402e92b3093a03fc09940b1832a0f742a3800500a612941f283e7093e035a057c5470ef6029c4a0818680ab151c02a85db015e19cc3af80b110e502662a3877b07ba11fc04c879d02a2030445f89a104424312060c79d08fe00142cb800702a21e742a391d108fe0f743bd824d08b60a2c8538ffd1ff606940d480c102f6106c895806e8133151c3bd85db024e116c00340818a8e0bdc90886732232107424d40278f3a00142cb82d107ba1dec50980e323b60edc1f280d7004e1844443808122ea195488c9200809f151c02a85db158a1ae49038673119e1d7c7fd917500ed007600883dd02aa007422588c1147205640ae852f242a476c1a283e718760c1200ec1550dae12b400e809902ca28e427087690292013c7fb91e2825f02a43bd854723c605a43b1914910dd04b6285861e82170edc1f282d280bb1744104805c80ab070402a819e81e701e4002816d025a03cc08581d1049a132c4038c3722ee17fc25b8ee303720b9a096c07903a20a0c096410b80f200140b681d10dfa07440798283049a1e6c09787070e12042c3ab8359135614c419c8bb903820b9c3a2842d0901042e5b7915b087e042a097c79b0e2219ec50181c1085904b6002812d000a04ba079c079000a03cc0b641a18c3232e20b6c12f025b34741d08c46824f03242078443025a15c2079c079000a07643ba879b049a06840b681d10506049c40384cb184a236c44d887b03ae26ac1f783f10eae05142c986570b06480c07987450925075e03c8005050628145d781e103ae2fcc1388d0a83af1dd430c83a118422d3c466829882db0684126877b0a8a0744403816d06b226ac1f783f1028a195c2c188c90086480a0b6c1a103a201e400282830a8a2ebc0f0816c824f093440383fb22821c141fc8583024e1cf4079920282db281432387a703b21dd40f2816d17e62d3c0eb888516c210342898a4301b5079632387a7074232e45bd834d13f5078698081db8452061a0ecc5fd1a29068600280790eea07441418a0503b21e9c1f9828f03b606820ecc1d103b60a0c03c830d000a1bf43ba88d51fae07648c441db8bb6039c3cd802f049a09e40e7856b01fe2ee401a841d1e55068646a8fd7034207661d08d0b12be343a0e8c079000a064e3ed8699175d03fe1ae80ff0325073e00d86730eda2ee20e4c215171906fe6278685188d03160628b4f079a2f7a062c3d707962daa04acc0719922e34557821702460a82037c095006a01bc23180c4835f14cc22285d3035d06f634487751b9235b44a484390b7a05fa050c1b5087202820ddcc5307a2349a0acca3902ba0564460417f82fe1d343a788450cb506de68e83d1188d06d668583d1184106ce3ba88c711b6227443d81b50d0a06ca0dacc4f06d636ba0d9cda906d6311a0d7c13b171e018c7e341ad8db6149c0d68b470e6d06b636d852701ae115c378406380c6373428a8d7683431edc61a419f8a8e01d20ceccd9186a0d341de41698dae478c2568168833708243ce8c37058a0f748c04199901e08241db832307ce035c332854d0bb1065640783b7064602b20c9c24d1141063e45080ff177106360d0924e81ef404c49d86df04420f741f381e9060a491407b85f92189061e12684cb0d620e7c0c385ac83171a3414886b1008215ba0c3c1451141029e1ee824d0652029c14586d9214e116c86282e28303321c72c417787ba431208fc5db023d05d63e0918f09bd05b630c8bd8805f00bc1ad82451771013e225804f1f0905a615f86ca82731b5c7f0813881eb002434e86870d3e07441d480f48023026c36b9381002231420b0c7650cc9)))) (q (q (ReplayFast.packedGroup 6 0x1b9459540919a460eac59c401f8252007a042c3510f360e8c3ac40818756347a03dd15d004501d63cd818e80e70024011406f96761a2c6f1406587ba1f62016d36d1361008e00a807900462bc43508c068047013400a894500f200b41d28693003a2b7c10b806f16420474011806f164204743498adf042e08bc09b8e03242a0f7459b8065160101be349887107ba2cdc5808065101e0c9c19d80ac80cb2b7c14e8647042e293c08b82a11062207445881350b662c72011c80f03c60c3c1ee8022805b013400a894500f2019434983a5165a2b7c590821707ae0fa40168b3a80cb00544a2804d00f21a4c1d2877b165a2b7c0328a4f030a48545808b3700db0d343ba928080cb085c08b81d3018e022423f8b1c808314fc3c485f30081008e0118b0080a3085c1eb8260809b005415540418082058c0ab890b244d010629f862d208a224c0a9857e806b0d448ae904d025604948708bb8805b1e94130402380460a8200ac189000a01e400a802d00a23b3c5f6804d0dba0cb40d08035140a01043d7905d175e086405081b517c61114710840b17e617141b3836914c1010603c8005002a00b40288ecf17da01340d083f3037600d45028359024201940db806d00810196002804d03420d645f6832d1d9e04843cd824d1356480c0c3828d038e42fc02d806517710106375811511ce22b40208edc80db17c4119403586b20cb436e87bb23ce0aa404883f1006a0b02028c00507ba1a4c062402d80f200140168192809b0f241e58bf280830a5c0be83c6806b19440bc86530b5a025c09f402d800a01e43d0801500f20f2c1ee8808803b0f74062401581e6005400e8b23000a01e40168623009a00143118043022e2b2c3448aae805b03cc00e869301e6005400e8b2307ba0cdc0028079006a2d3c0168b61046e013409b8050806b007403c80f3002a0fa41ee87d916461dd446588db10fe40d401a800507ba01d404a804108720c8201ac0f3002a00d405840519842301c21c8f2705ce1112026c005180e010c14d4041841e085c07181c8806b00740798015005b0f7419b83e707ca127c067401d81e6005400e81950331008e418882d103a426c167837f1df500760798015000a01e400e80230c4602a4058402380f203cc00a801d07ce127c33684e707d20f743ec803d039a1884204800504ba1dd41bc80231196236c3e988d50ffe40d4473909b006a00b44b58c4f18a60ecc53c921b0dce20dc0c881730f121f3c3dc403599ca338c66f8a8d0e82064424c81710e5500b619482a1179e083c14b82e50dbe0392011c7d9000a02a40118c2100da00b2011c7d90046083c40487750fd1008e36c83290eea13bc1728085052e008c8808a8c80471dd43eb401d81e60fa400280790eea007461283dd11aa22ac04c8023016e045c5698a8d159a065c532402380f2001407983e9003a0f74612877511b640d401a80750046001405a8094806b03cc00a801d0161008e10b82a11011007603c8015000a0074089862325661dec003879b049a192c01785f50eda15bc5cb868c803b01e407983e900460f743ec8079000a1dd446d903500ea00742e28094805b29e405d8c2a804701e4079801507d200143ba800707ba1f6446d90350f4209343bd805d0c961e6c2fa83490eda0db4107818a802b03cc03c802d002a00d41f4804d07ba0edc1f383e501ae0104349800500a2008c0de92228047095c124802280a3309419b80050eea236c81a811100ea17043ba88db206a232c43f8205010210c436d852708ae1372026c0f3006a0fa400a802d000a01e40398329184a01341ee8051041e01bc03d81670eea044c002817f0862024c08e92b480f730943ba88d51156236c44d88cb112a36846108daf1b56081c0b181670236191c93086b50c5e434c21e406f841e1dd446d9035000a1f7c03d806f0b821dd446d9035119621fc00282051e0a10c404992b480df30841508cd280a30ca406f805e809b005403c80f3006a0fa46128073065200b4002806f036601342188005022649c491280510127268404d80df1d8e07f40d3822911790136002804c80e703cc01a83e9002a00b400280790eea000461988d51156001c0398093023a02664b58c4f18a62f7c0cb8b4e812709246d88daf1dee36aa039c3e9000230cc3ba88db206a232c43f8005022201d491380728103158495a843b10663c1203dc24d000a03fc92a90c1052101ce549805f0ac210e40498d52806b00b40028079006a188c09b8073008d01d66108cd307062e8a039c0050c4604dc2ee8a931c0e113a01ac079005a017c0168005026e01e431180350dbe17745498e070f5d01360269270806b005401680f300f20f7400285dd061a188c09b8a93003a092411b8f2c802b00b40798079002a00d419b86d50bba01cc1db83e723b604241f2873b0a4e035c88e826923e213aa039c005026e188c0398047952617740234073800a188c09b8a930bba381c8794035802a03cc085803480df17dc342807280bf2a4c2ee813b088a018c2998fc6809b06fc3ba88db206a232c43f81b30cb23c1201ac015005a03cc0028079026e188c0268035009f0f9c1f283dd0a9a0fa400281370f3a12b496b903901ae4604086889901820e2c07b80ec809b0f7400286230a9a04dc01a84ad23c607148b1886e806b2a4c2ee80630a66) (q (ReplayFast.packedGroup 6 0x7657d838f15e100665438b63010e320200ac0070049004e0038a2480171a646504007800e002c00a8013136d00561d083ab12de001448b40138012002c003896f07522882003c00700260014005844d16660eac68d40138012001e003800b0023131c00c4007800e004c0058014800f004c00380110fc6008a008c02300220074003c0790046007c02f8013002202bc003401f8016004c00883e91d16371c61f831b1b4a0194194801f01be083c13083cb07ba336a00fc00b07d2371c18d92771b4a37740328ddb0dbe0ca456383d9009e375c16582610dce1d4c1078eed01b5004600580110026005634985768023002c2bb801100260ca4209880f002a03948779203000d005600580130022005424f83e507ce035c04f86df0652007c01582470636023a00fd2c70f5d00563e28dda8023002c129857707d2007c00880791b8e36e403180b88023002c00985770652176c00a89a101be07f4093801102ed005600a8023801615da00ac01500260ca415c8b8f026e175c204825d00160de495d80071e5e19741268f2507ce0bc4120880b104e0c544eb80d91d5100561f48054802701e4009800b0031004e005851d001600540098023158e30fc02e8da502462ec4017833707ba0b9c6c5808900fe038c09b8c13000500be00e8023841217440cc401d800e0f740cd8c370afa0302009c01307ba002c66d801516462b1c6dc8bb1187e0f9c6b280231ba61e3400e8da50a7e048c2d5855b10fa21dc43388810e263cc432485f11bae1d546c78d8b0276086a00ec013001635946dc80231ba6114c1ee801516462b1c5d88c3f07ce045c2dc801d014a362c044800301ba04f402d846b1e1a3b440ab84671dc900761f48023066e0f9c591827b07ca06b2009c01d0016004c61f40278f4a257a009c013002a19ac0058013026e4aec2ec8db9011e3694704895e802700541f4800b003a35947458c3f1762376c00987a5118e219c0ca8ac7004e045c0528d8b0a2e022400184c509321182013c3dd001630fc745804900162ec466d834d004e4a046eb40278ef608e409784430115006600c8b32802b002c00a888d002a002c6b2401580f20052011c24d0f360cdc071920309a600bc0338234803f004c62040158016371c0058019001630fc00a800b07d24e6a00ac00b1666172c0058ddd003e4e6c0058da50f4a2ec41eb80151bb61de40118db9004e038c1078260804f0f740058bb107ae1de46e980310daa002c6d2811d004d00c60748dd70c921bac06d40278bba00c42a683dd021602fc09b8781008e060c81c40238f4a13cc465401f80162ec41eb8779273600540058ddb003e008c085847f004d008e00580430f3a37743b883dd158e015c0e9857d1e0e17c47b8401f8016377470a8db8802b1a9c00a4019874a30fa00ac0150032002c28f4019802a002c6e3401580f200540058b32802b005400c800b12c1006600a801917da002c7458c3f003e0fcc1268cdb0f520d343d5883f067e03a41dd4019802a002c28d8e8b1a362ec46ee87a50d1e1f546e986e30dce1e6c1268f991bad00561f4800b002a01e461f4015802a3a2c00583dd0c4a006428d86a311961eac66d8895107e172c31585f11302487200ac00b1d16146c00a85b107ba189400c90510be601e46ee401f8e4a001a00ac6a31b71004e1d48ddc8017062401183510efa01a4009800b209a049409588788017004c034800b0046003400a801f22ba08b4826835111de00244a385a904860d843cd877d03fe06041e382d90f5d005600980690016008c1a8801506ea007e1a8855c802701a43cd8023002a004c8ae904d024a04ac01a82250075004e0268023001a005403c80730026007c04080790096008c826915d041e044c00a805900f6023c53040598efa113c34d8090803f309404a801e8027008c02c835100d241343be8333002501660118351002a01641ba401f803e293a02cc06900460d4400a904d22ba01d409890e0809b01a43cd802306a21df432585f5049e01348268125025600ea026c02306a201a43cd877d0c9617d4127877d06a21dbc07e80832099012e1d58d0a803f2cac05d8b208017008c005915d044a08b48268069012e007c03c8023001a0d4402c804d00161b748ae822d0efa089403480ab184a4134039801503d623bc1218947114216a4142804b050209f4037936b1cba055c725406f8f3a321c2ee81aa809707ac3ba8929165a2c245278b050c4e17c4025401f80460d4402c8069003e4132034c01500d10166037879b0046002c8ae8225209a044c0398351001a1df400a807900ea0a1404285d7171e024c1408077024a01642a1813b1d2d01de0f588ef00ed025e092803a80df01cc011904d0226003400a8079012e01bc7db809280df025c5958b2d00de1dd470a809596120f54527407b8756340a005c04d00e6008c1a8800d002a01ec1f6800b0f3a025482680cd040207f40fd838b028e01a41288c310002100a04ac07300f60054011835106ea025400540978d16025a005c079002a008c006800b1f6e413401a8b8f02261e6c049806f0d1625dc6e480411b51002e00a814300f2008c1a8800d01e2002c34580990f363c2c5dc40998eea01bc4bb8e151b91025e1d58d1c812b1e7400a82ee81272cb459d8b21243e2caa005c0f112521dd45968b3b0016) (ReplayFast.packedGroup 5 0xc01b80210026007424f88d32566004485380311ff6006c470802f000e00ec044873306520b8c93c8c368017000c01b80210092004c00e849f0022001c0058035007a0ca40ee8293052a07ec13f824b04521e6406b860708ca0ac4019844500c1002e01b80210092004c00e8043000e011c1c7800a808f010c02340498046301a00fc007089e007c005838f008f0124627400b801632aa01ac0070e6600bc051803b011200c401a92b30b6e057c0b790771c4d00ee00387cd182900d60038031256617442db90771c66056c76b40318c460b0a00ec00701a22fa400380d10039000e0098009000600841c78c2b0282004400380351842188c09b85af0062176478b4035800600841c78035187e011c173803b189d011e001838f0042004c1cc8af1066e009a01dc00300420e3c459403580060e3c0108013006a0e64578803b0022011c013c027189d012634c8c3e808f0cdc08c805280770084001838f07322bc44bf80350026127c01d8c4f066e0e44219403b8042000c1c78027916630fa001c021006a00440178013000e2f5408b83a515f6009c6508007133e1bfc0038bd5191e004465680cb00761ccc0238cab066e04641738c81014a022400180dd0a8e0274443808d0202127c8ed90eb08a1011e34c802280771e941ec8779000e1a4c0548cab053e329a013c00700422f541d28afb002200bc1ec8c8f006a004c644803b004e32b2021c33705cd00ee003899f0dfd00d60108007006a00b463b8689194100de0048012806b004c1c7839d073200d40048af0806b0e741c78005180e0e3c1ce80050d7d00be017838f073a0e6453c8005149d00be0038a8707520ec45348005148900460098011000e203c0f192b105fe00bc4e181cb01ae03ac0d2823f006a1efc1bd40358396097a017c02f101e0bfc95881e30022001c07c84c30866035c0d887c9038600dc29b402f901e0bfc95881e300220edc3f1831322b618fc0e581c31386069403e897909b2309c3d74011800e034c00980110a02140c06a802f02c21fda017c0110a0213f44814011800e004c40789c30022183442340118022004a00acca1071e30fa009c01500250046061903d138600242d3850b0c0e17643bd905d0022007c01787e3006a170c85388d3191900d60f185690ac632340d1814d250500be0f1880f207a00bc03882df0b8615a46464011901e0cdc18b801080632f9487e8d090bd100be20982ff0681000609c8000805b00b40038318805b00246238007071e3292015cc21000e0e3c6444015800a0052012c02d26da29e200fc01f00470ea400388f8803f007c00480070406301a00fc0070165))) (q (ReplayFast.packedGroup 4 0x14003800d18a6003c39980c5002a313c342802d0022419402480170dc6192c41287750f4a25fc009922b06220634369803b093210dc45d806b186a203c0174017800a001c007800d18a62f54062878b0f4a1dd494f401580260044081802d000a1a240244011800e00145ea8bdf069e003c3998775250225aa007c0130d26003a006c00f001a000c009800512fe001c5ea8693066e1ccc1f187dd16c2004440991db01de0b54615814f028216d400a86db007e08dc87781f8802b1f7408782b30bb63d52008c3370209003e002800b073a0e3c013400d8016000c1c7839d073230d40028b2c8017000c003800b1932001c1d4800f000a2f2a005c007002603ec003800d17aa3284005801a801b001c650800b005a00143458afa8017004c0048007194200540038bd5003a32843ba801300161e94001869302061ccc65383d700a21eac644880123b601b40e68c5708fe061400c8117005d002e003800b003a004c0068011133e005c19b8105000e002c009801119422f5400dc02d0d12008a00bc0070016004c0088ca1002b32ac34c80488023001c07a834a801b001c01c8cac80170014003800d002e32b2001c037000e00843218003006e00840248013003a127c00880070016234c7fd92b3008a188c015801b003e381421c80148037) (q (ReplayFast.packedGroup 3 0x1c007877517aa0034629878b002a00ac5db80411856153400040158ef6061490a80250b9e2362000c005000200ec61a80130022476c0e68775000e003c3998bd5001a314c3c587a5176e4ad47b885f10bce499424c806b005d00060098011000a25fc00083370db60f841ef85270e7d00060028003186a0044003800f0e661dd40068c530f4a2f546278001005e00940e992d90f5622444738801005230ac2a6801512d61b9c96187e11885005613d84ad21ce188c22c40118022001400a8c4f0d0a00b400b86e30d8e00640028007001a314c0078733002a313c02487750f4a004c01d8517086e27bc376802e8033) (ReplayFast.packedGroup 1 0xb071e0e74009800100120072000c005187e000400287a08003000c0028c350022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36153 : (runProg 6 (evenMask 217) (s36153,get4 s36153 0) p36153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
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
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h52 h54 h64 h76 h94 h95 h100 h109 h110 h114 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36153 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4614 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u95 Z1602 95),(R Z5358 u100 100),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 Z2429 109),Z6079,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3716,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 (R u28 Z990 28) 52),Z4956,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1827,(R Z5462 u124 124),Z1827,Z1827⟩,⟨(R Z2664 u116 116),Z6821,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4116 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z5113 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z5604,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2854,Z6986,Z2854,Z2854⟩⟩,⟨⟨(R u109 Z644 109),Z4310,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u95 Z1379 95),(R Z5248 u100 100),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2216,(R Z5715 u124 124),Z2216,Z2216⟩,⟨(R u57 Z3019 57),Z7405,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3534,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z891,(R (R Z4688 u114 114) u124 124),Z891,Z891⟩,⟨(R u65 Z1694 65),(R Z5380 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6502,Z2454,Z2454⟩⟩,⟨⟨Z296,Z3783,Z296,Z296⟩,⟨Z1046,(R Z4991 u100 100),Z1046,Z1046⟩,⟨(R Z1897 u45 45),(R (R Z5497 u114 114) u124 124),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u52 Z2682 52),Z6866,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z458,Z4179,Z458,Z458⟩,⟨Z1212,(R Z5155 u124 124),Z1212,Z1212⟩,⟨Z2054,Z5649,Z2054,Z2054⟩,⟨Z2876,Z7090,Z2876,Z2876⟩⟩,⟨⟨(R Z699 u94 94),Z4368,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5273,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2239,(R Z5772 u124 124),Z2239,Z2239⟩,⟨(R u52 (R u28 Z3080 28) 52),Z7541,(R u52 (R u28 Z3080 28) 52),(R u52 (R u28 Z3080 28) 52)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z942,(R Z4730 u124 124),Z942,Z942⟩,⟨Z1743,(R Z5407 u114 114),Z1743,Z1743⟩,⟨(R (R Z2506 u110 110) u128 128),Z6742,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z3826,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5038,Z1082,Z1082⟩,⟨Z1937,(R (R Z5526 u100 100) u114 114),Z1937,Z1937⟩,⟨Z2755,Z6897,Z2755,Z2755⟩⟩,⟨⟨(R u12 Z503 12),Z4233,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1231,(R Z5196 u100 100),Z1231,Z1231⟩,⟨(R u57 Z2091 57),(R Z5668 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2933 57),Z7195,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4464 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1484 95),Z5314,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u12 Z2255 12),(R Z5814 u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u95 Z3257 95),Z7729,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3671,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z972 28),Z4932,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1803,Z5439,Z1803,Z1803⟩,⟨(R u52 Z2620 52),Z6786,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3879,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,Z5073,Z1121,Z1121⟩,⟨(R Z1974 u110 110),Z5583,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2821 u114 114),Z6931,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u12 Z557 12),Z4274,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u121 Z1280 121),Z5219,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u46 46),(R (R Z5694 u100 100) u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2953 121),Z7267,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z799,(R (R Z4507 u100 100) u124 124),Z799,Z799⟩,⟨(R u95 Z1582 95),(R Z5340 u100 100),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u109 Z2334 109),(R Z5866 u124 124),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3500,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z854 65),(R Z4666 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1606,(R Z5362 u100 100),Z1606,Z1606⟩,⟨Z2433,Z6155,Z2433,Z2433⟩⟩,⟨⟨Z267,Z3754,Z267,Z267⟩,⟨Z1008,Z4966,Z1008,Z1008⟩,⟨Z1831,(R Z5471 u124 124),Z1831,Z1831⟩,⟨(R u52 Z2669 52),Z6828,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u65 Z427 65),Z4130,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5125 u124 124),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u71 Z2019 71),Z5613,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2858,Z7012,Z2858,Z2858⟩⟩,⟨⟨Z654,Z4330,Z654,Z654⟩,⟨(R u95 Z1386 95),(R Z5254 u100 100),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2221,(R Z5739 u114 114),Z2221,Z2221⟩,⟨(R u57 Z3030 57),Z7467,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z902,Z4700,Z902,Z902⟩,⟨(R u65 Z1701 65),Z5386,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,Z6718,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z304 7),Z3800,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,(R (R Z4996 u100 100) u114 114),Z1058,Z1058⟩,⟨(R u109 Z1902 109),Z5505,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u52 Z2686 52),Z6878,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z476,Z4192,Z476,Z476⟩,⟨Z1219,Z5160,Z1219,Z1219⟩,⟨Z2064,(R Z5654 u100 100),Z2064,Z2064⟩,⟨(R u52 Z2885 52),Z7112,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4414 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5283 u124 124),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2243,(R Z5781 u124 124),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7608,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z948,(R Z4909 u100 100),Z948,Z948⟩,⟨(R (R Z1761 u100 100) u114 114),Z5412,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2518 57),Z6751,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3837,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1093,Z5047,Z1093,Z1093⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5530 u100 100) u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2764,Z6903,Z2764,Z2764⟩⟩,⟨⟨(R Z540 u76 76),(R Z4248 u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1235,(R Z5202 u114 114),Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z5673 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),Z7203,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4486 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u62 Z1504 62),Z5318,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2259,(R Z5845 u124 124),Z2259,Z2259⟩,⟨Z3321,Z7812,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3677,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z976,Z4937,Z976,Z976⟩,⟨(R Z1814 u100 100),(R Z5444 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2633,Z6792,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z362 71),Z3883,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),(R Z5082 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5588 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2830,Z6945,Z2830,Z2830⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4289 u114 114),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1300 28),(R Z5229 u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2177,(R Z5698 u100 100),Z2177,Z2177⟩,⟨(R u121 Z2961 121),Z7278,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z806 u76 76),Z4543,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u95 Z1586 95),Z5345,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z5872 u124 124),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,(R Z4676 u114 114),Z873,Z873⟩,⟨(R u95 Z1640 95),Z5368,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u109 Z2438 109),Z6217,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨Z287,Z3759,Z287,Z287⟩,⟨(R (R Z1020 u92 92) u116 116),Z4980,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u52 Z1835 52),(R Z5488 u114 114),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2674 52),Z6856,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z436,(R Z4142 u100 100),Z436,Z436⟩,⟨Z1196,(R (R Z5132 u100 100) u114 114),Z1196,Z1196⟩,⟨Z2024,(R Z5632 u114 114),Z2024,Z2024⟩,⟨Z2863,Z7038,Z2863,Z2863⟩⟩,⟨⟨(R Z675 u46 46),Z4344,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1398 28),(R Z5262 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2226,(R Z5748 u124 124),Z2226,Z2226⟩,⟨(R u57 Z3034 57),Z7483,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u114 114),Z4711,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1712,Z5399,Z1712,Z1712⟩,⟨Z2485,Z6726,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z312 7),Z3806,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1072,Z5008,Z1072,Z1072⟩,⟨Z1909,Z5511,Z1909,Z1909⟩,⟨Z2719,Z6887,Z2719,Z2719⟩⟩,⟨⟨Z486,(R Z4207 u100 100),Z486,Z486⟩,⟨Z1223,(R Z5180 u114 114),Z1223,Z1223⟩,⟨Z2076,(R Z5659 u100 100),Z2076,Z2076⟩,⟨Z2907,Z7145,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z714 7),Z4430,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R (R Z5301 u114 114) u124 124),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2247,(R Z5788 u124 124),Z2247,Z2247⟩,⟨Z3211,Z7661,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,Z4921,Z961,Z961⟩,⟨Z1765,Z5416,Z1765,Z1765⟩,⟨(R u121 Z2550 121),Z6759,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3866,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R Z5054 u124 124),Z1103,Z1103⟩,⟨Z1956,Z5547,Z1956,Z1956⟩,⟨(R Z2770 u125 125),Z6910,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z545,Z4256,Z545,Z545⟩,⟨(R u121 Z1265 121),Z5207,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),(R Z5677 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2944 57),Z7227,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4494 u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u62 Z1513 62),Z5323,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2269,(R Z5854 u114 114),Z2269,Z2269⟩,Z3328⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3691,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u52 Z980 52),Z4942,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1819,(R Z5449 u100 100),Z1819,Z1819⟩,⟨Z2656,Z6806,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z366 71),Z4058,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z5086 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z5593 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2846,Z6965,Z2846,Z2846⟩⟩,⟨⟨Z599,Z4296,Z599,Z599⟩,⟨(R (R Z1336 u92 92) u94 94),Z5237,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2188 u110 110),(R Z5702 u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2965,Z7314,Z2965,Z2965⟩⟩,⟨⟨(R Z810 u76 76),Z4563,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u95 Z1591 95),Z5349,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2401,Z5963,Z2401,Z2401⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,(R Z4683 u114 114),Z884,Z884⟩,⟨(R u1 Z1666 1),Z5373,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2443 109),Z6335,(R u109 Z2443 109),(R u109 Z2443 109)⟩⟩,⟨⟨Z291,Z3775,Z291,Z291⟩,⟨Z1027,(R Z4985 u114 114),Z1027,Z1027⟩,⟨Z1871,(R Z5492 u124 124),Z1871,Z1871⟩,⟨(R u52 Z2678 52),Z6862,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u12 Z453 12),Z4170,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1207,Z5138,Z1207,Z1207⟩,⟨Z2044,(R Z5639 u114 114),Z2044,Z2044⟩,⟨Z2868,Z7056,Z2868,Z2868⟩⟩,⟨⟨Z679,Z4358,Z679,Z679⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5267,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2234,Z5754,Z2234,Z2234⟩,⟨(R u121 Z3058 121),Z7508,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z4716 u124 124),Z917,Z917⟩,⟨Z1726,(R Z5403 u114 114),Z1726,Z1726⟩,⟨(R (R Z2501 u110 110) u128 128),Z6736,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z3821,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R Z5019 u124 124),Z1076,Z1076⟩,⟨Z1924,(R Z5519 u124 124),Z1924,Z1924⟩,⟨(R Z2743 u54 54),Z6893,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R Z490 u76 76),Z4215,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1227,(R Z5190 u124 124),Z1227,Z1227⟩,⟨(R Z2081 u100 100),(R Z5663 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7158,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4452,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1464,(R Z5308 u124 124),Z1464,Z1464⟩,⟨(R u12 Z2251 12),(R (R Z5805 u114 114) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3235 u31 31) u64 64),Z7675,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z968,(R Z4925 u100 100),Z968,Z968⟩,⟨Z1789,(R Z5431 u100 100),Z1789,Z1789⟩,⟨(R u52 Z2576 52),Z6767,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨Z1109,(R Z5061 u100 100),Z1109,Z1109⟩,⟨Z1966,(R Z5570 u124 124),Z1966,Z1966⟩,⟨(R u126 Z2807 126),Z6919,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4266 u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u121 Z1274 121),Z5212,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2157 u46 46),(R Z5689 u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2948 57),Z7240,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z787,(R Z4500 u100 100),Z787,Z787⟩,⟨(R u62 Z1519 62),Z5327,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5859 u114 114),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3708,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z986 52),(R Z4950 u124 124),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1823,(R Z5453 u100 100),Z1823,Z1823⟩,⟨(R Z2660 u116 116),Z6812,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4082,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),(R Z5096 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z5597 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,Z6977,Z2850,Z2850⟩⟩,⟨⟨Z631,Z4303,Z631,Z631⟩,⟨Z1341,Z5244,Z1341,Z1341⟩,⟨Z2200,(R Z5706 u100 100),Z2200,Z2200⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7336,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z823 1),Z4575,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u95 Z1597 95),(R Z5353 u100 100),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R Z2423 u45 45),Z6030,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4650 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u95 Z1603 95),(R Z5359 u100 100),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u109 Z2430 109),Z6114,(R u109 Z2430 109),(R u109 Z2430 109)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3719,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z997,(R Z4960 u114 114),Z997,Z997⟩,⟨(R u52 Z1828 52),Z5466,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2665,Z6822,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),Z4123,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R Z5115 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),(R Z5606 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2855,Z6988,Z2855,Z2855⟩⟩,⟨⟨Z646,Z4316,Z646,Z646⟩,⟨Z1381,(R Z5249 u100 100),Z1381,Z1381⟩,⟨Z2217,(R Z5723 u124 124),Z2217,Z2217⟩,⟨(R u57 Z3021 57),Z7417,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,(R Z4691 u114 114),Z892,Z892⟩,⟨(R u65 Z1695 65),Z5381,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6614,Z2459,Z2459⟩⟩,⟨⟨Z297,Z3793,Z297,Z297⟩,⟨Z1049,(R Z4992 u100 100),Z1049,Z1049⟩,⟨Z1898,(R Z5498 u114 114),Z1898,Z1898⟩,⟨(R u52 Z2683 52),Z6868,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z459,Z4180,Z459,Z459⟩,⟨Z1213,Z5156,Z1213,Z1213⟩,⟨Z2055,(R Z5650 u124 124),Z2055,Z2055⟩,⟨Z2877,Z7101,Z2877,Z2877⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4372,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 Z1407 28),(R Z5275 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2240,(R Z5775 u114 114),Z2240,Z2240⟩,⟨(R u52 (R u28 Z3091 28) 52),Z7584,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,Z4905,Z943,Z943⟩,⟨Z1756,Z5408,Z1756,Z1756⟩,⟨Z2507,Z6743,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z322 71),Z3829,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1084,(R Z5040 u124 124),Z1084,Z1084⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5527 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2757,Z6898,Z2757,Z2757⟩⟩,⟨⟨Z519,Z4239,Z519,Z519⟩,⟨Z1232,Z5197,Z1232,Z1232⟩,⟨(R u57 Z2093 57),(R Z5669 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2935 57),Z7197,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4471 u100 100),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1485 95),(R Z5315 u100 100),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2256,(R Z5816 u124 124),Z2256,Z2256⟩,⟨(R (R Z3258 u125 125) u128 128),Z7798,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3672,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z973,Z4933,Z973,Z973⟩,⟨Z1805,Z5440,Z1805,Z1805⟩,⟨(R u52 Z2623 52),Z6788,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3880,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),Z5075,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1975 u110 110),(R Z5584 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2825,Z6934,Z2825,Z2825⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4276,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1282,(R Z5220 u124 124),Z1282,Z1282⟩,⟨Z2164,(R (R Z5695 u100 100) u114 114),Z2164,Z2164⟩,⟨(R u121 Z2955 121),Z7268,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z800,(R (R Z4508 u100 100) u124 124),Z800,Z800⟩,⟨(R u95 Z1583 95),Z5341,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u109 Z2336 109),(R Z5868 u124 124),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4668 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u28 Z1617 28),Z5363,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2434,Z6173,Z2434,Z2434⟩⟩,⟨⟨Z268,Z3756,Z268,Z268⟩,⟨(R Z1017 u92 92),(R Z4967 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u52 Z1832 52),Z5474,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2670 52),Z6833,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4132,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R Z5127 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),(R Z5615 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2859,Z7016,Z2859,Z2859⟩⟩,⟨⟨Z657,Z4332,Z657,Z657⟩,⟨(R Z1391 u92 92),(R Z5255 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2222,(R (R Z5741 u114 114) u124 124),Z2222,Z2222⟩,⟨(R u57 Z3031 57),Z7470,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3551,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z904,(R Z4702 u124 124),Z904,Z904⟩,⟨(R u65 Z1703 65),(R Z5388 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6719,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3801,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,(R Z4997 u100 100),Z1060,Z1060⟩,⟨Z1903,(R Z5506 u124 124),Z1903,Z1903⟩,⟨(R u52 Z2689 52),Z6884,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨Z483,Z4196,Z483,Z483⟩,⟨Z1220,(R Z5163 u124 124),Z1220,Z1220⟩,⟨Z2070,(R Z5656 u100 100),Z2070,Z2070⟩,⟨Z2888,Z7113,Z2888,Z2888⟩⟩,⟨⟨Z705,(R Z4416 u124 124),Z705,Z705⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5296 u124 124),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2244,(R Z5784 u124 124),Z2244,Z2244⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7613,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z950,Z4911,Z950,Z950⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5413 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2544 121),Z6753,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3840,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1100 u54 54),(R Z5049 u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1951,(R Z5531 u100 100),Z1951,Z1951⟩,⟨(R Z2766 u125 125),Z6905,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z541 u76 76),Z4249,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u57 Z1239 57),Z5204,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R (R Z5674 u100 100) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),Z7204,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4488 u100 100),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u62 Z1507 62),Z5320,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u12 Z2260 12),(R Z5848 u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3322,Z7823,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3679,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u52 Z977 52),Z4939,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z1815 u100 100),(R Z5445 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2651,Z6793,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),Z3884,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),Z5083,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),(R Z5589 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,Z6947,Z2836,Z2836⟩⟩,⟨⟨(R u12 Z564 12),(R Z4290 u114 114),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u28 Z1302 28),(R Z5233 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2183 u110 110),(R Z5699 u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2962 121),Z7287,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z807 u76 76),(R Z4546 u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u95 Z1588 95),(R Z5346 u114 114),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5923,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,(R Z4679 u114 114),Z875,Z875⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5369,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2439 109),Z6299,(R u109 Z2439 109),(R u109 Z2439 109)⟩⟩,⟨⟨Z288,Z3760,Z288,Z288⟩,⟨(R (R Z1021 u92 92) u116 116),Z4981,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1836,Z5489,Z1836,Z1836⟩,⟨(R u52 Z2675 52),Z6857,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z440,(R Z4144 u100 100),Z440,Z440⟩,⟨Z1197,(R Z5133 u100 100),Z1197,Z1197⟩,⟨Z2030,Z5634,Z2030,Z2030⟩,⟨Z2864,Z7041,Z2864,Z2864⟩⟩,⟨⟨(R Z676 u46 46),(R Z4346 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1399 28),Z5263,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2230,Z5749,Z2230,Z2230⟩,⟨(R u121 Z3055 121),Z7490,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z914 u114 114),Z4712,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1717,Z5400,Z1717,Z1717⟩,⟨Z2487,Z6727,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z314 7),Z3808,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1073,(R Z5010 u124 124),Z1073,Z1073⟩,⟨(R u109 Z1911 109),Z5514,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2735,Z6888,Z2735,Z2735⟩⟩,⟨⟨(R Z487 u76 76),(R Z4208 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1224,(R (R Z5181 u114 114) u124 124),Z1224,Z1224⟩,⟨(R Z2077 u100 100),(R Z5660 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2908,Z7147,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z716 7),(R Z4446 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1416 28),(R Z5302 u114 114),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2248,(R Z5796 u114 114),Z2248,Z2248⟩,⟨(R Z3232 u64 64),Z7662,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3647,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z4922,Z964,Z964⟩,⟨Z1773,(R Z5417 u124 124),Z1773,Z1773⟩,⟨(R u121 Z2551 121),Z6760,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3868,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R Z5056 u124 124),Z1105,Z1105⟩,⟨Z1957,(R Z5549 u124 124),Z1957,Z1957⟩,⟨(R Z2771 u125 125),Z6911,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4260,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u121 Z1268 121),Z5209,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5678 u100 100) u124 124),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2945 57),Z7230,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4495 u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u62 Z1515 62),Z5324,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5855 u114 114) u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3331⟩⟩,⟨⟨⟨Z194,Z3694,Z194,Z194⟩,⟨Z982,Z4945,Z982,Z982⟩,⟨Z1820,(R Z5450 u100 100),Z1820,Z1820⟩,⟨Z2657,Z6807,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z367 71),Z4060,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),Z5089,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z5594 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2847,Z6974,Z2847,Z2847⟩⟩,⟨⟨Z602,Z4298,Z602,Z602⟩,⟨(R (R Z1337 u92 92) u94 94),Z5238,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2189,(R (R Z5703 u100 100) u124 124),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7326,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z811,(R Z4566 u114 114),Z811,Z811⟩,⟨(R u95 Z1592 95),(R Z5350 u124 124),(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨Z2407,Z5969,Z2407,Z2407⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,(R Z4684 u114 114),Z885,Z885⟩,⟨(R u1 Z1672 1),Z5375,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2444,Z6347,Z2444,Z2444⟩⟩,⟨⟨Z293,Z3778,Z293,Z293⟩,⟨Z1030,Z4986,Z1030,Z1030⟩,⟨(R Z1893 u45 45),(R Z5494 u114 114),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u52 Z2679 52),Z6863,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u12 Z454 12),Z4176,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1208,(R Z5142 u114 114),Z1208,Z1208⟩,⟨Z2047,(R (R Z5641 u114 114) u124 124),Z2047,Z2047⟩,⟨Z2869,Z7070,Z2869,Z2869⟩⟩,⟨⟨Z680,Z4360,Z680,Z680⟩,⟨(R u28 Z1403 28),Z5268,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2236,(R Z5755 u114 114),Z2236,Z2236⟩,⟨(R u121 Z3059 121),Z7509,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R Z4722 u124 124),Z938,Z938⟩,⟨Z1729,(R Z5404 u114 114),Z1729,Z1729⟩,⟨(R (R Z2503 u110 110) u128 128),Z6737,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z3823,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,Z5025,Z1077,Z1077⟩,⟨Z1925,(R Z5521 u100 100),Z1925,Z1925⟩,⟨(R Z2744 u54 54),Z6894,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z491,Z4227,Z491,Z491⟩,⟨Z1228,(R Z5192 u124 124),Z1228,Z1228⟩,⟨(R Z2082 u100 100),(R Z5665 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2928 u128 128),Z7163,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4454,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1469 u31 31),Z5309,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u12 Z2252 12),Z5808,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3254,Z7707,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,Z4926,Z969,Z969⟩,⟨Z1790,Z5432,Z1790,Z1790⟩,⟨(R Z2585 u54 54),Z6780,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z338 7),Z3876,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,Z5066,Z1114,Z1114⟩,⟨Z1969,(R (R Z5575 u114 114) u124 124),Z1969,Z1969⟩,⟨(R u126 Z2812 126),Z6920,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4267 u100 100),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u121 Z1276 121),Z5215,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u46 46),(R Z5690 u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2949 121),Z7247,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z788,(R Z4503 u100 100),Z788,Z788⟩,⟨(R u62 Z1520 62),(R Z5328 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5860 u114 114) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3710,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z987 28),Z4953,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u52 Z1824 52),Z5454,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2661 u116 116),Z6813,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z386,Z4084,Z386,Z386⟩,⟨(R u71 Z1158 71),(R Z5100 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z5598,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z6978,Z2851,Z2851⟩⟩,⟨⟨(R u109 Z632 109),(R Z4306 u124 124),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1343 28),(R Z5245 u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2207,(R (R Z5707 u100 100) u124 124),Z2207,Z2207⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7337,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4581 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u95 Z1598 95),(R Z5354 u100 100),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R Z2425 u45 45),Z6031,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4651 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u95 Z1604 95),(R Z5360 u100 100),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u109 Z2431 109),Z6138,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨Z247,Z3722,Z247,Z247⟩,⟨Z999,Z4962,Z999,Z999⟩,⟨Z1829,(R Z5467 u114 114),Z1829,Z1829⟩,⟨(R u52 Z2667 52),Z6823,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4124,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5120,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u71 Z2016 71),Z5610,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2856,Z7010,Z2856,Z2856⟩⟩,⟨⟨Z652,(R Z4322 u100 100),Z652,Z652⟩,⟨(R u95 Z1384 95),(R (R Z5252 u100 100) u114 114),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2219,(R Z5736 u124 124),Z2219,Z2219⟩,⟨(R u57 Z3022 57),Z7428,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z4696,Z895,Z895⟩,⟨(R u65 Z1698 65),Z5383,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z6713,Z2461,Z2461⟩⟩,⟨⟨Z298,Z3795,Z298,Z298⟩,⟨Z1053,(R Z4993 u100 100),Z1053,Z1053⟩,⟨(R u109 Z1899 109),(R Z5501 u124 124),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u52 Z2684 52),Z6869,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨Z472,(R Z4182 u124 124),Z472,Z472⟩,⟨Z1215,Z5158,Z1215,Z1215⟩,⟨Z2058,Z5651,Z2058,Z2058⟩,⟨Z2878,Z7103,Z2878,Z2878⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4376 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5279 u114 114),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2241,(R (R Z5777 u114 114) u124 124),Z2241,Z2241⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7605,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z945,Z4906,Z945,Z945⟩,⟨(R (R Z1759 u100 100) u114 114),Z5409,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2509 57),Z6744,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3830,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1087,(R Z5043 u114 114),Z1087,Z1087⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5528 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2758,Z6900,Z2758,Z2758⟩⟩,⟨⟨Z535,Z4243,Z535,Z535⟩,⟨Z1233,Z5198,Z1233,Z1233⟩,⟨(R u121 Z2112 121),(R (R Z5670 u100 100) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2938 57),Z7198,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4472 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 Z1487 95),Z5316,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u12 Z2257 12),(R Z5839 u114 114),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3318,Z7799,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z164,Z3674,Z164,Z164⟩,⟨(R u52 Z974 52),(R Z4935 u124 124),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1808,(R Z5441 u124 124),Z1808,Z1808⟩,⟨Z2629,Z6789,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z344 7),Z3881,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),(R Z5076 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1976 u110 110),(R Z5586 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2826,Z6939,Z2826,Z2826⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4278,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1288,Z5222,Z1288,Z1288⟩,⟨Z2166,(R (R (R Z5696 u100 100) u114 114) u124 124),Z2166,Z2166⟩,⟨(R u121 Z2956 121),Z7273,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z804,(R Z4531 u114 114),Z804,Z804⟩,⟨(R u95 Z1584 95),Z5342,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u109 Z2339 109),(R Z5869 u124 124),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3503,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z4674 u114 114),Z859,Z859⟩,⟨(R u28 Z1623 28),Z5366,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2435,Z6174,Z2435,Z2435⟩⟩,⟨⟨Z270,Z3757,Z270,Z270⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z4977 u124 124),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1833,(R Z5475 u114 114),Z1833,Z1833⟩,⟨(R u52 Z2671 52),Z6835,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4136,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5128 u100 100),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u71 Z2022 71),Z5616,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2860,Z7018,Z2860,Z2860⟩⟩,⟨⟨Z663,Z4336,Z663,Z663⟩,⟨(R u28 Z1395 28),(R (R Z5256 u100 100) u124 124),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2223,(R Z5742 u114 114),Z2223,Z2223⟩,⟨(R u57 Z3032 57),Z7473,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R Z4703 u124 124),Z907,Z907⟩,⟨(R u65 Z1704 65),(R Z5397 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6723,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z3803,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1067,(R Z4998 u100 100),Z1067,Z1067⟩,⟨(R u109 Z1905 109),(R Z5508 u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u52 Z2690 52),Z6885,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨Z484,Z4199,Z484,Z484⟩,⟨Z1221,(R Z5176 u124 124),Z1221,Z1221⟩,⟨Z2071,(R (R Z5657 u100 100) u114 114),Z2071,Z2071⟩,⟨(R u52 Z2897 52),Z7114,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4422 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1412 28),(R Z5298 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2245,Z5785,Z2245,Z2245⟩,⟨(R u126 Z3204 126),Z7623,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z952,Z4914,Z952,Z952⟩,⟨(R Z1763 u114 114),Z5414,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2547 121),Z6756,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3854,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1101 u54 54),(R Z5052 u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1953,Z5544,Z1953,Z1953⟩,⟨(R Z2767 u125 125),Z6906,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z543 u76 76),Z4250,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u57 Z1242 57),Z5205,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5675 u100 100),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2942 57),Z7207,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z758,(R (R Z4491 u100 100) u114 114),Z758,Z758⟩,⟨(R u62 Z1509 62),(R Z5321 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2261 12),(R Z5850 u124 124),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3325,Z7845,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3689,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z978 28),(R Z4940 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1816 u100 100),(R Z5447 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2652,Z6795,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z364 71),Z3885,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,Z5084,Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z5591 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z6953,Z2839,Z2839⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z4291 u114 114),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1313,(R Z5235 u100 100),Z1313,Z1313⟩,⟨(R Z2185 u110 110),(R (R Z5700 u100 100) u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2963 121),Z7295,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z808,(R Z4547 u124 124),Z808,Z808⟩,⟨(R u95 Z1589 95),Z5347,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z5961,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z879,(R Z4680 u114 114),Z879,Z879⟩,⟨Z1659,(R Z5371 u124 124),Z1659,Z1659⟩,⟨(R u109 Z2440 109),Z6318,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨Z289,Z3762,Z289,Z289⟩,⟨(R (R Z1022 u92 92) u116 116),Z4982,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u52 Z1837 52),Z5490,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2676 52),Z6858,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨Z447,(R Z4167 u114 114),Z447,Z447⟩,⟨Z1203,(R Z5135 u100 100),Z1203,Z1203⟩,⟨Z2041,(R Z5636 u124 124),Z2041,Z2041⟩,⟨Z2865,Z7048,Z2865,Z2865⟩⟩,⟨⟨(R Z677 u46 46),(R Z4348 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5264,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2232,(R Z5750 u124 124),Z2232,Z2232⟩,⟨(R u121 Z3056 121),Z7506,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z915 u114 114),(R Z4714 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1723,(R Z5401 u124 124),Z1723,Z1723⟩,⟨Z2489,Z6731,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z315 7),Z3809,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1074,(R Z5015 u114 114),Z1074,Z1074⟩,⟨(R u109 Z1914 109),(R Z5515 u114 114),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R Z2740 u54 54),Z6889,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R Z488 u76 76),Z4211,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1225,(R Z5185 u124 124),Z1225,Z1225⟩,⟨(R Z2078 u100 100),(R (R Z5661 u100 100) u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2920,Z7148,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z720 7),(R Z4447 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1447,(R Z5305 u124 124),Z1447,Z1447⟩,⟨(R u12 Z2249 12),(R Z5800 u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7663,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3649,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,Z4923,Z966,Z966⟩,⟨Z1787,(R Z5419 u100 100),Z1787,Z1787⟩,⟨(R Z2556 u114 114),Z6761,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 Z332 71),Z3873,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1106,Z5057,Z1106,Z1106⟩,⟨Z1960,(R Z5557 u124 124),Z1960,Z1960⟩,⟨(R u126 Z2800 126),Z6912,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4262,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1270 121),(R Z5210 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5687 u100 100) u114 114),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2946 57),Z7234,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z774,(R Z4496 u100 100),Z774,Z774⟩,⟨(R u62 Z1516 62),(R Z5325 u124 124),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5857 u114 114),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3696,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z983 52),(R Z4946 u114 114),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u52 Z1821 52),(R Z5451 u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2658,Z6810,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z368 71),Z4070,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z5090 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z5595 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z6975,Z2848,Z2848⟩⟩,⟨⟨(R Z625 u45 45),Z4299,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1339 u94 94),(R Z5241 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2194,(R Z5704 u100 100),Z2194,Z2194⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7332,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4567 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u95 Z1594 95),Z5351,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2408,Z5970,Z2408,Z2408⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R (R Z4686 u114 114) u124 124),Z887,Z887⟩,⟨(R u65 Z1689 65),(R Z5376 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2446,Z6386,Z2446,Z2446⟩⟩,⟨⟨Z294,Z3780,Z294,Z294⟩,⟨Z1032,Z4987,Z1032,Z1032⟩,⟨Z1894,(R Z5495 u114 114),Z1894,Z1894⟩,⟨(R u52 Z2680 52),Z6864,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u12 Z456 12),Z4177,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1209,(R Z5146 u124 124),Z1209,Z1209⟩,⟨Z2052,(R Z5645 u124 124),Z2052,Z2052⟩,⟨Z2874,Z7078,Z2874,Z2874⟩⟩,⟨⟨Z683,(R Z4362 u124 124),Z683,Z683⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5270,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2237,(R Z5759 u124 124),Z2237,Z2237⟩,⟨(R u121 Z3060 121),Z7516,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,(R Z4724 u124 124),Z940,Z940⟩,⟨Z1734,(R Z5405 u114 114),Z1734,Z1734⟩,⟨(R (R Z2504 u110 110) u128 128),Z6740,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z3824,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,(R Z5027 u124 124),Z1079,Z1079⟩,⟨Z1928,(R Z5522 u100 100),Z1928,Z1928⟩,⟨Z2748,Z6895,Z2748,Z2748⟩⟩,⟨⟨(R Z492 u76 76),(R Z4231 u114 114),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1229,Z5193,Z1229,Z1229⟩,⟨Z2083,(R (R Z5666 u100 100) u114 114),Z2083,Z2083⟩,⟨(R (R Z2929 u116 116) u128 128),Z7189,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4456,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1470 u31 31),(R Z5310 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2253,(R Z5809 u124 124),Z2253,Z2253⟩,⟨(R u95 Z3255 95),Z7708,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z970,Z4927,Z970,Z970⟩,⟨Z1791,Z5433,Z1791,Z1791⟩,⟨Z2613,Z6782,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z340 7),Z3877,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1115,(R Z5067 u114 114),Z1115,Z1115⟩,⟨(R Z1971 u110 110),(R Z5576 u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z2813 126),Z6925,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4268 u100 100),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u121 Z1277 121),(R Z5216 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2160,(R (R Z5691 u100 100) u124 124),Z2160,Z2160⟩,⟨(R u121 Z2951 121),Z7265,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z794,(R Z4504 u100 100),Z794,Z794⟩,⟨(R u95 Z1580 95),(R Z5334 u114 114),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z5862 u114 114) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3712,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z4954 u100 100),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1825,(R Z5458 u114 114),Z1825,Z1825⟩,⟨(R Z2662 u116 116),Z6814,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z387,Z4111,Z387,Z387⟩,⟨(R u71 Z1161 71),Z5101,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z5601,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2852,Z6979,Z2852,Z2852⟩⟩,⟨⟨(R u109 Z635 109),(R Z4307 u124 124),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1349 28),Z5246,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2210,Z5713,Z2210,Z2210⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7338,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4582 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u95 Z1600 95),(R Z5356 u100 100),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2426,Z6041,Z2426,Z2426⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4654,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u95 Z1605 95),(R (R Z5361 u100 100) u124 124),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨Z2432,Z6154,Z2432,Z2432⟩⟩,⟨⟨Z265,Z3750,Z265,Z265⟩,⟨Z1002,(R Z4964 u124 124),Z1002,Z1002⟩,⟨(R u52 Z1830 52),Z5469,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2668 52),Z6825,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4126,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5121 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),(R Z5611 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2857,Z7011,Z2857,Z2857⟩⟩,⟨⟨Z653,(R Z4324 u100 100),Z653,Z653⟩,⟨(R u95 Z1385 95),(R Z5253 u100 100),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2220,(R Z5738 u114 114),Z2220,Z2220⟩,⟨(R u57 Z3029 57),Z7464,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z901,Z4698,Z901,Z901⟩,⟨(R u65 Z1700 65),(R Z5384 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z6714,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z302 7),Z3799,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1054,(R Z4995 u100 100),Z1054,Z1054⟩,⟨Z1900,(R Z5504 u124 124),Z1900,Z1900⟩,⟨(R u52 Z2685 52),Z6874,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨Z473,(R Z4184 u124 124),Z473,Z473⟩,⟨Z1217,(R Z5159 u114 114),Z1217,Z1217⟩,⟨Z2059,(R Z5652 u124 124),Z2059,Z2059⟩,⟨(R u52 Z2884 52),Z7110,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4399 u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 Z1409 28),Z5281,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2242,(R Z5778 u114 114),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7607,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z947,Z4908,Z947,Z947⟩,⟨(R Z1760 u100 100),(R Z5410 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2512 57),Z6749,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3833,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1088,(R (R Z5045 u114 114) u124 124),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5529 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2761,Z6902,Z2761,Z2761⟩⟩,⟨⟨Z538,(R Z4246 u124 124),Z538,Z538⟩,⟨Z1234,Z5199,Z1234,Z1234⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5671 u100 100),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2939 57),Z7199,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4476 u100 100),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5317,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2258 12),(R (R Z5841 u114 114) u124 124),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3319,Z7808,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z179,Z3675,Z179,Z179⟩,⟨(R u28 Z975 28),Z4936,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1813 u100 100),(R Z5443 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2632,Z6790,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z3882,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),Z5079,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R Z5587 u100 100),Z1977,Z1977⟩,⟨Z2827,Z6942,Z2827,Z2827⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4286,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1299 28),(R Z5223 u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2171,(R (R Z5697 u100 100) u114 114),Z2171,Z2171⟩,⟨(R u121 Z2957 121),Z7274,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z805 u76 76),Z4539,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u95 Z1585 95),Z5343,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5871 u124 124),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z4675 u114 114),Z864,Z864⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5367 u114 114),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2437,Z6175,Z2437,Z2437⟩⟩,⟨⟨Z284,Z3758,Z284,Z284⟩,⟨(R Z1019 u116 116),(R Z4979 u100 100),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u52 Z1834 52),(R Z5479 u124 124),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2672 52),Z6838,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4140,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R Z5129 u100 100),Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z5623 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2862,Z7026,Z2862,Z2862⟩⟩,⟨⟨Z666,Z4342,Z666,Z666⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5257 u100 100),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2224,(R Z5745 u124 124),Z2224,Z2224⟩,⟨(R u57 Z3033 57),Z7475,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z912 u114 114),(R Z4704 u124 124),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1706,Z5398,Z1706,Z1706⟩,⟨(R (R Z2480 u46 46) u64 64),Z6725,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z3805,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1070,(R (R Z5000 u100 100) u124 124),Z1070,Z1070⟩,⟨(R u109 Z1908 109),(R Z5509 u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u52 Z2691 52),Z6886,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨Z485,Z4204,Z485,Z485⟩,⟨Z1222,(R Z5178 u114 114),Z1222,Z1222⟩,⟨Z2072,(R Z5658 u100 100),Z2072,Z2072⟩,⟨(R (R Z2902 u54 54) u64 64),Z7124,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4424 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5299 u114 114),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u12 Z2246 12),(R Z5786 u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7639,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R Z4919 u124 124),Z958,Z958⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5415 u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3861,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1102 u54 54),Z5053,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1954,(R Z5545 u114 114),Z1954,Z1954⟩,⟨(R Z2769 u125 125),Z6909,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z544 u76 76),Z4254,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1248 57),(R Z5206 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z5676 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2943 57),Z7211,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z768,(R (R Z4492 u100 100) u114 114),Z768,Z768⟩,⟨(R u62 Z1510 62),Z5322,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2262 12),(R Z5852 u124 124),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3690,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u52 (R u28 Z979 28) 52),Z4941,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1817,(R (R Z5448 u100 100) u114 114),Z1817,Z1817⟩,⟨Z2655,Z6800,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z365 71),Z4055,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),Z5085,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R (R Z5592 u100 100) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2840,Z6955,Z2840,Z2840⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z4292 u114 114),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1322,Z5236,Z1322,Z1322⟩,⟨(R Z2187 u110 110),(R Z5701 u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7308,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z809 u76 76),(R Z4548 u124 124),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u95 Z1590 95),Z5348,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5962,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R Z4682 u114 114),Z882,Z882⟩,⟨(R u1 Z1663 1),Z5372,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2441 109),Z6323,(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨Z290,Z3763,Z290,Z290⟩,⟨Z1023,Z4984,Z1023,Z1023⟩,⟨(R u52 Z1838 52),Z5491,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2677 52),Z6859,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4168 u114 114),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1205,(R (R Z5136 u100 100) u124 124),Z1205,Z1205⟩,⟨Z2042,(R Z5638 u114 114),Z2042,Z2042⟩,⟨Z2866,Z7049,Z2866,Z2866⟩⟩,⟨⟨(R Z678 u46 46),Z4352,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1401 28),(R Z5266 u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2233,(R Z5752 u124 124),Z2233,Z2233⟩,⟨(R u121 Z3057 121),Z7507,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨Z35,Z3581,Z35,Z35⟩,⟨(R Z916 u114 114),(R Z4715 u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1724,Z5402,Z1724,Z1724⟩,⟨Z2498,Z6733,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z316 7),Z3818,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1075,Z5017,Z1075,Z1075⟩,⟨Z1920,Z5517,Z1920,Z1920⟩,⟨(R Z2741 u54 54),Z6890,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R Z489 u76 76),Z4214,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1226,(R Z5188 u124 124),Z1226,Z1226⟩,⟨(R Z2079 u100 100),(R Z5662 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7153,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4448 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1455,Z5306,Z1455,Z1455⟩,⟨Z2250,(R Z5803 u114 114),Z2250,Z2250⟩,⟨(R (R Z3234 u31 31) u64 64),Z7673,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z967,Z4924,Z967,Z967⟩,⟨Z1788,(R Z5429 u124 124),Z1788,Z1788⟩,⟨(R u52 Z2563 52),Z6763,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3874,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,Z5058,Z1108,Z1108⟩,⟨Z1962,Z5568,Z1962,Z1962⟩,⟨(R u126 Z2806 126),Z6913,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4264,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u121 Z1271 121),Z5211,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,(R Z5688 u100 100),Z2145,Z2145⟩,⟨(R u57 Z2947 57),Z7237,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z777 12),(R Z4499 u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u62 Z1518 62),Z5326,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5858 u114 114) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3707,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 (R u28 Z985 28) 52),Z4948,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1822,(R (R Z5452 u100 100) u124 124),Z1822,Z1822⟩,⟨Z2659,Z6811,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z369 71),Z4072,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),Z5095,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R (R Z5596 u100 100) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2849,Z6976,Z2849,Z2849⟩⟩,⟨⟨(R u109 Z629 109),Z4300,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5243,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2198,(R (R Z5705 u100 100) u124 124),Z2198,Z2198⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7335,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z817 1),Z4574,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u95 Z1595 95),(R Z5352 u100 100),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2411,Z6029,Z2411,Z2411⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z888,(R (R Z4687 u114 114) u124 124),Z888,Z888⟩,⟨(R u65 Z1692 65),Z5378,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2452,Z6478,Z2452,Z2452⟩⟩,⟨⟨Z295,Z3782,Z295,Z295⟩,⟨Z1044,(R Z4989 u124 124),Z1044,Z1044⟩,⟨(R Z1895 u45 45),(R Z5496 u114 114),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u52 Z2681 52),Z6865,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z457,Z4178,Z457,Z457⟩,⟨Z1210,(R Z5151 u114 114),Z1210,Z1210⟩,⟨Z2053,(R Z5648 u124 124),Z2053,Z2053⟩,⟨Z2875,Z7089,Z2875,Z2875⟩⟩,⟨⟨Z689,(R Z4364 u124 124),Z689,Z689⟩,⟨(R u28 Z1405 28),(R Z5271 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2238,Z5770,Z2238,Z2238⟩,⟨(R Z3069 u124 124),Z7518,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,Z4728,Z941,Z941⟩,⟨Z1735,(R (R Z5406 u114 114) u124 124),Z1735,Z1735⟩,⟨(R Z2505 u128 128),Z6741,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z3825,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1081,(R Z5036 u114 114),Z1081,Z1081⟩,⟨Z1931,(R Z5525 u100 100),Z1931,Z1931⟩,⟨Z2749,Z6896,Z2749,Z2749⟩⟩,⟨⟨Z493,(R Z4232 u114 114),Z493,Z493⟩,⟨Z1230,Z5195,Z1230,Z1230⟩,⟨(R u57 Z2086 57),(R Z5667 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7194,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4462 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1472,(R Z5312 u124 124),Z1472,Z1472⟩,⟨Z2254,(R Z5812 u124 124),Z2254,Z2254⟩,⟨(R u95 Z3256 95),Z7723,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R Z4931 u114 114),Z971,Z971⟩,⟨Z1802,(R Z5437 u114 114),Z1802,Z1802⟩,⟨(R u52 Z2619 52),Z6785,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3878,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,(R Z5071 u124 124),Z1118,Z1118⟩,⟨(R Z1972 u110 110),(R Z5582 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z2818 126),Z6926,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4271,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u121 Z1279 121),Z5218,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u46 46),(R (R Z5693 u100 100) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2952 121),Z7266,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z798,(R (R Z4506 u100 100) u124 124),Z798,Z798⟩,⟨(R u95 Z1581 95),(R Z5338 u124 124),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u109 Z2332 109),(R Z5864 u124 124),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3713,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z989 52),Z4955,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u52 Z1826 52),Z5460,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2663 u116 116),Z6817,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4114 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5103 u100 100),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u71 Z2010 71),(R Z5602 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2853,Z6981,Z2853,Z2853⟩⟩,⟨⟨(R u109 Z641 109),(R Z4308 u124 124),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u95 Z1378 95),(R Z5247 u100 100),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2212,Z5714,Z2212,Z2212⟩,⟨Z3018,Z7399,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z845 65),(R Z4584 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u95 Z1601 95),(R (R Z5357 u100 100) u114 114),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 Z2428 109),Z6043,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36153 ok36153)
