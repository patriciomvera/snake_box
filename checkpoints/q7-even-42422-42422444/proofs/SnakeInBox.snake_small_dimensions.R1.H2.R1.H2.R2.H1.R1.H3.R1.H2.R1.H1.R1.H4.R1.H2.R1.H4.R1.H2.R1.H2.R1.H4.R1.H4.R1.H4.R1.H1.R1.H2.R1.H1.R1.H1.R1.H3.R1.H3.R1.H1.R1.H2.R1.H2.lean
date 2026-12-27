import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s41920 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293515) (lf 7969660049559096819724) (lf 90117)) (node (lf 3422871587) (lf 1138778) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 9150666019036560490540) (lf 1597507) (lf 1597507)) (node (lf 127558517031076) (lf 1117024657037197402) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 614411) (lf 3506557) (lf 8191327227616722354196) (lf 614411)) (node (lf 58827831894059) (lf 7084387477402337886232) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 8855473082258443518004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194637) (lf 1130494775867523092) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403111059) (lf 954857688331354156) (lf 7010528451209908797478) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 7527082315773431414812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308436063486623812) (lf 131953610063926) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1126035161941164210) (lf 1130522265135022122) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 84122774184073) (lf 12214951990) (lf 8781650087062056714310) (lf 84122774184073)) (node (lf 3691421721) (lf 7084369473998944649260) (lf 3691421721) (lf 3691421721)) (node (lf 136904298930389) (lf 12885770304) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293455) (lf 7231790284410349322248) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335429) (lf 3359067) (lf 8560027917512914272268) (lf 1335429)) (node (lf 12148056227) (lf 136348770959466) (lf 12148056227) (lf 12148056227)) (node (lf 13758931139) (lf 7527109350565335220276) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777095) (lf 16643981418) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293049477) (lf 918817891967762443) (lf 7453250300183650320406) (lf 95118293049477)) (node (lf 59926672416811) (lf 8855355973274968883224) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793849541) (lf 7822284278442500816950) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192058031) (lf 1130511268676403222) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 819754097556504628) (lf 7453340383171314171946) (lf 99516339626131)) (node (lf 16174817457) (lf 7084387479601361141788) (lf 16174817457) (lf 16174817457)) (node (lf 1761367) (lf 102261695660090) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1130517868430622782) (lf 16577650871) (lf 16577650871))) (node (node (lf 85231410240267290920763402) (lf 954868683447631936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115739) (lf 8264979109117012951084) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844702937114) (lf 126457528238156) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227941) (lf 8781343808202534502408) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3359083) (lf 7969903243938975268876) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 6641602569237720039448) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5973270597) (lf 9150449850652492824628) (lf 5973270597) (lf 5973270597)) (node (lf 9076870067985174806694) (lf 1130494775062216712) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 10201653272) (lf 8191291199919214952470) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 1080947480969560088) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 112162400469046) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107185) (lf 1130514567479771162) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957683957892) (lf 1035926879670681652) (lf 8781532989073698357310) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 9150503880653881835548) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 8486421113790339317824) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 892989) (lf 1130525565549002822) (lf 892989) (lf 892989))) (node (node (lf 10537361549) (lf 1117004867103031372) (lf 10537361549) (lf 10537361549)) (node (lf 4362575925) (lf 918828888023990316) (lf 4362575925) (lf 4362575925)) (node (lf 1835231) (lf 8855446078252865290324) (lf 1835231) (lf 1835231)) (node (lf 3244337) (lf 8781505937789120135176) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3473779) (lf 7305658332095684329492) (lf 188423)) (node (lf 15637815463) (lf 8264952076524132401176) (lf 15637815463) (lf 15637815463)) (node (lf 5973352457) (lf 8265105214304626065460) (lf 5973352457) (lf 5973352457)) (node (lf 16712081641) (lf 1130493675819008012) (lf 16712081641) (lf 16712081641))) (node (node (lf 11879456909) (lf 1008892087766876188) (lf 7969885237237047148570) (lf 11879456909)) (node (lf 12819243183) (lf 6715389547731715719196) (lf 12819243183) (lf 12819243183)) (node (lf 131956429430988) (lf 100062672404534) (lf 131956429430988) (lf 131956429430988)) (node (lf 974931) (lf 1130500274633703462) (lf 974931) (lf 974931))) (node (node (lf 819738705199775878) (lf 954863185621057590) (lf 7969885260326791331908) (lf 819738705199775878)) (node (lf 3691307031) (lf 131951865233436) (lf 3691307031) (lf 3691307031)) (node (lf 6510288981) (lf 9150548936441364922432) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 1130531064315183192) (lf 3514795) (lf 3514795))) (node (node (lf 12953297041) (lf 1008923973604081750) (lf 12953297041) (lf 12953297041)) (node (lf 106115691405487) (lf 1035922479141044268) (lf 106115691405487) (lf 106115691405487)) (node (lf 1013431976714764496) (lf 8855473100950141190230) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277119) (lf 8560226073697495678984) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286727) (lf 3457357) (lf 5682272791614206427148) (lf 286727)) (node (lf 12013838499) (lf 15033171979) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 7084369478396991160372) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616163) (lf 15033253984) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1663115) (lf 702645113813434392) (lf 6125012669280108625942) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 102264782405656) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13624688778) (lf 1116991671688314932) (lf 13624688778) (lf 13624688778)) (node (lf 16175177933) (lf 1130512368053829652) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161240211) (lf 94567328858156) (lf 8191210143922015158310) (lf 14161240211)) (node (lf 106114751783085) (lf 9150395794262824747036) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308436063486509076) (lf 864793389076840506) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023543) (lf 1130507971886301232) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 954865384644313146) (lf 8560226109981379395658) (lf 119307280507017)) (node (lf 8120623129) (lf 819749696221659180) (lf 8120623129) (lf 8120623129)) (node (lf 1117015867454570708) (lf 8855392030659290234956) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211543) (lf 6124994647185017716744) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3490139) (lf 7231889365801174908940) (lf 1335431)) (node (lf 12148121765) (lf 1117024658312331376) (lf 12148121765) (lf 12148121765)) (node (lf 13758931077) (lf 837768493851426868) (lf 13758931077) (lf 13758931077)) (node (lf 131407143526599) (lf 137999045009434) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 963853892201398296) (lf 7305766419586253045782) (lf 7526974222789667537028)) (node (lf 59926672416805) (lf 8265096191712208519192) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 8486367065097252634678) (lf 130306155323589) (lf 130306155323589)) (node (lf 16108085422) (lf 1130522263792844822) (lf 16108085422) (lf 16108085422))) (node (node (lf 117108525703317) (lf 864790093830291508) (lf 7453367404769078444074) (lf 117108525703317)) (node (lf 1466419) (lf 837755299711893532) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 123157785346106) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456473) (lf 1071961172771455038) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85232590957989897410068490) (lf 1035933476740448320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 94905178124558541550665754) (lf 9150422824656682041388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304989) (lf 9150666036628746534988) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 7453232278088559411208) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 8560226075896518934540) (lf 4630618117)) (node (lf 11745419427) (lf 774702704831594520) (lf 11745419427) (lf 11745419427)) (node (lf 7047094343) (lf 8265060178308352278580) (lf 7047094343) (lf 7047094343)) (node (lf 8121032807) (lf 1130512367248523272) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433739) (lf 810733703893778460) (lf 8781623039076013375510) (lf 1433739)) (node (lf 3288719403) (lf 9150593950447406153752) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 8486457137089800208438) (lf 6375989319) (lf 6375989319)) (node (lf 132507057856721) (lf 1130531060154433562) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 30238650343447) (lf 1116991672695062580) (lf 8781541996272953114686) (lf 30238650343447)) (node (lf 3557187605) (lf 116558702215196) (lf 3557187605) (lf 3557187605)) (node (lf 9076798001593970114710) (lf 112163071557696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1941725) (lf 1130522267282505802) (lf 1941725) (lf 1941725))) (node (node (lf 10537312397) (lf 963886877550231636) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 8855355984270085161004) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018385) (lf 126458065109076) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 7969876220142187741192) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3408249) (lf 7305703368091958116372) (lf 1237127)) (node (lf 15637717129) (lf 98966247473176) (lf 15637717129) (lf 15637717129)) (node (lf 12101460473105837752328) (lf 117659824472116) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 61030076801099) (lf 1130507969470382092) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14026940553) (lf 1080949681804935196) (lf 8560226083593100328986) (lf 14026940553)) (node (lf 16040452267) (lf 7822194192156302082076) (lf 16040452267) (lf 16040452267)) (node (lf 131956429430928) (lf 8486511180285328752694) (lf 131956429430928) (lf 131956429430928)) (node (lf 679987) (lf 1130514568285077542) (lf 679987) (lf 679987))) (node (node (lf 963870385950048390) (lf 100064886997046) (lf 7969930296323065118788) (lf 963870385950048390)) (node (lf 105015642841255) (lf 7084360466799689891884) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 105560230543424) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 1130534363923857512) (lf 3227913) (lf 3227913))) (node (node (lf 15100747921) (lf 1117010364392734806) (lf 15100747921) (lf 15100747921)) (node (lf 105565935583414) (lf 11543461932) (lf 105565935583414) (lf 105565935583414)) (node (lf 1859779) (lf 9150666042126304673878) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 8560289124092278980616) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 7674521151578461880332) (lf 548875)) (node (lf 15235080355) (lf 1080990363735162982) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 819754094268170292) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1080990361923174502) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217707533) (lf 810731504870522904) (lf 8191048005539336503318) (lf 42334217707533)) (node (lf 783720904639398026) (lf 8265006119719660945432) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 136351522422836) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 1130525562193559572) (lf 15906480301) (lf 15906480301))) (node (node (lf 46731190542357) (lf 1080958476085461003) (lf 8781559997477323096102) (lf 46731190542357)) (node (lf 132504104607919) (lf 7527091322972686172188) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510599237781) (lf 105565599039546) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798679) (lf 1130517867491098672) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877001) (lf 102263910252602) (lf 8781623070961850581072) (lf 14563877001)) (node (lf 8120705049) (lf 8855256905078282829868) (lf 8120705049) (lf 8120705049)) (node (lf 1117015867454570648) (lf 1008918473160212556) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3326231) (lf 7453160220494521352200) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3375457) (lf 7969786150348663422988) (lf 1597579)) (node (lf 1482917) (lf 16644137080) (lf 1482917) (lf 1482917)) (node (lf 6912925767) (lf 7527136372163099492404) (lf 6912925767) (lf 6912925767)) (node (lf 135805726941351) (lf 138001997799494) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 139275) (lf 1008889888475185176) (lf 8781505945485701529622) (lf 139275)) (node (lf 90673421238059478307602444) (lf 116558433779736) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 105565330604086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946225) (lf 1130493676758532122) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516339626117) (lf 954862086377865268) (lf 8560226092389193351210) (lf 99516339626117)) (node (lf 12282405043) (lf 7527136358968959959068) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 1080966172667363386) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712007896) (lf 1130517868833275972) (lf 16712007896) (lf 16712007896))) (node (node (lf 837755303000948874) (lf 1116998270033264704) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1126004372998078618) (lf 7896071249239915102252) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 8265105231896812109908) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 7010555456314998652936) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 6272568606372032331796) (lf 13221568645)) (node (lf 15503646887) (lf 94568200896536) (lf 15503646887) (lf 15503646887)) (node (lf 7047012361) (lf 9150503893848021368884) (lf 7047012361) (lf 7047012361)) (node (lf 16712016103) (lf 1130525561388253192) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140957193) (lf 864776899690758172) (lf 8560036932408750424090) (lf 1140957193)) (node (lf 3154468903) (lf 126454038577176) (lf 3154468903) (lf 3154468903)) (node (lf 6510223437) (lf 116560447045686) (lf 6510223437) (lf 6510223437)) (node (lf 1085498367919587504) (lf 1130500274499485732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84023517438318590189256710) (lf 12080734260) (lf 8560226103384309628990) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 10469720092) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 954868681233039424) (lf 66526426882133) (lf 66526426882133)) (node (lf 3219847) (lf 1130522267685158992) (lf 3219847) (lf 3219847))) (node (node (lf 4228112411) (lf 1080980467862077524) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244527) (lf 8265096202707324796972) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520556769360) (lf 9150666041026793046100) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277113) (lf 7674737322161552801800) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 7969876226739257507860) (lf 9739988966106397196292)) (node (lf 1044931881714614408) (lf 7822239225953552613400) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 58829174317131) (lf 1080962874132348980) (lf 58829174317131) (lf 58829174317131)) (node (lf 109412288176133265261609034) (lf 936825696159399948) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1204243) (lf 810742500255236140) (lf 7969759141945038684196) (lf 1204243)) (node (lf 8781505959783715651750) (lf 8486276978811053899804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 123157516910646) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 1130531060959739942) (lf 2023635) (lf 2023635))) (node (node (lf 1677910025) (lf 1035927979182309430) (lf 8560199086184591867974) (lf 1677910025)) (node (lf 135801968320663) (lf 810742496966901804) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769369) (lf 1008911876761583680) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 7231754255613330292744) (lf 3195149) (lf 3195149))) (node (node (lf 123155772539024) (lf 14362435670) (lf 123155772539024) (lf 123155772539024)) (node (lf 1581121) (lf 123156845821996) (lf 1581121) (lf 1581121)) (node (lf 15906660549) (lf 15033172058) (lf 15906660549) (lf 15906660549)) (node (lf 3293511) (lf 6124985642184786214924) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 7969687071156861091852) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 15436177510) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 8855256909476329340980) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780391) (lf 131956831289446) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 81000833945388945089052676) (lf 837753097467133963) (lf 8560036930209727168534) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 9150449835259330035736) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 8486340043499488362550) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110620845065368920025317422) (lf 1130494776001740822) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83417800140907063963435012) (lf 11543085067) (lf 7010555475006696325162) (lf 83417800140907063963435012)) (node (lf 106114751766673) (lf 819740901202378780) (lf 106114751766673) (lf 106114751766673)) (node (lf 990910679573217428) (lf 8265096210403906191418) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712130775) (lf 1130534360165761072) (lf 16712130775) (lf 16712130775))) (node (node (lf 50029725442067) (lf 1116994971498381370) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 7527109346167288709164) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 9150593979034708475980) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 8559964864919107715080) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7453376395475658784780) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 7895909108658213191704) (lf 11611185285) (lf 11611185285)) (node (lf 126457193447558) (lf 8265006135112823734324) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266394278) (lf 1130484879457419272) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253963) (lf 1080947482513244184) (lf 8191246163922941165590) (lf 253963)) (node (lf 97318390243469) (lf 8855401009271242670104) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 8486421108292781178934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454063665) (lf 1130500273828397082) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6641530511650192507012) (lf 98965375369268) (lf 8560226095687728234544) (lf 6641530511650192507012)) (node (lf 12550856883) (lf 8855301932278463594524) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 136351925076026) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007675) (lf 1130534361507938372) (lf 1007675) (lf 1007675))) (node (node (lf 1279055281468424212) (lf 963882476215304203) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362575931) (lf 8855301941074556616748) (lf 4362575931) (lf 4362575931)) (node (lf 12913153249393488019486) (lf 1117009263874228308) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326251) (lf 7674701293364533772296) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 7969669061156398088212) (lf 11074183301)) (node (lf 11879637157) (lf 7527082313574408159256) (lf 11879637157) (lf 11879637157)) (node (lf 7047159877) (lf 8486457135990288580660) (lf 7047159877) (lf 7047159877)) (node (lf 16712016103) (lf 666609718919331852) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957257) (lf 963856091224653852) (lf 7969759136447480545306) (lf 5435957257)) (node (lf 7449468967) (lf 9150666008041444212760) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 9150548930943806783542) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974965) (lf 1130517866685792292) (lf 974965) (lf 974965))) (node (node (lf 100615582834835) (lf 864791188308672523) (lf 8781623061066245931070) (lf 100615582834835)) (node (lf 12148048020) (lf 126454307012636) (lf 12148048020) (lf 12148048020)) (node (lf 53332287348761) (lf 8265105220901695832128) (lf 53332287348761) (lf 53332287348761)) (node (lf 3285391) (lf 1044949471014486096) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 14228185172) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893935505438) (lf 116559775957036) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321425) (lf 14362034262) (lf 15101321425) (lf 15101321425)) (node (lf 3522875) (lf 8781541966586139164680) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3391869) (lf 7674755343157132083220) (lf 1138699)) (node (lf 1400875) (lf 819738702179123224) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 1008905279691817012) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941613) (lf 1130531059214909452) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 837764098019508268) (lf 7674701308757696561188) (lf 10134659219)) (node (lf 62125695672337) (lf 94568469331996) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134467) (lf 1080963973644107830) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 1130511270018580522) (lf 2056371) (lf 2056371))) (node (node (lf 48929945329673) (lf 1116992772206690358) (lf 8560226107782356140102) (lf 48929945329673)) (node (lf 1107986125593821334) (lf 8855247897879028072492) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441764505) (lf 9150620994035402981440) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162383) (lf 7969624018563054534664) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 9329000538) (lf 1335331) (lf 1335331)) (node (lf 4362575921) (lf 126455380754476) (lf 4362575921) (lf 4362575921)) (node (lf 15637979301) (lf 15435874394) (lf 15637979301) (lf 15637979301)) (node (lf 3162443) (lf 7231790286609372577804) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 8191020978444014092300) (lf 155653)) (node (lf 6644097059) (lf 1117015861950873696) (lf 6644097059) (lf 6644097059)) (node (lf 4765294659) (lf 131952938975276) (lf 4765294659) (lf 4765294659)) (node (lf 129757540286628) (lf 16107044954) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 1155211) (lf 3539325) (lf 8560262109091584475156) (lf 1155211)) (node (lf 58827831861283) (lf 837753099614896152) (lf 58827831861283) (lf 58827831861283)) (node (lf 112163810721930) (lf 9150620987438333214772) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584194605) (lf 1130496974890811412) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013723795) (lf 963864887317676076) (lf 7453250308979743342630) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 8264952078723155656732) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308436063486623764) (lf 136351656640566) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 991349) (lf 1130525563669954602) (lf 991349) (lf 991349))) (node (node (lf 119307280507029) (lf 864793387331960839) (lf 8781695123058330501190) (lf 119307280507029)) (node (lf 8120623157) (lf 7527091331768779194412) (lf 8120623157) (lf 8120623157)) (node (lf 123709622493337) (lf 9150666030031676768320) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326223) (lf 7305577260705321746440) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597573) (lf 3391835) (lf 8191102043237306908684) (lf 1597573)) (node (lf 1351843) (lf 1106026) (lf 1351843) (lf 1351843)) (node (lf 14295802051) (lf 837768492777685044) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777063) (lf 136355548954736) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552835717) (lf 954846692946640920) (lf 7969759134248457289750) (lf 112711552835717)) (node (lf 24741897609229) (lf 9150503878454858579992) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 7896071254737473241142) (lf 112713566560397) (lf 112713566560397)) (node (lf 16108085478) (lf 1130512368188047382) (lf 16108085478) (lf 16108085478))) (node (node (lf 117108525670547) (lf 837768496066019380) (lf 7674701312056231444522) (lf 117108525670547)) (node (lf 16174686353) (lf 7527109337371195686940) (lf 16174686353) (lf 16174686353)) (node (lf 52232775720983) (lf 1080966172667232314) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 1130522266477199422) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 963875882702389312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 8486340038001930223660) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 1080976068272013388) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162407) (lf 6272640657369000624136) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3391851) (lf 8560199054298754662412) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 7527046284777389129752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047012421) (lf 105565196386356) (lf 7047012421) (lf 7047012421)) (node (lf 1908841) (lf 1130496974085505032) (lf 1908841) (lf 1908841))) (node (node (lf 1187979) (lf 10201686040) (lf 8560226081394077073430) (lf 1187979)) (node (lf 1062944631225090188) (lf 1116976278525394968) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 7896161326730020814902) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074449) (lf 1130517866014703642) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822230220957885309060) (lf 98965375500340) (lf 7674737351848366751806) (lf 7822230220957885309060)) (node (lf 6863008549520194945170) (lf 112160655638556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 918839884214009920) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711434936395595836) (lf 1130531063107223622) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 14832345243) (lf 13691314252) (lf 14832345243) (lf 14832345243)) (node (lf 4362575917) (lf 8265060173910305767468) (lf 4362575917) (lf 4362575917)) (node (lf 15034212566) (lf 9150593983432754987092) (lf 15034212566) (lf 15034212566)) (node (lf 3309873) (lf 7305793433487435923464) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3506547) (lf 7674593213570546450452) (lf 319495)) (node (lf 15637733513) (lf 8486313005409049673752) (lf 15637733513) (lf 15637733513)) (node (lf 7047094281) (lf 8486466143189543338036) (lf 7047094281) (lf 7047094281)) (node (lf 61030211084363) (lf 1130494775330652172) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 14026940557) (lf 1035913685531148316) (lf 7674755346455666966554) (lf 14026940557)) (node (lf 16040468655) (lf 6862963500321660567580) (lf 16040468655) (lf 16040468655)) (node (lf 123159329734800) (lf 1080963973643976758) (lf 123159329734800) (lf 123159329734800)) (node (lf 974899) (lf 1130507971215212582) (lf 974899) (lf 974899))) (node (node (lf 963853893275631750) (lf 954863185889493046) (lf 8191246189211708604484) (lf 963853893275631750)) (node (lf 34638307680295) (lf 136349911810076) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 117660629778496) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 1130534362850115672) (lf 3383707) (lf 3383707))) (node (node (lf 15100780689) (lf 1035945568885194763) (lf 15100780689) (lf 15100780689)) (node (lf 106115691372719) (lf 94565114265644) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 126458199326806) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 8191327221019652587528) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548871) (lf 3490125) (lf 6272568601973985820684) (lf 548871)) (node (lf 15235063971) (lf 15033524320) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 7527091336166825705524) (lf 13624713411) (lf 13624713411)) (node (lf 65428391796839) (lf 9150666047623862812768) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1155085) (lf 702645106632753163) (lf 6493947550754970746902) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 7527136356769936703512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 12080463924) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 1130514567077117972) (lf 16175177901) (lf 16175177901))) (node (node (lf 7748434236364146507923) (lf 1008900883859898412) (lf 8560145025396877279270) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 98966515908636) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 8265006138411358617658) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 1130511270421233712) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876937) (lf 954865381221548043) (lf 8560262138778398425162) (lf 10268876937)) (node (lf 4362510361) (lf 8264961094718503436332) (lf 4362510361) (lf 4362510361)) (node (lf 1008925627905638552) (lf 9150539935839179931724) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227927) (lf 7010438362724686807048) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3539291) (lf 7453250294686092181516) (lf 1597575)) (node (lf 11611185285) (lf 16107266160) (lf 11611185285) (lf 11611185285)) (node (lf 14295801989) (lf 8855274923874838855732) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526567) (lf 137999850315814) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046280383705464964) (lf 963853888912556043) (lf 7969849206241004863510) (lf 7527046280383705464964)) (node (lf 33538393350157) (lf 954846691000483864) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 864791191127326774) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436235950) (lf 1130525562327777302) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 99516071190661) (lf 918833289358835764) (lf 8560181056392919564330) (lf 99516071190661)) (node (lf 3691421747) (lf 8855274910680699322396) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1035930175990972474) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712122600) (lf 1130534361105285182) (lf 16712122600) (lf 16712122600))) (node (node (lf 102814874558611) (lf 105562445267008) (lf 102814874558611) (lf 102814874558611)) (node (lf 94905178115550791936065562) (lf 102266124582956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832804045) (lf 131955086458956) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 8781397851398063046664) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3260783) (lf 8781587004781436207116) (lf 9463472261)) (node (lf 12282290339) (lf 8486276976612030644248) (lf 12282290339) (lf 12282290339)) (node (lf 5436399625) (lf 8486421107193269551156) (lf 5436399625) (lf 5436399625)) (node (lf 8121098345) (lf 1130514566271811592) (lf 8121098345) (lf 8121098345))) (node (node (lf 1433735) (lf 810733704162213916) (lf 6272640667264605274138) (lf 1433735)) (node (lf 3288719399) (lf 123155503644696) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 954863183674900534) (lf 7449731143) (lf 7449731143)) (node (lf 132507057660081) (lf 1130534358689366042) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47830836387863) (lf 1116991672963498036) (lf 7969903271426765963326) (lf 47830836387863)) (node (lf 4094074901) (lf 8855401011470265925660) (lf 4094074901) (lf 4094074901)) (node (lf 1777753) (lf 7896161332227578953792) (lf 1777753) (lf 1777753)) (node (lf 16779149532) (lf 1130525565817438282) (lf 16779149532) (lf 16779149532))) (node (node (lf 14832345237) (lf 963886874261880843) (lf 14832345237) (lf 14832345237)) (node (lf 4094009373) (lf 9150503889449974857772) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315920) (lf 1080980466318524500) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522869) (lf 8191237149027105013768) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3424633) (lf 7305793440084505690132) (lf 1368199)) (node (lf 15637815433) (lf 6863008534118911098904) (lf 15637815433) (lf 15637815433)) (node (lf 12101532535098593280008) (lf 1008905279020679220) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 61030076801067) (lf 891789700288266252) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1450129) (lf 1116978478823964700) (lf 8191327230915257237530) (lf 1450129)) (node (lf 12819226791) (lf 7895981168451274506268) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1008906379203444790) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 1130517866820010022) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 1008906381149601846) (lf 8191291225207982391364) (lf 1253401)) (node (lf 100617327796375) (lf 7527082324569524437036) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 1080969471202115648) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 5460866824533992112136) (lf 3260681) (lf 3260681))) (node (node (lf 15101075609) (lf 1117010364661170262) (lf 15101075609) (lf 15101075609)) (node (lf 105565935583406) (lf 1008900881645305900) (lf 105565935583406) (lf 105565935583406)) (node (lf 1859747) (lf 131955757547606) (lf 1859747) (lf 1859747)) (node (lf 3211591) (lf 5534689831825006821388) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 7969669056758351577100) (lf 286739)) (node (lf 12013887651) (lf 1117019160754192486) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 8264961099116549947444) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365639) (lf 1117019159479009382) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 42333143932933) (lf 810731505138958360) (lf 8191093041535610290198) (lf 42333143932933)) (node (lf 837765199746654346) (lf 8486367048604578218008) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388872717) (lf 7084387493895012302902) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1130534358286712852) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 1080958477897957420) (lf 8191291208715307974694) (lf 46732801155093)) (node (lf 12953460909) (lf 7822239228152575868956) (lf 12953460909) (lf 12953460909)) (node (lf 119311307415701) (lf 918836584605384762) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 1130522265537675312) (lf 7986798647) (lf 7986798647))) (node (node (lf 972861642219094152) (lf 102263910383674) (lf 8560289163674697580624) (lf 972861642219094152)) (node (lf 1405158271735988248) (lf 9150404810258172526636) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1117015867454554264) (lf 1117004865827717196) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195163) (lf 7674521149379438624776) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3408225) (lf 8560081960708442816524) (lf 1335443)) (node (lf 1351813) (lf 6346382606463792283672) (lf 1351813) (lf 1351813)) (node (lf 98531217821735768159698950) (lf 7822284277342989189172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 138002266234954) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 139271) (lf 1008889888743620632) (lf 7305793441184017317910) (lf 139271)) (node (lf 97318390292645) (lf 8265105198911463276568) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 7896125297933001785398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913489) (lf 1130494776270176282) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525670533) (lf 963869285364187188) (lf 8191327239711350259754) (lf 117108525670533)) (node (lf 12550840499) (lf 7822284264148849655836) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 1116994970223198266) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056315) (lf 1130522266879852612) (lf 2056315) (lf 2056315))) (node (node (lf 102264984453258) (lf 12886007872) (lf 102264984453258) (lf 102264984453258)) (node (lf 1126004372998013082) (lf 864785692495446060) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690034775) (lf 963886875604074580) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 7305703361494888349704) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 7010438369321756573716) (lf 10000375941)) (node (lf 127005875298467) (lf 6715425574329711493144) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352517) (lf 112162266251316) (lf 5973352517) (lf 5973352517)) (node (lf 1908967) (lf 1130531058946473992) (lf 1908967) (lf 1908967))) (node (node (lf 3288473613) (lf 918820090991050763) (lf 6494019610548032061466) (lf 3288473613)) (node (lf 4228243499) (lf 1080947480969691160) (lf 4228243499) (lf 4228243499)) (node (lf 7583965261) (lf 8265105215404137693238) (lf 7583965261) (lf 7583965261)) (node (lf 1085498367919390896) (lf 1130507971080994852) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84023517546404981246148614) (lf 837769590141796359) (lf 8781587032269226901566) (lf 84023517546404981246148614)) (node (lf 12148162724) (lf 9150593952646429409308) (lf 12148162724) (lf 12148162724)) (node (lf 48934106603545) (lf 8855392024062220468288) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227907) (lf 999913474338046032) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 1080980468130512980) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148527) (lf 954857686116761644) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321437) (lf 131955623329876) (lf 15101321437) (lf 15101321437)) (node (lf 3309881) (lf 7969885227341442498568) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10268778629) (lf 3187075) (lf 7674737328758622568468) (lf 10268778629)) (node (lf 127554490237064) (lf 819738701105381400) (lf 127554490237064) (lf 127554490237064)) (node (lf 50032947060803) (lf 1116991671688183860) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261609002) (lf 1130517865075179532) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1543675923) (lf 819749699241558060) (lf 8560054952304818077732) (lf 1543675923)) (node (lf 1450033) (lf 774704904928591900) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1035927976967716918) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 1130534359494672422) (lf 2023603) (lf 2023603))) (node (node (lf 48929945346057) (lf 100064887128118) (lf 8781560015069509140550) (lf 48929945346057)) (node (lf 855784546461073558) (lf 8264952087519248678956) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901657) (lf 8855446067257749012544) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 7305541231908302716936) (lf 3244301) (lf 3244301))) (node (node (lf 123158188490904) (lf 123154631229530) (lf 123158188490904) (lf 123158188490904)) (node (lf 4362592317) (lf 1035922479409578028) (lf 4362592317) (lf 4362592317)) (node (lf 15235326117) (lf 126450951569498) (lf 15235326117) (lf 15235326117)) (node (lf 3342663) (lf 6272559594774731063308) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 8781343810401557757964) (lf 1106053)) (node (lf 1315075282931302404) (lf 131948912394247) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1613893) (lf 9150404814656219037748) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 136354877866086) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 837753102903230488) (lf 6494019608349008805910) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 105563317338136) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531337228) (lf 837769593363054646) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13503521126143666798638) (lf 1130496975025029142) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 86321931657363) (lf 11543863340) (lf 7453277332776530870314) (lf 86321931657363)) (node (lf 132504104607917) (lf 8855256896282189807644) (lf 132504104607917) (lf 132504104607917)) (node (lf 972894631594852500) (lf 9150539925943575281722) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130743) (lf 1130511271360757822) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738724379) (lf 12483354682) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638710399019) (lf 7822257251347178405932) (lf 34638710399019) (lf 34638710399019)) (node (lf 50033349713947) (lf 123158993305676) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440925) (lf 7010456377123196321800) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3359079) (lf 7674737324360576057356) (lf 1089541)) (node (lf 12148056197) (lf 8855139800492854706200) (lf 12148056197) (lf 12148056197)) (node (lf 126458200121478) (lf 8486367063997741006900) (lf 126458200121478) (lf 126458200121478)) (node (lf 8781695141208057757862) (lf 1130485978969063432) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385055) (lf 1080947482781679640) (lf 8560181045397803286550) (lf 385055)) (node (lf 130303739076749) (lf 9150548914451132366872) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 918834386655871030) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488510992464) (lf 1130507970409906202) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7822122132367603810436) (lf 1008905281637974068) (lf 8781587024572645507120) (lf 7822122132367603810436)) (node (lf 12282388643) (lf 9150449837458353291292) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 7822338327135587500096) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056379) (lf 1130514570432561222) (lf 2056379) (lf 2056379))) (node (node (lf 10478020865789331144716) (lf 112159514902604) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094124085) (lf 9150449846254446313516) (lf 4094124085) (lf 4094124085)) (node (lf 12913148743045081579550) (lf 14227816532) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457325) (lf 7969849198544423469064) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 6272586620770541846548) (lf 13221666949)) (node (lf 11208532105) (lf 7822230218754297856024) (lf 11208532105) (lf 11208532105)) (node (lf 5973254153) (lf 8855392017465150701620) (lf 5973254153) (lf 5973254153)) (node (lf 16712081641) (lf 1130484879725854732) (lf 16712081641) (lf 16712081641))) (node (node (lf 5436219409) (lf 963856087935844363) (lf 8781415875692177211418) (lf 5436219409)) (node (lf 7449600047) (lf 131951596797976) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 117659958689846) (lf 132506252353741) (lf 132506252353741)) (node (lf 958563) (lf 1130525563267301412) (lf 958563) (lf 958563))) (node (node (lf 118207768879251) (lf 864791193341919286) (lf 8560289153779092930622) (lf 118207768879251)) (node (lf 1499191) (lf 1116978477548781596) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 8486466149786613104704) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 1130531063778312272) (lf 3318163) (lf 3318163))) (node (node (lf 10537345169) (lf 14227767307) (lf 10537345169) (lf 10537345169)) (node (lf 11732417495893667069982) (lf 963864884297777196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305049) (lf 1008923971389489238) (lf 15101305049) (lf 15101305049)) (node (lf 3162431) (lf 7674755336560062316552) (lf 3162431) (lf 3162431)))) (node (node (node (lf 106507) (lf 3416479) (lf 7969930269934786052116) (lf 106507)) (node (lf 58827026571307) (lf 8855256894083166552088) (lf 58827026571307) (lf 58827026571307)) (node (lf 99739700883462732043010058) (lf 8855446060660679245876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194667) (lf 1130534357749841932) (lf 7584194667) (lf 7584194667))) (node (node (lf 10403094675) (lf 864785690750451719) (lf 7674737337554715590692) (lf 10403094675)) (node (lf 62126769446929) (lf 6715425576528734748700) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134419) (lf 1116992771199942710) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1130512369530224682) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 1116992772475125814) (lf 8191327255104513048646) (lf 5972893717)) (node (lf 1107989974220062870) (lf 9150395803058917769260) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930391) (lf 126456722931776) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211535) (lf 8559919828922833928200) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 136348770959450) (lf 2617548835) (lf 2617548835)) (node (lf 1441187619047702576) (lf 1080958476085968940) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906414757) (lf 131948912394330) (lf 15906414757) (lf 15906414757)) (node (lf 3195211) (lf 7305577262904345001996) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 8559955859918876213260) (lf 286725)) (node (lf 11208532131) (lf 1117015862219309152) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 136350985551916) (lf 5033730115) (lf 5033730115)) (node (lf 129757942939812) (lf 16643981402) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1269899) (lf 3383707) (lf 8781623037976501747732) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 837753100688637976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13691871370) (lf 126455917625396) (lf 13691871370) (lf 13691871370)) (node (lf 7315497005) (lf 1130500273425743892) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 963864884028997643) (lf 7969759143044550311974) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 8486313007608072929308) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 102762974708232082422267924) (lf 7527136375461634375738) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958549) (lf 1130531061228175402) (lf 958549) (lf 958549))) (node (node (lf 10268893321) (lf 864793392365174842) (lf 7969930299621600002122) (lf 10268893321)) (node (lf 4362526745) (lf 7822239236948668891180) (lf 4362526745) (lf 4362526745)) (node (lf 136903762026649) (lf 131954281152576) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195157) (lf 7674512142180183867400) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138823) (lf 3440987) (lf 6494019602851450667020) (lf 1138823)) (node (lf 11611185315) (lf 868363) (lf 11611185315) (lf 11611185315)) (node (lf 14295867589) (lf 8264979113515059462196) (lf 14295867589) (lf 14295867589)) (node (lf 135805324288199) (lf 137998105485324) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552966797) (lf 954846689523597323) (lf 8191120063133374562326) (lf 112711552966797)) (node (lf 33538124898317) (lf 112160387203096) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871693) (lf 864791190053584950) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436235950) (lf 1130514567211335702) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117110136283283) (lf 864790093561856052) (lf 8560145027595900534826) (lf 117110136283283)) (node (lf 132504104607889) (lf 7822257242551085383708) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106488855) (lf 1116994970223067194) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032793) (lf 1130525565012131902) (lf 8121032793) (lf 8121032793))) (node (node (lf 85232590957989897477251082) (lf 105562445135936) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 32439015923739) (lf 837764095804915756) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 1117004865827848268) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 7010510420318724866056) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3441003) (lf 7969930265536739541004) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 7822194189957278826520) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4765294601) (lf 7896125296833490157620) (lf 4765294601) (lf 4765294601)) (node (lf 66528037642343) (lf 1130500272620437512) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187975) (lf 774704900767711243) (lf 8191327228716233981974) (lf 1187975)) (node (lf 1062946280693858444) (lf 10201284632) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 954863182601158710) (lf 6375989323) (lf 6375989323)) (node (lf 132507192074417) (lf 1130522264061280282) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 1080962875676033076) (lf 7969885257028256448574) (lf 1237015)) (node (lf 1482805) (lf 8855392004271011168284) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 8855355995265201438784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056429) (lf 1130534361642156102) (lf 2056429) (lf 2056429))) (node (node (lf 86322065875085) (lf 13690830859) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575901) (lf 8486421102795223040044) (lf 4362575901) (lf 4362575901)) (node (lf 1827030) (lf 123159530176596) (lf 1827030) (lf 1827030)) (node (lf 3375413) (lf 7453367386077380771848) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3252619) (lf 8781397857995132813332) (lf 581639)) (node (lf 11879620745) (lf 8855247886883911794712) (lf 11879620745) (lf 11879620745)) (node (lf 7047159817) (lf 8855401024664405458996) (lf 7047159817) (lf 7047159817)) (node (lf 61030211084331) (lf 1130496974353940492) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187977) (lf 85771235967004) (lf 7969903251635556663322) (lf 1187977)) (node (lf 11745452199) (lf 7084324429206577840156) (lf 11745452199) (lf 11745452199)) (node (lf 131955422757008) (lf 1116992771199811638) (lf 131955422757008) (lf 131955422757008)) (node (lf 1007699) (lf 1130511269750145062) (lf 1007699) (lf 1007699))) (node (node (lf 7896026202252887867526) (lf 963870384875814966) (lf 8560181070686570725444) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 6715425585324827770924) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 1008911876090445888) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 1130531064717836382) (lf 3178761) (lf 3178761))) (node (node (lf 15101075613) (lf 1035945571368353878) (lf 15101075613) (lf 15101075613)) (node (lf 105015911309487) (lf 1080958476085837868) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181492323) (lf 1117010363385987158) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 8560262102494514708488) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 7231799293808627335180) (lf 155659)) (node (lf 11476983971) (lf 126450951569415) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 7822239241346715402292) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 131956428636256) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 24740152582149) (lf 702645114081869848) (lf 7010456384819777716246) (lf 24740152582149)) (node (lf 102815948431523) (lf 7822284261949826400280) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 9150666023434607001652) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941709) (lf 1130517865612050452) (lf 1941709) (lf 1941709))) (node (node (lf 1220629) (lf 1035922481624170540) (lf 7453376409769309945894) (lf 1220629)) (node (lf 12953460911) (lf 6863008536317934354460) (lf 12953460911) (lf 12953460911)) (node (lf 117112149942421) (lf 864793390150582330) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 1130512369932877872) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877013) (lf 963872580610506763) (lf 8191327260602071187536) (lf 14563877013)) (node (lf 8120705077) (lf 8486322023603420708908) (lf 8120705077) (lf 8120705077)) (node (lf 9150593986187843240088) (lf 116561923440716) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3277079) (lf 7231799291609604079624) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3277151) (lf 7969759128750899150860) (lf 1204363)) (node (lf 1417381) (lf 16644104312) (lf 1417381) (lf 1417381)) (node (lf 954875284410613892) (lf 9150422829054728552500) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127008828350631) (lf 138000521404464) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980976582794) (lf 83568923705355) (lf 8191210135125922136086) (lf 7527046286980976582794)) (node (lf 90673421238059478307651596) (lf 8855392002071987912728) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 8855301946572114755638) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040902830) (lf 1130531059885998102) (lf 16040902830) (lf 16040902830))) (node (node (lf 117108257235077) (lf 954862086109429812) (lf 8781541985277836836906) (lf 117108257235077)) (node (lf 3959857203) (lf 9150422815860589019164) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 8855473085556978401338) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712122584) (lf 1130512371275055172) (lf 16712122584) (lf 16712122584))) (node (node (lf 85772310036618) (lf 1080969473014235200) (lf 85772310036618) (lf 85772310036618)) (node (lf 105015911211163) (lf 7527136367765052981292) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 136353133035596) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 7010528434717234380808) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 8191327223218675843084) (lf 10000343173)) (node (lf 12282355879) (lf 774702705905336344) (lf 12282355879) (lf 12282355879)) (node (lf 7047159879) (lf 918833287144243252) (lf 7047159879) (lf 7047159879)) (node (lf 1621361844068098150) (lf 1130517864806744072) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 95667176423558) (lf 819740903148535836) (lf 7969741122048971030554) (lf 95667176423558)) (node (lf 4228259887) (lf 8855473066865280729112) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 8855392018564662329398) (lf 7449862223) (lf 7449862223)) (node (lf 132506789224625) (lf 1130494776941264932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47832447000599) (lf 12080701492) (lf 8560199081786545356862) (lf 47832447000599)) (node (lf 3557072917) (lf 117658213859356) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 8265096213702441074752) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 1130531063375659082) (lf 3187075) (lf 3187075))) (node (node (lf 990878240020267148) (lf 1008922873824018516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 112161729380396) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 1117009263874359380) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178809) (lf 8560172030501967134728) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1630343) (lf 3449251) (lf 7453367392674450538516) (lf 1630343)) (node (lf 96768164659336) (lf 7084369463003828371480) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663051) (lf 1035926877187555380) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 1130512367516958732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1712273) (lf 10470088732) (lf 8781623041275036631066) (lf 1712273)) (node (lf 16040452263) (lf 774704903854850076) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 8855446061760190873654) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 1130522264866586662) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 1008906381418037302) (lf 8560226106682844512324) (lf 13745439023113)) (node (lf 105015642742935) (lf 7822230229749414133804) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 1116998268757950528) (lf 8120967257) (lf 8120967257)) (node (lf 3293449) (lf 5534653800828964536328) (lf 3293449) (lf 3293449))) (node (node (lf 15101075601) (lf 14362402902) (lf 15101075601) (lf 15101075601)) (node (lf 105565935550638) (lf 8855446056262632734764) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007363) (lf 136353804124246) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 5682263784414951669772) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 8191029985643268849676) (lf 548883)) (node (lf 15235113123) (lf 15436144742) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 8486322028001467220020) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365607) (lf 15435907174) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 42334217805837) (lf 819738704125280280) (lf 7305658333195195957270) (lf 42334217805837)) (node (lf 837764100167843978) (lf 864774698452910104) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12249124497688531386436) (lf 7822257256844736544822) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856929895) (lf 1130488178931875862) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46731190509573) (lf 1116987274916986924) (lf 8191327237512327004198) (lf 46731190509573)) (node (lf 11879686289) (lf 7896026204447548293148) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 918836585679126586) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 1130525564072607792) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 1080966174210916410) (lf 8781650092559614853200) (lf 1269787)) (node (lf 1405189058732671000) (lf 100067101294636) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 52232909905995) (lf 13690945612) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244315) (lf 7969669054559328321544) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3440993) (lf 7674701295563557027852) (lf 1597587)) (node (lf 99517413499013) (lf 6641530511643681980440) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044291) (lf 7896071253637961613364) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 138003608412254) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253969) (lf 1035911486239457304) (lf 7453367393773962166294) (lf 253969)) (node (lf 97318390292621) (lf 8486466127796380549144) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 918834385582129206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913457) (lf 765696606900404250) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136348821) (lf 963869282075574283) (lf 8560262121186212380714) (lf 117110136348821)) (node (lf 12148170915) (lf 8265006121918684200988) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 12483117114) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007723) (lf 1130525565414785092) (lf 1007723) (lf 1007723))) (node (node (lf 1286173) (lf 12885426187) (lf 1286173) (lf 1286173)) (node (lf 1126002723126591642) (lf 8265006130714777223212) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 105784551419033653416149022) (lf 8855401042256591503444) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 7305766411889671651336) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 7305586274501646270484) (lf 11074117765)) (node (lf 127005875364007) (lf 6862999526919656341528) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094341) (lf 7896161325630509187124) (lf 7047094341) (lf 7047094341)) (node (lf 136905372803303) (lf 1130534357481406472) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957261) (lf 954848891969896476) (lf 7010528444612839030810) (lf 5435957261)) (node (lf 7449468971) (lf 1116976278525526040) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 8486466144289054965814) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367650955440) (lf 1130512369127571492) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 84023517546408279848181766) (lf 837769595577647158) (lf 8191327250706466537534) (lf 84023517546408279848181766)) (node (lf 12148162708) (lf 123155772080156) (lf 12148162708) (lf 12148162708)) (node (lf 6510288983) (lf 9150539929242110165056) (lf 6510288983) (lf 6510288983)) (node (lf 3252619) (lf 1130525566220091472) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 1117009264881107028) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148511) (lf 8855392013067104190508) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025179345) (lf 136353669906516) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 8191246156226359771144) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10268844169) (lf 3219847) (lf 7969885233938512265236) (lf 10268844169)) (node (lf 127555161342088) (lf 8264961083723387158552) (lf 127555161342088) (lf 127555161342088)) (node (lf 58829979623499) (lf 12080332852) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261412394) (lf 1130522263121756172) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1812111379) (lf 819749699509993516) (lf 7969786163542802956324) (lf 1812111379)) (node (lf 62125695688749) (lf 8855211860285916020764) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916739) (lf 8855473083357955145782) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 1130500274902138922) (lf 2056419) (lf 2056419))) (node (node (lf 5972893719) (lf 1080963975187660854) (lf 7969930297422576746566) (lf 5972893719)) (node (lf 1107989974220161190) (lf 8486313016404165951532) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509781) (lf 9150593972437638709312) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260685) (lf 7453115184498247565320) (lf 3260685) (lf 3260685))) (node (node (lf 123158188490896) (lf 126453166162010) (lf 123158188490896) (lf 123158188490896)) (node (lf 35738356260913) (lf 8855473077860397006892) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906709701) (lf 1080990361923141722) (lf 15906709701) (lf 15906709701)) (node (lf 3408201) (lf 6493920523659648335884) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 7674584201973245181964) (lf 1138821)) (node (lf 1315079680977813508) (lf 131948912394251) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 5704884293) (lf 100067638165556) (lf 5704884293) (lf 5704884293)) (node (lf 108203214782563847118798918) (lf 1117024657037197418) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017453136398098442) (lf 864774700399067160) (lf 7010528442413815775254) (lf 81000834017453136398098442)) (node (lf 33538393350187) (lf 7896125281440327368728) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082885) (lf 102266795671606) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143398363182) (lf 1130500273559961622) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516071190675) (lf 819754097288069172) (lf 7969786166841337839658) (lf 99516071190675)) (node (lf 132503030833297) (lf 9150404801462079504412) (lf 132503030833297) (lf 132503030833297)) (node (lf 990909030104334484) (lf 116560715481146) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 1130512370872401982) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738740763) (lf 12483387450) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399003) (lf 7896044227642150830124) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844703002698) (lf 1035940071595622476) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522845) (lf 7305604282303086018568) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3457383) (lf 7969885229540465754124) (lf 872488965)) (node (lf 1368103) (lf 9150287705672744402968) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 864790091615698996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076843046387410583718) (lf 1130488177992351752) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647199) (lf 1116976279532273688) (lf 7674755344256643710998) (lf 647199)) (node (lf 792728653582860428) (lf 117657945423896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 8855355989767643299894) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488510992432) (lf 1130511268944838682) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7822230220957885309074) (lf 1008905281906409524) (lf 8191327243009885143088) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 105563585773596) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 7896125303430559924288) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007677) (lf 1130517868967493702) (lf 1007677) (lf 1007677))) (node (node (lf 1279055281468375052) (lf 112159515033676) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4094124077) (lf 105564659515436) (lf 4094124077) (lf 4094124077)) (node (lf 15034212566) (lf 8486511196778003169364) (lf 15034212566) (lf 15034212566)) (node (lf 3178801) (lf 8191210127429340741640) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3506545) (lf 7969687075554907602964) (lf 13221798021)) (node (lf 15637733541) (lf 7896017195049270280216) (lf 15637733541) (lf 15637733541)) (node (lf 7046995977) (lf 9150539922645040398388) (lf 7046995977) (lf 7046995977)) (node (lf 1974505) (lf 1130485979237498892) (lf 1974505) (lf 1974505))) (node (node (lf 9731940489) (lf 85767946993675) (lf 7453340374375221149722) (lf 9731940489)) (node (lf 11879702699) (lf 136349643374616) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 1008906378532306998) (lf 132505178579089) (lf 132505178579089)) (node (lf 958547) (lf 1130534359360454692) (lf 958547) (lf 958547))) (node (node (lf 118209782161559) (lf 918834388602028086) (lf 8781695118660283990078) (lf 118209782161559)) (node (lf 4228309031) (lf 10469851164) (lf 4228309031) (lf 4228309031)) (node (lf 5973401625) (lf 963875880487796800) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 1130534362313244752) (lf 3449251) (lf 3449251))) (node (node (lf 12953297049) (lf 14228217940) (lf 12953297049) (lf 12953297049)) (node (lf 11732412989545260630046) (lf 9150548925446248644652) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305041) (lf 9150593984532266614870) (lf 15101305041) (lf 15101305041)) (node (lf 3211583) (lf 7969930263337716285448) (lf 3211583) (lf 3211583)))) (node (node (node (lf 221195) (lf 3441021) (lf 8191291198819703324692) (lf 221195)) (node (lf 58827831877675) (lf 9150404799263056248856) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 9150593965840568942644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 1130485979774369812) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013707411) (lf 864785695783780396) (lf 8560262117887677497380) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 6862999529118679597084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 963886882651390098) (lf 12214681654) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1859763) (lf 1130514568553513002) (lf 1859763) (lf 1859763))) (node (node (lf 5972893705) (lf 12214919222) (lf 8560262136579375169606) (lf 5972893705)) (node (lf 9076653868811560468630) (lf 98967589650476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 1080969471202246720) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244303) (lf 5534689829625983565832) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 1106010) (lf 2885984291) (lf 2885984291)) (node (lf 12953575601) (lf 1116987273641803820) (lf 12953575601) (lf 12953575601)) (node (lf 129757943185604) (lf 136347495776346) (lf 129757943185604) (lf 129757943185604)) (node (lf 3244363) (lf 7453151215494289850380) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 8781316788803793485836) (lf 548869)) (node (lf 11476967587) (lf 15033491552) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 6863008549512073887796) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 126458870415456) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 136348770959367) (lf 6051225692985136201750) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 9150422813661565763608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112163810721930) (lf 1080962874132480052) (lf 112163810721930) (lf 112163810721930)) (node (lf 1974509) (lf 1130507970007253012) (lf 1974509) (lf 1974509))) (node (node (lf 12013756563) (lf 963864887586111532) (lf 7305766428382346068006) (lf 12013756563)) (node (lf 11879702701) (lf 8855247889082935050268) (lf 11879702701) (lf 11879702701)) (node (lf 12544308434414017740820) (lf 7822284280641524072506) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958517) (lf 1130534359763107882) (lf 958517) (lf 958517))) (node (node (lf 14563877015) (lf 918836587893719098) (lf 8191291228506517274698) (lf 14563877015)) (node (lf 8120705079) (lf 7896026213243641315372) (lf 8120705079) (lf 8120705079)) (node (lf 136904298930329) (lf 136352327729216) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162391) (lf 7969660047360073564168) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3473755) (lf 7010528436916257636364) (lf 1204359)) (node (lf 12148056227) (lf 1138794) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289221) (lf 8486340042399976734772) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608413863) (lf 137998776573974) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6346382602072256233604) (lf 954846693215076376) (lf 8191147084731138834454) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 7896161310237346398232) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 8265006136212335362102) (lf 121510062301381) (lf 121510062301381)) (node (lf 131957436235950) (lf 1130517865746268182) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 99516339658901) (lf 864790088797028363) (lf 8781505956480817807402) (lf 99516339658901)) (node (lf 8855301943827497320592) (lf 8486340029205837201436) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641372183) (lf 12482986042) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 1130531062570352702) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85232590957988797898440714) (lf 1008911878976176192) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665770) (lf 8855274919476792344620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305037) (lf 13691076684) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 7305658325498614562824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3457387) (lf 8191291194421656813580) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 7895981166252251250712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973352519) (lf 918833286070501428) (lf 5973352519) (lf 5973352519)) (node (lf 7584161895) (lf 1130507969201946632) (lf 7584161895) (lf 7584161895))) (node (node (lf 1433745) (lf 774704907143184412) (lf 8560262110191096102934) (lf 1433745)) (node (lf 1433647) (lf 8855446045267516456984) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 8265096208204882935862) (lf 7449731147) (lf 7449731147)) (node (lf 132507191877809) (lf 1130525562596212762) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47830433718291) (lf 1080962875944468532) (lf 8560181067388035842110) (lf 47830433718291)) (node (lf 3557187621) (lf 9150539909450900865052) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061472918) (lf 9150503900445091135552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056413) (lf 1130517869235929162) (lf 2056413) (lf 2056413))) (node (node (lf 121506572230797) (lf 13691347020) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074925) (lf 918828889097732140) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 8855473099850629562452) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 7674728314962298044424) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3375481) (lf 7305676346494193844244) (lf 1122439)) (node (lf 15637815461) (lf 9150395792063801491480) (lf 15637815461) (lf 15637815461)) (node (lf 12101532535098593296452) (lf 9150548929844295155764) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 59930564976683) (lf 1130500272888872972) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 11879456905) (lf 1080949681536499740) (lf 8781559990880253329434) (lf 11879456905)) (node (lf 12819226795) (lf 7527046286976412385308) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898653840) (lf 12214550582) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 811091) (lf 1130512369261789222) (lf 811091) (lf 811091))) (node (node (lf 963870386017198214) (lf 963870385144250422) (lf 7969903274725300846660) (lf 963870386017198214)) (node (lf 65425170161703) (lf 6862999537914772619308) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901717) (lf 1035933474257322048) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 1130534363252768862) (lf 3211529) (lf 3211529))) (node (node (lf 12953264273) (lf 1080981567373705302) (lf 12953264273) (lf 12953264273)) (node (lf 864796144299327662) (lf 1116987273641672748) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1892579) (lf 14362165334) (lf 1892579) (lf 1892579)) (node (lf 3408193) (lf 8781623031379431981064) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 7453160222693544607756) (lf 286731)) (node (lf 12013854883) (lf 126453166194790) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 7896026217641687826484) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 136354475212896) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 24740957921293) (lf 774702701744422923) (lf 7969687076654419230742) (lf 24740957921293)) (node (lf 102816082649251) (lf 7896071238244798824472) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921869) (lf 131953475846196) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941677) (lf 1130522263658627092) (lf 1941677) (lf 1941677))) (node (node (lf 29139004497941) (lf 94567328989228) (lf 8191246172719034187814) (lf 29139004497941)) (node (lf 16174686383) (lf 7084369465202851627036) (lf 16174686383) (lf 16174686383)) (node (lf 121510599237829) (lf 9150449853951027707962) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147447) (lf 1130514568956166192) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280490633) (lf 102263641817146) (lf 8560262142076933308496) (lf 119307280490633)) (node (lf 8120606745) (lf 819749697295401004) (lf 8120606745) (lf 8120606745)) (node (lf 1117012018962530456) (lf 117661435084876) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3293463) (lf 7305586267904576503816) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3318163) (lf 8560054939110678544396) (lf 1335435)) (node (lf 12148056197) (lf 16643981323) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 102266661453876) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 138001460928574) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980775231620) (lf 83572212580376) (lf 8560145016600784257046) (lf 7527046286980775231620)) (node (lf 90673421238057828838834188) (lf 9150539907251877609496) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 9150449851752004452406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 1130534358420930582) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 954862082686615563) (lf 7969903260431649685546) (lf 117110136316053)) (node (lf 3959873587) (lf 102265050841116) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 126456320278586) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905708339416) (lf 1130514570298343492) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 102265051635850) (lf 1116998269764829248) (lf 102265051635850) (lf 102265051635850)) (node (lf 1126004372998078634) (lf 7822284272944942678060) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832738461) (lf 963886874530332756) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 7305676339897124077576) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 8560262104693537964044) (lf 11074084997)) (node (lf 15503581351) (lf 9150359763266782461976) (lf 15503581351) (lf 15503581351)) (node (lf 5973270537) (lf 8855355988668131672116) (lf 5973270537) (lf 5973270537)) (node (lf 16175145191) (lf 1130522262853320712) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187857) (lf 819740903416971292) (lf 8191102050933888303130) (lf 1187857)) (node (lf 7449485359) (lf 9150620972045170425880) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 9150539923744552026166) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 1130496975964553252) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84022336846697872777953286) (lf 12080021515) (lf 7969930293024530235454) (lf 84022336846697872777953286)) (node (lf 93091568025196665124454420) (lf 1116978477548650524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401685) (lf 8486457142587358347328) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 1130534361910591562) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 116557561544788) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 7896161321232462676012) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818512) (lf 14227947604) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211577) (lf 7453376393276635529224) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1122313) (lf 3473785) (lf 7674728321559367811092) (lf 1122313)) (node (lf 127555161342116) (lf 7527091320773662916632) (lf 127555161342116) (lf 127555161342116)) (node (lf 50033081294923) (lf 98963160776756) (lf 50033081294923) (lf 50033081294923)) (node (lf 58830516477995) (lf 1130514566540247052) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14027202705) (lf 10470121500) (lf 7010528450110397169700) (lf 14027202705)) (node (lf 16040583343) (lf 8264916049926136627228) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 9150593966940080570422) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 1130525563401519142) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 1035927978913873974) (lf 8560262135479863541828) (lf 1677910037)) (node (lf 135802505322663) (lf 7896017206044386557996) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288921) (lf 12885639232) (lf 6510288921) (lf 6510288921)) (node (lf 3178765) (lf 7010393326728413020168) (lf 3178765) (lf 3178765))) (node (node (lf 105563586494608) (lf 14362001419) (lf 105563586494608) (lf 105563586494608)) (node (lf 105015844192430) (lf 9150593961442522431532) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007331) (lf 123152416637018) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 6051198665889813790732) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 6272586616372495335436) (lf 548899)) (node (lf 8338730055520019054755) (lf 15435874315) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 819754095341912116) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 9150666050922397696102) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 80999653353768227677749252) (lf 819738704393715736) (lf 7969741119849947774998) (lf 80999653353768227677749252)) (node (lf 837765199679471754) (lf 8855301930079440338968) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249124497688531386380) (lf 837769592289312822) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 61030076833871) (lf 1130493676490096662) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801187861) (lf 11543830572) (lf 8560262118987189125158) (lf 46732801187861)) (node (lf 16174686381) (lf 8486322014807327686684) (lf 16174686381) (lf 16174686381)) (node (lf 990910679573217476) (lf 112162668904506) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712130791) (lf 1130531061630828592) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437673631771) (lf 1080966174479351866) (lf 8560289168072744091736) (lf 32437673631771)) (node (lf 1405189058732654616) (lf 7084387488397454164012) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 52232909905947) (lf 1008918473831350348) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 8191029983444245594120) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3490145) (lf 7969876222341210996748) (lf 1597603)) (node (lf 12148121765) (lf 7084252369413516525592) (lf 12148121765) (lf 12148121765)) (node (lf 117661100425350) (lf 864790090541957172) (lf 117661100425350) (lf 117661100425350)) (node (lf 9076870068535266394310) (lf 1130480481410842632) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647185) (lf 83572212711448) (lf 7674728322658879438870) (lf 647185)) (node (lf 95119232770189) (lf 963853890255241240) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 8265060179407863906358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 1130496975293464602) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283269) (lf 963869285632622644) (lf 8191291214212866113584) (lf 117110136283269)) (node (lf 12148170899) (lf 864776897476165660) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 131953878499386) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007707) (lf 1130531062973005892) (lf 1007707) (lf 1007707))) (node (node (lf 15944730714125) (lf 12886040640) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 864785693569187884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913153249393756454942) (lf 9150548947436481200212) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309867) (lf 7453340364479616499720) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 7674521155976508391444) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 7084360455804573614104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436383241) (lf 8265096207105371308084) (lf 5436383241) (lf 5436383241)) (node (lf 16175145191) (lf 666609718516678668) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473609) (lf 954848892238331932) (lf 7453250302382673575962) (lf 3288473609)) (node (lf 4228243495) (lf 10201415704) (lf 4228243495) (lf 4228243495)) (node (lf 7584096337) (lf 8855401025763917086774) (lf 7584096337) (lf 7584096337)) (node (lf 1085497268139327664) (lf 1130514568150859812) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 84023517546408279781031942) (lf 864791193073483830) (lf 8560262132181328658494) (lf 84023517546408279781031942)) (node (lf 99517749035156) (lf 8855473069064303984668) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526963769431) (lf 116561118134336) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260675) (lf 1044949470611832912) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 1117009265149542484) (lf 6375596055) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 9150539918246993887276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321433) (lf 1117010363385856086) (lf 15101321433) (lf 15101321433)) (node (lf 3440955) (lf 8560181037701221892104) (lf 3440955) (lf 3440955)))) (node (node (node (lf 684626317392527492) (lf 3375485) (lf 8560181044298291658772) (lf 684626317392527492)) (node (lf 127555161325704) (lf 8486322012608304431128) (lf 127555161325704) (lf 127555161325704)) (node (lf 58829979639883) (lf 8486511179185817124916) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288167125515646877738) (lf 1130525561656688652) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1812127763) (lf 837764092583575559) (lf 8560081973902582349860) (lf 1812127763)) (node (lf 62126769446957) (lf 9150359765465805717532) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 126456051843126) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 1130507971483648042) (lf 2056403) (lf 2056403))) (node (node (lf 1677893641) (lf 1080963975456096310) (lf 8191291226307494019142) (lf 1677893641)) (node (lf 1107989974220161174) (lf 810742498040643628) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762043093) (lf 123158187999296) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293453) (lf 7674476113383164837896) (lf 3293453) (lf 3293453))) (node (node (lf 123158188458128) (lf 7114276871) (lf 123158188458128) (lf 123158188458128)) (node (lf 4362592305) (lf 9150620983040286703660) (lf 4362592305) (lf 4362592305)) (node (lf 15906709669) (lf 1117019159478976602) (lf 15906709669) (lf 15906709669)) (node (lf 3457353) (lf 7010429357724455305228) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 7969732107153134878732) (lf 1204357)) (node (lf 11611185315) (lf 131950724382826) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 7084387492795500675124) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608643271) (lf 16107044970) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552868493) (lf 864774700667502616) (lf 7305676347593705472022) (lf 112711552868493)) (node (lf 26941055131661) (lf 8265060162915189489688) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 7527136373262611120182) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 1130507970141470742) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108257235091) (lf 819754091852234763) (lf 8560081977201117233194) (lf 117108257235091)) (node (lf 12953460881) (lf 100066027552796) (lf 12953460881) (lf 12953460881)) (node (lf 990910679573102740) (lf 117660227125306) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16577781943) (lf 1130514569895690302) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707987) (lf 918839886428602432) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064422427) (lf 837764094731173932) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696389844703002650) (lf 8855473095452583051340) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195173) (lf 7969687068957837836296) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 7674755338759085572108) (lf 1409359877)) (node (lf 56628540137507) (lf 85772107743256) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436399685) (lf 8855301945472603127860) (lf 5436399685) (lf 5436399685)) (node (lf 9076870068535266164902) (lf 1130493675550572552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647215) (lf 1116976279800709144) (lf 7969930271034297679894) (lf 647215)) (node (lf 1062946280693907620) (lf 83569997987864) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 9150503894947532996662) (lf 6376005711) (lf 6376005711)) (node (lf 13577312604388730732592) (lf 1130512368456482842) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7822230218758660702340) (lf 1035926879402246196) (lf 8560262124484747264048) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 8265060165114212745244) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 918839883140268096) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958573) (lf 1130522267014070342) (lf 958573) (lf 958573))) (node (node (lf 10537361557) (lf 1080976070084001868) (lf 10537361557) (lf 10537361557)) (node (lf 4094124061) (lf 7822338316140471222316) (lf 4094124061) (lf 4094124061)) (node (lf 15034212566) (lf 1008922871877861460) (lf 15034212566) (lf 15034212566)) (node (lf 3211569) (lf 8560145008904202862600) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73735) (lf 3359091) (lf 8781343814799604269076) (lf 73735)) (node (lf 11879637129) (lf 810731501850624024) (lf 11879637129) (lf 11879637129)) (node (lf 7047159889) (lf 116560312827956) (lf 7047159889) (lf 7047159889)) (node (lf 2040041) (lf 1130488178260787212) (lf 2040041) (lf 2040041))) (node (node (lf 1187981) (lf 85771235835932) (lf 8191210137324945391642) (lf 1187981)) (node (lf 11879702695) (lf 6641602571436743295004) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 1035927976699183158) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007735) (lf 1130496976098770982) (lf 1007735) (lf 1007735))) (node (node (lf 118209782145171) (lf 918834388870463542) (lf 7674737355146901635140) (lf 118209782145171)) (node (lf 4228309015) (lf 9150666010240467468316) (lf 4228309015) (lf 4228309015)) (node (lf 66526426882073) (lf 8855401031261475225664) (lf 66526426882073) (lf 66526426882073)) (node (lf 3482023) (lf 1044953869060997208) (lf 3482023) (lf 3482023))) (node (node (lf 15100780697) (lf 1008923973335646294) (lf 15100780697) (lf 15100780697)) (node (lf 106115691405495) (lf 117659287601196) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272273) (lf 123159664394326) (lf 15101272273) (lf 15101272273)) (node (lf 3244351) (lf 8191291192222633558024) (lf 3244351) (lf 3244351)))) (node (node (node (lf 352267) (lf 3473789) (lf 8560226080294565445652) (lf 352267)) (node (lf 32438747488291) (lf 100065759117336) (lf 32438747488291) (lf 32438747488291)) (node (lf 99740291233317385855918090) (lf 123157382692916) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742765) (lf 1130488178797658132) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161191059) (lf 954857688062918700) (lf 8781623046772594769956) (lf 14161191059)) (node (lf 11216124835161333678124) (lf 7084360458003596869660) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1744981) (lf 9150666024534118629430) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 1130517867088445482) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 12214255627) (lf 8560289158177139441734) (lf 10268893333)) (node (lf 4362526773) (lf 6863008545114027376684) (lf 4362526773) (lf 4362526773)) (node (lf 136903762043033) (lf 1116998268758081600) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260687) (lf 7010429355525432049672) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 737291) (lf 2886000675) (lf 2886000675)) (node (lf 12953567408) (lf 11543593004) (lf 12953567408) (lf 12953567408)) (node (lf 129757943185572) (lf 868442) (lf 129757943185572) (lf 129757943185572)) (node (lf 3260747) (lf 7674512144379207122956) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p41920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c3cb87510eb21dec3ff80c1001611ea0a2c48b23a612ac7b38f3924e6074c95f40b3a5863c643ae928f1e0e05147a780db1eba474c7b380b30b321e2475752c38e760b841fe83ea8f131d1478c829b05f2035c76e8e5504d206143688ac0828b1d749478f070e7602243c483eb05c205123c4c78901124a8695c83e301991e26044875d251e3c1c39d83e907fa051678c8485053e036c95040b38b6202d4059875d251e3c1c03f86f70dda05145e792c1029e1e243a887930342068c13e85991e9e485c7a285490a4e379a960c73b06b60d841f782eb1de54afe20281a308f61e5c42687fea533030494c8780a57b1cec95dc085035d4ae637c86ed00d201ac1bc9268a56f1d343b28070a56b03e40b052b3829e0904958c78d109a1ea2957c14f00e24ab63c392ab90e61d92954c48b08f54a3e39d8087251d4a9e02592a5830a01da951c49f09094a867ae849f1cf52f3e07880f7179d4a7e8e98f5ca53b0224244529b8f1e07fc94cc241252f1d6c3d5529587d64a4e1758378908721ec42152918f5603043ad8780a5171cec945528f85ce0a4a93ed1d31ecd2bb60ff82408ec74a342e08f668ebb1cec3ae83e907e22fdc934927d01920b1c17582e105ce3bcc78c8f0700c607fc03f8763016a0bf43de874d0f5e0a149468f670b824a3c765819d032e0794576528f8e7607940d7528d8e76075c0e98eaf1d964a2e08081b28ec70fc493f8f5d23a63d9c939928701a6035c73d8e550ec6029c944c1dd00ed4a1e17e928581824a0e3de928190e61de293fc0db05fa1ef43a68779018212ec25e926ca4fb1d7493cc73b07dd49d602980a6a4e71324262926d9e8a485c7a752698e76032c1f74bf78e762f6e06383ee8ebb1d743768b9d8cbe1caa42cc6bd0ebf1d7c42c475d97b630143ae870b24d11d8e3a286f5009e0144301475d8eba1974601475d8c862e742a5872710d61d7442b88670ec62ffc33d86bb09a6135c5e68bf117ee49a63298bf897ef133c420883b17fe245c3a387450e66179430e86710862112c21f846d17be395479c84b50afa014406e807697b71d1437a85ff0bfa2fdc7b486490c961d149348e5504ca2f6c3688bf4a4d33da42288f4517b647525fbc6f50e8a17fc2fe8bdb17ee3da43a2864718021b448ea82651e8a114472a4bdb8dea1bb41288638973b49a45ce8c04979f49c47654b9da4da49cc7b1857324ea05649388ecb0e8e1cec37b855b0ace2f6c5ce8bcf033614640948aeaa4eb156c52352739ec605740af92751e8a49cc7a780890912102c2208f38a4e73d8c93c9272a4f7133c25752798ae6293423a85670882290c52284251e7149de1188352a4eb49c47658f63242e14ec7a78f670b3249ce2b98a48a4e31cec937c085036549b69358f630dee1bb41b68eaf0e4a3da493685451e8a14945ef526d80d61d1437a86270872102412e8602a4d71be43768378a4d31bb439652678e760bbc1f552658e8a0f8c19086ad0da148be2b684d70c9648ba931c5ab0a2d49862bb872c8423083c10887008ec31d84438525f82ba0de292ec70b0c921c9a92dc19b0371496643487c790f61f1a92bc12724a5495607681f48a531c442188528a4a70cc41aa52458e86173c9228878a4a31c6c396524f841200e2926c7190afe1cb2925c12724930ccc1aa52479022491643d8832a48713cc2bc92418b5a04a428c523f866648f60978354a47713bc28152398f36204e43688128cab195491bc7170e552086407881b910a20823e4c80f0e2b221440d43258f3621b43e44311864a0c44066452b8e2a15640a6852aa46b1bd48e2523385ca0a42918c5ab0d1a1094257522f8e4e172c916c86b10da20d2915c5fd0e92145a914c7050a9e13b42805227803e00d4216522587620ed4911c087040e0b9c14852218a7614dc085521f8b4a07c290ec5a703e1486e1a880fd027148662088482a42f02242088488a42b48547ee84491fa548569068fe1089a3f42909c7a3242321cc3de43b58e760ed2907c53b0b791f6e43987daa41b117c2238fd6a41701b421c871d086d482603380e5031601da3f7c7ef240f21343c652058872189630f86250e01082e1998352841308241058700a40701b421b520180ce03b48f651ff81ca06140f751fd8d9e1b5c8fdc2e3019947e62d384b4a3ef1c5c39751f5897613628f9c035081a103c0a083510e0147c6072818503e147be072806723db064403b51eba3a6476a8f4c18d0b25479e07c813aa3cb169c25c51e38bb213a28f0c73b1a69477e07583268a8f0b8c35544838112120a2a0c5470de215028eec5dd0e95476e72585991ca147661188604a3af150c2a0871d23a94736044840b2399475603684090871474e2ec85c0a3a3019c21c51cf80ce03a403b51cd893a120a8e5c4f909f61bfc8e4c353238f08ec1138038a38b16bc3a551c38e6e11d433e859d0e8620848e0c88510ed46fe1748292a37b1cdc33e84750ce946ee3a187bb10b621fa8dcc691236f169c3a551b58dfe1bc41288378a3671cdc23a85a2a36318cc8d351af821206b28d6c4f509ee00e28d5d1ab0cfe08c464351ab845a08c45bc51a98d060bdc35f51a7841a0b9412b51a58e6e16cc278859ca3471a0424a51a18ab615b46ac519f8ab615b4669519d9ac215546ba47278e061c9a8cdc4d309ae36628ccc43108cd) (q (ReplayFast.packedGroup 6 0x30431c864101a2485c7228f0f04d219b476882a3050d4c1696e8f111dc202cc9478ef503fe0b64031835b04821e9c3aa877d0df21bb4935930506f14c4626384cb261b3c3c90b8f0ca60b01a4733807b0dee1bb48e980ed1e2a133406080d11c8a061498283e3019a007401680312402058c8e8853ea60b4a2c3a391ff24120732935d26b25163ae40e991d31e294b7677080b3251e3bd40ff82d900c60d6c12087a70eaa1df4733807b01aa1304060926b25163ae40e983031e294a2e042928a860717042e285d70a763c4c2238f0c808f002c39d82eb25ba02cc982830307d60fbc1b68047259f3a7496c81d7257a4c0c78a404787e20b5403f806b259e0a7c48d930f0e8a1b4c60186b70d6a3a9c7ad81cf04ba3b0c76c92bd036a011a967c7451cba073c0eb8e5f1cee4af40df91d303ba396c3698e7302de1adc56d430380164c1416a807f25ba02cc94782eb00d61cec1f583ef07e20d6c1b692cf261a3974181829b1cc2096c71b92f90982133473991d31ced0c0e72e806105aa01fc48d83031ce64c3e07680cca61b0fc414f80090982133448d80cd01da07b42e08f54a59f0b5403f87451cce3a7496791d30da63c44260930b1c8a096c1318ed11e2e0a8c3598c02a59f3a7416a807f1e2a13349858e4504b64b3c7689271257a06fc07892cd1d094c2e030803d01a24c260b89280a59f096c9679209809a4822004c07f053e034c0045307a42e3d02982d2dd01664a3c0058ef51cca4c14069807b059e0bac39d930107d60fbc1f8835b06da3a6c00492f9054e390c12d8ecea60b4b74059928f05d61cec1f583ef06da3a6c96a81d7257a3c0c981c1e50b814c0626084cd1dfe4bfe8e98f02a5fb03c407b92711d6d4bee75f92171d814be603080d702e203043bc877d0e9a1d543b2878b25ef01c4001814e8607036c2608302808f034c02392f5812e0bf4979c77125e321d43df52ef81120332973d2e701814bb6432878aa5d71e2c974c8650ef94b9e3bf9207029d0c0e06086b70f020c0c3adc75b0f854b969718ec703ae3a52971c1cf03a63aaa004c2cf05fa4a1c3de800900c201943a68e9b1d461ebc90b82870cda3a92970c07d00fe3ada96fc0db01ae393296ec2eb010601ac96dc0df01994b6675c81cf1d394b5675b81cf1d354b3e75c8ed11d3a3a1407b92cca4eb020c0e49274a59b01841a6816f0726053c95987cca59705bc53452c78ff611f2959c8730f0d4a0603880c125021d923cbc84d0f2d1d8e39d820d052d0c661ad83f12589002e00583191e320b8439d875d86260faa18cc7630eba020c18c800b0e8a1cec17982bf05ce4a8614b802901992f3e16580630e760304943877d07e21d541f487a706b609023b1c75d00160ae478c82b71e0e0b2403f82990e764a840da92bd1d961d8c17583ef07d60db41f88eaf04b601840e78e5501ae49fa3b1c75d00160ae478c8bcf1caa035c15b8f071de607fc03192a1059201fc041831905321cec95992c707d20fc40f5876324fd4b1e77980630df21bb41ad837904824b2c955d2ab0f454ace06b81b5257a3b2c164807f03de4b341f8874d0f5e0a140cb927fa4fe4a1c7ae927324f92f3e3ae800b056e3c1c77981ff254206d495e8ecb00aa0c6415c8f190592019c03b806302d606147578bcf06c2073c95952a1a54205ac3ae92d11d964b3c1ad92c71caa017c00582b91e320adc78382c925aa1d343c387a315da3bcc1b68eaf179e4b5e0e7814ea5ab4a84967875d00160ae478c92c71caa035c15b8f0705920a6439d86f90dda1d943de92cb05fa0fc494a52a1a59e0d6c3ae800b05723c649638e5500be0adc78382c906320a6439d92a107d60bac7798aed0f461d3496652a18eba4b3c041831925414b4e95c80cca5a3070495e52cd81ae017c3b287bd05fa0fc40f781c925994b3e3ae800b05723c649638e5501ae017c15b8f0705920a6439d83e924d20fbc1f882eb1de607fc17e87bd0f821d343aa87a30ed209041b08eaf2596058407c92cd9d2600fc0bb8070a597017c0b5817f00e200fc74952c78eba015418c873b0dee1bb412d8ef3258e0fa4964818503ba06440f58eaf1ec617041b08f670a86148c58a52c980ce01da963c75d00aa096c03383190df21bb49528378a58b0bf49098240a58321cc3d152bf90ea1e4a3aec00b01660b8439d83eb00160c4c059c7450e760b04162808705ce02ca18cc00b0e8a1cec06180c707d60c6406f82c1058a02ce103829680174a3c783875d25863c6414f8e7b01be4a3c78392c31e321d7414f8e7b01060a6c76e80552572029c0e48e9303823b2c05981b5001502ce02a816b02ee01dc72a400b8eba4a3c78392c31e320a7c73d808305363b7402a80a703923a4c05582c900fe03d4059800b1d5e01840e792c1029e1e2c3aa877d01821ffc9398f4f251b3d9c907c4bb253d002e059875d251e3c1c9618f19053e39ec041829b1dba015405380ab00161ffc7a785991ece474c7ae85c50a663d8c223853b1e89002e78c829f1cf6002c7a787ffa42e128c24f8f451e7210fc7ae47898182069e3c9814590ea1dea005cf19053e39ec0e48e9301ea122c164808300fe1d140a28f5d0da612ec005928d1ece1e243ff87590f2e069c13e8abf1bf6077417b8d688f1301fc39d847f08f609f42038a831e8a077c907400b8346) (ReplayFast.packedGroup 6 0x1d343de8bcf0602005c34a848083134a2c00580b1059e011c0c49217260a0be46968edf1e063adc77e84cd258f02049538063260a3c0c39d81d3258e0304943877d07e21d541f487a706b60912953c069019e035c0698e43254e3992963d3051e0616640e9808100c64a2c14c92c70182033c06b80d31c86399496e8be0a58f0a6404080630e761dec3be87510eaa1e4c3fd87a7048a090c1ad8013002e2fdc1f781a308f603240da848b012a02b47324d2d8e7627d604382e7052634b40cbc0b300d2012c0cb42f983124c14945800b01620b3c02382f90d3e19b45068eb313ea3bba506c07f00c607fc18182870f4a27de43a87b093eb002c02380b103120be434f866d098e09e403f82cf0e8a1bd437681d30b3227dc6f98be30c72196432b82bf045237f46fd8c6f13ea0e3494349f593f201a406782fb1ad20e0c06683e319c11a7e03f9305242e4a2c0348ec11dd23d2c0e981ff099a2f3c06780d701a6392c9538e6e85f301fc982921725160b3c14c829b053e283435786b705ee0be434f8ec11dd23d2c0e98063060613349484849a5d21e9a34fc4c70cda4b1c34f8063265227da34fc4c70cda4b1c4fa80830d3e1d543d383031dd63acc76680e30b3201542748d6903ca029a34fc8490d3d4b1e03f8e771db63bbc7aa808300aa018c07180ab0606122c25587a51e6a1d4420292c6941b4c1494582cf263a131c336869910921d543d38a0d1dde286e0318302941b1d1450d86d10cae28349958df29437286c6fd932b86064ca62cc8eb2a63b0a7c14d829900fe4c1490b928b059e39bc7608ee91dae3d2c031830300aa13340e987a50f4e1d443aa87930efa2124060869901b609f47a38083242e4a2c76080e3014e4c140da8f4b03a6068407a92751d15062602386f50dda19040c4932326394c9e32e86d0a64737d413e8e14a63b1d140c48279262e011c37686f50c822fe24fac07f1cc6397c73b931d0605062602386ed0dea190494581891a5a3adc77d8e432646112c22784451dfe3c0477c91cd1dfa03b48e99327263e3c0c2cc89f4a64f4a2c0348747030e177c0fb81f107c64ad40e653258ef221cc3b75323a64606240238d2d1c863bec041844b088a3bfc77c80e30956015c05553238312011c6968745262f08b415f4d2d8e76021c1738293262e02ca0c4c0690e76062404382e705260a5c0598021032f03749524189808e292c37686f50c824a2c00580b1059e1d149708edf1d6e3bec265818901d24b740cb8d2d0da209a415f8ecf03f6090c3d1874d0f7a2f8473280d3054e0c025f0c0830096029a0cbc2cf0e8a1ad47828269057e3b3c0fd82430f4e1d543be8df516b2065c0cd80c105f22f826fac73b1a5d34b639d8df51a5a066c5ab52dd80d24a943acc747009601340e6418980163bec265928b25c2011c52586ed0dea190403480b1059e1d1439d86d31dfe036c35b8df51a5a1d64223843f018e3c0477c818925b94c8626384cb1e754c7e03480cca63b1e9c0e9931b8eaa4c663be80c0a62f020c39d82e705260adc136531590ca1fb23acd28b0e760fac1f783f106b60c143de874d0ef21e8c06082450eb14c4e78287251e014c463d5882f0fe1292e03180651dcd1d660ce8eb2860707fc12140b1808e002c5258303019e1d6403492a701614b662038432a54701a495240b19dc24c5477a81ff25163ae403480cf01620b640318e4501b23c448e9826d1e2a015495187510f4a090c303861b1e1a475421d8f0b0a6a116c78952a381064c443d887fb24d63c3c3368599050e11fc14c848b015549ae04192a28eb30c0c05a8a4b0016011c77082d900c63a7498a8ef503fe49ac72292d106c23ae412080f70f521d643c68171029d49ae0238ee10016292c98a8ef503fe3a7418180cf016a0b64031806700960d8496882411d721ea407b87590f1a053c0b58076a4d3101c29384328607292c04180471dc2002c96c93151dea4c5c065830324d249aa181c1ff26220b64031928b1d720c0c12186070c363c3490b93131e1e0304336877b0ea21fec9828f150b321204200843886074a2c75c931105b2018c3d387550efa0c0c06053179496020c95c92daa62b020c39d86f90dda0b9c14982b707de0a5c010802901be0de4952826ca5b31cec03e807f1d723bd493882e7259f00cc14b526b9d3a4c4416c806301821df43aa87a706c2018c39d824115da07e477a82e7052d49a696892d89497002c98880471dc20b64031873b0166399c947807b1dea49ac1f48a4b24d20304967928b1d720c0e0e98f1523a60c0c7885313a5163ae40e98f15260b14ec2e25269a4d207fc03d82d900c61de43bd877d0e9a1d443aa87650f621e9c57682430c1e186c78b8f0d242e3c3c336828705463b441348e4506c200f40388e9d02d605f40b385351e25292e935926917ee1cec1f480b3251e3bd473380471dc2002c37680d501a23c447229305149609a4027872b1e2e48043078f130e4a386a525ce670df20d4c76882a326263c3430d8b8d16ea0d841c08e9d030a292a989ce670e8e1d1490b91d51e1e3c2c25b866d09222f1a982c7470e8a1bd437686390c82195c90b84e909ca07ac25b92dd80a201da935c0471dc202cc9478ef503fe399c03d800b26220b6403186f50dda0d6c12087a50f4e1d443aa87b10efa4b74788926b260a))) (q (ReplayFast.packedGroup 6 0x392c7378269057e182a4fac2cf0e760bf413e8c9c874b1d1437a86ed0da218e41d28f4c8ff322143ea475181da0be62ef81f685130124023873b0df21bb4144837907d10a26024804705f21d441448e9a8ea30be41cf8049008e002c37a86ed0c12485c320875105123b7a3a8d2170df21bb41bc927905ce31bc77d460985123bf217cc39f0092002c05882cf008e1be4376807f06f22fdc0cb80c905f23a94774806103fe0d8457687a50ea21ec4143829905360a7c76b8e6f24ea01540538e8b03ba1fe217cc04700921bb437c837917ee09e403f83f1073e002c05882cf0dea485c320860914963a6417c8ee70c2609a426589f51c81292e37686f5242e19045254c6f8c362afe1b08cf294970b3c5258ea30c364c8c5064a4b8dda1be41bc836119f9182637686f906f21d143688cfd14960d84304449f8112485c2428e6d093e3cf2525cee91de2485c35a8ee70c1a38423aac1fb04851a7e3d892f1060118263a286f50dda1b4431c8ead0d6a183c708439f8016131c02480b1008e1cec37c86ed06f20fa45fb819707e2032417386091d3619b41cf80091cba4b4474a932b05320a6c74b8055014e07942e08eab0b32338437c81dd03922afc1aa838118dd0e7e0058049008e065c17386091d3619b4058839f25a202cc34f8e5c873f02d40058049008e065c17386091d3619b41cf84c7010202c416787451d2a4b948e986d30eaa3a9a304c0470092065c173873b0dda1be41bc83e9073e02c400587450c12073c0eb836114964b54972866d23a61b4c76186b719f1292e93892bd01f607940ee85c11e063a4433687f982de29e23aac6b70ff118260238049032e0b9c39d86ed0df20de41f483f1073e018c00584c708da020405882cf06c24be43048a4b1c8619b40048aed19c238dc3d392d10eaa38f43be91eb25be0302525c19705ce1cec37686f906f20fa41f88bf72572131c3a28269057e182c9048a4b0cda00245c78e2b85363982525d2fd1d9e4b34741460b80964a245f046098e8a1bd437686d10c7233f43368f05074b1ad43078cf4873f002c2638081009202c416780470e8a1cec39986f90dea1bb47158e9905123b7c336837907d22fdc1f882f90c2627d40048e411cc609a496886d10c723bc43958eb30d6a38446fd8d311c3a33e430586090b360e941cf83832356217a4fac06101ae05c4060928726161de414c8e630e9a49d43b28e810d2f00fc0384613839e075c7598eef26064af217ccedf0e8a1be415f8ecd04da0d4c14d8b77171e0e041a68a4d03163a02144c2e7032f1cec37c86ed06f20fba024c0470e7627d402441899dd2186c79d404983124a2c00580b1059e011c3a292e105f2065c30986971dd2022490b8a4b1dce132c95382890d2a4a14369926b239a398c2428ee5053e0124245830125e74bcc04d531d90ea1dc2942c73b1c0634dc13e819d1c634a141804289808e02c4953800b242e3b9c3068ef11c620a22953c0db01a64706775926b1cc50a260058047242e3b9c2658a4b01620b3c3a291c106021ef43a6828917c637ec059926b0da5470690b8ee705360a7c7668e6304d249ac720844b1dd538c635b8eeb24d602cc731869f853e2ffa34bc00b008e4a2c0c481970c260be497080b1059e1cec031860f0d2e485c982869f1e9a3d2c14c829b053e13340e98ed71cde09a404180551c96035c06087790efa1d343aa87bd0f4e2bb41ad83e917ee0fc4053927503ba0c14745869502ee2b5a34bc00b0c3607fc03180b1059e1cec79d8e310d2e0a1c3d787b10e9a1d443de87a515da0d6c1f483f105fe0bf435b80d31e7a49ac73646978016186c058873b0d2e1a54953926b016639b45f48bab01a64702953c0b10e8a1cec3698f3d1c0634dc06d91c1833a2f3a718c00b0c36183c7a180b1059e1d1439d829b053e3b54736826924d61b4c79e92df09821adc3fc827d1a6d1fe60ff80630e7637ec6989331033a1d3406087bd0efa0c143aa83f10f4e0fa430bc35b15d9184e7598ec10c36485c75f419785f24a2c97081890c0e02c4023800b0cda184c759860f0c363b2475f819705363ac41348e3d00d2475421d8ebd0a6a116c7624197a51607fc03182cf0e760a1c3d787b10e9a1d443de87a515da0d6c1f483f105fa035c5ff81971c79184e00582f90cda131c94592e1031202c416780471c624a9c777930514963b9c30684071de2184c15086b10c2e0c043de874d0ff20a24240461781b6474c77546138cda4a9c77793051dce185c3098e2b0cda1cec6ff859b23820e7c69a42898ef21ebc143828903fa067476680c104d2035c7204e3180160be433681890162186430a861b263a4cac150829d1bfe166c71891c18e66217c1d291e09c6338c49828e3490bf1bac3a191c110bd4cc63bc87af01820674145532f9e7a4c147aa532d9cda4c1473b532b8cda4ca63a2931717fd4c7600582f90cda4a9e2cc8dfe90fb21f43a142f9a5164b840c4800b01620b3c023873b1dbe3adc031861b1df6485c98292a71dfa3c0c26381d30b3203043bc877b0efa1d343a887550f7a1e4c3fd87a705f24c74120835b07d20fc418286951bfd4c7614c861b1df6485c77e84c70e8a004c00b81fb0346120423d8ecf036a1a5404a8e031402399436992e981c634b602a80a685f3018c26382cf01821dec3a887fb0ef2) (q (ReplayFast.packedGroup 6 0x38ae3a1886910f621e267dc6c70d511d863b08816904721ec411486b90da21aa408c78101811d7675d928b1d3d02ce96180b28d4b21ec40841af824e0d5208cc119068e1d740d786a49913122478f47bf8cae1b5a0d7cc8919f638ac9458e9f00c23c2439d81b3035e4b44019803501f606d47348e8700f6034c02280970ee221d43bd87bf1c5e0a5c16382e909120c047958f1f0d6e131c79080c123a6075c7924e2f8df21bb43a282c1176e0ddc1aa8b8f06fe2dda715cf090e760fc40d981af25a200cc07d81b51cd23a1c03d80d3008a025c3b888750f7e0bf416382c9052e3bda67dd28b1c5633ec37c86ed06ed38ae37c86ed06ee1f52352c75d1d761a9471587d587e21f548f04e2b8eba3aec352834719f70ffc67d47af8f5e484417e4cfb8e7633ea352c6a50eba1be4376824d06e91d8e35b8d308d4b0d1c08c87630d4a3aca3b1cc890ec64ca267dc7d51a191a961a3875d047a0ffc3524c898e8a021c04182c1121d1a961a38eb90eba3aec39d86a50eba3aec37c86ed06ea1f523aec34702321d749668eb88ebb4c2c37c86ed0e8a1cec042928b266638ac93881af07d600cc1bc829725a207748f682c1149a3a740b78e84868f04641a3930b0e761d745ff4347a3c21be437a86ed0e8a0d1c75d8bff06261f5499a83748fab33f41e78d80868f4a2c1a3831317fd0d1e6c086f90dda0ddc8f08347079e33f21a3c6f90dda0ddc8f08e9f19122e3c1168ce11c5e0ee437c86ed0e660d4c7698c17069a0d1c1c6838b075233ec53c87d50e5a1614442854b1996203c91d4c898df21bb41b0837f070e3b8c12c826106a6322208cc11923c120063d38aec8d4b0fdc686411985321be4376873b02324a3c985880125164ccc980837907d6094499f800926063bd435282a324ca09747684801823220049618299251e3adc75c829b053e3ac472f805524ea39fc0bb817b1c7a47bc7624801944e0a6408c928f1d6e4c2c39d8ad725863ae41f5829b053e079c0ee8eb11a5a397a08cc11910024cdc75d533f8dea1d1499ac25926750466400835b266a4a2c9998e9f26824cfc08c534186b64ccc94583611d3d4cf678f84c71e551e16042873b26790466945835b26663a7c030808505321bb439d8ee326823b4c12d820504ba096472382950e563c2499581711dee035c14f80711cd21d9c99188751d0e1e14079811906fe0e0c6bf5341a4e21be410c835306b64ccc04282990dda1cec01980fb052a3a1c77b834d053630f4784838704c232263958c88a67f0d6c999808505321cec1b083ff1dc60c3412c92d105263b4c73482a31ded4cce39d9332a66b0d6c400873b1d764cce98583ee90030a6439d83cd266a20041e78a271b024ccc75b829305ba0ffa999ca2705321cec9459333267b0a540199270a6670d7c74d4801a66a0f3414c873b144e4ccc9458eb710024ce60fc8294a66f4a2c999480185321d1439d8eb7010e0a541498021006e081c10680c7058e0b7417484891d623acc75c8ecb1d820a9c03182410102131c72f87ab015620bc245880108fa101475e84ab1d861b4c35b8e1ea66b4cd499b83cd19fa4ce4758829b1d721be437a86ed0e8a0dd499dc2610bfd4ce61e686f90dda0dd412c8eb907fe0fdc6c05337a66a0f3c6c09337079a0ffc12c835d1d654cde37c86f50e8a0d4c64585ff0cbe0e0c7105335879a1be499a83cf1b024cdc1a98c8b010a1cec0d781dd07022b5a99bc0850df21bb439d83ff04ce1cac0d981af1c4203ec0ee835515ae0e3c6455335a5160f34999c6f90dda0ddc67e533185460a7c76982651e110466042873b26463a1c08c81b5035d4c8e042873b26454cae042873b007a00fc7348e87264703ec0e281b0a6170bbc1708008a6074b447335301a5161be4376873b05e6002417783ef07d60de412886a525a2499412e8612a4eb037c93a487790ee1d0a97ec2ef0d861aa296fceb70cda3b028edd1db1c794b563a291d30dae1aa2966c2f30e76002417783ef23da0bcc00482ef25721be4376837925121ab4310827504de0394953c185009e01da944c6f50dda1ab435486570c7949e616482cb1dbd47b6179800905de1cec1f782510d5946ae26484c501613ab606e8be09c5703ec93846138c2638ac7324ea18baa1512730cefd242e3bea637c08705ce1cec1498297053207e45e74bf7890a127c245803d0131292e0ff861b048d27d6060884915d91da643287a68e9b05b40a7469781ae034c71b4613854e0a7c767460990ca1da21cfc0630d2d0a2626384cb01633ba490b8ee68093018406092eb02ad0026023800b016201241cf828900123ba21d2c5210a4e17147774009a42e3b9c2658e9900c24a9c167873b0df21bb41bc83e9032e0fc417386131dbe002403f8e63018249ac3bc8eeb0e9a1adc3de830485130a24024800b0162011c39d86f90dea1bb495c837907d22fdc0cb80c905ce0e9490b84890c82008c01a840b24e218247518ea1088a110471d91ed1d51182e06d80c08c134b8490b83f1059e1cec1b086091df64b5475b93010c364be466f8c991c86066c9448b168c13018c1678aed0f461d343de89f501b6034c24f861b19ed0e960238049032e0b9c39d86ed0df20de41f483f117ee4ae40318289073e002c05882cf0e8a3a94304836103fe09043d1874d0f7a0e944fa80d701a6) (ReplayFast.packedGroup 6 0x4f2e04493d509094f0e3a2873b010e0a4c14b80cd040e4f429b5c0690e8e1d145e782d326d602242428489019a1aa4356840b272b4e5425c536b8b32074c03e805f1e8e036425f80c10efa21943d386ad0c0e112c79d935d06063ba25e7c59903a601f43a993cf13eb4f0c73047538e763bf40438e2f052e07e49e5427f833a09fc4fa8bcf01960bbc3a98f24979f3aac39d8bcf1e4a0fbc1f5835b07e24dac961933f1e2a3c0c06b817105924bdc41787c327b71aa49e9c6af06092f3e39d83a30ea63c0c0148025052d27d60cd819d00fa017c4fa8bcf099e4f4c16382e305de0ba49c48ef727023c24068803d053e4c9404b53d3979e1aa49e993d98112121424484dd27af00ac06653d3979e1aa436189f50b3209fc78f8f4d032e4d742288f3a979f27d43a38745179e02242428489081612e404593d305de4e2422593a4a7a71d145e78089090a1d1c9e2c489081612e401586a90d5a03349cac0e10f7d2f3e4fa859904fe067403e873b27563c7c7a382ef07de12fc1ad819725864cfc7878efd05924be24fac5990e760e8c9e28029004a00ac0658297272909fe0ce805f0e7601a413f87531e4a0bbc1f783eb06b60db41f88eef13ea1aa435686af0d8e181c9eb8f1493eb0bbc39d83ef06b60fac02f87470e8a3d5406c89f5179e3d2a4facf5500fa12ec9e989f51e054f4e7aa84bb00fa1cec043829318de0c4c78a475380fa1d1439d83a31e06021c71782e905264f3c14b8eef1e9607e410382d70ea64f4c7aa475380be036425d93c884ff01a402f873b0b324f1413f93a505de0fbc1f5835b06da0fc43a993dd0d521ab490b86af0d8e181c7748f0f27af035c165936c8ea701a49e2827f274a0bbc2cc819d00fa1d1c3a287530ee62f3e04484850912033420580df09711dce7a384bf27b11d4e13f8069278a16640ce8bcf274612fc9e78f4684ff01a49e28599033e066c0ce807d00be10bc26493d727b6133c9ee93891e3e034401e8089090a1224245840101321dcc3b8886510ea1d4c3bd801904fe03029eec6f50dda1cec17792fd07de1ab41b6863ca7b706742cc8069278a10bc26493d700fa1d1c3a293d901121214244840b0972022c9ed82ef08964e229edc74500fa06742cc84c927b2022424287470912102c25c806925b54f6602f873b1e3e3d1c17780d907de0d6c1b68ee913eb0b444fa53d780d22f3c9df8efd1dee022424282ef0d524f5626e80cc979f01a43a38745179e022424293cf09123bdc20582ef25b612e25e7c07d0e763bf478f8f47010e0b9c717829307d6036414b8ee9053207e45e783131e1d4f162cc819d00fa1d1439d83a3278a4e8c0438e2f05d20a4c14b81f9040e4f3c9e593d38d52033436393d181c60b129e7c73b010e0ba49e6c297006e12229e5c05f1e8e3ba406c84bf05ae4f2635693c78c0e4a429e2c3a30b32066c0ce807d00be10bc26493c3099e03b49df8efd276a022424280d1007a03342458099058e4c929e1c5990e8e1d149e08089090a122420584b901be112c06682e91dfd4f062258f46a77f1bd437680871c5e0ba435486ad0d8618f29dec6a926ba3c343638f3ca7770e8c69353b99ece149c75753b79cf649ac7ae53899e4a3c84734859927114ed67818e651dfe16649358efca7673bd43638efea7633a7c75293afa72212023c1c78301814eb61d1873b27254eae75585991d494ea675784c71d494e9e9d382d305aa3c749ae8f2aa74f4cfc77b8efb26ba4d6a9d0d35b27414e9678e8f25242e166478f53a39cc2166478153a19dee0b54795539f84c21b3a9cec48b09094e6e0b68150a733046496f8eca890319b4240535b85a64d6a9cbc40b0bf94e562448efca72719b469a539185a60e8c00a8017035211e4145538fa42e3d2a990d3211e8a130c7a7538d85363bda9c5c77901814e269358f1ea70f4d7c1668ef6a5074a0c060538583fe4a4297dc4c509924bea941d28306094e0e78b86211e194e0626284c91e3e485c78e537fa6fe0b6416d8ee2a6ff3bcc16b8f2aa60f4c1c7a5537d9dfe10ec27486cd0c714dee14b81f904854de630d8302a6ef0d9c1b1885ea5234a4412153758cda37fa9b9c82f0f56090a9b8c171255d4db69b68244a6df19b477b536da4260c129b5c1971e491dde04b87770f554da639d8ce7079e349a9b2c05f26c94d9e1d183d6a6cb010403853638c0e1ab29b0cf0705663b7295bc05f256d4d7e16982c91e114d7631986aca64700f401f8e6326463a029adc2db1e0d4d661af8f1ea55f017c97b882f0f5609040098005255d4bde02f876d0f1e4bda939c4cd24e521264248244a6af21343f052b7a56e1de29aacf0906ca3a729a9c73b05c20fba9a8c7d51a19051600c80c1028a1d3a9a7c781050a1ede41787b6a69b0b8c3565349a6923b2a159c20705654d2e034853302c54d261d18f06a68f0b7476f47f38fca1fca15ac0830e760ad41495325a64a03029a2c77b0181069e1d180c1034e06829a1c2e30d9d4d0677a83a31e114cfe0438e2e85671cec04382b305294cde07b814ea66b0e8c142533389e216cc2cf53298e760b841f5530380fe0a12980c17902e639f294ac7450e760b14161926585ba0a5a717c73b1c5d48ee94a8376a4231be437683749a5b1edc3bbc82f0eed0ae604180e1057234b28f6d2c31d7138be10682e5052d)))) (q (q (ReplayFast.packedGroup 6 0x3cd48e693d49e6b4cfc2258efe9dbb022439d80cf01a2036495093b4890f09fc1e6937f033e022493981d300fa017c39d80c10ef221cc3b78487279a19aa719c03d01351ffe5b08b5d0d2a2d62335c27f24e601f40e983cd26fe017c060877910e61dbc376819f242e1bd432080890e764e8c76f861b1a5e066c22593b5007a4e7404c4487811201f439d8f0705260a5c14c8037040e121c76e848b0ffe010404d8e7a833f16643358f370b32067c77e866b058e09fc93981d300fa017c1d18e3305be3c3c06b80c10efe21343f08f2f87ee0f62737c5c70b7138ce2cc819f1dfa0e8c774835d079a1be4376873b06ea32720cfc66b058e032413f859924e6074c03e805f05ce38bc16e8f1f1dd23c3c06b80c10efe21343f0819f047f0d741ee419f84fe49cc03e81d30cd60b1c02f859905ba3c3c06b80c10ef621d43a780c91c5e3ba47a782e71e3e032c71985970e66067c1d0839d0406181c0c491d51e5e010c21d84390a42100422d80191e9208fc29a80492755080e0608781105e213c3be88650f4e4a44122869d04060d9c358885e8cd73cd413f85991e9e165c93981d300fa017c7378efd05aa3d9478f92e301821dec3be877f10ea219442687b10f4e1f84909866aa5c7035c9e84f659dfa1cec1d1899d13364c3a7a0c73b1a6a1bd43768d3704c21a5431b8d2e9cdf09fc2cc8f4f24e6074c03e8f4101ae034478782b51cdd3cd613f85990b2e49cc0e9807d00be3d1c06c8f65058e03043bf884d0fc24b8c77e8f351e6f4c2c78f4f358b323d1c7a787450e760e8c79a82df1e6d3cd62cc8f351e9d4b8e939807d03a63d1c06c805f058e03043c0882f109e03247a78e330e661d1439d82e71c5e0b7478f8ee90da63c3c35b869b1a6e1a7471883a1073a186430a867f10bd3d962cc8f4701b209fc7a7859724e6074c03e805f1e823bf416a80c10ef61df43bf887510ca21343d887a70fc219ac0358f651e3e484e96180469ecb3d1c7a787450e760e8c4ce80cd01d63cde3698f0f0d6e34da335c2d50e763ba43358f1f07de0d6c79b466b9dd207fc16a8e3303a601f439983a3050a0a2c1ec83dd0cfe0f0c33593769e83017c39d80871c5e0a5c7748029006e07e416c92910c0e10e40c44f3780be2bb279ac3a303a60b541ee85990ea70d74774427f8ea609fc3e1c089242e12247a0840b088a3cd23b9c089091200ac150d3cb0d5109fe3a9827f00fa017c7a582a10ee60b1c17182ed05de0ba478a8eef1e4a3c0c06b81ff03a21f0c7a08f3708ee478279bc05f2522181c35191d50d863cd422e8f648f87130c94886070c221a8c3618f648ee70a843a98f4b04fe01f4037873b0d521b1c3618f1526d63d94781877303a24b8c79283ef06da09d23b9c2c901ae1ab4303805f08a23d049ae8eef03fe0c0c94887a708ee21943d9828a85431d4c7a5859b1c6a09fc03e805f0e663d5406c84bb0ee60b1c17182ed05de0ba478a8eef1e4a3c0c0ff81d125220304303877b0efa1a8c43a88650d5e1ec43d38e3105162bb4150829d0cde4dda3b9c7531eaa036402f873b0d521abc3b98f030f8602ec0e892e31e4a0fbc1f592c306b60db41f88f151dde2f3e182921315d91f0e35686070ea63d2c25d80d900fa017c2258f4126ba3bbc16893848ee71aa435687450e76021c14982970052033418e87be8ea701f40e985990ea6032416382e305da0bbc17487730f863bdc9d28f1f1e12121424e80d708a24c6c79386070d861a8a3e1c7730ea60ba417682e3058e03242cc81d304fe01f45e79217090a49ac24e93dd27c21f0c3618f371e5a11747a14f3788a2111479b47c380be1a8c303931b1dce1f0c786531b80be132498d93dea7c3035c0688e66a7bf017c3d3844506063b929eec5991cc24f562228ef8979f0ba417682e3058e017c77e8f0f1dd21f0c35086c31e9a114479d91d508ba3cba3e1c1ff0e761a8c30382430f4e219469b87b30fbe0a1417b83d88ee71d4c1778773274a112c79047738ea60bb417182c70192165c2cc81d304fe01f43b987c3242e12242058bcf08964f0e22b8f2c979f3cf44fac4451e611f0e02f87331c663d1c7878ee901b212fc0ff80c125221de43bd877d0c0e21cc43a88650d461ef43d887a70d5e0c0414582410cfe0a742f293768ee71d4c17480cb0b3227d23a9c59903a601f402f873b0ea61dcc35486ad0d5e1b1c303936b27b23c7c77e8f0f07d6035c16483f1060a1f043e18865105e1e9c3c0830301823ba4264935d1e751dce3a387450d521ab43b98089090a2f3c24447738d5a1aa43a993c30b32074c03e8f1f0ee64b0c3a286d70c46065a95cd2b906214f469618f0ea78716640e9807d0d524f0c9e78eff089639829e1c73b1e3e3d1c77e83eb01b212fc0438e2f05263ba418d8c6f1e1d1d4e2cc827f0ea61aa436386c326d64f0c9ec93c58d521b1c9b580ed278a0334035806d25114f1678787450e764f429e1c5991cc24e562288f04a6d71cec043829700524f0a3a9c7470e8a1d4c04493c509092f3e015840b272a03323a9c75305a64dac2cc81d300fa017c9d58f4701b212fc060877d10ca1e9c356860708963cec9ae8ee906ca07fc12347538b32074c03e8753179e02240158488a6d7166413f87450e7601a49b586a90d8e4f0c9e58efd1e1e03b406693d1810639bc160829f11f1) (q (ReplayFast.packedGroup 6 0x1f40e8805f01821df443287a70fda1de443987650e7610bc7978ee90312090c12281f9002e00141ad8365052e10cc0388ea50196148411f4f2f80fa3cbc2e0844f08964a8677685d51dd53cbe203805f01821df443287ed1e5d4a16043873b24270b7414b8029241f03ac06651e185b601f40e8805f01821df443287ed1dfa3b7c8f08efb260a3d0474d51e180be101c797c61b1e5e10ca8e0c19f090e3d3c9078f07010e38bc77983cd26fe074403e8f371e8a4c147578f418b8a03dc1b2852100913cde227844b1ec63d742ea85c09e5f14842e24e358efa21943d3877910e61d9478380871c5e3bcc1e6937f00be1cec9b082dd03f64d9414b824102d600a4019835b06ca05847574487890e38ce99f82ed26ba1ab477d86232729121e2e281d1055219ac24387c3260a14bc30c8edf1e023a6c712c1730fc30d9495747c38d623cec77d84bb277e3cf2358c42f098612f477e93bf1e8d19ae16682d71dc1121e15481d100fa017c060877d10ca1fb43d384870cd23bec30a82e926c519a62e2852103a201f498286191dbe09fc74d46198e8a0ba435486ad0c424dac36b461580be1cec7738efb010e0ba49bd44878b8a14842e0805f07b2101c2198607089e112c35682e908e73bfc2ea8f0087b310bc77e93bf27810aa62e2852103a201f437a86ed05e60b8c35486ad0d8a18f4036930501d603340438efd1dbe4ecc74d82d7097609fe07b8365009108fe0b58166833f067c3e1827f033e3d9c7a5823f01ae034478a8e7725863c9415a82a8874319041cec61b1a550ad616e82b4847f067c7a5823f1e4a09fc1b3d2c3001108fe13f819f1ece08fc99f82a9a75a3c0a11fc27f033e3d9c263807d03a2017c16d80c10ef621d43d88eef047e3c0c33683a303fe0a2a11fc19f1dde09fc7b384c700fa074402f82db01821dfc42687e10b3638d4399823f1e2a0aa4358839d07ba0f648f0836706c60fd4334885e873b1ac403e81d105b60e841ce82030c32185442f42a9810e0b6c060877d10ca1e9c3bc88730f7a38d4399873b060a38c41fa8299052a07e4103929104823b6c30c861506c60aa442f423f810e1dec43a874f0ef221cc3b7819f00fa017c39d82dd056a0a4c14b8e77053207e401e8e33012e11cc0cc8018833f09fc0cf8487047e19ac71280d101b2484c9c44e25890e09fc0cf823f0cd6002c16a808924e6074c03e805f01821de4439876f1c4a011c78493a508961ffc9c44e2584fe121c0cf823f0cd60b7c2cb8e251e574b0c7904e25a42e3cda335c1d300fa0e8c33582df1c4a0224335848908160b7c1698279242e49cc02f87450e760304795877f0f02213441787e1109e3cbc1ee83d91e8249ac1608bab250a1a748e082f71e194a1639d87451a6a1a5469b86d10cc20e1c69c51c18d3a0bdc2228f0a8cd701ac044866b1ecb033c066466b85a609e490b927300be1d1439d80c10efe21343f0866b1e560f647978f4124d647349ec82c11a6e2eac17b8f0b088a3c327a0c3f71e213cbe39d92170e8a133c3698d370d6e112c7864f2ba4e60b4c02f80c10efe21343f08f2f1e311ffe14f939d1c6519ae939805f01821e04417884f242e1d1439d85970cd634d43ff8695273e34da3ffc69d0d5e3d02335c597242e3d142258f5c847f121c0cf827f0cd608fc79580d701a203649c482e10ffd3cae13f819f090e19ac11f800b0112122420582c7242e074c03e8f2b05c24b8c98d8ee58c3611147724f2b9e564e9211fc2c70dda485c37a864104f249cc0e9807d00be1cec1e683a305e208fc06080d101b2127c9db8d2f0c36470211fc2c70dda1bd432081d30e7608fc6978d350d2a0c3c69b423f8efe21343f0823f1de519ae0cf866b1eca035c06880d927124b0c3ff4f65890e09fc335800b05aa067c90b808924e6074c03e805f01821df443287a725424b8c9428f65091200ac9875285a4e601f40e9800b05aa017c060877d10ca1e9c9bc8745099e1b4c00582d500fa017c77086b7250a387a971c0091e394a8613f927300fa074c243866b00160b5402f80c10efa21943d3819f242e165c79b8f651e793cde2258f368b2f02242cb4f6585aa017c39d8eeb1e4207fc30d83ef06b6091a79bd2c31e3919ae13f819f090e074c03e83a30cd61cec69a86ed242e1bd43208d2f0d2a34dc3a293d90da61cec69a86ed242e1bd43208d2f0d2a34dc4cd80890e8e1d142428489019a4f6479ac40b01c212e2335c66b01a203649db466b9de60b4c939805f01821dfc42687e1047d165e07793d70911121e243819f0112165c33582e709124e942058f2b888a3c6a335c597033e022439d93cc8017002c7954597833e0224244840b27b9121e0cf80890912102c243933f27aa4e8a243c19f0112121c2448037058e032c39d866b05ba0a542cb8e2581ae03643ffd3e124d63c422cbc29904fe1bb40cf92170dea19040448489081600d4242859724e6074c03e805f0e761bdc060877f109a1f8476e87ff099e49ac7128d3507ba34bc1ad86951a6e136c69485b31a3e152429f818702c1389603e805f01821de4439876f01121214245873303360e841ce809d17ee398c7128e670c36080a3ffc7470e8a1cec25c86d3014a1ffc0cd8d351a5e1a5469b4edd9e8a111479c466b84fe4e8c783844b0cd603449da4487833e3b74243933f2746) (ReplayFast.packedGroup 6 0x345435486ad1e3a188c1f583210dad0d9e0cc91f5001613041b392f3a6fe4bae24f819f0b8a14840cc807d00be4b8e78e93050a5e3a7c79180f7039e05cc950c0c125d605428fac4cf093e06643a291c123ea0b1c35486ad0dae190c310938305963b9a8fac1992382133c24f91f5250b017c3a2873b05de0fac1f786a90d5a0fc41ad86af0dae181c321862127064db477351f5893e067c2e281991e3a14bc2308f22a3830b8c35486c525863bb62318f26893f067c0cc849f08963bb48e080471dc947060cf8f4985da3cfe8e086ac9ddb112c24f8199033e3bb40048ee49e571bd437682c70d521ab431e86c31dd60b2c7884eed889610bc0cc819f25120bbc772d1d31e41127e0cc819f08960fd68e98f2a847f170411f8401080e4a74772423f8996171429085c100be10cc227861b254106660cf8199019e035c06880d91e5a3bb41d18f31010608fc799849f23a60fd2251c3650cda326a1fac3cd0b621be4376873b1e7a3d1c9978f611dd601b41be83651e86326c3368f5c847f067c0cc80d101b23cc404180d71e5a3bb41d180cf0b823ccc11f848509460fd2799c06b05be0332798d1d31ce508fe21783a123a63d1c7ae866d047d3cb68e98f109ddb474c76ace73056a3bfa5fbcf07056a39ea1d0c6f50dda3b5211fc42f0dea1bb439d83a11dd5066611f819917ed345e3a284cf098249b4542c2ed15092fde044819f0912102c90b8f2d08ae4b6a0ccc199033e08fc25e89f4950b3bb435449f58112122420591d313e9080622784451e6506660cf823f0b820224244840b090a122c90b820105a6074403e805f01821de43be887310ca1dbc3c583f51e5a010c0cc8203150a3c3422b849f053e026a542c0890912102c01584850e8a0b7c2cb80cd01c247920ccc23f0112067c244840b242e170420085c50a420804169807d03a2017c060877910e60fd479680430ef621d43a7876f03fe09fc00c8ea3033214cc5fb846f88c23cfa1fac44b089e111479985d51e6108fe10081d1033e08fc2e28d1708de3cec982852f1d4a3d240b98a851a2a3d3c26083f49a2b0bb49ae4a859d4a0b4c3f08ee888df067c100823f1a2e17041d1873b098e12ec23784771a2a2a1494f82ed277a0bcc8fa4a858b8217141e685b10df21bb439d92db260a14bc1be87d51a1a07ac8e98a851ec205cc7a851f58e8a1aa435684db1e7a188436b4f4385c6483a68bc4c3097a0fd211fc20105a607440cf807d00be03043be88650f1608fc68b93ad1e764c1475285c501ee1484297815102e63d2268bc23f04020b4c03e81d100be03043be88650f16067c2e285211e6e3d0c1018d1704fe3cec9828ea49e870bb43568f432383188c96a4f378b8a148402f8f451e6e14bc07b815102e63d8a7a1c2df05e64ef49ae86a90d8a118c7a14d17833e17042e385c50a420804169807d03a2017c060877d10ca1e2c3bd88750f621de4439880d074616c439d820303fe0a2c23a827f1e6e3d0435186af23ea3d8426d8d169ec34cbc7534f4180be4f1a79bcf45260a3aba13fc1d100fa09fa797c05f279108fe100819f047e4eb42e08ee5889e112c7a485d51e8d389e0c49384847f08041d187451c4e08fc7728f4f05da1aa49e28eed8d5a188c36b4ee5833e3b941768f36847f389c10082d300fa074402f80c10efa21943d3823f1dd20d74576423f84020b4c03e81d100be03043be88650fda1dec43a87b10f2609e41e6819f2722112c11f85c50b820bc4290843308a2113c30386a31dda17543618f609ddb175c7a84e2784020e8c71382df1dca3d3c9e293c09dcb0804169807d03a2017c060877d10ca1fb43bd88750f621e4c0cf9391089608fa713c42f0dea1bb47138f4f1dab0b8c35486ad0d8a18f2713c20105a601f40e8805f01821df443287ed0ef621d43d88793033e4e44225823f0b820b8c7ae859b8baa113c7b1423f80be17142e085210866113c30386ad1eba17547b1420183a2067c03e873b040211b40449217090a12242458037081608fc23993cf052e0a5416e82990b3649b47868f2d0982010c24f92f325c5166e90b84cb1db911ce2368e61097a474c77f423f8b8a14840448489081610040158037242e0f3402f873b047e38bc9e7829726fe0b74060877d10ca1fb476e84731daa3b9a239c05f1dca10ca11fc46d047e3982100c19f2382080426084c707eb474c7a34201a3820b6c0e8819f00fa017c060877d10ca1e2c100933f07ea3bec9828e9b0b8a03dc290852f02a205cc78043f5a67e08fe2e0844f089611ca100d1c105b601f40e8805f01821df4432878b033e4784942823f0406080479d93051e823a92100c19f03a20b6c03e805f01821df4432878b0406166c100420380be3b9c9828e990b8a03dc290852f02a205cc7764201810e0b6c02f80c10efa21943d3878b0ef221cc3de83cd0df21bb4399873b1e5e032c2e285211daa4c14297837d26364d8c14a829905fa0c041fa87d50d2a4a44122820106ca389c10153638efa21943d3805f006e07e412193618c0e10e298dc05f26aa3c4c74e817302a93b56043877d10ca1e9c3bc88730f7a1d9416d805f0e763c349718299052a00cc0fc820704823b541ad836526ca3a8c0b58160a5c70b6c18086b725b7474c79e4f2f810e1d1439d802985260a5c014820725b60b1211fc08705b6))) (q (ReplayFast.packedGroup 6 0x2c610081990df21bb439d84cf016202fc25e84c1097647d49368d17250a4df490b93051e3e3ba46918486a6fb12f425d8f3b0112122420593c29a470df4752843787460d9464b40b1840202c400484cf04021d1405886d303324e249b780b1086e4cfc9d0807d00be066422584cf04021d14369938926fa0744060877b10ea1fec3d88793032a1cec691443781624e2426782010e8a1b4c0cc843727094ce614c9338886f02c49c484cf04021d14369819926de02c49bf81990896133c10087450da64e249c7806d1de6118422b8f631e72102421b93958a4214d413f8eaea6fb002c78e8ef70d6e485c9be539180fa017c060877d10ca1e9c0cc928704820d6c9b44d23a4da3c1c9a493911a46134c23d538fa6de3d129c4c4cf04021d1405886d30896066403e805f1e123c3478c937703a20b6c0438e2f01823b843be88650f164c6c78a92e327114c6e2e2853b0a4214bc98d538983a201f402f82db01821e04417884f0efe213441681990b6e135c34e52e39bfe1a5470140b18896133c10080b1150a0804971928524f20b2c30c8ee6a5c73c3430c8d15250a4b8c77a40b1899e0804542844b016207440e78cfb1e3a4c1474f40b188964e24100819900fa017c0588f1d1dc6485c30c82cb1e3e3bdc06081ff0ef63d0443a86ad0d461e4c3fd80c9018e1abc7188299053e0a6c7348ed300aa02ac053848b036a11fc13e81a48163066439d93bb0402133c3a280b10dae01f402f844b27120b34060877d10ca1e9c30a8efb00da188422b843908123be230ac2e90c321ab43038614816301f402f844b27120b34060877b10ea1fec3c981990e761a8c9c783a30352348c00a801309a63d0423d80b0a71f112c35186070d520ba403e805f01821df443287a70c2a18842318f04a71308040cc873b26eb3c3430c9374a70b4dbc0055383885e1bb437a86411dc20fd478c4a858e8a2a129becf1f0cda37ea9bbc73b26eb4d04693536f8d6e380a9a3cf150a4e3a72975c59b1e114b8e1688ee0a53f3bfc077929e9377123c4dd420184020b7c035819901d64a7e50080cca383101c2404f378e76349a797d3751e3d33ee0e881d31e4921260cc859b8e764eea100d2c304010ad642480c085530b445764201856a080479080ef03320a2400582a91e3a01b490b8f1f08de033416e92ea88df021c9b789f88553002c24f8ee285130b8c67d4201856a066437c86ed08de166c154820125b6485c982837d27524a7c144836519cd08062e0842f09964c847ae91cd0baa08022cdc59b24e63d9c26584c7271e3d322cdc3a105c61aa490b86c71eaa13147a3446f83a20ad40cc807d00be11bc154937f01821df443287ed0f16166c11f820308de0ad40e8807d00be0664154937f01821df443287ed0f16166c11f85c50a4216c413f91d31ec1166e2e08f5d0b363cda237c2b503321cec2378eeb01de349c4fe8a01019a0e8c9a3446f83a201f402f82b51e5e4dfc060877f109a20b40cc873b08de4eec03691c11eaa3c0c077937aa38301b403e81d11e5e066437a86ed0b7628042db85210b8e03ac06682dd26f911be0cc86f50dda19047a683f508dd3cbe1d082e30d5201b436393771dd63bfc16b81ff1e5d38d677785bb086237e2237c1990e764eec71a42b588de0ad425e84c10976470493642b588de3b8c15a819900fa017c2e291c10a424dfc00592e3093f1bd4376842f093d478643a87fa88df0ad40cc846f097a130425d82a924d911be0e882b5033201f402f85c50a420aa49bf80c10ef61df443a88650f261ec43fd878b089611bc79b820300da485c982827f27624784075937b810e0b74066446f8b8a14842258ee704fe3a8c299846e9de3022424242a98e760e84171806d242e483c1548eed8746264215ac19900fa017c22591f51de23c947718f1d03a601b490b8f1f1dda4dfc00580c10ef621d43fd82b50802005c9e384389ddb0b8c35486c51dd947d625f84bb260d3bc622581990e763bc49bf8f4d00da47d46938a0107463b7c16e920ea3eb485c03e81d100be03040cc873b26f64eec3bf884d105a1dec43a87fb03a2066403e91f4a6f701b403e81d100be03043be88650f4e100400b84390c0e4bce1ae82469e9b1bd4376873b1e8a19046fc8d271bfe27f434a83a31c063bec16e93769de30e8417186a90d5a01b490b86c50c0e4ddc9798ef103a2066403e805f0e760b5c060877b10ea1fec2318f4d1e0a11ec24783a31cf2264407080cca5e74bcc778c4631de14dde39d808705264db618e80cca6c703ac0f852f3802e074403e805f05ae4a42975d3751ded0ad6240847b1dee123c15a8e68a3eb133c3a3874523ea16dc268847b1b2a398415a84b4a3eb3d2c781847b056a123c73b4f3f9dc60fd40054f319dbe0ad4731449f8c820fd630d8df886cf39a415a8ef6833f07440cc807d002a101c0d483a307b106660cf819906ce033c06b80d101b23b947968f3105c2020c9694367833e0fd41b391f505d63cfc02343f5a5d6127c1b3869300110d9e1b3819f03320fd224fd2eb0d26127c0cc8f1d25e6485c99e52eb86ce127c0cf819900160fd48fa91d31dd63c441659284a3eb067c0cc8ee506cf127c0cc836723ea002c2609363008e3c2416792eaa6c70d9c16f92c30332127c1b391f5001613049d392eaa3eb133c3a2873b05da) (q (ReplayFast.packedGroup 6 0x8042dad211090f0ffc23744819dca3c92239c405030602c410081990df21bb439d8f21150a0e8c77584731e7a485c7a384c51ec24cbc1b2837d192d11ce0c180b1098613247a389f51ea911be9b48d6e880b060c202927308de49f426584c723a64c1a237c18324e602c47ae8f550996131c96d92171e8d10160c1820104063bdc2028e6108da13142438f02880b132435884731e05080e9e786190f85067e7888ef505d24daa0c1c201033e060c00441a59dfe0b9c0d24183833e1cec17783ef0d5a09440cf82ef040202c439d818304060b24202846f0d521abc1f583f100fa017c8e98eef03a64a0a237ca851dd510160c182030592067c1fac73b047f0bbc1f7835b07d60fc402f8aed0f4621cc3de93da8407067c1778183016208040d292fd1e1a3c14101935d08a23bea101c183040202c40cf82ef034a3c3497e86ad0c0e1dcc77e873b07de0d6c03e819500be1bd43768edf23a618f493c82b5258e4b920d2c73b07de0d6c1f583f100be3bfc0438e2f251e0a5c775829903f20b2c962419f830602c4100819900fa017c0d2819f267e4e1c060877b10ea1e4c3d887fb040608fc1fa859b1e42002c78e92171e3e11bc336848108fe005400b848b03460a1c0da8299053e39a407180ac87eb08fc10180b1034a01f402f81830402067c99f938701821dec43a87fb0ef221cc3b7819907ea3c8400591c11e3e022493587ff1cd10fd6424823f830608040cf933f03323bdc1ff83f71add080e05881a500fa017c0c18201033e4cfc9c380c10ef621d43d8879305da38cc10186ad1a2a188c78e84511e4d080e176806b0402066403e873b074626440d48013050a0a7c54286ad019a188c0718e791a2a1144736419f816206940cc807d00be067c9bf80c10ef61df443a88650ff61e9c11f820310923c74771800b242e3c7c18184810c0e10148ea8f1a840708fc05881a500fa017c0cf937f01821dfc426882d0ef621d43fd8183040206641018f211e3a3b8c77b806d242e4dac78f80c707ea475478d840508f6116c245843b1e46138c290852f0b8e16d479243f5810e03043bd88750ff61cec303929103f2005c14a847b0532122c71886af09c9080e11f80b1034a01f402f819f26fe03043c0882f109e1dfc426882d0efa21943c5820103320fd47798ee71dbe080c775806d1dde4dac2dd85b7018e14842e3926c87eb08fc05881a500fa017c0cf937f0182060c10081991a4638d41fa86150196181c76e877910e61ef437c86ed1bfe1a547664edd9e8a475479c845b08764e547b14e35847e067c100819905e23bec0368a01261d348e3a28eff0da63d749718615810e03043bc88730f7a1cec15a929106b607e49b4829505320bf21fac08703061cec30a423f8162069403e805f033e4dfc060877d10ca1e9c11f83f507463b8c9bc800a87eb066479b423f8dda067c37a842f0c82066411f8f3e87b30a5414c8e30847f0664058819f0dda1bd42178641034a01f402f937f01821dfc426882d0efa21943f683d91de608fc71a43d983320804058819f07b21bb437a842f0c82069403e805f26fe03043be88650f4e1de443987bd03061cec691808726d6031c1fa86af1c620c1414c9369052a0d6c0fc824087eb1bb437a842f0c8206641fa819901620f64217807d00be03043bd88750ff63b748e68f4f080e4a12691c3f51e0d185614b8d2305250f6637686f5085e190477583f51eb9067e05881a5040201f40cf83d926be18544248f1d1dc607fc7a086a323aa1b0c78d845d1e4d185605881a500fa017c10083d926be03043be88650f4e1de443987bd030606647758f2103fe2bb47a0835b0d464da49e943d9816206940cf820107b23c7430c8ef687b347d405881a5033e060c100819900fa017c37c86ed059a03043bc877d10e621943de87a70c2a398476f83d90d5e3b36182837526d10f6603e805f01821dec43a87fb03321aa435180c71e82139400b92a8834b07447728cfa833f067c1ec820126be060c0cc807d00be1cec060877b10ea1e4c3d88ef91dc60e8c4c881a9034a004c0da828505320a7c14d8e6325d23b3277cc77d10ca1e9c3bc88730f7a017c576830306b6181c30886a30d5e1b0c18293691e4d0f6610080b103321be4376873b1e420e8c1ba83ff26d234220cfc42f016208040cc807d00be47d49df8f2b1dee0744060877b08a2111443a8f051df21e4c3fd86c3239a067c35483d9018e4a1623d848b09c947d60c180b10e763bac77f8f2105ae021c174829705260744691c1f905324e420c1c2010306348c0044f0d85ce4daa691c18301620804788807d00be1cec177936b07de1ab477a835b0c0e348c9de8ee123a60b4478a81d30569348e97e8d22830702c41008f11033201f402f8f0903a2060c78c82db01821dec3be877f0f0221d4432884d105e1e4c3d887fb0f1620b442791f51e1a4c34942933f275e3bd2942c06d1e123c6416d81d103323b8498d8f1525d616ec77a85210b6e4dac2e380c724db13a4357869d0c0e10ea8fac201030606649c1933f26ed060e10080b11e22060c17693bd0d521b0c691c4511e2d060e1008f0903a2066403e805f0e7619ac060877b10ea1e4c9ba82011e1207440588f11033201f421793bf268206a40d2844f088a03c407a80f7036a3c4c7858e851d3a060c02d85130275) (ReplayFast.packedGroup 6 0x664243829d010a4a2c3a7873b0366009c07d859705d219ac02f86191dbe4c8c74c8e811dde01fc0b691ab250118660cc8487053a0214945874f0e7606cc01380fb0b2e0ba401a866b06c6165421c8d2303fe01fc02f86071e820c0c26287ab1d563a44417836502da4bda2cbc66b0e8a1ab435480cd01da1b5c3108ee7150616567518bcf1d110d8e7418bcf1d350a7633580b11d723b0475f8eb301ae0a742e2853b0a5e3a5476281d51c490a760588ebf0c323adc0ff81190cce19bc0408eb901ae38a402f87330e76060c76392fb252203047a0877d0d46219435787a71c622bb414e827d0e260d8c693859510bd121e0cc873b0b2e02140d98027090e2a14176930e890f10bc2cb928b150606643a7873b010a06cc07d866b090e0ba41598df39dd2348e7528e8b179f0d940b692ae950702c437686f703061ffe2e2898f0b811d3e96893e08567101c26180810cd61cec04281b301f603c4945805f01821de43bd877d10e621d443287650e9e1e2c3d382b30ffe0e9674c8e81074a4e6a3ffc73b010a06cc07d80f12516017c0ff8019007e39f41b28aec85671cec04281b301f64a2c7418e9b05663b7a2cbc0b11d82165c17686ad0c4611447644597833202c475c85970b82113c2eb8ec48b2f02c4759848705d23adc0ff84c301020b3406b805f030611449488ec90c0e1a8c361844b1d85121e2179288890b4d7c9c38ef486cf121c7758ea71d1a0ace0b6839e833302c408c873b06ce0acc75d800b010a06cc01a81990cda32220ccc2b303320b7477b42b386ce1d1c3a282b3267e0b7c2db85970ff6133c044848509123cd479942b381621cec15987ff0112485c2448ebf006a06ca3ffc2b306ce4dfc058811900be1be4376873b0ffe021494581b30b6e0df4013803501e203ec16e8a830b8a14845fb8d230cda3ba479d8ea51d1607fc1b2816d179e054a691d28b1dfa3a6c0ea89f497ef017c7578f071de63d140ea836503fe1f0c5e7c78d109a1ea49b0824695070b7439d8085036603ec078928b0162046402f81830ee627d47308ee91d4a3a2c0ff836502da32740a7827d0f1a2e54426830b0f52340434a824693eb1cec04281b301f603c494580b10232017c04084c70cda3b7c7418e9b02da0d940a7878d109a1dfc06080d125a239923b9c0b103061cec04281b301f603c4945805f1e0e3d9c3e1807f24e61e34426877f0ee603023ffc0b10e763afc3fd806d010e0b7414987eb862a0332159c0b10ffe1fac2e285210b8210bc1b3937f0dda1bdc159928b131f175c2a242b3885e4c84058805f1d963acc76087fb0c36101c15984331d621fc40fd93728fd702c43f587ff8112122401a840b24e2111475e47eb8dda0d9c37a842f0c824dfc05881190df21bdc990844b0ffe4a2c2db837d0a920b7424f807f109219b40c48f4b0fd63a92424c73b010a06cc078928b0162060c75793b91de60d94024877381a21dca3ffc6ed0dea10bc32080b11d863b2c75987fb01de186c04382dd142a03322dbc73b0b6d1fee05893988b2f02c408c8ec31d96165c96f47eb8a4e378a24fc6ed0dea10bc32085bb093d1f0e02f8eaf1d261d3477947bf83aa3abc75287a38cda3a6a3a6c3650e991dce9688e7a8b773c1c30d8ede893f3b7c74d836519ed0d9e14482e301621cec2dd8367051202c43c0849f05c61dcc35447818e8e1d1404280830112397c25a89bb1d811dce1918f328d63149c9cd461585ae3b7a1b3c28905c602c439d83670b773b0c2dbc0850366009c90743678162112c2db8d1506ce3afa2dbc289016204643a387450742485c24f808501063b0425a8475138d127e1d0806d1e85121e05880d101b239cc9688ec2890300fc239c16d00e10d9e042820381d63cca0ccc0b10e763aec77b8085259e06ca0c1c1d503b23aac9458ec6816302c4067818303324f840418009033f0bbc9694199a586060e10181990162035c06880d9033e060c1b38e69001649ac79744059dc6002c37a86ed0c823c7430d8df286cf06642cd8202834b033437c86ed0349080e0cc80b101ae067c10193e11e323bd40418e2f1dc237fc1b38df90c1e1a5478b865d1c050d9e05880d70406067c06c819901a2060c9f080831dea38bc06786f50dda18e432b84e909ca177c2558f1308b63c2a101c1990162034406c8367040601ac99f82df253d080e05880d11e62067c5fb8199019e1be4376849f1e9a01b450080cd034b0c341ba846e833f069414480b101ae0664784819f090d080695f87ea833f069414480b101b2035c0cf8f0907461cec0cc80cf27c2020c4c780cd05da48420d2c0b101b2034406b819903071be4376873b1e223c8476a83a3030609641308ed906a61cac7ad8c231a4a0d341c787251d1a2a0c0c68f5083073c8437c86ed0e763bac1ba835d192d02c61008405001210140c180b104021cec17783eb07de1ab435483f106b61abc0d282030ee6094405f91d308e612048d58eee8903017c5e744739e1e131478a42038402101417786a90d5a1d143df41a585de067c10181a50ee63bf426292fe880b066439d84052776060c239927301624cf40058f25242e132c96d4473880a060c239848100d6345417687730b6e3c742618f1e8b6f1aa43b981990e760e8c9e28d21132211c406684dd1a2512060c180b10b6e4e0424045b78332))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc3f8882f04ca1eac3aa8ece82f300fc72180e71d6e3bf477b80691e06166450081a482db00fc72180e700d20b8c0c280cd003a01da058c0b105a60b4477140b18c2a3bda04cc285002607fc0d48ee90b323bba01fc03f258602c404c8179007d02c604c803f01620214175806b257a1cec15983ea816300fc04c873b05d60fbc1b6933f02da4b943fd92c31e91026639d819901120a740cc8089007e02c439d80991d6e0b9c9e64099813202c475c8eb3007e00240b680b501760fd401f41998332026401f8009007e4a2c1778196833302640b680b5017600fc058805f0e763acc75c8199010e4a3c173829705320fac1f781f906310666058816d016a02ec01f873b0ff608fc75b41798542011a0b6c179007e05b439d82eb07d64cfc0cc827b010a4af415b804703c2067a15bc5b704f71cec01f83eb016204643fd8eb705920a0413d8eb90d524ae418d88f8833300fc0b6873b05d60fac0358199010a4af4159c1e10199066601f816d0e760bac1f7836d06b64cfc0588ec10ff64b8474a80991d724be42618d151d7d05b601f86f90dda05b40cc928b0e9e0de49a9419981ae00fc05891ec82db00fc37c86ed0e7605b416383ef03324a2c1bc4199807e02c475982cb23d905b601f816d26164a2c0cb803e82db02640588eb91d823acc0b684c509763b1c8e98ec282db02c47608081007e017c39d80c118de1df43fd8eb710ca0bbc3d3861707dd0266961803f81621cec01f8ebb010a06cc01a8c89016200fc3ae8ebb0e7602140d980fb1d0e05b40cc874f2656046404080991dc64cfc77b84850cda002c15982b703ae3d2479242b780be4a02159c4c31a2a3c7204cc081016200fc3ae8ebb0e7602140d980fb1d0e05b495e81b503321d3c995839f0ece21d43b882b303ae3c9477292d11cd2123c04c42b3833200fc78480b10eba3aec39d8085036603ec743816d0e9e0e7c3b288730f0e1de4165808101e2017c0608151098a14842e28f24807f05e401f42a180d60bb41508a84853b06cc01a848882f3485c058929d006a102c9388ebd088a3afa01fc0b102320a740bc933f0ff64a2c3df829d02f24cfc3fd873b010a06cc07d81990e9e4a2c9ad82b300be0adc7528e8b1dfa00fc0b6807f256e030468b92731e8e474c7a542b7853a05e499f87fb0e7602140d980fb03321d3c945935b00be020415b836701810ade0588119267e0e9402f877910e61d9415b866d09023a0a15bc77910e61d9402f84811d2505e6159829d033202c43a387450e764dfc0bc808525164af40d980fb056e07540c18e9d1d5e3a8c75285c50b82474c968852f03be1b4c75384b51cba3aa435b848f26022a8215bc199053a0acc9bf81790e7602140d980fb0e9e4a2c6f9829d26fe0664159817925161be4376837d05f20adc1b3c4c5098e4a3215bc78501021cec04281b301f603c43a7928b00be03043bc877d10e621943b2878b0f860d9c15b93231d3211cc74042b78102017c060877d10ca1e9c3bc88730f7a1dbc14c80b102320c04943869526d24a441228475000a07ec1b2809b1d2e0adc72e436780be3a74742874d1dc10be639d8085036603ec0788035004e4a2c4fa8bf682f302c476587fb1d723b0475f8eb30102131c0bc81d503064c1474a417981ae021c058811900be1cec06087790efa1dfc4398865109a1d943de87a7105a05e474a8365056a090434a81f907b105e606b808701621cec1b3803301f20a5414b8e7f0532031c1cf830105fa05ac0bc86b707e23b1417c8ec286cf01b404380b100be0d9c9b280711d6200ec02182070072102475e436781624c14763806d02d6058c29085350b7215bc76242b3853a0664058811905664cfc3fd928b0e9e1efc3fd935b06ce4a2c21786ed0dee1ffa1b3c7fb0e7602140d980fb01e24a2c21793210162046402f8367010203043be88650f160e94243866d27724e6c749448780be3a0c3588f02874b1e8c757436780be3bf47528e8b1e9601fc0b6852725410d8e7878ef50cda3c62159c42f053a06649bf836325162a0c0cc829d26fe0d8c376928b085e1bdc3ff829d26fe06641b1808525161d3c39d81b301e203ec217932100be127c060877d10ca1e2c1d2829d03324dfc1b1928b093e1cec04281b301e21be4376837d0e9e10bc99082b306ce1e1414c8486893f1bdc376842f0a921bd432080811e9e3a947a581890a4e278a243c42f0dda1bd4320805f10924a1c30d8df5079e0ad21b3cf0f26aa3a749a3808100910ace1b1928b0e9e10bc990805f0566127c3b9807f1c4d0d8e21786ed0dea190499080b10e8a3b2c75c8ec11d66186c1b1818323a61b4c76186b71c310d8e30d808101623ae406b805f06ba0ad214ec1990162121c14e806b150a0bb468a8ebf06070214987429d890e0664058829d25160c0c0ea81d903062a0c2e2852f23a63aa42308f6086070664243829d010a4a2c3a7873b0366009c07d859705d203c4335805f0c32171429083031dbe3a647408ee900fe05b40a887870f1a21cc42687650efe0d9c06043038332121c14e808525161d3c39d81b3004e03ec01a866b060610e42ca43038c3217142908199090e0a74042928b0e9e1cec0d9802701f6165c17480f10cd6017c3038363060601fc0ff87ab1e8220bc3b6878f06ce3a941b2815686cf12ec8e983668c33) (q (ReplayFast.packedGroup 6 0xa413f91d3011a392c7748f0f1e9e3d1c03184c101b603043be88650f160ffc03b816b030a3a943a9933680ef039403381ef0eb201da046c02900321d1413f91d30da61be437683ff01ea023411f837507ee361435b83a11dd508fe13c83ff0e8a474c3a386f90dda1ccc7708e2d06ea16d41ae8cb10faa0fcc33184750e8621fc42d87bb198212d404582ad0e76327417c8b94811b0064014827f23a60ffc07a86f90dda02341ba81a507b23b7a0d2c73b0746069207ac66b03a201f439d8f191de63d7403184bb01b603043bd877d10ea21943c987b10f4e03d4043823f07ee49fc99c824081eb00fc72a80e503a201f4783934903fe0a1414c829f1cf62f8493a81b501ea3a4a15bc03f0e76390c72683a30cda1d8a13fc0190df21bb41b3827f1e1e0dd43a9831884ff0d9c00c86f90dda09fc15b8eef07eb0dd41ecc3f707430d74658439d807e390c8ed859a86cf00641ff431987ee32c217cc46f03362c7c0528cc08567018c979408d8e760d8c9a08d34805300643a2873b011a021c1748028811b006437c86ed0e7602347878efd07460dd41ff875307ee324a058c0e52591026606d84bf0181023600c80b123a60acc1b382f9073a16d40258367074603b48e9866b03a2166404c88750fba0fdc03380ed23a607449b392a50119026603e87930f620c6404c439da3a6006401f91db0b690be61d180190cd6074403e87450e760b0417c829f01a62e7c47b8ba50b3211dc77780c103fe4d3a1b3d1d304fd0ace8e982b2853b1dfc060427f856e3c52058c0190cd6074403e873b053a02c47758edf1dc212ec06d83a304fe17041b383a105320ffc1fb8983250d0d9e7708edf1dd61d1c3a2873b058212d4731848f053e2e6213fc2b71ddd02c600c829d016217042eb827f06ce0e741d043a58976182a1d0c04b01ca019c5f081df00ed0e7e36b863d0d450e760ff83a300c619ac03e8299050a1ecc432835d10010d9e3358ef51dfe3c0406d836684ff171429085c10bae16c433587470e8a1cec16084b5073a0e8c13f8f111ce60a7c5d28b9f08ea2e6213fc4bb073e399c73a80db04fe3974223932c873f12ec1d180e500ce1cec06a848f04fe2e6414f82a31d3a4a9c768439d8cd63bd47328eff1e02034c1b3c4bb0cd2111c77d40b180c619ac0e880b105660e8c0ff82b71eaa12ec072807d1e2a036c060877b10ea1e4c3d8828506330a645f09275036a3a4407ac0f503410ace15b8f0281631d1c3a2873b058212d405883a305f20acc7888f55053e16645cf42f99cee0ade2cc85b485671cec2478b991a260a7c2cc8f14816339947818eff0b3202c214ec66b03a201f401f8e411c9a390c722806301b612ec1d181ff01821dec43a87930f620a1414c829f053638dc71f808300aa49d406f8e39014e03d40da81a0834b19b49a840198e7600640439212833306140b0418981ce03320b6c0ef019902c62478d9481374c9404d40198dea1bb439d801901624e640e881cf19f63c7c7718ef700163a7c982866d0c823c74202861b033a34aa058c16d1d7607540c180b11d2905b60e881cf19f63a7c058d3050741006605892e10df21bb40b6837d03324e640d2818900323c7c771800b1d3e19b41b080f700c610bc67093a50b8a148494d815680331be4376837d0e760e8c00c8ee91d4a0d9464e40198df21bb41be80b107460a74073801905430d7415b408d8b324eac1b28eee80330e8c39d895312aa325c64d84770b320e94336847901ee3bcc7b381ff0b8a148413f81570f1a1e2c42688650eae1ed43ca8019050a068401d808d053206d40538e7a831306940cc86f90dda05b41be86f50c82062478f8ee31e3a002c74f861b0cda2afa0c4c6ed03321bd432081a527321be40b6837d0e760e8c1508ee91d4a3d3c0c4836519310a860d2819927321be4376816d06fa0e8c14e82a10dda1bd432082b3056f0d7c74c42b38e760d947518eaf074a0e72150c6ed0dea190439d8c9b193219b47798f450c2209ac7b4429d807e1cec7208e3b094639520d2c19927321be4376816d06fa02c401f8e431dee3b7c74d806301ee0d940d2842f053a171429081570f1a21343d482651d9e07ec120429da746339a0d2c6f50dda3bec32085bb19ed066637c86ed02da0df401f87470e8a0b8c14481a502323aec7608e3d1d663a54761806701ce0d94066808303321e020d2c28905c61be4376816d06fa1d1c3a281a5074201b421786ad0c420a7490785c5010614bc25a82a11dca3c9c22f8f2285431cec1d189551322264c4c384750ea50a7614482e30df21bb41be87470e8a0a7407380cd010612d41508f1f274a3c844dd8e6885431cec1d189551322264c4c393ab08ea0d94774429d8df21bb41be803f0e76390471d8e4723b610da0d2c28905c61be4376837d007e1d1c3a28e431dee3bf476f8e9b00ce039c1b280cd010625cc4b48199896a11d44af416d82da06649cc81a501ce05e40c280e700d21be4376837502c200b418680cc84f70c3c066423f86ba3bca0d2c03f0dea1bb439d8e411c8e392c72a83a30cda34848ed93050c820e74724419982da01a401f82e301d60e840669305003a06940cc8e3c834b03ac9514199807e1cec8ed8eed1c8d05e696e91fe82db02c401f8e431dfa3b7c031816d1e0e131c0bc93050b8a3bec29084070b76) (ReplayFast.packedGroup 6 0xfc729434780960374964431985de0332180c7af050d0bee346874a856f01a40bf92b48543216c3dd419980d20662144d2f10f610a160138035087109fe2ef84e88367175c0f841838bae07ca0bcc06d0879046641787e281eb035c9b840c186c24aba046c2d703a20e8c57683dd0f4e21943ef40298fca200a00cd2c30017002c07a8f0f07fe1be4376801925160ddc752935906323c7a005c019032a0464042803f0e7606cc01380291c8e0394046933f1dee19b4060800a811b006496880291cd24af40df8e87008a06543ae806101ea3c2401f8e470e7602140d98033036a020437c86ed25160ddc3a28ee306c2023477b8785052e4a54174826900161b4479386b51a01023616580d315da0a7c3bb402980324b4437c86ed25160ddc07a83ff0e8a09fc014933f058202340bc825b0c260d7c5ca4179803203d40ca811900524cfc13f80e50e7602140d9802706c6030617680cc811b1d1499f82c11d3a397474d83f702f100a600c81950df21bb49458377023203d41ff846f08ee09fc39d8085036603c400f92bd25a202043a387450dee00a4150866b011a12d425b91d324020be40c1872d0a8605ac0ef8289029e1e34426877f01820adc06982851ce90ade78a8f130a46467c66c42898dda1cb474e8ea9050b0fdc8cf919c84ff020495e81bf036a4b44945803f1c8a38ec34b8e371c720b3403081d5008a09fc04b877110ea1dec1d280c11c9a13148e98e5084ff00fc14c829f0f0a390a0bcc29f177903d600c8195007e03d499f834704be392c721866d01d605e472a40f580324a2c0ca8085007e1be4376873b06fa4b4495e81b3037e00cc0d280f50eba391c7718e691d0e3bdc132933106aa3b4c94a836104fd03d6042873b036600cc0d292bd037e4b440ca811925161bd43a280f504ca09ac2ff427f869a2d920d2c73b24c905e639d80850366009c8fd408d811a11ba07ac03f0e8e1d147208e4b1c7638e472180f506ca19b40ee816f1caa29cc1448475096a29ba07ac46f007e1d1c3a28e411c9638ec721836508ea19b46608e55051212d2046c475198100a603080631d31006601f874500324cfc0148ebb1c7a3adc0468eb904b60ffc75882bf07ee0a6c5de408d8052006401f825f1c7900a600c933f007e1be437687450052391c78f8ef7011a3c24131825b0e560ffc76982bf06a60a6c0bc85991e4a0c0407a417996e22f9c1c68bb2811b00fc046402980324cfc37c86ed0e8a00a40bc83a304fe098c12d872b07fe0afc1a982fb050a474c36b830106ce0e741bb81a5056d0e76376872b0e7606141fb8d0f183e0e3c54043678e763c5c1b18f191e5a1acc698430185da4b5217dc73b1e1e0c0476b42858df20d4c1d182fb050a1cec76d830187ee0a6c5cb42fb9e2a0a162cc8284856f1cec75783f706be324a13fc179074600a400c933f007e1cec722827f07fe0adc1fb8d08856f00fc8f58a8484ff00fc7228e4b0e8a39541ce91d30da60ada0bcc019267e00a424281d125c200fc37c86ed0e8a390c77a8efd04c6096c39583ff057e3b3c1a983f702f2012c93a8e83069a31048f7931282f3399430980d317fe2ecc47d8477250d00a600c802902f2097c1d1803f0e76392c9c98e548053006401f8029003205e412f83a301d609fc0418f32850b1cec6848d25071a308a13fc03f0512393407587470e8a1cec71b84b5091e261c7994179803200fc99f825f1c8503d6005866d00164cfc77b8f09007e391c3a2826304b61b447938ed3057e1ad414d8bfa81330564085408d84be391a014c25f1c9500660148eb300323aec75c86f90dda0ffc1fa4077810e46fa014c019007e1d1403e80291c8e3c7c7718f0900c60b2c046809923a63b9436980f5074a1df41ff88650f1601dc0b581851d3e0d8499b40f580163b8c37a86ed039e3a7c98286411e3a4dbc30d819d1be90266046803f1c8e3b8c37c86ed1e4a1664142837507fe09a49048ed306a63a1c1a68c11186e0d841c28e9f030a297a046cee31e120b2c031803f1c8e01f437a86ed0e8a02648e98ee50b82175c79181791da60ffc04681cf1d3e4c14134839e811b17042e38ee501b612ec01f8e4701ca0e943bc877d10e6219440687ed011a01dc71884d903be0a6424780f482f301f40bc81cf1d3e4c142238f1c82f307ec06d84bb0596018c1d292910ef2181c43986a30d5a1ef435782e9271a0c0204ccf091dc61cec67d8f250b320ffc04c81791dee021c17493bf052e1ab4310820704dd05e637c86ed06ea16642628ee3007e391c03e81ff02f209fc0698e6900964804791872d05f61b0c793872519ca35b41b083851d3e061456142fb99c635ac1c38e0084ff07fc2cc84c50596018c03e86f90dda030413f92911c621df43038299053e21943518e690f4e1b0c93a8aed0e560d541bf838718e505e677182cb00c600fc72386af0d46181c94880d305f639a4652804b06c202c40c28e9e81333c9467d803f1c8e0394165806300fa3c8404c877b0efa21d443287930f1605e474f80f706c2068c0a781b502d607ba0bcc0e502f10be602891ce850b002c78487450da23c9c35a8e0284ff01f439d84c50b324a1c4d28d091ad20a6413e91bf1ded08fe17486ac81eb2f84734408d89761abc35c86a31e4e181c31085c51e3a148496c402980fa006401f81d10cd6))) (q (ReplayFast.packedGroup 6 0x1402734c955005a05a40b0924d13320e0c4918e67856e2a023f1c15d09e6145c8ea8544842b19fc13e87e28427084c10a87009ccb01fc16488109cc7175c2e144e781de139a730c4c7080e186c2194e5f81ee38e272ec2d703b24c6272ac12b06b105ce0b981548b7317242dc4e53875a06c2728c6cd09c939260348e489c9f123c2468ff89c9b1d7c4374e4ba00205cc7f54e4980da1502723c0ed01be3ffa722c2cb059e4192696c29f1a59390e02c813e9a5b025c69693029c8318cc12b4e3f8ea616d234dc66d0d3538f604382e7019938ee083926e9c7301849504e3780ba00e271ac5ed1c671c7c3804e2f85920bf41449302850f0b240fe829b050d38b635b83049c5314bc21d4e27875a0b9c1f34e2583961d2a700c3df06720eba6facc2f078e2eaa6f9c5870e612c9659283c51a0d34d6276854d0a0534ae2d2874a9a47169428b41438e3621e209ec143003e04f2690c23706a5345e20884389a2b1a3c3a54d138d0e1b5a684c5970ebe1afa67dc40b0859338632d873099b31bf43014c978e9a16d2644c7190e5931be19983b497ef1a942804be1846e0d5a5e7c23706b12ece212851c8ceb19fc43b866f0ce92e7e13782ed0d592bb63908548957f1c841bb4a8586421b42541c4f30a352a06118835894e717fc37a874a94df165c3998676881b1bec2ff85fd00ba10342164a5f89e61462525c4250c052836390815d06ed27d639d874a93c717a42fe49bb9066172a4c8c72102ba15e42a149878bd600e24c1c07d01022184277882512a7204c28148fb846e082a47bc1330a3920e62f58838910b19bc43b488386164db2440c1e3019921fe343874a90f7045c0dd48798cb61caa43ac877065a1fe41d548739c561c9a436c32d075521961038290908b21ac422486386260ffa430c4ef0b45216e03187f1262a4a5c98c800f0485214604084c70eb9148e3758522909f015c054484d87460f72424cef1253a102c8f248479092073c4234849909242340eb90de909307540e881d92121202e076880a908f074c0e890ac8fdf018429387810fde055a025c04b015121060808198907f1a4425b483d818e1aa241dc3270d8a09ca41cc5e9007106fe07d81bf03611a7e14d81fd0d3d18be03e806305ae074494c46298c5218bc38048378b5a1d2a209c41508261c020d3c07f05a6069a417c4f30a2d20b61988352905316bc17d481f86c20aa240bc38d135520361ae82a88d971b2c3a5480b8bb207d2404c5ab0e9520161d181d10341200e34491c4900304ec0a180fd06a51ffe07392c88ff71a243a547f780ba10b23f6c60708711fa60b1803524051f9600f92c88fc71f2c1d347dd8812480a3ecc2cb0c1e1ad434c47b18f620aa225dc36109751f5634691f88fa714ec90147d18d921d2a3e5c7f910ed1f0e204852f24051efe204842c8f77149c0ab47b5881205e23d9c0f902c11ec63d4860b07251a7e164869f050d0c0603f829b03fa0c023d7c04f016112b6207840d0e010aee02a82bb095a02aa3d5c071255a12ea3d3c0ed09c51e8e3a185b48f4313bc20e85008f3f013c964437b82c61c841ba437386e61bcc1bd479d8e4a0e52180c2c906011e5603d92f4813701ec04d479380c64a4215ac06305691e3e03692048f1b016c8f9478b809a4b22046c06301191e1e03f93348f0b01945254781898a49a23bfc64324291df62d7921c8ef716b490f47798e7648920b6c06d02d91dde1688a0c8ee71184906407180be01c233ac7350ce919de39a86768ce71cd433946718e6a19c22d0c7370b41167639b859c834301f40d0424180c60902143c07f050d068e03e81a2835301f40d4409780f6025a23ec08108f910ce0328432848f018c123424380c6090a122c0630489055e030815682a301840a8415380c2054a0aac06102a9053e030814e88f7020423d447f810211fa04ec07b01391dc626a91a2869f1c1c1a745058e0a1412284c7050a11141e38285068a071c14281428b80fe0a2a1d3c739074d168e39b85a28b3f1cdc2cf43ab8e720eaa1d4c7390751140638285008edf21b440f459b90f6166a3b3c87b10091d8e43287a08ebb21cc9c547598fd21f623abc7e90f951d563f4879c8ea720e441b474f907220a23a6c839102d1d0e41c880a8e67216c42346eb90b620f2358c85b10111a5e42d87f68cdf2214420466b910a20ea334c7e510a118663f2883e8c2f20bc4274615905e1f4a309c84d1059182e42687d08b7721d43cf45b791061d0a2dac8810e85166e43c87428b2f21fc3a1459590c61baa291c8610dd513661d181d105a60f5a154c063055112ee07b806125ad128e39b9332893f1c649304489810e48ca243c0592435121607484e8890303b48f140af810602ba055c083015511e603591b084af01ac12b4297810e0a5a148c08705210a4e0438292852b021c14a43b18e760ec221cc06d08710586034816082cf01a40b3416980d205a2054c0830151029e04180a6815b020c056416580d205920b1c06902c50ede39d83b687671cec1d943af8e760eba239c085235d06b604281ac836302140d8443b80da10ea237c46d0031069604381a4887b1044901443780a247ba202c06b234d00fe01f8e5087eb00fc72743f3807e39321ecc03f1c950e9601f8e48874300fc722439f807e38ea1cec03f1c710d9e01f8e4686c7) (q (ReplayFast.packedGroup 6 0x1142ca88ef144e09f433f832f077a1c0c041802d003a021c10a84e714160d7c80581b720a2225e0f5813a8f970cbc804835f075116560ee81e512da0e2445941cb923601143e58897039616540ee87cb11dd229e23a91a48b2b16541c4888c8b2b020c04285ad039a04d41c483831125072e0228897119e077445385630b2a1d340e548d78b5e12d20e5c083010a0e241c188930396073408688d68397072c54048d78a0613bc45748cf808a225c46b85630b2a1d342b188df09de140c0868e90916f1a1442c48978b8e0ef438187391d0a233c45b8e7f12c616d43a6875311ca077444b48e58112020c2e888e50b5e257c4b484ef0cca1404249848d02de403a472c083010a0734086866512d122de04180850b5a07340ee8135112e0e3c49047cb92360ef43818739010e021447287cb1d0a258c43b881b12d2066c25189670ada22dc2bc90d904fa25ca45bc1b50b8e030c0f847cb91ca246c02285c70e06030c0418087116e1f2c4e748b787120e0c4de8943116e27e60978a80937b171c38180c30106021c3e5c56d0f95239648d8045134e23923e5c3bd0e7219fc3e58ea291cb13fc0da802d003a23941a28141070626f2472c563077a1c0c39c88e50c8627e4387872710d2166c32e8e7893f31c0c74286530b3625c4434925c91cb158c2ca874d077a1c0c39c89f90b6e1d644728921150208c408683530a121bf420d860091cb021c0da85c7077a1c0c061808307123a8c4a188b711ca3a72751c32f036a0ef413e821507560d7c80590a3036e41440c681f09d3f1bf41a949f98cf21a1473c8e8110b20c848ec874b094e1b5a2cac3bd0e061ce443885b50cf23a1433f870f065e1c9c1c186431d3e178c2ca84ef13f13a7e4a182310bfd3a76197808507520f3474e835d06be0ffc0c6908904b20d6274ec08506be423a734c6891cd1243e33e890e9d3308b415e42c18106021c18d82c09d2f16942ba8a5e9d1b131c34e8617102139a6044808309b612d24dec087010a233c4b1896912e624840cd811704fa416a4d3c0c901120fbc00548e59d1a2392453c8a70712258a42cc67f1379199e23a859c8ccb1594331c4ef0a05185627685530a05172613e8475224242841b29102822b1d5c40c4045808a00b40b08169022a15fc5184115805a05a402281148b43165c3af86ba89cf1ce4043808507563ad43e542c18d160b021e9c8590b2d04566448a30808b269c73488ef008a045474c88ef077e1c0c39c82b71cf2289c1e985b70eb20eac13e891a822b18541e6811507ab0c841ff41159cd20e4c30a40458c2a045473480451d2e0e4e1c9898081370f3c4af4045810604543a48087058239a44d3861511de0efc38187390192022404286a91d3a28045138e9f008a198c86b86650b6a1d3c2d0886113ba16942d58a0b09ce1724871404581061d2404382c105e60a641df87030e72022404290e721b611dc23a86670b2e1d7c02282b720bd0116043808521b60b4c041901b005a01140cc8fa100be0344392809b0d7a0f544bb4e9f877e00b40b080851d463a7c0c390ec9d470224042818721c93a7e38186638e72198c33685b70eb20eac19789809d3b39a44d38e9b91de3a660cd8a009ccf282c2b189dc910b22143394615822a269c73486151cce1d243818083010e3a64463831305813a66467832f042a239274bc7490106021c18d82c0842b1ce41de82149ccf185473480c907de399a74ac67b0d0226f2746c19b13f13a06478867f12852436507867f121939e673c8a1f0d06243a73cc67b0cfe244a733ce67056e39e41ff831306423a041c18e8511e93a064a3868311e139e673383bf0e061ce41e985b70eb20ea40cd8969070625423ebc7390429185608a87490106021c740895b0c2a3a1447a876d84520b0a30ace691d02269c467895b077e1c0c39c85b70eb20adc1aa83290752066c73c4115805a05840c3811487a70ca4197832d06aa248208ac2b7022a25a41c18a811271045608a8e8113010e4e1e789b6822b00b40b081eb07e200b40b482b714be269c734816102d6020c04281991d2a066c1e989631cfe417480c8f9f022e0454068839300e218543b643d39d2a0f4c5408e8c87a71c3c197819b077e00b40cc816914be02141e983a90fae21ac40983831d2e13bc2b18f9f0e4e11742804e97950224c21e9c02d033205a452f816102d60f4c1ea8e970ac60f34042838306ba1c94498835907fe099c12c90d09d2f0324044808300f200bc042905d21ca40647cf835d008a017c0688071219a1d9412b88510eba43b4261863321c13a564678e9187062a044654e8d870624f2745c75907513a263218e87846209ca742c67f12e53a0e27484b49d030e1c4db4e7992d20e1c4d249a79cd200b40b08169030e39e474089a7005a058406481dd07cd269e0ee89a69d03020c0428749056e07324d3c0890016490c04380850e96077c2d78e83070e269c4cf89a51d0226aa741c089010e02144b1896d12be25a44b985631d0311d4897914b0746439273fc9630ac625b24d3c9a10ac6269a4adce7f12b60e344904e7f870e0e0c4944e7d92f626c473dc37f129539e60168161030e05a49218e6903ba0adc644897b13ae26c438283cf07720cbc39c837f12960d641148915042a288273bc7610a0539d61bf892292a7254c43e4e73992e) (ReplayFast.packedGroup 6 0x3c9637e863c9e43091495580709e3f1bfc1bc4f1d81c602b278dc2e90d4d3c660fd82409cff07fc73f4f1580b20502592cb2507720efc5994a5587220e3452a4bd397a61a0c6e54f1387920f2c5bd4f118b4a1462787c7110e1a386a0bdc17b1ef93b66390871f02f13b262258eec8eff3b243bf47739d923f843b98fe49d933b647644f0da562055206ec1fb05ae0902025c0dd00953c2e38084ad1e1317bc01c4f0794fe29a41c18adc9e0b0ed41f74f038c4210e2244c20d09113c0616b835d05693bfe10282569dfb07ec120821d0b761e9202bc057014d277e7c3817120b1154e2a985590abe370a4e6c051259127264ef89cd0aae27224efc5630aa2277a696c61b1a593bee2d5851c9df313bc2804ef789d615225fbc86909de2fda77ac1fb1d2138fe71f85d09de717542de4e2786b6389a777c06900da17042a04eed9dda115c22e91789ddb457c231916486fb1c841be4eeb8b5a297a769c02b003616947694ee98bfa3b9e37d851c9dcb164c2c885ab09e61472763c4491d8d3b8e2f385fc9dc301b403486fb0dde15223b0c7610e4d18fe015801b085a063431f4edf8dfe1bcc2a4475d81ae0b2c3ae8e390eca000c0384edd9dba458423291649dbb116c22e917c9db71114228844f22dd3b66227844b08a2463a76bc1ff0f25286e1688a1a9dab0314254868709c91f8e39087e29da7169c2164015802a10ca768c68b0e9518fe289863f0a263b32237c46f07b13b3e7ed84911eed3b36015801b0d1a10b2764cec908c2118c8be4ec9a2ea11948bc4ec788863f1a75cc5e70bfd3ad637d86ef0a8918fe013801b238a04ea31dc63f0dde18ea5d9c4f30b562eca72fc691014a12e24b5c1cf1cbd1df675c896a8a6314c432f872b0efa3ad2762c6870bf93b0e27685289d7b05bc7c74ebb80da3aec225845720d53aee03680671f0610fc7c04eb989ae25d275ac06d00ce3ac48bf84631fa93ac622584491fd13abe38c872a9d3b044c2844e9b89da1402458c8b10e323a6a4b7c71913e522c64588e9b13e625ba458c8b11d3627cc2b088a29d373a6c2ae856f13bd3a6e4588555115127ce036806909e615124b7c5690ade27323bec7190b851aae036806900ce3f8c7cb85251fa914c6298872d0a621df406287170e361cc433084e90d563a6c4b7477d9912170a298c5310ef9202612392b102ad14c62e1853117391df63be8067007e27cc0628e9d09c6202406284e90d12138a74ec06900ce3a723bec067007e27cc0b580690b161c643958e9d018a13a4271877d0fa13a7686081711fbd1aae30380cb018a01b403584e90d56444c8bb861b232927ce32f89f29d3701ac0348e9a93e723042bf85850a9620c491b89f31d3a25ba4f9c57f0b8627cc3958717142a10c44f649f380da01ac03490b906c2443a418c71b0e5514ae418852a911327cc44448b5916a10c44544eab8d1e08dc754ccd906a53a9e035806906620de274ec96b12ca3a744b04ea580da01ac751c5e70c793a7627685290b9620c638a88309d37444c1b090c09d230b2c3c940c182e20302745c1fb1a5b0b641214a37827e04e42d685168f6f28f451b838d14691e6606386ac8eeb102c241409787460a7c04b81a10006004c69640978f321e5c3db87750f0e001404b459987ee0c120d4c59903510f760ec82db07b934b61648d2c9d0b073c07b81569cff0b441234e6983aa055a67dc38d18c9209e3998826911322244518117112127ce4f988c9022623524f9c111021e24b24f8c06902c600b4066490b812a0f2c48549cf8e161c9a4dec685092925ce27987210e0125a61e5896892db17fc2fe805d19f525a634280950b2e1ac424d49678e4214fa3d1c337024a0d5a3b8c7a30ee1257e34a85e50ce1242e0de92390a0d242602b80ae9203072c041808712020c4c15e4901845a072a477c1cb0f97020c043868f0ed9167e2c2872c839726744c0859f0396246c0f288ef0f960324500819b07de240413e8a269203021c04290cb06ba43523eac08901061f5230ac1110c29239688083612139072e0e58a3091c316ac17d48af8e26179442f459f839628c42cf88af1739237e26986ba919f0fbc1ff48af8e3227c22cfc88d0b3d216642c9011091a403242cc48f092242da2cfc59f130214843e5804501920fbc2e181dd10b11f2e064802f04ae1f2c91b4859810e021442c88af0746230c0a690a48b3f14844c08045019200bc04285bd0b3e1c5c12b888d1d362162457d0ad06c244222cfc0c30e5a167c2c281f090b342441b090ce8b3f01144c0859f0e561f2c29085bd10b2223650585b31401216602280c901062164446836106be0fbc884488d810e429414f82a3214e099c8494859a02a0d8481147cb819200bc32c82568b3f14842de832f010a242c463890112120efc0cd84ef0b66167c848835f1d1620aa2cace3f0b99139e2bd8c888397072c4c043a98b4e39a20e5c045134e246c0e58595119e223445783a91a5627ca1d4c32f077a1c0c39c8083010a066c42c85b709ce1d643e583a9053e0a8c1ae835f2112421c12c908a90b30224041868510b216ac21284b6915f246c0e580450b2a2234381838911be27cc0f588ae91bf19e419783bd0e72020c042819b0b6e139c3ac87cb07520a8c1e6835d06be0ffc8448259210d2236470838903d62232467c91b0396)))) (q (q (ReplayFast.packedGroup 6 0x18f2932c5ad24c9438e8718c04a5a74aa477852d19a02388c6f5838924862b6a967c38319cd4b1e1c18cf0a58b0e3c53a52b985da1aa2947c339251d4a862c292a0a21f0f7c7008721221d4ade39b8dfe9e9f1cdc7a752b589aa025424b4419883217f2955ce1d0d062ff26d1d2ab1c3d2fee38f919c978f2f1c6d1868517f54aae3418bfe978f1a043418bc68cef13cc33b52a98d1a1b6a953c70f19f94a9611191aca5471c2c4394a95871e2a52950c1290a3d49f639d927ca53f0f1c5da529b99e20dfc6bb46778aee19da6b6cd6d07162b0a94cc5ad13e94a561e38af6a52304a42c8528fa21e0eba946c3c1078e2eea2f7c71f0bde1c02856d0ad1ae933966728d6ca5170e44531528996e60f0c61c41c5838a1472943c3b507624a161738290a5070e1c8cf4ec99d92310a536c38d07060e3c536527f82523ba293ec33912e521ce3818872a4f3117c22c844d22bd49ce1c08cbea4e30e0c65b526d8bd6088c2ff526b8d0e179c32785fca4d31c2c6d052658d0e27d2930c71d0e01496e1c48c08a4671cec19c871b0e013cfe79f8290a45b1a2436d51f58d0e47d2912c3ed075d487e19c83b6a43b0c5c162521b89de13b46eb50d9a1b22b7c1e18afea42b0f041e483c715c9432e34390ca915f33044578da09e7f17ac79f52138bc617f2908cc43072229a27a7c4ef1ce5201e7a7880709292e2e1c18b8a97130e0c5c450d187be0944868520d8692217a902c095037947fe0888a68a25f169c89750cba1964a728fad0cb0905435e40990d70a1147ce19c8e0107be1c6c2448374a3db21bc375861ca3d71c2c60a49878c0a17fc2148986a3c70f7c1ea51dba6861b5a8e0c65d0dad46fe9a686d6a3770ce48d8c71f06f146be10c85fea35715fc38c872ea34f196c75751a384ca1dca739c7051ce5467670083df221d3d9e7b3834ea32b1c840ae8542a2970e345c0512f89b61782889c4db0d9d09ee191827aa21f1224795510987063342881c6930da5440602a80aea1db1bcc39550e7870633f2872c3831705438e1c68bbca1c3197436750df8cfe19f45b550db812a126286cc3cb078a2da286bc54b0e61435619c83df0761434638f8f2aa19f02542da90cd8e861262865c419081642e632e85fca11b10b4301502394de31748468d5494df408c53750ad86fe33ba853c317262d42963868d62a1470dfc65f50a18bce193c2ff509d87062c42849c3df07fd424664b8508a11f134471f4e358e760ce471a508d86fe333a672c37f19c9422e08b898292cf259c2a05089871e2a42843c123007141964af88451f414176393905b8e1a1c3c66d500b94d20e2460e4f458b9a48b43934d7fa01635fa47bc5ab084e23da4d7c0fb027124964928f45135e0e0c4ab49bb904626ea82cc3c10776343a828c9cf19092a361c6838f1519408e1c683831941406e1c7838d153540661c7838d152d40561c68d6e994b0e0c65250119b0e0e2c56e500d86260b12805c38b15a93d86116860298230e1c61d4a6f98660e1c606486d9ec230e236ec38718211b6e2d789f48cef1c6429f45a390da1b6c36e8677104e168a436c87714de206c43650098dda1d2a7f4c419272d3f6e1c68d809f4319144e74f9f8df61bbc29f4f978c961c9a7c0c5e70ca618da7bbc377020206b27b4c38d1a9d3d9e37485029ec703b42744f61870e304a7aec3c907822cea7adcb09078a31027a7c8130696140a328c6510bce3d3a771c6511dc53d5626b8e3e9ea3210c42a86ba9e9f1c5c31b4f4d87920f0459e4f4b822e044c51f4f4980720d043bfc4fb0e011dce3bf8772904313bc43088210a013d1e7028e1b1bda10c42d9917a915f0cac4574f45871a0dfc4bc4f438d2a37227a0c4310c393cfe10386029e7b1c9c3868c689e6b19ec79a4cab871a32aa6aec38d1ab93cee58583c5188508e621482390c053ce6381870518b93cde1e483c1166929be39a8a6e9e6b135c6844f318aaa36ca797c2e90da13cb618d83fe9dbb083417282969db730fc60c83871919295e08b896193aa0e0c4b04a5394ce295c1c38a5290eb0eec39c887499570e0c6554ecb8e1e3072614c7390e6a30a2492c92512920e1c48e4ec9870e3072763c73519153b0627688ae812f0b3404b41a783a2069a3cac0d30f29166616685989c5b036c7164e5d80c639722dcc4bf0b711f8e2bc87e28fdf075c3f7484d85a6213207ac2cb01e93afe074878a9d6f133c7644eb3877e496a72fc4511d8d394676d8edc8353074c0d44e4181de39423c3c2d30f0d067e076819e8f0b0b543c2478180ca1e02512ce971ddd28762d78e5e92bf19ec4af49c585da3902488c07d01023b0490b8ebf00fe3adc99f8eb3279e3b2c37a86ed1221065e065806900564a74035819700150abe1dd82ae92df15dc4b7490f8d0a243a4cec7391339269e39d89a69233195c21c486d8dce168a157c07d00fe21b2156c2ad055e1a1c50e42af929e0ab434382ae9223186c3208a16855f1c1c4e289190d1e1cd433c89110b2e020403d807f05421ac439982af093219dc10c841b0bc617943008653142d24661e3868f0d0e2442156c2ad129d19d638387390776165a156ca25138a19e4156868f12310ab639a8707010201fc1e38675010201ec03f91bb055a1adc2cb86b1092d271634689c49e570ce41ba496792ce0ada793c659246d) (q (ReplayFast.packedGroup 6 0x1a54339513794ce306c1c28c40a0a31c3c43950478a2e4a4428e4f538c7a18dc622c24f0d51208e4118bfb866604d41aa482390462fec2d692d9038a31fc6228ee18ade155452e4c45988a208c0e285ad25b21cec43f92a918fe24fc2988ec7178e2fec2e084e11dc214740998c8f09ae45ac2e58f530886117441991771fbe166c90c83472592039c8c39047226e12441558b6a9dc3190c37d86ff0c021de404291c2990f313c6388c8708ea4b7a622c1c50b5a208c96c873b10fe4aa463f893f0b82138432f8c8f09ae464a49fcc750b6631a2411c1c50b5a208c27992430a3a04d4648900b09e60ce4390927d0b4624fc0429286927f16b4279851d02664b6c2e08ee0914f310c1e18b7c904716b48288129188a414409485ad25a607148288129026a4aa464888a7127e190c4114c458dfe4b4a49fc6fb127e18040ca8778914f4b8c530855f18c1208e6488c7f1e7a21a44118c8b18ea314c4538c68927f414437f86fb0de213ac0e29265026a04a49548c7f19224b8c6228f3d0c8618043bc8085254a3e8449f91c2988b311463f52e38ae2155c52e493f9d4a24fa828c5ad0a3e41442c851c384464bc2828c1dd20a131164348823191631d425191b3188941462d692652552147437d86ff238627d40ca84eb0a3e152c94f81c520a2180491f8c911d8e13ac5e3870325c621a49758f3ca5e308cc8d652eb8c964a96119894525494ba63258c7aa0a317dc1ab8c910c86194c82852d38b22145a828cec70e064144434882325c64b4c86f8c4d8d0a3132971c8230b364b4c1e18c3d186246cc61b52d396ee2dac8d98b70a5a30ec41d98087067d4b16042808707654a8606181f695670cfc01c81ab250d0d062b9855b15650cfe19f834100714a7e0428083039932be2f5821695332a641f88a6d06fe0e2c53e4a9994da2a6465751c3825216b40e6928703b6008405550d18e6e1cd46fe50b98e6e1cd46b44a9987022a6280ad29d096d300e6018a750716329a6d1c2dd0521300e1bf838115212f7e1e0929e95af21dc40d91b294470e0c4be49c792f20e0445e49c38d0e42e24dec383258907162e081c48b471cec19f85eb0e01071696985a30cee245c21281c4922f245c33e867f1799245e5ff86851b4d19de6d1867f0cf6300a2d1d0d10e0e168c56b8425122e28046ff8be91b2a38144fe86770e6a0f1c2688dd90aaa38fa48bc707138e288c4de83c7122e301448d86770aaa2f7a4dec737084a106c2cb86b1137a15544e14a23944e288c71086770aaa379a4e3c4250e0e271c1e3891717fe30145e6891b08ea19dc2689014938f1cdc212841b0b2e16d4358875323864bac4de89c3a5d210944e389c30cee363a4decdad180a11d426889bca38710945138a231c42369c33b84d125a12b5e2d185ad0e764aa456b8d951c0a4b6443f8dd91c0613545fd8ac50ab237fc39a870717d20f1c71f4bfb8b5a4a8256bc7070b5a2fec2a585170a3e13cc0948ad723860f1c5ef855914a1470e2a5851709e613ac8e1856f1579470e2d9855923862a9256bcde70ab22b5a5fdc5ad24ca2fec1e38bff180a300c5e692d909aa11d480ad01517bd2fee93287370e0e16b42cb85b50e661d4c97192f325d64bc423a8bfb25b237ac4af8f271bc52fee7118ded12be490c70d8add17f60e0468152f38e6e1c1c2cb87330b5a4bac978847525e64b646b18bdf1bd60bdc26a895f1a12378c97fc643246d4bce97d8e22a5e336b496c8d8ea5d71cdc2d98594a5c7388470f8da725b21354968cde70b66172a2d1d2d325c6168c212856d24ca138496883c718062fa45e684d508ea4614289834b20f14b462b684250e6a1c1c968908f1b294b4638387350b2e1ac4212841b25a24bc497492f2a5a3109420d85ad0e764b443a592eb0be235246c7927d070e3302975c7350e0e165c35892e988ea134424a52d189e24baa2d1d2e325d2499495485a3078e300c5f48bcd09aa11d480a8bdf2486406e1c78a50a02b16cc4dd91a48b474ba439a870710fa21ac2d18e031f4237e480a8bfb259d168e974873520364bc497984750b461c1c39192d125f7135471f52f5871e3c1a979cd8f24860e3c55252f18e6a1c1c43b881b0b66128c27891c3032a0e0c86a8cc0a03716b480d851d09d613cc975838d1ac54bae38385b3071a470c6a452e98b5a152c2ab85710a2e147c279812915794b961e083c71779406e094901aa5c737fc95b870717fe0f1c2da875310fa21ac9548da724ca387c26a856d1f42172c3258e150b661c9c2f38de724fa4a9a5e3cbc70cfa19fc33d8bc897cb15bc71f4be397c637ec33f8be497c719ec3418be2a5574aac33f867b18012ff65fe867d0cfe2f2a5fecbfd0d0a3692970c67f0cf62e4296fc4d1230d1f4638f82510bce194c31c41c58d0e16b439d9231096e1f442fe86050df61bf40e28778a1a338245f8867f078e1cd46f887070b5a1cec8688e0f10fe38349548d9b0b2e11d4399895f1e4e381a868ce0917e219fc1e387351be21c1c9328e0d2552366c2cb84750e66257c703838d1aee0e0c8688cf0a5bb0f7c79552db8b5a1bec2f585e9210e147233bc42b084616b439d84f30cee15dc52f812325b61c6401c833f0e014b6e2f384388b474354700819504f2168a5f6c67b0cfe2fb296cc4f30aee145a96bd0ad07060e3465352d5a406) (ReplayFast.packedGroup 6 0x317a6fdcc911b0e0dfc6814ca59bf6351a63ec72124bd30de8568c7c8dbb30dc1c686dc986f329461b4dfba1463142339c6930ce5219e38a88669b2b15dc3974bdf97be4a22560c381158132ee39b87351bf5209e413867098f301b40664c57882605e2626c5c10a852ffe20e916922ce123c81b449589a612525f4c389155922be42e85ca8a5714ac2e5446d88da49ea147c2310c01070e0e1828f09330ccc93b43d389f21c020e1c65f0385071617b83d28387070c0e292a9115e31fc6298b7718ea317c2b08498915f492c3a7c72b0e621c642c541c383860f1c5ff81c3115e07141a2874f078e2f643a08b8b078e2fa20e1c8af038a0d143a781c32552373c6ff89171975070e0e28345051e4aa46268c570e7631e40e1887e98f3065438392b7038a0d1414792a9115e19f443b866f189a365491b8c789b2b1c1c33e8877103621f48d98813083a435c91481131bb2493456248af838a0d141478c4d2552369c91b92a9115d315e8768c56915f4adc4188917115e0f1c5e648af9b1a365438384ef115d21763a9885c9b370dfc6b74c57a182315a63ccd8d1b7637246e98c4788ea257a429c2f70d791d3e383828f038a1d3c8f992a9178637147048bf119e21cd41e3832b0cbe1cac38c87171bbe3b04703466b8cd6214a3a7c74f0e0e0a3c0e28bdf25522f0c6bb8d9b1c122fc439a859b188e21547068f2b06fe31e46784f2b8c86375e26991a898f3430419c8c578ef24a1c6f78600989b197c1474c478d0e196c87693008e9f07146b392a9178638246e2874f078e2fc23a7c1950e0e16d43a78d9b236637c25c4c70d0ec248a249dc41d245119960898664900f179c300437d8d0e4282152c6870c090a3e40392a9038a0a3c1528ee106fa31d45bb8c53093313bc49d8b8886fb201c1be42a596ee3b846248c1318fa315c6358b7318f2107438784751e9e3be494488150e9a1ac43998871092a126439384cf054a4ba48de83210d0e440a403c28f2552201a5c5c4ef08ea15845c4c41d09a2140424a86b11029201e0e28c47171631341e38c05078e2e242b183c70e8213bc6eb8bff083a134423a88069baf0f1c8724c4d989a2ff47028dad1977158420e8f4e989b31341c18c6d98da1a1433e8b8e98db32ec33f8b82989b0e0c673856307063d3c20e8cc0971707146238bc3189a0f1c5c58bee989b383c95b92650e0e16d43a68383196e1e8466e4c47a2123752147c1c5051e3b84954837d1e72311c6268f2b2385313679c8c47189a20946eb819521aa229a626cf39188e204c77c8f2b083a4a42623cb771d8e0ce439d85b50b361d343a78869189a311c6394c4d96ee13bc6eb8f4f0a06065420d810d21821de4943860300421d245f24c47988e107492e8e73261a31b25bbd0df189a2dda6ebc86118a624ee23a8c8a86fb071462f428fa55224ec79581c51baa43445fe870706724a342da874d1c1e4c6c244837d250e008401b828f085a3cfc3a48e0509de2f9408685610a052f960e680df01550df686885b50e9e1d3419c8195075a4c4c6c984d1083a2f949148ac31bae05741be531b97fa1c1c86885b50e9e0ce41da81951c0a4c4e4308dad08ea388249dc93b1e57380424490d503560f7c79583730e4207740b151b389de46ca6f7c021006e10b26b3c7370e6a37ba559c05104e124ee38383392552071439d92b7127619e455992e5071a35dc2b18d67083a35226b3ce731ace4c362758e32a5e71074934493ba55224ec20d930d25ca0e349794d678b363d3c434925d1acd4bce48b92f31ade158c7a753058dc239ca980d0c10ef217fa719c5e71c6524ee954893b261a4c043219304a6034c1c98085e70466180a95bc735256d4bce6f892f31b2f159c7a74bc39b2e19f433f8bc29b2f365c3428beaa61b071455953078cba4c16119860492774aa40e2873b12761d2c559930503864302982c5fd0c86194c980cbc725ca0e3485c87070b3621a46bb8563139e35ea979c41d1b352ace1c68d5692770ce449d89c30dde17ac2f48ab300d201ac1bc52f18842180a975d28d18820f0c5bd52e38ad236c296fc56d1b792f4e5e9867b0cfe2f5296dc68310e54b66387870b19914b4e2f582230c054b2e2b68dc4a54b158467752658706158c74150c18dfa17ac943507d8ada3532770cee118fa158462e4ee18ada159c62b4e838ace331a6d8cac90ac22aba529ca9914a5321e041808901863a0a49cc4ed1ce5208e49c85610ada208a5fdc33f075d154e49c85610ada2abc2a98db692732fec2b3893897f736c42ad8dc29287480c31d493d80d2019c0c9493b810a00bc94349398a9e3772411c5551b6d17c6387870b19ed142e033806b04e907165fd8823084a1cec2d685f110fe138421184830856071428584f3248615dc4b787190b462acc49d8947128624ac449893909ae15bc23a91848a17208c212873b0b5a17c443f84e10856108c0e285bf18fe323c49f84d70a6224f4770918d0a16144c94f907d156600cc2f5923302ca4b2c860493d8b5a04a42c285190de2167a2f8cbfb0be124ee49e893b156517c60e28823084a499464884230906321c92185ad0e761d2c2f8927d2015321e64884e10b7e31fc49f92a5190e135c2e5883510d6192c79e52a58ada155463349bb894616cc4dd529196d60f0c61851c396e20f0c61b51878bca))) (q (ReplayFast.packedGroup 6 0x48b44b6c6870cba25b41168317214217fc37a93b492db25b48fa8a52a09b179c9944a538d0e19740f291f3227a4b8a4b6c6870cba25b49d4926d277a40dc82685e714a5499e45f89b10716252a449c391071a224a529c1c3124a16b49d280392682048c2a58be50202041c9338a530b2207dc9b48abea4cf490c93393298e3e094496a5267a4ce37ea96bc37f1921499e95b870310da229c48b8595127e0e349a74925a6b22492826c6870cba25b42d693a923ea1d2c9949392a06f17a421185fc92db1a1c32e926d081a413493590a10bce1efc119896d206e4e640f283e9001647ca81bc42d081200c4015922703864ea41f48343001640dc529926725ae1a8498052d78daa133c9c292b7265e3ce443688a7122e38fa933c58904ca096431d86c70ee544ce6f6854f1ba940b6899838d16fa40b464251339af62ef4816c64920594136343865d277e2a64826913323ea44f693391f304ca11ba899c321274d4136343865d27464e4a04bd04d226644f4875915501a6025a436d2d710d94e8e343865d06460c3c9d14f2b8062033254cc6050bfe17a42164a539e562a6452953c1870e0e3460e53bf8d0e1974119930700a209dc13982df0646006c00e80cca77b1a1c2159306a74f07949d348b38ada15cc45953bb8bd6088c1258216a77319244d453b7886e09ca9dad1f3272518c63188700a76713bc283402b803600ac21653b1849a1ab23dfc65d0d0e42842f38251275a08cc3df53af87d64cc29d6c71f0c794eae03a8274a54b3a0c95253a986424e9e0f09370a6a310ac9a853a58b5a4a7c09492a0a747138c35686cea6eb4dd46c353a19de2002a9cfc4e30da942362f5908ca73b0ce463e43d38e420f4a954c11b01310c2e78792a884770b0c162830b052d048611d812090eb09f443a539b87722d9a943c567250d0e8696683a0a7331cec8f953978c9232129c6c68723e544fe2188dec9a4f1cdc39c8d26a23b108c27a851ca1fb1a1433f8d428eff1c743bf50f5a6d207da878c085010e0ed2846c6872119423e342908ea06302249c6502da27e413c153829f21fa3e5489a501fa03e447481882a321e9407e80f829b054e40b280fd01f053e43c29cac3a1259a002a6d9c12703ed0a4e16e8292928736cc4a15393a6e21e6436853918f324dc27cac2070529277e4ef817702de3e529c7c10102c14e3620580389a3315b42b38d18a717120c2f4840b0c052e861e383bb17414e261de83bb16f94e166ea93851c1d4236010803721194e1e343874b0df20d4a9c2ce211b5a2e2c702538385ce0a5a9c0d29d00154dfe37f8354a6fb147474b851f0de21bfc27b91ad0b0608140b18378a6f31bec3014e838ada3a0a79cc7071e714dde17786aca6c34d8460253759a720f3c68145418a961504411437b86f60dca99ad33517ed4dce2218fd29e8f16fc7a34ea58de63a9419f537189c61b5a090d1c726b604829b7c71f26a61c029b6c40926b53446688827d1b010d062b68340a6cf4d9c6ea536b86f204143805369818e0faa9b3d0d11bda3884276867f1ce54d86710827d1a7104860908354a2ff45fc7589192a6bf1c843bf4e9f9d3e17fa9aec12100714d6e19a833700714d462119350a6a70cec9a9535980d6032c974535597de15845eb486790ce14a29a9c33d00713e667cc85271fad499e8f986d124ce002a3aec0630eb94d4609a934ca5c71bd42ff4dc389a217426d8d2e31b6215bc6e15329a652002a9a7cd771ac616cc6b7534d8f460d5c19a8038971719f45c55349940e27f42d989eca68f27642a689eca6871c8427d833d0e014d062d691ad0072048c28c533d9dc20e346ba5339a4de0732996d32d2597159c965533782ba46542a084f908713d1e7a38e0ea66b352420e8d56a667029446b533182ba0dca908c12706b14046998921120214cc654d8d87071e310a908c38d24214cbe7708d75071a0dfc952d2a5199d35d683e8d550ac235d283ec56720f94cb66ea85611c1d4cae2f8872697ef361c6bd8d571ade2fdc92e532589a64662544c3cf15114c8e56293218b662af298dccb1072229fa989c4d11b5503f607e80ff0e014c3619e8374a603076c0664e43839a390c0c681cc907f16bc41f529189a24a42974c06907d60dca972c56718bd4aa63858de2a52310742b091689c1338246ab528d9446253285bc3e1019942ce2ad8c649763156c6b14b6f97622dba555d0b7155536de6db8569216547e642491f8954f159c2b98aa6a513156c2b98a46a20700b488152878ab6352a6d7c5670ab636ba85bc5690a9e2ada6d9c71d0c712aae6d9855d155536de6db855d155d42ce2a78aba9f1b42dc7c6844b216549ee0b08544a14b1c9c1c690a4a4cb1c346f5525b8e1e3402536ca6d14a71c8c529839124b5492e39d81c323e716a43a551c3818e0fb2808d011192146f6379872c995709d43cf826e987b0b841f64c17987a0e1c1c68c16987b32ac61e51b3871a323a8d4c70d10e5459e39a8dcea26f354c1c38ccca207007409f929e9e831a547a050e59aae317c1bf8cd0a1bf161c39650d78b5a146256bc73515ad3c2638e87010bda3c22860c55b18c142b61c88a60a147107c28e50378e3a3c2a5d8c38d17613cfe1c48a649e572a6489b4d6d9ada31ca764cec907060e346584ec187da0bbc175863a914f4b944534e09871a) (q (ReplayFast.packedGroup 6 0x9ba888c7050b3544368b9910d0c1a44428b9c6110c1e45ca9e7c2ef0d514f363a584a90d9603bc2725055889641529e5c423007138be0fe829b1c5d4e4e1b09392a79303940fb53c78202058a9e2c41102f14f0e00893c1802e1e4a875c68721d543162f390c4a77f0d1c13653b581f2059264fd3b5193e0e3460553b5870e0e0c6185337825e0d625e4d32726a631f2322c6430c8a2f2c5e2c23121da0d4a322c643266e2f143228bc9274708c49b9c6871d3d4d269ad8039023a0d5299bc23106fa192c5e453278bda10d431e440f8d0e08c493691d90bfe0d5c207805b023a00e298ec6ff0de6150a974c6f306a54b7624686ba8c3b094438f86390d520b8c1f183fe8a47148c30e434989da0d2288ac719173943ae1909326a18b194c2ff4b9f86420df432e8b9f0da14186793865f10623d46202826e8ce33d44338447b80ba40c204ec4070986019404081cf0f064d1401489f7263a11ec981819b01393df631391d4942b03a44abc0670199227604382e501991eee0eb87ba8d571a943fa41b983720e041c58956837322541bf889c81a327b406886ab10ce032c0358069129a0e341c181b90e1a281c2a5806b00d2019c511837307fa09d4321872710e21d4c9b941b992ae06e497440d181a227a44338b9c93370e044b240d1a6921aac068816b0a6216423d5c38112f1034646086ab031a23040688a2c83730ce41bc40d180d21aac4338a0700d614c42c289d9129a03444d9837f12fa0de419c935881a301b4034806703ba23b41e481171a6a20643aa81b9037a03447be85271f050346036806901a200f43d5905508623c9c50a47ab80da01ac293906106c21eaa355c867140e01a403386ab0326266c86288c10ab2277a862c72d13d1266e03480670326266c454857113bd266e03480670326155c4ef88c08ee31a043b846aba74627b44338a070d56155c2ac8a2d0b3e2302355d3a313da25342e18867140e01ac03493490a621aac88a90c5145a4cdc1b0838d118225f44d9812925ba4ed4476899b21d6066c4fe53a393da0434503934713b234d4352883326e74d242e653378ab205c48624867a77e4cdc9d1894d26e627b44fe8a2309e21c7c50a886724b94efe503856d26e54ed601393a907be07740d853a980d601a41b953a787060e3c44a53a3a66e4d229c9c35f220d4dce5169337269214c29b3c44522d94d7e0cb874aa65f009c00d932ea66f1c6499b8a2ca69f045c2845337929a1c84511532f832607740a0530b8de649da753c7211d4d4c1e118826ca60301ac03486fd0dde0de2973c73925b54b8e19892769ebb197c4184e779cee1c9a7a6c68b06361b42501c0a9058927563478ee70c05153629089c913aa15345014f3b9e9a3cea7adcf5d1eb538b61678e2c909b074442640f586c203d2397c7190e5d20fe052883ea42b1a1c98350d9a42a436211cc6910471292e3468a4aa1bf1c6c86f4e8d81023a3241dc06125cd18fe171883a8967144c31f44b189661d2425852d786ba037293fc2cd10221d6c2cc4e618c36398498882448ed71ea43b58071000a090a4b5c07d12d548ee1168eb88e5f15ec3975235846e0b12916c05b0859484e0b491fd866e0d528cbc6870cba17fa8bdc5831e210fee1e182f707f5432e39c83bf0b35369627781110a0648e4759485fa37e1b3a1a4c87d1026140c73983490836484c42f496d8ace15b46df4925924a38743408da4924b19ec33e8da886130b141618309052d025e343865d012e067e1188e9e812f1a1c4b68097014a08b490e409792da1a1c04b9399033e2494343865d12da025c26d83a91fc71b5c19191fc9e8f020c04484b69ca339447e493731fc9390e0af84390a89360638f825117ef057c1bc409792da025c0cf901094a7465c8bd84511fc522369a9935e812f25b42d7865d0d0e025c212927e812f25b4529819f124a1a1c32e80970bfa17a437e86fb24d649b44b6819f214216bc80a80830072046c4468bf7021605640ad858902f23b247a34bf78d0e19742fe85e90b5e070480a409792da067c04b8a31136e17ce1c68950812f025c2f985e70dfa1bec4b684210836294c343865d033e261c08d888d1b02042c0ac8bf69b031bbc37e81012476179c5fb488d8dde1bec2a5882302b631320bfc15906f1025e4b68a530d0e19749368295033e16bc2ff8d810106022425a80850112170406483eb0016020c01681b51c864ce4365817f241209d4423809710464cbc1289336812f170406483eb0106021404b888d205a094499b89a3126e0e344f5502d92b628c26c0c96d21421a1c32e926d084200e408d85ff0836067c2d7902d039a12ac8658589104636049a98159227a064c12d83789b033ce44538d8126ce30126c0c8a7256e21b49e08d81269e2ef433f8594a19700e408d841b09f6056c89e810b189a4d4c2a58bf726020c3c35086d4a05b25b485086870cba49b42108039023617fc529819f020248b42c488232196064c13281c1240648d41f49329205a3d1a91ac5af246948b64b690a10d0e197493684210072041c0808a53033e48b496b935f22062afa96bc5af07d248d6005874a97ef2fdc9e092d71a0548b64b68421253944f637886f30215440e98583eaa1431a1c2149306833f16bc32e868706422a1491a874b0dae17f424e842500160774881819e94a7) (ReplayFast.packedGroup 6 0x191451389bf122603dc4d683c300f2274c3228e791402009432186490ace28447a785e70836503a07bca270c8a03dc0e580250192192450888bb8d521f4207bc025010a31bc86a8a0f117501e607b807911f228040fb80250c9619144a389ad118e077447448c7810a246c86a8a0e8c8b009432186490c963c6c50840f7804a01e4325838d128d01e647c8a0103ee05ac06480c30112021463787cb025e2604971832707ce011407b899307a211c403c864511ea231c23a83cf03364372238c8d111f90f462d6929e81ef00943258a1e80f30224043827d00f226fc4bb8475079e448204dc127253d024606181f480f309f4044808300f2021c04282f70122026c88c409184fa446c869909b204a446423881cf01ee02441e883cf10751f5e4d6899712ee287c48983b9065e0f3c3eb4b9f804a23c4487c38d11f9232e46583c9121d232e46583cb11e128ae1c689ac8b2b0f242ca4a278c960092507c38312ed26de26a85d09363032435649a1871a26824d2c4ed0aa2140a4c9c02518de192c4cb491b92263f6448d89be91f31a3447c498589de04442814981a4a61e5a468c8d1135626944cf898504fa246a3b6c083010e1db24b8c6871a55246e0448083010e021404a902b202e11d40cd8992921f0f1c46348f98b5610947a348bb804a192c4a341f783ee2544012838f118522de1dd83c711f1227e34383a9019200c400e86d10d5a179c935842d1d2e4ca2449c893113e0e3c494489b916e243c5e641f78192030c0188c6f123607dc0f7889b0d0e0fac9c091f29137030c48d81ef03ee16a494f81350f9639e4086889b0e72009438188bb113e26944d088fd0ad613bc1de8952917700941c8864b1175226e6378025130a0e4444d491ba5c61e5a413c38112f5167623a867d104e1672477c03124050096518802500624bfc21c48e5822e3ff2443c3170da1051634891c4804b051497180248f2f31bc4774025819205143cb802f04ae00940378e888f2f190c91b8a308ca31bcc37e8636876b0c4c9f643b3862e505a141c25104e90a0604a849a828b28c43218145136e190c0a280d305022542069c0c9010e021406983ed0765034e043808501a6487a140c643028a03241f582810e36050ca088a2b0c8e2862140c37f1301068e32184511dd905160648087010a20c439594130de63c12069c0c91f5502763468c8681271a1c5cf40258c8600944188a30804b190c01280930bce4fac069809d0bce03240438085258a3c1437983211ea5034e2f380d327d6072a069c5e727d6027606480c3064e0df411892371cf9024e069809321e2009404e80c90d5a246c4b88650812700940498643013a021c04281451cea43b41db414581920fb4049c643004a034c04e8087010a072c04983b481a71a3c041808701a502760418087013a1a3c069c22d05850276064802f04ae021c3218265013a2f14637897b144224544cc804521e2072c13e89b1079e239204ec0c90186190c04e83270d0e17fc377872b1cf902760438085039602741da40258192021c0428643004a3c1404ec6f30e5628c2049c91b0de63e8a012c089010601e404380851d320094507888712f628844d88e7b008a266451383cf1f363eb47b78fb71f623e2c140827d0506034c2618407039e03dc04e829d028a11d43cb8093034539ee74c89b11cf625ea73ac9b112f603240178a1304ae39d44cc8e7b98de39ea73aca27079e18447d24a0f804a190c91b8a1912370324356802f04ae246c7d3497192e2246c5074a27810e02147d78fcf1f39246e3088f90804b00949688e751302289ca0b891a944f0f3c5138083010e09f48139119054e43bc1bf823112a139d69688643258a25545e28e74a5a326dc74cc083010e4b1474c81ca804b28844bd80c9004a00c400e8087005e0214a0989b1282e2454a0c825704b60df451492d105ee26641e7827d22315066a09897b0c8609bc4d882311cf5505e04180871d3143c606481cb07cd3c963798f249f570fac7d4c33921e13e8e3958a129f23032435680c9005e095c0448fa9010e3e447d5860d141d25c602280c9005e095c04386ad12e23e443088a189f233e8c3368faa92e30324017825701123edc7c88fa9221a0d944b8541589e615d42a25413a58a218c0e5541184a218f437e837498df021c0428c6e84031e0410081a89fb3244c50f827d132d3f3e1d18fb49f4f3f643078fa68ca3021c7d780891f9e3f643368a210ca2283a4c3c68d130d503e34685fca81b08a49084ee78b5610947738a4aa8171cd433e859aa8130b0ca03c0e1015108962f58225149550161e5859a968f0f245a354038eca01c2255c4ab109d5006630838d1ab124de1c68936939327244f453ff968e044c58453fd861e093413a53fb8d421b42991d32315954b7634a92dd12bd4fe618a82c4a7ef134c68453f58a5e10f29f9c28d07694fc602980aea7df1ce44394a91871a2a429f6c22d0d1e0b129f5c22d0d1e17fa9f4c0e503e14f9e26986bea7cb16ac2128516911b223401c50e18d0e43829f1c4670d563be27a0c6471e81019602f806100ca3e3a9f0c4f327bf1c840ae8544a7bb16a40d653dba702102c005499189e626429ecce970b4a15d49ebc05b0a2d48ee0ae81929e371a3c91d46c58d8a3c6a9eac68d0c094f4e2d6851ca7a30b5c122517384a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91c7f882e51fe6185c732424783aa01841b2800f263201243b48013048d003e006800f101116e621a85b88d7301fc0ff8e908c830b1c16f82e11fe23fdc0ff83650b33091c9588e848a6f401c26584c70d723fea0b9c6070a423fc40ff90011fd605cc7fb82ef0e3a075c80185990df614dc32045999fd6073c7f680bd0c0e14840ff900102e63fdc1708ff505de401c38e80cb0192396c2a28435242e3ff433687771fde082401c81070f1e40142cc84651ed505ce16380c703aa0d9412387a9240e05540b9816b25923daa71bc4611ed538c67f5836d1fed347e68f80e51ed5347e3198d1e9b6307f416882429aab05847f5498f8a42149c4c743ad8f320c62106c2eb041a0eb414b4d47a566351c1ad836d1fd605c40aa4d4788f2101468fcffb0c46321e2289004983f3a147f54b9f81823fc2574c7a9240e0d840aa4ad785b20d84122418980ce06224d3c44b089e3ffc2ea90008c43112c72342d380fe0b4c98c40bf830a3dac05f90010c42113c7fd462182ba10ec0c280bf20023dac3109007098e269c7fe46218c422aa62329004817f06147b5815d017e3ffc25e8ffb15131f74209c4571ff102fe0c28f6b016e02fc0ae816b08263fec2648ef32005104e1ad8e5b0fba10ec9018ff90c0e1c7c209804306d63c847f849a782ba2aa480189a702b22a242279000955313244d34a8b8826480a544c187269529662568e36945701ac72d936500e23fbc01d8205008600e42568ff8944f1ee4723498f82d23faa00ac0151fe2263c2278f6a94233fdc4f8c3f707b5263e131844d200900560ba82cb06c2005478c90070f524b0490387651d0a054c0aa8fed000602d40ea808500e23fdc3dc8f6b05de28547ff44038d2627c45088feb04d63fd4201816b141e005616784cb0c360d8412287a90f5a481c3f9801502a5100e201898e8fe31ee47ff440381ca27347fc89f1009e3fbc50784030c361fc494b8e8a9423401c4f880e5030a27347fc87b91ffe09a48e78fef003e09ac13181991fea3fc4722835b08064c4478c49f18a4227c47f5818502c6007c4c7d1cf131e3ffa507c2631fe118be29089f10c5e3faa4f8c5210a4a149c80089d39cc6400a317c0e5030a058c9e3816713e2007c7f6835b05c60bbc17482ed239e3fd47fb8ff31fe23ffc06d81ff0c5d26b6176895781ca255a3dcc98f0d391a6e33682870f7219a434d49a7887a3fea4d0c07f1dad267e71e8ff2932f091415a92c10002500a4c0c269200a110c22689808eef0a6c3bb4993898612f47fe8fff0112285224ec49d1ff1166635a860f059616647f98a1b0f5a19a434c866d0d73485c7fe459980ce039471e41f98596018c3c98e3103f207fc14c92851fe512060368621200a0094240930f019a3ffc07284631ed503d607a8fea8903188480286331fe2181c17782e90d423fdc7f98a1b0ed21f042408fff0d7216623f0cfeb1c961f8234ec44b1ed5185e30b869c931f10fc22389819ff210dc800484b83fe212c6968ffa909707fc16c82430552181c1ad91d1006a06622dcc2db0982480c21c85210a7614d430390032002076434e85b90c26212a4bbc4591ff1100e30d8403099610ca48cc5210a76246480184e9099a0764737495b931e15224a3c3230dae03a413b493192623f242259168926310fc2228fdc925736c42b385730ada2aa2468c8d112560e3c1c58d46925730c41c88c509247238c1de83c3183d0f3e6bd8d2f079e33da48dca7f15122a6a489ceff04ed243e6aa8b3b022e3102486c645156123a69a98abe91cb23944748ae902262b7a474c10f02222db2472ca451466045c52048e387820f1c1dd8b9691a32a8c52c838d1515231e727906e913f227c83c84911ffd227e249848d1ff9205e02d81408d370b5434d47f58bba1e9a322cf4b23fe2c2a2f9ccd11a3a0f3c6ab44a19a3e336c1e78d628767112c21f8fcc856311548ba419f89421dd203ccfdf08a245da037c67d15ad009603c83b300de00940cf8649121a0df411881f79d02243c33f8816833f01e43438643033e01e40128723012e01bc1d98a0121b207dc47c83a9056249ac20d8e670c890ac615880250c920e344a041f783ee0094037895a854313cc93041f780de07dc06480310c860a842f985e704a24ca493e93ae8be7009403785f305634ee401242a180f2009439180970192030c018802d003a190c216814124d61ab4150889f273d0a8603c86870c860074018842d24d610e454c821914021cdc012806f0e46025c1d990d90e06165c15082f304b22e7c158872501921ab45008025011219143eb8491012a443447147d792560e344cf46459e9e11a64d0893080df01e434381f70192190c87583211a2601bc4d381eb0e961ab493584a70f4d01be03c92e3010e380487586430642344c0fb80c900620074356926b04a21c7c13a8ea300de10bc901815d236a11a49008c4c88d301e4012841b058222dc3218d13099e280439b87030752226c392859b0fea11a21e8c13507a103de20d8f4e80f328040fb802500f2191407b848b144e287c23a88c7123623a43eb88d1128d1f5e381925703ba1f5a468c645144e07dc03c80f71402287c23a88c70916246c474802503ba28aa463c91313a60224041802d003a31bc4638947028223a404a88e4916f22dc49183bd11e1231e0ef81c281ef) (q (ReplayFast.packedGroup 6 0x5ce0168027019a391c263900702e63fd435b84c1019e0acc7fb82d11fe204047f6807d03f2182c7fd80350fd9131e1598ff7020a040c72d93770c52185a159c2b30c3204047f683cd05a23fc408281030066396c31586070c523fec263869d83a2080401a89a10c9b130c318d29d1ff918ae35682b28c4314ec0bc4619804e00b47b242b3804e00b47b282b2898f18847f942b3a00e04047f681d105a23fc4031807d040218ac263881126324a5c98a86190a420a147fd861b0866005c159461985a23fc401a86190c3605e47fd462f9ff6186c78044c78206040426684cb098e400c7fd8ffd24424f12315c6070c3304047f683cd05a23fc408180330c423fcc1ae86188c430ec414b46199cfe1ea49ab884c85a30b4430bcffb0c171fc42ebc027005a4c3a1b8ce470199005600a869c85a30b4408181051cb60dc4380815f006a18b40bc42d1820a040c0198e5b04ae0b447fd85998c5a18d4380454787320a5a168c027005a03341688f6b002a03a47ff44fda00a0b5612e8fee85a300b4013862101990b1e3dd81572006148429285c30bae4002100c2d1058e009c0168201200e0b541678ff31fea1fac24444ada00606a47fe420185a20b1c013802d0066033410082971fe60b247fa8d1f06461a9a100c02d058e009c1688035003e396c19f82010d5a0b663158630840300d41cc82d1058e03c4082810909f63fac94e8fed1ffa1ab430386331ff608042e2900285a30b1c013802d00663fc416c82cb05a2401c7fa8ff30522220c354448585b2149c30d85988807100c1308ff08807181c30d8547200d0f6e1b28f0d27a1036606c83948427084c14b40d781ae0e560018f6a85130b3c14442ff9ff247547fd42fd88763fea16dc5a50a390b5e26584cd098e3fec80193f51ff90a2635a8304850f1f747fc423d80da00940668e3d058e0bac1708ff31fe23fd40ff877704861eb4334845d08c61f647fc8fff0cda086e8e68ffc82e703ac98f415580d60dac38084ad020a46b427e40db84c23fd200ac26308924012001c0e501b605540018ffb04b61ee47ff801502e640042ef93d509c506661af8fea82e7055412d8fef00063fec10d80db200a1ee47ff802501ca019c0b98198802b055412f8ff504b63fbc0018ffb086e02c480081851fd6149400a421b82aa09340018ffb01b640143dc8fff004a28520b9c525002a3fd416f930e80070554001825f1fe9000e07280db200a00940aa800302e6401c17e8ff70d6a0fdc0aa825b1fde0bf47fb82cd01b6401401280e500ce033444e824d1fe6210414d81fd1fda0bfc144878682e70bb498f416d8bb2170a001c15505fa3fdc7f581d502da401c16d825f00063fd43e6835f07ee1f6c1ed400382aa0bf47fb80db200a097c7fa835f07ee000c80081750f3905b60aa80db200a00944d6415581ca3fc411e8155200206440b68ffb050e47bc3cf8ff3004600ec7f781ff0872181c50d87a50b76086c14d82d71fe905b60aa9001086e3fe406d84432009055606d900512ee036c802815508be3ffa0aac0db200a05542268ffa82ab08f405881851fd605ac028854b1fe2036c8028025050e47543ee8ff30c0e14840aa8a1b15d23fd40b9816c847b3fc406d9005004a019c72d90070c1e08f421b8051200202c40b581851fd60d8456b844d0f523fec90391d50fba102438e89430a421bec37e815301e23c2a058c051016108f606d90051ff208f422c9000847b401c11e8ff901b640147f8860f01ca06441ca8fef1d1611543d68fff0c32177c32684e30e463b921cac1910f5d08f67fc80db200a1abc3598fff08b240042ef848482ab07fc16580db200a0094072806702d606147f58361048203343d482ef0c163fdc1fb879c81b705547fd840301b63fda0aaca0f01ca09a47f7823d1fee09ac7fa835d25ae0fdc3d492070c160e548038f0300464b248f78185200205547f5439584d23fbc11e8ff725ae1ea4305920704d63fd41fb835d072a3fac001815520010e5607282691fde08f47fb92d70ed21f041358ff507ee38b47ff87a90c2606143f492c9004624620aacff702ea07541ca855b02a9036e13180db1fe1100e17e823d1fe10e6e802802501990bf6131900500ce039401282eb01990b5e21b826504d6201a06ec45d087210247fc400383aa0b341fb80031ed6035c0b892f702320f6a001c1d501ca0644964802300061f7c17e4003a5da000c2909202800701b40ea81551cd205ac0b8800300263dac072879f1fde0b5c3ef87630ed203747f8825f1fea086c14d889d1fe50b5e0b88f6b01ca05ac3cf8fef03aa0bf47fa825f1fe20b5c77e838b07b50bf616689f081b709a47f792d70ed21f043d289f704d63fd41fb82d703f6100c80380db1fe60a1e174808712ad036e20182691fde190c72b8e5905360a1c98182ff05fa0e6c33d80db0b4108f607282691fde07ec11e80671c7a3fcc168826b1fea0af430b829b04821e943d489f7240e4c0c1cc87e51ff6100c80382ef132603343178085003a43c44838fed2592057460f47e580ce039471e8ff304d23fbc1358ff505a207ec11e861704821e944fb82870fca401c3368ffd0ca6345a3f2c2ef1e563c0a3bbc0250c1e0c64803461786b603947f8836103333fac0cc81850fc916e680386b70982036c30382c70a4216e47f5806103aa) (ReplayFast.packedGroup 6 0x4406b8ff505be186200bc261200900467fb80b71ff603c400b8feb020a1eec3c887f325da003c7f881d70a4e00b47f6810700c20804019804905a600447f9843305ca181c12b8abf13dd003e0e880c11fea02dc7fd8151200e186c0a980171fd6075c293820101e21864007804882a702dc7fd80171fd603c416e82e11fe63fdc1b281990f7505460608ff5002e3fac0eb80b71ff6149c0168fed040203c4171861902a238e4024816b06b60d947fb83fd01d60f9c0d581ee82a300d40408630818303041ca41098c36036a060c0d7002e3fac10081d70181036e42d93c3086500b605b8ffb002e3fac030820100fa073c06d8ff103063fd40a980d70c0e00b4801852709921e0c3f993c1086500b601681831fea074c01380cd016e3fec08484bd1c8d04260a88ff7005a060c7fa81d3004e005c0ca8035003e04241ad83ef067e0682084c18302123fd20a8c1831fea036c7f880171fd60d940a841838352401c06d8ff1002e3fac0e78201005a0b8c30c818901823daa0a9c0171fd6036c7f883611fea05447fb81a9200e009c01683ac82a3074c06b803302a6060c0a885471fe5054e05b8ffb004e00b40a941d381ae06a480380db1fe2005c0ca913d1fd602dc7fd82ef05d23fdc7f983650306132425e90031ffe17142e084fb1d4106a606d8ff1002e3fac0e780b71ff6080430d84cb03f209047fa80d703a60d940d48ff6848307e405b8ffb01b63fc430d80171fd60b741708ff31fee07fc3208365090a148429281d32006400406c8ef31ffd07e630c80171fd6036c7f8836103a702dc7fd84cb002e3fac0e7820100fa036c7f8861b0569036e01680db019e035c7998ff481b7065406d81d3002e3fac0fc82e505d63fcc7fb835f030507e603e80171fd6073c1008061032a036c0e9829d240e02dc7fd80f10066095c1ad801500921eec7ff85210a4a400c779900083a702dc7fd80170066132c264900720060bb412b833d0343042c27d85c48213005c7f581cf00fa080497c839481b704247ff80db05d6175a084c0b7002a3fea06dc109200a068406b80da83433fdc08490050c46401c08280b71ff6132c0c18ff302a20e6476e4151816e3fec00b8feb00fa073c0788201009214948008527200620ec0b58061102204649a292bf07ae05440d04183816e3fec00b8feb00fa073c0788201009214948008527200620ec0b58061102204649a292bf100a13640a8c1b507e2060a084cff7032a02dc7fd8017004e00b4321810905da05440a9c4bd06e1054600b80b7032a190c08482ed0c323fac0e7807d1ff6018410080f1053a481c08282c6821344f432886370df6042a05bc153016e04147fb40b7802e3fac03080b71cb60a140a88ff102123fb40e7820100fa074c9a292bf049e18d4316815306b603c401a801f004e00b401983ef07323d2490b85c50959074e14281511fe2093c30c4109820e04242cc41d1802e0d847f541a985c20b9c7fa8ff301ae26820a8c0171fd60d840a940b7872a005c7f58171016e02f41428607002e3fac10080f1006a480c2908151240e1dac7f886330c4e401c80282d7056505ce4cf8ff682af0d847f84153872a05cc7fa8035240613ec2908439002e3fac07881530a5e400c0eb8157240e05c406b8607002e3fac1008e5b0ed63fc42cc8633020e401c7f684cd12d5054e0b98ff501ae00d421c8607240613ec9058017040240042a18e4b02a6481c3b58ff10c4e2aa20a9c0171fd603c4290852f1c96054a0b9c0171fd603c401a817305be0b8416e8ff11fee3fcc90184390a42181c7348199a56239fa0b9c027005a483a082c0170331018e1b28240802f0804078803502023fb403e817303a2005c80382e305de0ba41768ff51fee3fcc7f880d70746018c08281d31ff61884801929d1ffa06a4262878883a705cc00b900705da3fc41778ff705d23fcc4068173002e401c1768ff100c604047f682e31fea035c0e8807d040200d43b4864d263104160b98017200e0bb47f882e91fe60b8c7fa80d705de3fdc0808fed020a040c72d86070c521a747fd401782e6005c7fa82e105ba0b7c7fb8ff31fe2074c3d281f90c0e0d7473f41f983a61e940b980171fea0b7c7f882e11fee0b747f982851ff60d743c241d382023fb40b980171fea0b847fb82dd1fe60e8c16f8ff103fe080401a89f7051619b4318401783a63fec00b8ff102e600d4127843883a7005c7f880031ed6017c0808fed02e60bac7fb82e51fe60e8c06b81d100fa080426588110eb60fdc06b8e2f051213f200bc0d703a205cc0808fed00fa080401a81d32006133400b8f6b03f23fec3f680d713423fcc1738f011fed07e606b861b1dea26047f7401783a2018c0808fed00fa080498c931510224a5c0fc8ffb0c3634b415a8017000a0d6c21992810a4205ac0b341f9820a040c01a8e5b03f21e3c3f490050a6a0ace232900083f300d40ad920283a700d40e984cb0fa63fea0e9c06301ae07440b981011fda01f40828103040200d4408929703a63fdc0e881011fda01f401a87d30c5d074e06382e71fe607fc4258d2d1ed607e47fd41d182e6031c0808fed020a040c01a8027005a02f40e981d120063fdc18c8003200e3dac0fc8ffb089e400429985c483f3396c11e853b200a18940bc417382023fb401a860b1ff605cc0e987d32005))) (q (ReplayFast.packedGroup 6 0x1b248ee4049816a3ff480380071ff601b401480bf1c7a3fcc336802d1fe207fc03080170596003c50d87a50f5a27dc8f0866905161a641cc86af09ca122c23f819d016d00a605a8ffd0102001c7fd806100da005c0168ff10596035c01489a101b605ca014c017005a3fc416580d7016a3ff404080031ed6017c03087830052401c42887bd000e3fec30391d5087206247fc84012002010c024928081b7018400b802d1fe20b2c0018f6b01ae017c0078793056a00141ad8365250207e47f540d9816a3ff480380071ff6018400b802d1fe20b2c0018f6b01ae017c35a860f047a3a3405fcff703aa07647f590030a7605b205ac0071ff6345c303802d000e3fec00b9007016a3fdc0308ff10596000c7b580d7087a14841238feb0a6a400455480b51fee001c7fd843d00c2005c06b802d1fe20b2c29082471fd614d4800841100063dac05f876b0c26246205fc00302fa3daa05ac0071ff61044030806d00063dac00b802d1fe2035c71e8ff32406345c30391cd0d723fe422d90010a6a4fd47f581d72005018629b8017005a3fc416580d700063dac05a80bf032a3fdc0038ffb00da018418c40bf800e3fec03682d7200e02fc80184bf098a3ffc7fe92ef1a2e1a8413f40bf85ae401c0038ffb002e035c2978481087502d60038ffb00063dac00780bf016a058a05fc0071ff6000c7b5800f017e05a405ac5350a76400480184bf099a3ffc803846502a1001e0078007017a02d406d852102c602fc0b4400780063dac007844f2002001c1ad80d9000e00b40ab408d86b6003c0b581491aa9001e08287b91ffe000c7b58017005a3fc4165845102a2401c2228ff9000e0234730821a811b05ac007852102960232003c02d1fe21ee47ff80f500063dac00b82cb048a4b043b287ad0fe6041406b844f2002003c0388007086614840838feb03ae274a083c18702c504160168ff10f723ffc07a80170596000c7b580d7001e02d406d852102d2058c1ad816b132d03d630d810481b7036c26184c91ffa03d480140db8f723ffc00b802d1fe20b2c06b80db021204163088151200d03d63dc8fff00063dac22289a7093a138a05ac017005a3fc400180f4811b058c7f5402d80063dac0168fff002200b47ff80031ed602347be8412811b00b47ff80031ed6118c802402d805a0b947f982ed200e005c06b80031ed6023480286b5016a3fbc34f866d1ffa473422e8ff8816b0234802820500063dac01680c900d6003c22e8ff900ba00e420480b4811b00b41728ff305d63fdc1769007002e02347fd86271a2e3ff4336825d1fe6035c7f783f706010236046821b005a0b947f982ed200e023426580170bf23fbc34d86af020d023600181d11ed500b603592ef1ffa02340168ffa811b01ac0668031004a40143138438805b00b47ff806b002e0234801889d019a3fcc0128151200e19b408280031ed6269c2744105804a40147f980d70d5e1a7c16a408d805a3ffc00b80031ed6003c228844f200a05448009007011a06a40eb80d99fd6061c0b0408d859e101c261808101ae000c7b5805f001e4c644089315023202343c084331fd6263c1b6835b1421023616780d70102000c7b5805f0f0600a442887bd0eca09747f79365009305ac16785df0ea20fc418286af0d2a1384245847c805b01ac1cd80490c4e073a00bc1051ffe3fd4016806d002e0234802826704c23fbc7f880d90eca4b046d8937b1fe503660018f6b01b2003c9b2846102d605c40d59000820b3fd4046900500063dac72d86cd018213a42ef900108b604120e8c4451ff100b67fd808d005a401436681078006041c7b5402d8fe23fea00bc08d00063dac00b8ff103a23fec30d900702a200b20e8c1d3011a401430382031ffe39048ea8d1703a1080e0018f6b0403181c10141d38c0e074c1868201039e3fea100c08d0642100c80241ab83563faa0e9c1d31ffe000c7b5860704023fec101d1d5082508063a48003011a401413380171fe2181c30d90070c7e1b1416141d3811a401436680c083a31a3425b41cf80da03340188438802f005c046c02503a60234012860f0c22401c7fd82e318f1023604680031ed601b405a408d839e401c0128643000607441008ff10c764dec0668ff3011a0b8403f8a1b1fee1da40018f6b08ba11947fc90010f860b5c72e90028403009479941f982d605820e9c2031fe107460018f6b016a000c06e8f6a839f00948fd41ab8a6a058a0d4c1d703b238c20d0ce290333118480041959fd607543f04189889e116c17f41839fe6394c7f6415182a240120a9c5f904d905460a886c3107905460a8900100063dac22d844f1ff23fec2048f0282a31b0c13f40f581ea3daa083c4e9089e177c8004105a79a3fe2060c4e50b4e13a2046cf6b011a02d62288ffa811b3dac06b8ff505be3fc417190070c1e0b747f98a1b0f524d5c1708ff7016a02340c382b2811b003c0b181610a760d6c80183dd011a0e6405b40b59fd6035c7fa82df1fe20b8c803860f05c23fdc05a817107b6148422e8286816f49bc7f64061806202240128ffd200a130c7818ffa801f02dc7fd800f002b132425e8015200501263dc8ffa805b112c7ff400f80063dac0079003016e3fec2258015a3a63ffa008c44b1ff5003e0168fed0022003c7f882eb016e3fec013801506063ffa008c00f1fe2) (q (ReplayFast.packedGroup 6 0x3c5a240c0e3095511fe2d2937c88fb0cf49b5423b8d1608ea23dc3c910f511e6449926685670acc6db44338d1e429a213c33b0bdd104e06f884e880f490c0d6440380b2493a200c6f11e3d0fde894848f205102de05b8931089e111c2208fc6816f02dc1fb845b08a63f421fbd15f08c23f0a05bc0b722c10f9e37786fd0dea315a1eec12f00fd0f6e982818287af1a3c41b43ad83860e8e347929887371c646ca43958d1620da1b7c36f03850dc63468425206e3b1437d85eb27a623dc843436f8d221b6a0b9c68102e50da62f38f5286cb1c144a9431b8b021462182c5832481037638280dc8607161c16b43018ace1e8217fc3cb0d0621f217ec56920e10ba63e4852c85cf1efc93542e58e46025a16bc65f0e610b56111817a85a7156c43940b7816e45d2168c68f06264c5a166cedb059a32b41c68cfe859b0dfc1c18d8285970e0c67a42c99d9237ea163ce1b1c461a5471042b59aae045c59e423f8d1608b41be823f214d0ace2ad8aa68553177c3d342a78bce498214ec05b0a26489c09f429b865a0eec1a7428b8d0e17fa144c26d050f0bac12b4285a37a0d4a13fc5810e61091e1ef833914190916008863884871b043a542418e6a3cd211ec23d15ca0ee4571423d87860ef4590423587960f145da422b87960efc5d4421b80da4db2106c7052121081e7e3848f1f89081642c90b484070084019813a8403031c0f741ff81be02b20fcc18506e5076613e806083ab09341f1933083a7156c21891ed24b907462d2812f0a321bfc27a84f7238e0d5a0d5c839046e00ea0d4c74906424702038c23700e106866bb819d871a31fa038c74900e2066666c8356832b1c74128925f266205749ce86ff0df21bf42a29369086a03349b782e100e60414136418990da30da0c1c56310e505ee41c860082e7135435d416d8d1246da0abc68b04564872080c3df21aa04041bb415189e613d4994414f8d160c6c36b414ba6b60d5a0a4c6010dfa0d5a08cc4271df5042637086df12a5041602c804f032503d607a8c750e1637e43878ce704a228043868dd913fa1c242f38653264e04149a9823304e6014430041058e1a37643878ce718fa0e3c56240f58e1e4b8c67340eb8d220b1206ec11112a5036e01a80230271036606c811102262c1a06ccb45021e316a06bcc0117de13545e54005800a40cc810829b205d033e5af810f191902fe05f905702ee3e4a05fc16f02e23e1205ec5b31bd502ee37886ff06ed02e63838874816f24c422b8fd2809301ac02440b58cba103a046c4f327c901fe2bc8a5e80e3108c21585152699018e1e58685219d018633d918680bf1a5432386ba80871cec881403b8d1e180a014c5ad208d005e1de8c24802b08d409b835680271a4499940118dfa1bbc1ba400f8d1e08b4862400d93be05d40be817a800f3bbc0684005800a447c15190f6800b0a9c14f90f280070b8c36383268003001c72380031ed603ac7fa801100020b347fb82c91fe60b3c80382cb1fe202ec00b8feb000e033c06180031ed6003c72d863308f20da41b78c5702e214845158d470ec9000600b8feb000e033c0018f6b000202f47238b9f002a3fec0018f6b097e130480190070c660682000c0171fd6000c7b58171005200340008ff1000a001c06780031ed6017c940803b0086010405b8ff8800b01fc03e8ff3041a3fb2000c0031ed6005c7f58171001a004c00080610ec9000600380cf00063dac038802900020012030d2c12566005c7f58007001e078440f84bb0305004e0068013000a00a600380171fd6391c0eb900300063dac22b8ff90f7211847fd87c3200100160148ff5002e3fac00380cf00063dac02f931925021d743b480050a42090c218860705f9004e00b8feb000e033c0018f6b00fe01f405c8ff31fda389c957400d800e033c0018f6b00be005c7f58ff703aa003498c876925da02347fc80b51fe20d9415a806300c2181c009844b1cd23fec29087b4816b000c7b5808d1ff202d401d8041016f3fbc1028007018a030c0018f6b001e00e4204825d190e3fea05ac0171fd63fdc0ea80031ed6017c00380cf2612003600380c5001e01fc0408ff31ffa00347f7820708f602347fc400d9fee000c7b580171fd605c40018f6b001a005c7f581d5000e033c1af814f255a4d92046c0071c8e000c22b8f6a80c3391c0034049840a296200bc017000e000c7b580491ff614d480084611c8d01265138006802f003c0838007002e391a016c5570ac6352a00bc017200100a60758006802f000c71b4007802e00a47ff80071ff6000c5448f6a802f005c0148fff000e3fec0018f6b005a3fac0eb90030a5e0662016c0291ffe001c7fd80031ed614d40cc401780523ffc0018f6b0826001c7fd8409005a3fcc04380291ffe001c7fd806d002e10e471e80cd24063fdc17485b8805b00a47ff8061000e3fec00b802d1fe20b2c0018f6b01ae08044d0402980c2001c7fd806d002e00b47f882cb00063dac06b802902a2009406682e91fe601244d0860701b9012601480071ff601b40a88025019a0bbc05f4029800e3fec03680031ed6005c0168ff101ae00a405f8e3d1fe6012430391d51ff2010c05a87fd0c121da4038808d055102d60038ffb0092181c21c8401016a3ff4803806d005202fc71e8ff30cda036480280611cb611f424584e509c6) (ReplayFast.packedGroup 6 0x21a4352886b0fd60434404c35901a11fae2b187030fca34d44f3890305fe23622e5c7270e1a27b22ccc7c90b32276451681530c86281c2b188050fb21fac39388690d4a032c38180c10b96135c190826711ce0d64105810d132a1424865841b0cf23aa22e5ca2d02a6190c2b187eb0e4e21c43a980c10b9616c43ed826706a51fae75387ea900b28b406080cb07fa01a403587f386e64a323f2c6df0dca39da285c4ed06c9054e51681530fca142a3f6c2370d1e3a7a0a9c1530fcb01ac0338e8682a71f240a980c1019616243f283fd27511f963f987e51446219c50380c101962474190870f0fda25123f2c0cb03ba1f9452b894c8fe72584496450b8f92032c034806702a64cba060c0c10a15054e2cc80d08183054c0cb80c50cba139406082fa8f9b065c200c68d236d054e035806702a61fcc402880904ea09b454080cb03d6169403580690f9a17e4200851c9013019c06581eb0b4a01ac0348a81101209d413685f90a3a10049d3891c900b1fcc065806b00ce009c00d81e50f9209b411881388fe7054c03580670fe620142cc84f304ea09b406281f10bf24f4a402c7f3150203423f9ca2d02a61fcc2cc880511820e3c4a6480987120e0c44848058b3203143fec13503e11fce0a987f1818a034409a812f03e11fa606580270036079444b415382a601ac03393070fd11fb62b6806d00d2192c9178e770b623bda3f4c0cb004e006c0a081dd027d054e0a980cb00ce0774035827504da17e43f082310fd11fae387897c8fd325344ec811711d91f9646683831191054e3f2806d00d6019c2c981528fcb01b403580670fca054e05b81530ee51f963e480cb03ca1f9444487e11d9a3b4c9af47e5819601b403483550dfe1bcc0f5895b0b1d1f8603680671d7641cc83784451f091efe1ae87be8fbf123424990428b3315e42cc8a248a9b15344e447db80da01a476f47d983ba032a3e9c069088a112c0bb87d30a263b5482b47d380da01a403385df1f191f364e389488f9307ac06547c38dfe3c42265c695099503ae05280ea8b3304bc2cc47bd826a4dfc9e940cb8f7a032c24c93588197032c4d98a2d070e25f23e0c15304e91ef606589b3129a0e3451640cb80d601a40658401260248cc9ac47b780da01ac03487c08197197c06541b98b0225bc06840cb81960fb4036806b00d206e43de87b70f7e11443e0d39321511efe035806900ce3e941b08f8a8f7b01b4035806900ce1ef41af835d1f12114484a41b9893a24740dc87312356161c06847bd80d601a43ddc35f06ba42623dcc5a50bc11ede03580690d6b1ad488547ad8cf61a5435d47a995ea0f245bc47a58e1a1c3c4b247a1877a0efc57b43b387663f849b391788f3b04bc5e7451b825e494c49e8797025e0d6491e86ff0a36017419b879d27950ece75b83b31fad1e7619a923c8f271a3421285ab1dd11e0e1e487828f231bbc30047898b5a147a31ac68111bd14368ae914d0cda4492221c73b0b463d2215ec0fd0a1a100a12fc0850199084649f8c7e808f02540004005881210e4058844304be0144131825b00ce10243c486350c66480c279857923ee1e44097811f008e084401c80870106009415e800511e224541c188f4808f011c9ed47918f12297c3a48eb88f1310b43c3c68d1d71110e204825108710ac622182b08f0b45bc8be843f231d1e0e9a781170a7505560ae81548f031c842a28eb50dee1bfc1e947778b4a147a3b5d1ad0a390f4e1e9888c840b2164102900f092642f23b4cf15102e180a2cfc71b0b3d1d963b283c107922cc23b2cc31078a2c023b1c3bf07762c223aec5730ab62ae23adc6c90ea314cc54b838f187d14ce1c685328d9b137c36946c995b2360c1c58c8c8d8f1ce469c46c5880a09b2361c38d18ed1b060b8816f1efd1ae682981771f150c661ff81e706311ade7d0884500c11ad61b090ae8d67036451d811714c91a9e80d8b7c8d3f44c4824829f22711a765c98b7b0702293a34dc0ef09d112d62d384db0dae12d40708056895f1bcc37e863880af12d402b84ae8d334f9437d8a4a8cd30cf404c4115822a198a326c4d50d7d191633e820c8c8313cc03f8579097613342048516890308b418b82a5098a1204162463f8cf619f4627463d8cf6322a31bc645121a2d240878c5e8c33295430c463188723ad2317c0bb05d61002314c0c926a618a20fecc07161a045c64a41fb83fa07ec882462ba44e205a314c721252623a2312c0c907d5188e2798d228c4318849ff8111021e3172310caaf147a045c5334619985a0e2c54340cf819e2b6230bd111106613442b085d08c271c143838c328c231edc3088b0907222bfa308c7b7071e0e2c59d460b89b61b5a304c65f27d517be64485b88baf098476e82bc8b8b1c3c66045b9993e32922ccc86713e5151e1c68d728a7704541a74537987e14ce1c88a648a5f1744923934e8a4f1bcc37c86ff042514962b68c1289fb0e0c64544d989ae134c6c844cd823e04b401c44cb8d06214a076c0ed0631040619e8100898f198444344c58d0e47021d9c449076512ce0cb84b28637169418d418f831e1e2a261c2991245000e0778002898316ac85144bd830a4f2225dc57927c112b638e932686171c8c18544ab89e64f6224ec65f1789123e37686f50d4618f490b93cf0015121607692fd032e0c6401292c3259a)))) (q (q (ReplayFast.packedGroup 6 0x202401c85bf0eea4f6c1ec80f1007e480c1b683a50fde0e7a40bc2e70a7349ac2f3864308424ca21bcc4a710fd081e935837d00ba179c34380250c860de429c8629206e13cc34d93db040e204436b80e9074118a638f842d081a164c21a85c10a7d14e61be871f004a49ac02e86430e361e9c12c8d1286f349ac1be805d084a1084314859312560de43d783f486f30094935837d00ba108419f85e70c861c7c024ce332686012429c83788c530574314881690832a4c1c78c3a8fff1ffc34484db237d20ee1e4811706c920e61c6928a906f0e346314805871a321211ec23d100a0efc1e58b9690674f1c1b9481f990a0e3c56843e387c6205e012833290230094321820727f60332406d323071e0842404c1b30d350f961f280cc8e5304dc3944805878a08f23ffc689222514669eb85188ffb1d2436845398df614e49d64403880614723f9c05d156512be128864302ba31f499887f3237612bc35083ea8fe7190c1908283004a1fcc03a83e301991fce128871f004a190c1ba84af0d42033413d807505051fc619c83df1eee43522a3c54718f51fae02193808fd333ec6af4779a3663612394c1250071091638f82e105c609120bfc33d02fd14ee27681170a76140a199c1e7019904ee27c872881f70ccc1a9822f0ef2492407d813a8fc313544b447db86422a1436a86890f4d07462c181d08c171a2430547d98836188e2ba86228fa70c4c9df900c872b0e540e147cd863e1f2618680cc8f7f1d241624315860e0c540664493818e0bb49648270891b031c0fa400d840a05c40068ecf091a124c7ba47b79fca05c486347898a3a1e2427985908f5709cc13780510ffd1e9609a937e82a31bec0a842bd84060d5a070c0e10159001e00382bc8ed7001c3b5425f800e097a3c0c0070f010f4e00383d28633001c18c4443800e110a320c0070c81100e0038402899b001c2664629800e18a2076c00701d91df60038fe286e3001c1b8427b800e09ea0e8c00703a101c6003807082f7001c0bd414b800e052a0d5c007035502d600380b48e5b001c4404729800e3c220cac00703291c6e0038bc88d37001c9b745cb800e20e22ccc00717f5103e003840e8abf001c9a4454d800e40c223fc00708fd048600381208a63001c85b451b800e4d02259c00726b5107e0039350867f001c9a9431b800e0cfa188c007130d0b56003937a8577001c71e4207800e0c420e6c007238d06e600391ca819b001c0664039800e00e20d9c0072359065e1988a8a80af015c0538023253904fe2b580dc81a3045c08a829a81971c3c0c140c58d22029416140c1879a4cc2036c22906260d64904827680d7001c8e4406990ba05ca033c00705a900ae20f9262804f001c098935c80373e5c3258e4d0c6900361038f70800f00ac00380c1001a0d6414285810fd10036060802b09ce0304015854d0de2006c01387c9019601ac0f28139063601a4033800d1146222438b871b00da04fc45a854f20e901ae015800700d6019c3948272818300ac060800706a614c42d887db050a0d64062818d0966162c3de81f08183219c2a640078182146c00380d1027e00ac273896f02a7197c3a7413f9152266c49940d180561c6c2a6400781a200ac00380c50a3601a409f8067032e003409a81f10e621cb43788152832f0344003851b005603142c081970ffa49220cbc00700561604068851b032e03140d981350b5a1ef41aa874b057638ec0e641b3818a07c209fc51b1181034600385210a36032c0158027003603440dc872d0de2079409c8f10800f0304290851b000e00ac036806900ce009c00d80d1027e06cc444854d0e2e157c00688b520e9157e0cb85db0bbe1f84766874a8a9b2e74015451b80561f2492680d1018312740154007819600ac2a580c1140e14c42d88e49000e153428d93468a9b152c458802a8183152c065802b004e006c3e487310e5a1bc437981e501820d5409d81538bf2348a0a0c5e51e810306065854b03ca00ac39686f119121f240348067004e006c09c831b001a228c2a788a88057032c0a981e50282230406080cb06421a6c0158a2d02a601ac0348067071e0e241fe8373123a1df409a80be805705042a685930182032c190869b02a6065c0368067016e3b348e2802a8a9b054c0d9c1e50195054e0a08153036622f20a9c80504620504065880502a63a9c0d988950e1e030419088b900da01a4013801b06b20d4c09d86f30fb650542d8922f140d06ce0a98141004e006c40281b3027613cc062806d00d207c4985895a83670314034806706aa00340d987da82a71534034806b019603040a983fd0fe515360a98949028222f406080cb00d601a41fe83730f55054e54092e3028223040a98141018a07c41c489650abe0304065832112ea0c4c47986830f4a0bcc3258f9710de1d7c35f84d30f9a25720a9c141004e006c09d80cb0182065c036806b00d222f44f48979029a1fc42ae85a50e960ff40a9854d06ba425c3e990948a9b054c03487b70fa642aa0a9c06b00d2019c3df8f8882831f242cc8a2d02a6190c06080cb06420c4c13387eb0fb215340a088088a9b032c3e485990a96153428d80d08283172c4348703028204bc0684141804e006c4e888ff11aa0504341820b219626223f5c0c102a6099c065831306421f242cc8a2d0c861f6450385630b96) (q (ReplayFast.packedGroup 6 0x1ea66478383071e077453d463b8c96106c31d843d8f5210f41e58b068c77192c0088f4f1ce61ba431d8c710fbb0e0c3c18b1a8c77192c7a78c71069a0832253c6e50a0102e61be82310172129a29dc38d16ed129e0088ec887b3328c1c68c0e83fb1b4412c87dd0c7502e61ec926b0d0e129c008837d03fa08c4391809701720e0c62f40b9998a32546068b851626332c0cd867f017107f61ec81fc89fb0f2429d41fda4d61a1c253926b21d61a4c1be82311a4e159c10c841b0e46025c00881fc894f27d40d484a70fe907f60fe84fd109e19fc1c18b7c909f1c0c427884d10a60efc1dd8ade90a70e0c7a78b70909f213c428838316cd21461e583c715f9213e1c18f4f184507f6693884f0e0607f2427cc9b1916213c58c41fd90a219fc0fe485190a22dfa0fec1fd109a21465b28ae1109f0cb43c1484d877a09f473986e7110907f66038b7f03fa0f1c106446f88de0332425c2e304e9205e210940e8fef09ec9d5463f8c7e322a34dc5e71d46102496a4271902e09c227dc7390e6a3432249c7f71c2219f46cf446f84f6137c689420789f6202a0cbc68d040d02ae212940e8023213c05580110c864b8c213846f209a108c0cb44278c9621321eac23107a9065e32180250bce09443e88151265248ac2fe848f107a109c0118749019a1dac1718196887b0d141e387a8860b13dc31c4029860a00a20cbc18f050502ae325884f0022212c971872300221a6c427849302d615ac42686430e3e179c12887d1001e3a8c247883d265210f42c780230812065ca078c4f015613945ff44938c96124a427c64b071e124e0088493002200943e8883d019a4f3c3e882e30c86004456d825106e606160c28282909b1924640484ba5c6316a422c68f2731205e33d868317e520265ba83bd0796309c0e18b048fef19ec3408d9c8fe70f1c1dd83c91746070c57847ef989e322c23a8c708fd70f1c1dd87a903862e9a34dc01108de192c249c6491c3111be01286430bce09443e884ad091e4d0c237863909261aa231cc233044600e2249c2e3100e1fcc249446f84a21f449e79330881b06cc02444038d1e48d21eac0250c8618040a485e90bd61ca2173c70b17f109c6708867f17e905565468638809313348bd40118022012413886430d0e217c34385a501e20094321926d03660b9c81b815481e3007c21580f10c6109c6024801109be1a1c321903705ce4ef4012926d03660554138917b2592009432185d484e3190c26d8483004a133475f827126ee1b442378d2a84e34e046954155804a179c3f5869a81e3190c81b80250bfa1bec37a86ef0805004639180970d0e190c24086430d0e012400891db21c21c8c04b81550d5900460248723012e055420686430d0e09c411983d50da203c49bb86ad049a0044913837302c6061413a4011802217f2078c4df004a190c078815d259217569fe80cc84e30124391809702aa103434386430c0a2a6402883d50da24ec413844b58e4640421eac30f0646009406642e7804a190c19090eb07aa03b46894155a4d60b9c2108154881b190c3ff40f18e421a1c26d840d01e21754576843923aa278a0aac37d0c861a1c0aa86d70572179c3f788490969055632185e702aa009426f80cc8c73296c1c88c3284ab1b843858e731b91055638f86a104aa18e2016c02d1ab215446a640498d0e0554024864324da0094198823123b217fc1ab85e90e5248b2078c687081a094c2a28ec508121fba024c0f1009205543fb864910722022405c7211c85202632488408fef1a1c321840f86421e9c36b40f1881e03c23c6c56725bd103e01286430662103a078c04902aa1e34078838d272d1fbe3438ec50fee17fa3c6c6870c860c840f393708c63009432186050bfe10ac2e544299d8a143c3a5415580921c8c04b8155085207ca314c7990da908460128643042110a68508643064243ac68984dd25924ff435643e3821a0832108c0390b9610847624207804a190c30284210621055639180970d0e00943218207074a16240aa8421085249b401c815907c6084429cc19300ea07d2108c18b0e46025c32183e3042212bc68942118e46081c34383a50b1205542148421004a190c02487b5012e0cfc20783e31046202c3218a5304220e3407843e387c60f52257c32303e90f66012864302ff3d340a780ed1e59055634380250c864f542fe86ef242a172c0bf824d04b2055436b43a5804a190c81b84250f2617f42f584cc873f15e404642538bd218c2103c049004a081c2108429067e31f41268a0d02aa4ddc870420782ba1c840248687004a190c9ea85fd0dfa31f41bb824d04b205549bb86d482ab137406640f18c9235ea024c723012e1a1c01286430e3e49ac1be85e700ba012407881550b220d04103903725aa094c12d83f51011081e07882e682ab01742f3871f004a190c0aa903725aa0cfc1298809007206cc26692bd0131055602e85e70e3e00943218def085a162441184091d46096c1fa878d02aa064a078c53900931c8c078926b06fa01742f38687004a190c02484af0c5240dc279927d09061a6c9ed936926e24b24237404981e249ac1be805d004a1094210833f095e164c49580490e764f6c1fa93690f3d01262f3871f004a190c02440f1a4d60df402e85e70e3e181c343835b004a190c1038539102e40dc96a825304b6) (ReplayFast.packedGroup 6 0xef468348b587860ee45cd48078ca6201a458c1350f4a435a454cb0f07962e0211ac2351669107e64983bf161d0f461e8841e911315cc44447878ca61e1a451cbaf07962cca44ec89d176e0f2c59b489d87860f1457945d78bae34141df8b30912f225c68683bf166d225e1e283b9165122562b9855b156d175e1e283b91645027e348809f27f1014e029804d0bae09b2449c2c50586224618382968f571be4690424f8ca6179c118828f1d721a343d5933725d20d6491684090ca63a8c1278f8106fa1aa23d5c65304624b8c1be85e7051e224454092770f2e4ba402d821b0f5631147c04891a5c6109a394c72910e522362b38573156122262ad8a8e84df0a4c1374427884e4c6a443c7230a960d0478882b2910704bc9bf917a82331bfc26081188e534a0c8d04119866a1ca408c84b28f6344d43d89116827f21cc370870f14fe334409f8b1e90cb12cc4324881a0b621ca035c4f500d521ee116831304ed0f8e0e183e28fd7070c3f5887598560ef45bc486d90da2cac1de8af490db0efc1e58ba690cf1ce439a8c9a844f089c15e48658abe00cc0354571825e3a5a117c22f1ca909c61388adf077a2bf22b5c56b0ac615c4538485d9826158c606485b822e269242ccb1b07062c1a0abc0a102ad087e010821f1405214e4898274909b1c3c8f542cb8e160b2a2b5ca750ad6331a333c4ef0ccd20461c18c848fef1fdc57883bf17451fde1e583bd164d1ea63d4838318211ea6654838d18291e3641b8d5a8eeb0c8413b82751dfe0bac1ff472587962eaa339d3891be9192e32583bd07762d92325cb7f078e301a098cd1117790486090835306b204c425944c389860f0c1dc8b7e8987324c1de8b80884f0e1c1c48a9a87c7238c261939b16d10af619a82bc874b008c053427187960efc5b341978e6a33f2078c73516b9011e8a58b64800f011c32187ed074a001c3258649008e03c40088cf501720e2456640f18c960e943248007008e03c41ea8dc681e3192c1d28649000e2fd45ab804704e203c46cf83cb0462159c20e83e281e308c40788196874b011c32193a285971c343878cd48093012465c40f1866e49da023c007272e1924325800700220b2c172804680930e1c6a04047884e001c02383a507061a1c2d280f10c8640dc3248011004a49b40d98049071e29da15cc68709b6109430591e505720a921d2c649008e001c37383830d0e19240088703162e33a46798b8d0e6a19fc2da838f0e8629dc1d28cb909a2025424b847519bd12060ad8252808f001c008864b0c92011c1658c80808f011c00380110c860c5c1168f510865109e32183ab8d161202023c0070022192402385670ce63162023c007272e1924325800700220b2c1d5873b084e4e3402384270c920eac00386a11ed1011e21386490756001c0088383008d1a86343873b0c860c848ee8d12808f2c5c5c68117071a1a1c65489f503d6169c0d4813d19723c7402344278c920eac00380110dce109c339c3831991109e1c181c30e062c5c6798b8d022e1cd433f895309de337a1d5c7250c92001c21383ab07760f1c5d144278c9219cc00380110e06190c645842716ea31646148c27182a19fc1c38c3b064243ac30586931896107442643ab8d420eaa339c0070c921b9c3c686728dcf1fcc40446738c92001c00886730d4230541c38c3b03ba0e2453146a18c92001c0088383071e29dc0ee838d195119ce3248007190a0eae00386490c96004432183830e0632646648cf5162e33cc5c6873904fa1a1c08b838d0cfe19d44a98ca90e661b9c3398a84865f0cbc13e819b07550b662f380aa817308c4908400781720f54003864b00220b6468043d5804a0f54540863ba4ee11be21183350e51110e22183831e7d110e60c838f14f50b661c18c8e800f003c00341a38346397c7e184551fa107f6266807e800f02e416c863b0c861a1c935801106fa001c0fe86a1004a190c2374007a4d610ac3218687206e0df401285e70e3a13cc74b800708860fa49ed463b85b21a1c32183211a26137c40842d9817249ac21586430d0e40dc1be80250f5218ec16c801114d90b663ba863b05b11f76432922485b3190c01280b90d0e40dc935842b1d4a49b40d985e70e760a8400887dd0d420b643fb80cc8fbb480c01285e70c86250c2448ec10b311dd61be82310c7602e43ee80110e46025c31d86430172179c055926b07d21a1c81b877500160df4901887f0a1e49548d18d128fbb00441f486430bce0df434390370e3a13cc2bc9381054208241a1810318991ea611384b30e520d5231dc0b90c86179c055836986421e9c68940b9801e0da405c864b0bce190c31d828f04623ae43469227002233345ea87a924222fa23d4c64b0c8608c475c868d1b12179c147841b002233346e587350e062d144b484d1070e37043d48d528c770da405c864b002233341c18c5a86d318ec118863b0c86201c05c802506a60d64974805b04360da23d4c643100e0d6402d889687c7082c1ac87a907c51e1e11887868c7718ec05c80110e46192c16647a98e721cd469846e9827a000231dc7250172192c008863b0f5202e43258cbb0432179c008864310a6323c3ee83830dd233e45c88b1b0cfe20ea429c41b083a503c3faccbd0706313a31dc643100e3ae433c80b90c9632ec3fa863a909f3be463847f58022))) (q (ReplayFast.packedGroup 6 0x109c05c814a862f13ec11ec56d10e5055e2138157023a052a0abc38702ae00a42138d43029635a411e8681075635f211ec79d1aa208dc755820b0836225c6cb41ab8ac617420abc427281a052e60b8029870e00a202bc68900ad00a60148ec9084e055c18b814b0e6a0cbc19b81ab1232355c11e870f000e0c020d5c32f02960cdc11e84270052055c76483170e1e001c0d5907d0e6a21cc33f84b2866f1264764432f9d9208e605c84268357169c34484db07d207a43a591f9074a4e020a5c42702ae3b2408ec7cb046e052c095811d03561084498414b846e1a441ab814b0dfa4bc20a5c2370f960d5c0a586fd04710c5e2d583dc8603159c439423589ae21bc3af87ac80af169c26d81e900ae47e20e6c00f045a05b618b84330cba3d420abc3871a9205b411a8157178e1cd40e687030b2e1ccc1278570839b07340b6842702ae077c2384235870e109c0e6815702da077c1f180b482db0e1c11a4157870e1cd4381830102da055c47985970e66093c3454157839a109c0b680b902ad05b6180832f0e6a1c3c00387232046327c2b3816c86030cbc387800706020cdc47d8b250bae159c3938567083a21a43528ef91add0cde79d8301884e5034197870f000e1c8c18083370e4d0c0643486a51a92355c1808d6e8e53354c6a283011ad51a2e6a485719ade36146238d7a866f159c811432f839a00a42138571046b0e0c62141cd870e07343918d75066e24343458427039a08d42b68b35176a1cd439187030b6e06243ac923f065d08d61c3823d21b208d42b1923f11451a2e1c381cd084e00a4921907c866f0e1c19b81cd0e4635d43ce8426866f0734391856d0311074e39181890ac6408a0e6c3870e6a1c3c00381cd121a0cdc0e9887308e3126411e4337884e02e40e9c1cd121a1c3c00383710e6a21ca0e6c42703a61e740e6870f000e1c0c393833710d1074e39a870f000e1c8c0e9870f000e1c9c4388753039a1d946e18f3718710736213940d03990b4e69d8ef91a7d074e439867d0b7107362138029039a1c8c0c48c9f17161b720e6d24314dd05b633e887280530e1c01441578f5605b2093c5670ab63152038c6870cba055c54c40298e1e00a4038847103a60734118820b084e4a1c1278735000e1c0c3938869066e2464093823d2221073621385830b4a04bc00a8f11223a147c37f84f7084a0f8c0e6835683a7074c1c18c3483a7001c014847103a6246486c87350e1e0b4a0e9c471001e1c3c3918383059a1ea461a86950bca074a238c471084e01c4345801d846202d446c801d00620ea4216447188e21a2e03880290e6a1c3c0038383186a24a41d5827b21b22434169427b8cba09ec305416d8d162f3c47d8229062e34840b6812b058a0c74054447180e2220c21343e398de11c2038c0290e1e109c00383e300e2468439a87030e4e21a419b8231041608f4394867f123212ce47e80b4866f1a943e582371d56082c1a9835908360cdc19a810d025600e42848421164a502c69d407187c600a439a870f084e001c097923f002a01c411e8728816b02d411886fd232d01c600a867f121a23f408c401580e21f2c11b801517c2447421584b287c700a438780070e461c0c8d0838315fe1c9c434886f0d4a1bac40b8b691286003c811876107c5205e39a88168ec31c8c343865d24da21a449484270e063cec81b940b099a1e4c2dc412791da44dc35b8d4e8053109c0ef8028805b1d8449d40298e6a1c3c21380070e4600a40168383127e1c9c434886f0d4a1bac09388b5030619fc05c894392862da245ac0b92045049e3878029005a001c393886f0dd621a43528383084e1c8c09388b5281a250e61a9229045a003c20d88d907c524fe21387230172062245ac0b906e1049e811812724922f3c45a4029a3420e0c00384270e1e24fc2d681290e461c9c434911d07a224a44a184251dce0c1401449438e6a1c8c381859b012e23ca49fc70f000e1c9c43786eb0e460e0c04b83d106e2003c1f1493d8ab62a72499c55b1471046608c8354926312cc1a94527886a164c93d41338266048c2e54013943a1534009431d8d16031c18e8527057d24b6007822d0d1e1e8a491c3c507822bea48ec095120d246633f867b1771243633f86b38cfa2eb206cc6b301b22ab2483c4d30935240e3318be291ff135c3d648f78d1a4312479c67b11e319f46a248ed9a0e09f45d7432f9aca0cbc68541738d2a05ca474c67d1979239e66b8cd509962e1a471c7350b36237e33f867d17050b7e16f825691b319741524885878a0ee45864851878a0f0c57048178cfe501231ac6950c691e8e15f82c5080a4efa1f1cc351876050461f40158f4606ac01d86fd00290dc61f190d885730dc415c43ab8cba0eaa129c5e704a5091616f8244872b1cec1ca431189820c4238dc3bd10a1131e34584c6898317a440b42c389ea13020d2c745058a069416146d98e6a22121edc56307b51926390871a83a719240e941098db20422338c67b0ce1017e33d805e919323249aa48d58d0a4ad21b8c8f906e101c63e5807083571f2c0d54599a58a16620a0c7110281233632982d89193159c2b68bd09183194c2f38231051e22f6540805b100105969da91fd02c922e645c83cb077a2ca245ccba5077e2bca3d2c1351dd50a862f382a087a304d43d293d304620f4245ac8b5175e) (q (ReplayFast.packedGroup 6 0x10243b9405b80821c8c02782b3044e093c1188a8125c6014c07d880100b63aa43468289000e1c0c995886910de1d7c10d4165818e07c2027c04102ca0874198816b000e1c8c1f88345009e096c0f588230b12445c114835b0f2e219401a816922ae48241ae92491f2a1ec20b4d117244605a43d88361218d0d6e12d816b07e20d141ad92530f6206049118372843b059410e833183160d6210ec26902cb08c41ac812b041620b402080070e461c0c0f5882302ca093c3cb8865265621a4437875f03f60ffc10dc73505e60c4c5e3859b0fee21b434a86bc83f71a342108ea882cb08c41a98335105a01041fe824f05110106020823106a60d6437e81651002016c300416584620d641a986fd041620b4020812b0fda180474f81cb04361a340c5835903d60634270877282af0594198815680831274321823106a620b41ac8329008220042c782b302ca013446081fb0d460b1c86481711fcd07ee39a8ad915762abc567871109da10c438285e50d2a148a020c231105a0d4c19a8359093a194c020818b051101061f8834502d60e5c3e785bb06a60cd41ac830d04d609841898291031a07ac41182c70d4643fc7f381fb00820872054c3590256082c08e8403057e02a4063821287432e645e08ae7177e369452142ef85de0fba1b2cf63087602da143c275050e0ffa19bc359009a200218ecfdd02ea3e4a0d1c1a307650a2614483fe86030e841ff42cb82ee05c482a423b80b601741ac419989ae066211cd18322e219b489542258f3e4b2409b8358841b08342b7855515750836564855d1bb9074e21284e0817b02f470641d184fa1b620e6c4d11b5102f605e8e02833322bc35f415786a60d5402c91e6825313b4094414b93f23734868836482531ce41df8364823304642b0854f1bb504667988dbe8213134c20e828081c7387432383d51182384a00aceab0a26005205aceab046e22f2029c313179e23ec11480531001029e39a867b0051015e2e5833f12e5015670c8bf91bae3682023cee711f210942d5868d223a405402a876b044a029c071929d246100b6385870d1ab500a60848872803b00740148cfc803b00a400e84270e6a001c3818ec9065e00b408e815725c2166c023402d865e3b2401480070e0600b40ab88e3008f21544348119003a06640148007049e011c2b38ca1170a132c66440478ace3332016c029003a052c1978ec903321cd411b8eab04160d6420d81d1021a33442b3820c803b1c8c2138047012e066401480070e060074016805702ae238c43480b50ace0466127932a816b258c05a40638836018a016c427003a1c8c04b8199046e0474846820b06b20d4c095823a803b1c8c2138047003a025c2be8199000e073402b91f5204617bc36e865d08ea159c8c5401d805a066439a8029084e001c381823905960c740ab81d3003a166c4398855023204a4180401d884e00b40cc801d008d0c7601682cb0472066439a8029084e001c3818237023a3aac1ac83530416106c6f7810d0256074411d814b0b6a21cc3a68daf27660c062ad8cc284770c74054823a847308e4016c199008e1cd401480070e4600b41ec90230e1a15441d28301066e0c5c1d4827a874b011c0ef8426862f4b84439402d833200a4003872307b2408c2dc870d0aa200b20ccc047084e220c764414b8cf623a2094c551049e239a08ccca10aa2328a024c8f91dce292c08f812d0b95011e0248029084e1c8c0238119254a04a42138049008e0474014814b0e6a001c0e9887303321c2c1278ce883a719fc97088f501690666346873507b621cc20d86e106ca043411881988253109c0248047023a00a40a581190e6a001c5c28e830cfe0f744394047809200a439a80070e4604a40c481d320460c5c19b83a50cfe011a1d2c87307b61c2c20d87a90bce0d5e329940e866f1c8c39a81cd001e0b343d4867b25450c5e391818906e2073400782cd0f523e8426b8e4d00bd04a602480290e6a109c0038723073e04a40c483d90e1a155c439867f0cf60b340e68046825310942d5831706e204a441f911d25390126014872306ae4a9419b835700521cd40038703074a107c46f85b510e61d343708049198e32dc23885008093001c0148357066e0e9439a841f11be21cc38583e308e2093c02444718e6a001c439841d07b9107e003802906ae0cdc1d28735046e3aac1ac841b021a107c6638645196d107e755841b0f961cd4014842707c619ec33e80b519790f8e003887307b60f7612792d8874b1cd43918189193e408c33e841d07b50cde0148427066e052e0a5815711f607420a5d40d02950cde1ab8029000e0dc41d283dd193e003c19b87a910ae21ac4e743dd874a21742b183c119410e9665383c118250d5e21389f91d910b2e12782ca866f1c8c0e6800f059a05cc3d4431782ae1e74180c92318120f2458741d1910a107a0abc8511151052e0e184c280530e1c0a5831702ae00a43878427000e26ac5db8337113a074408c8d5104f612646be84fb0ace4b6a0e8c15700520cdc44e8bb71356052c18b870f084e001c87e81d10932354427d8300862f0e1c18b411991f2046218bc31702ae00a419b889d02961c3c213800713562edc6b8849909f604646a881830d0602d46be4119825e046218bc38702ae00a419b889d0e1e001c5db8d7121fa0c5c24c814a866f) (ReplayFast.packedGroup 6 0xcbc01a86a90d4620f41768221035e196438b817e835f009c1f49375035e4712110c5af094a36cc99c41af8df2123c1b3826906a504d667088790de606bc1aa8135041508764d881208403127400a80b9002a025c100421b85c60c9a100c015043622c449584e1040220f40264201804e0fa4100801d26e9086e00a83d10b25085679386a2802b126400a411d9ba63d0c6e7406d80da381a03cc07908c63ac47ea40a9878a2bda035c0a924f201ac8b6844722c902a63c282b122d211248b0406b88a611048bc4015802a01ac1178229023a1a3c0fd8d21066a1bcc37c86ff112202a2109cfbf041b4544225914684073f048a0845722a507eea0482be83df162441185bf00b64552092c04b0d8901ae03582310cba4dca035c015004e0fa4117806b003a1274118878703f60b1c9ba83530d46219479483291442266410a891480d700540928883004e0fa424e823106b20d4c37986fd066a007414a937503de1a8c03541ef900e194c91684091ea5049624e812482ff17b490b8f52825709dc16f8272824b08c41a986fd232e07bc1a98335002a0d640958125004e0fa40bf93751c460a54101878703f6388416386a30abe449c48a827d1331080e27080af233643e48a7903522460a8c46440b5816a2f5a0f7c015031a0d620bfc027003904964fc801480830f2c1e18b3a80531f940144015808212640138015018607ba05acdcd042a346a00ac015016a2a0424e80150406009c1f48231100222f490a88070d46007414a937500d70b1c9b09126802b01ac6908229179e084c00a806b841a05fc03587c306a901ae0bf820d0b4a0494035863b0a2d08068a78fbb08964512035c6ff00d505fe540820d0b4a009c1f485130402177c93a804f10fe08c440391df06a605fc13642138dfa1bfc2378136841b009c0f9420b8b16469c2c941cb9b46122413a415782ae002a0dcc3ff04b20dca0c5c70b1431055e351800904ce09941b1414989aa3422036cdf90b66378a02dce0f1c0a16cc6f6404d8f3e4b240268358804f009c9048a80804f4b8c03681e5004e01b40a486f9035e0d5409a805b1d5e0d4c133830080b7164c02d414980da052411b868f1c4a0d620a4c49d0291052e26b8cbc8293052c0368121006e009c0dc83d103ba05240ab82310511055e036814b03c21f220a4c0350e3a149a036c18b00d904ee15b895a80db4b8c1188149004e055c3cb83530de61bfc1ac806d056e04ec4ad4157861a05240f68156809f1d1c3a2800b27b6013a0c5c6f924ed05a63d0822b165904ee0b4805906a2088409d861f0c5a09d20b4c2770c4e09b20a4d2e3093a05a40a4417f866a095a0b4c31f061a055e3cb80cc82930524118806c829305245408231004e1c741a9827704da1bfc31391e9056e15120a4ca8113f249dc19a835104da05240b28256829349dc1a8865304ed016e3d2892b07e9014e029805b08ca116422f8fc682771dfc09d80388253132425f8fd08233227c463906c80a7016c029845b08a63f82029cfcd08c245b2020c7af00a5009e08c802700820d640ee87ae82334824013c49d004e01040f2858913f21642013c49d0232010401381290b5e0794210809d024104a60138041116204a408c81e5047605a2094c04103ba079407680270bea17e41ac83f51c49009e971812900823aac0a582310c0205242f585e9004d04a602081e50232194c1b2405b80b604a422a84571fc904a67ee845d231d046602081dd02321a1c32d83d10e561d3c37691f28233025c020c04113f20464072822481f703ec56384d3153d04660208119046220b41a98359029611bc0948119046220b40a581ed02ae1f24136415784620d4c37e820b105a055c1ff82eb07dd055e1308600829731bc0e5413f8bce38cc3a285fc82530104118835306b20464416820b039611bc11883530dfa1bfc0208129026f145c3a48602825301044fc849d0b210466020823706a61be408c85a51a29046602082370d1e0d4c19a86f30df21bfc10589f90612046415f8165042504661a98359026e1bf4525940681f7134426b8aa081db0d04106404184620104029d20906b101060298231057a20b4020832104ee195c144405ba2de45a42318fc880a7010402d8053066209940c581eb07fe494c924879701da0bbc36a40ed81da1f6a029c05b00824dcc02d805306a249da029c3550de61cac0f5858900a5038e160817e80db0d4c19a828880b719740204053a4a6086a020c04100b601041188330808301040298119155601b407d88b9093a163c0718f5f02ae2adc56a821d235104660f580530082046424e8231105a0d4c105835904ee09cc19a810d06260c3412b824f16b637946e68d33255604a2029c0410c8608c441683530df2052c5558053050a12742008bc7027d0a1611883590296200401188bd0b16230475481790d1a089e27080b6829707ac118882d0f2e08bc4328359021a082c32180410232089c14281fb066e22e40a5433786a61bcc37c86ff062602a634780a8844f12742c4413f81f604fc71040e3800e038a0abc1570f6d04fe45c8d27027d087656986831499052e5e38d27043a37946e684ed0295087695388728437484c0c9404f89723bc2020c04f0082016e3d7833680830104027805b049e086c11888bc84371c8c159858f087639420b4c42d09c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc387832f000e1c8c04980cb1dc2005e6148b7710e61c9c00b80f710e21d4c4db43978a4a467c921856d13790d9e17192430ada29821b2c03d06bb0794197417386ba0eec1e38ba10fe62e940b98b9886bb322c00b80f702e62022004c31300110d66172803c866f16b401d813313a90cd66d58dd31c3e199c7014331909e316a07bcb6b077a3082065c8750195005e00b8b7281e303c45bc8685189d03d61e483c715c103c6340868316d500f600e803d0d1e4034168800f0626049201ec01d012600f2065cc8b18b631ec60c8735019500f6078803d01ea159c88440f581e200f400a92e4814f045c05340f1978e005400380f1178e005400380f501ee0b3e1e483c715f103de765872705de2c2a07ad2b7007a001c43985f10e1e03d440380f719a100f600e8093007a0cc41678337002a0e0c19a43378ada33b219ac56d18f50b3e00a8331007a00743fa843d178e0cd465d87030b2e0e0c3588cf916362e4467182cf012a11d42298496866b32ec38190b3160e2de43f780630c450cc601e8bc7003a00541ac8337002a00f400e8bc706b20cc419a435986ba0d64629838319810d760f5835b8ae60d6c1e483c714650d6e52083cb14690d6695b835b0ab6134c38183830b2e1ac466d8b1f06b22e521add2b70e06165c358855b09a631a45be8b0b06b3188c20d8280866f0cdc2b69270866f15b462443318ada0cc457783c716050cc61e58330866b005419a8735002a1c0c2cb86b10e660cdc23a895f06b2201c20d849486b30d641c1856d19d10d662b68c76866f0cdc1c1856d19b90cde2b68c6a866b322c1c1856d19d500f65e38015000e00f4078c43d1976496c439403d807a2f1c00a800701e20cd42e28726866b0cdc4348bc7066a0aaa078c015000e1c0c078932b0e4e201c36f870f0602106c58f87e1172903c6381886906b20d6c078859a86b72be41e38b0a86b321a41ac82ef90d61c0c17743598e06166c1aac19707063b1a198c3c916e500f60038015007a496c65d843d178e21ca167d0db08ea338c0f58ac0807b2f1c00e8015000e0cc42f390c5100e1d1420d842b06b200f2155c7030b361cd46d3403da0ba21bc3af869710d21d9c435905b07e20d5401e8335168500f6381801b09a6126c35f846b055600f416782ef0f290d6674b871d01fa07ac09c4355a56e2202198c01d178e0fc400a8007265621bc3af86eb10d2210c2f892b710e60d5419887d906b20d6c1e38aeb15e20504579435b99164b74582435987960f2464592dd16e90d5619a8337a13a2c0219ac3cb07922daa198c72710de1d7c34b88690ece006c269846b0d7e126c01e82cf05561e541e48c8b0f5a2dd2184c6a50ece1c0c2cd86e50a022f645a4891d1b190c069638c7e85ff1c8c97a900a85df1cf417f83c916f90b8e2b690c0824f4a1c1c6812685bf128421883ce8583129c2cd42bd9aae374c5ec8dd71b190ac65e68d491b42132c6d342a3922e21ca147c28f0e4a2cba147c3bd077e2be2144cd8b012a2f5a0d8cbb50cfe35c2057c0af003e06c2142c5791505097612e8d890d0a2f5212ec6830d022efa034c69500d1093e04a8d92847703bc2714225844a2f2c3408c0080d301a44db42398e9a198a11bc58124a104d63418134846348e430a422fa436141a00ad2e3002908ae26b84d3167d08a62188238844b1a143418da8844315b44f040a9864602a210ec0430015085641983b08407096412e86d084031c0c43e887310261c2c6fc8ad11b9226145ac41c58f5a11b4832417f9492198c52240a98f321b32020c04117760104054413587860712090c6ad0da502e632e8a98816b1614670404d8f3e0994026409b8a9620bc076404d89be1b5a00ac231002a026c2d493870932005404d80b50242077c0618027065e04d4026849d008a1a8c1f49375058e02e445f40b5893a02d209dc6c10d7102e685881711f8102d601b81350d460054013832f01360b1c1e8823101720d641a986ff06521bcc0bf83e9065e4dd456e8f29016a04ec2b4858f22b105fe11883590d1e0724449413b865e4dd41f48f29016a2b742b49159027648242ef8409040504d624c92770ca63c9c00a802702fe0484064832f0d5204d20bfc6530dfa05fc204828e82ff194c32892b91e49026e24c809a826b0094044808707d228849ba850c8137005401381350242026c19785af274a127451089fb138228145c589d6826b00540bf8135012d07be8ae914908a23f020bfc17f082a10240f7828e835f183c306910682ff07bc01383e9002a0cbc0bf820107a2127405c9375058e06ba100c65124ed07be0bf80150ca61274013832f07d24dd416383d1017206be2c9892b22b105fe01383e9002a05fc0d7800b040216bc04d812108121ef44018027065e0fa435184351e4e4dd40f74201802a05fc0d7802707d20804090802f010e01144e2809b0e921db4197821d1e4e28844fd89c1122a26642e4897a8137026c9504201802a05fc01b89c50402025c67088790cc21bcc38b83550f321ab40c7884a8403085400a817f08121ef401383e9065e1a8c9ba843503dd06be0448411024105fe01383e902fe002c00a8829040105fe100801502fe06bc40186ed10f106be00a80b9002a009c100808902420cbc20587bd26ea05fc34483e90b2624ac79191c482ff005401380890242) (q (ReplayFast.packedGroup 6 0x348a155ce95137d0a8e87e86b3176d03962bc80e4852716943f182e6826730fc61893251875041e55c8a471bae2a7204dc015007a041c0c9809b005a001c0938132826f357464541339e7621cc09b9166820f0eac099409b826600f400b8015000e0eac04d829302aa041c0e84293802a00f409983ab000e159c04d41938c7e0e340c988f11af9064e340867b1a85026e79d809b032504de14792f3026d026e381863f09260e344e78869013635f4a058d44851f1c0c13588690e4e1b7c982426b8d4a0b02083c68f01ee00ec2ff8def0c56041c091804b1125098e15a8c42826704cc01e822b802a12d2016c70d0e1620dc01642279d8e0e3485c4173900a35ea099c03d002a4364003817303a204cc5e382270dbe1c2c9348dc90c2e381a113cbc70e4e04dc4398869061232ea099c17302650746391933c82e700f400a90d9000e05cc5e392b703262f1c38185970ebe159c15e4193a56e1c8c439870b100a4cd20b9c03d002a005c0b98127002a005c01e81730616436400392b7054505ce07b919680ab01546bd41378e4e21a443982ab083a459a099c03d0d0e1974257828e824705742be8192820f4e742be82632475037e37d813327a5026e33d86811b4d017e2f281d0807b017c189803d0a96017c06f872303ca005c0e18293259616b40ee88b30682026c52f842b0846048c19f851b026e172c65787452675037e02f8313007a037c083856d0ae62b2a09bc42b0846015a083c03d01be041c02f854b002e0c840b9821501cb13cc25d815d0872094c211813681bf041c02f82f3007a152c00b8015000e1c0c2d281eb06b60c840b98bc701be4adc19793f70eb9017e083805f0b5a00f42a580170e4607740f288b30682026c52f842b0846048c02b874527164e540f092c880bf005c1de8107007a152c00b8015044e017c1a084f30e42048406f83ff0ef63134072836d04d9017e00a803d044e0d6c083854b002e1c0c1158d2704d64a241978685012604843ae859b10aa134c2b9855b112a017c55a426b82420b9a115c5a521aa11cc7888519135d089e083803d002e07ac1d982158ada0d9a083c03d0e464cb401e81eb111900f601e8313020d05ee64783bb1a6d041e3918107012e00f400b81730e46041c04b8bc7007a0bcc00a80070e0607940e186731a4e089a083c10706fa005c01e81738fa20c343544107807a0c4c0b98bc702f6041c00b8015000e0e8439d833907be4a3c10086ef12e5080619c83df1c02122410a4199a4b20d920bdc015002e00f408381eb05e6001c0b98bc702f609c4693820110e6264438585b11c0e066470c417b85e62f1c1ef928f0e121c9c434886f0ebe05ec155887327ce32ea0bdc86f0ebe2f1c21e82ef04561afa083c03d0626005400381071a4e05ec0f58015020e09c401e82f3000e1c0c6938173178e089e43985970e1649a43af8e070c9a38620bdc173178e0e920b9c3210079041e01e801706720f7c7d48e011b4612240198037211a37bc0bd826b06e64a3c3908ed906f6041c0f58226807b005c01e81218ca645ca01ec03d024205cc34782bf07460b1476e826d03ba0d1a0b9c7230242025c0f281c31a4e2f1c00a80070e0607740b94121802e04841dec68f058a012c15f90931dba09b2090c01721260ef400a800702422f1c1d0cd27074904861d083bd0d0e04821d0c3bd007a005c00a800705ce0c2c0498bc70742349c1388872877b024c00b803d03d60ecc5e38017002a001c8498200876713cc2bc872102ba313206fc4f314be146406f412182ca1e9c09042e79d2e12ac279857501bf036c4058138807b005c06f803d0d1e0afc16281dd068e070413690d51db900f639180df012e2f1c01e81c3002a001c38181dd1a4e05ce1b2886910de1d7c2cd81c302e61faa0bdc021006637bc0bd40df807a005c39180df0b120b9c34782bf058a012c1d984e1082600ec1f380b68767423479683b187be4e0a173c0df007a005c00a800705ce2f1c1d082019a4e0c2c100871b10e50e8619c83df1c02122410a81f904d9037e01e801701be0e8434782bf058a3b74025826c8743001c00a8017007a037c17383a0874b1c0c10083650e3638aa147c27715320144302425584aa21ca100c28f04010e866938bc70e0609c4439870b24d2381c97d8e18872f47549ef42e78d0e19744a3937084030b9c43940df86720f7c887868f058a283406f81f0807b079400b8015007a19e434781eb212609c46938007040109c61678270807b00f400b86030dfa1bbc2f59093072e0afc1bacedd27060dd21cbc017007a424c0f581ff2716180c2f582950dea005409e874b0bb6177480f88e502320e8207bc15d0afa094a01ec1e5007a1a3c07b403d807a17d40f581ed139a09da01ec093002e2f1c00a9227000e00f40f58d270ce608021b3c55b1bbd0d964e7881e86b315cc499432f8ae624f207bc413058900f64fa93dd21a9005e01e832f002e1a3c01e800f062607743d140cb862607744964017807a00543918365002e03dc04b83970386192c4338c6d0e06032a07bc365002e1c8c952870306ca00f40e18015002e192c4338c6d06b2032e2da87531a020c044db8cc0802f00f41b28015000e1c8c1c483830196025c1b381c307061c3c381872710d2005c0e18c2916ee1fac2cd40cb802a0d9401e81c30706) (ReplayFast.packedGroup 6 0x76404b8e2283b3388c7028add16c6478c049810f1a720864759832505350686024801a8237086c1fa81a118fe1abc08d838f08061abc1f8821517e20f1c0088acb048e0b8c2b38d191b7a0d2c39981d912d90b8e7038d290e164fba10ac3b31595046e35783f1042a318463b82e324ba21bc375811a842b1abc10a840397da1a0c5f5421597e20f1c10a43f98616359c43942158d5e0fc40088d670616085443943f584360f8e7ae8e0e860b194c01d825104661922120c6530bce130499441418c8e050210dc305043609043418283977a0e345be42418ada004426b86af04821c7c32985e70fa200ec12893ad0d26123c111823308fa1aec01c8857086a21ac12a4241802215b445381730e160bba10dc3050d5e090432987d104a220f49e7821b06e612f414142419eba4bac12087071921090670d86471b0e301417b82411c410c1635783f11eba0c1464883e319090fc632985e70c390c16357830507e219dc1c783f50ce60f1c12386a687eb15b438384d707c62b441238d2f0e7238fa1f1c56d09ae0f8c92e43f18d5e3d749558f5d21a21c1c6028e1b078e191c26b86af058e1682182c4d7060a00442b6830b07df1c9c1f1c8710ea61742182cf5d1c36191c6f681411c4100ae0158699060a4f921eec3e70f6a17f206cc8e50d0603621edcf1325290f665eb811715ed0ee61dc83bb18810f5e78981e5252a2c221eacaf7021e293a1e8d19d0e42080219ec33d17ed0c562c592508587036c16140ed86424e44542405b8b7e016c27081cd01da16448c642e7802a0b9c74b84ab062a04e2173c1e505cd0f16986816306e50f0e30c8d0e877f319c55d838b1ac10ef65678d790716320a1d6cd7f19150e965278b7b07162eea18ac33d01f20c521c8c57d02ba10e405d93de86670754199437b968e31721b6c763185a0f24596436799220f046c34141828223fa1adc4ed241a142a1a5c6751a390cee3d681418cd605020e6d19b039a382a19bd13f1c3504c609883fb1a6e09f470f43318aae282a18ac251236104ce19d813285cb0e3462942d38e42019c62684f900710b3e49b89a2858b12c43eb42c1844e166a0cac2510afa4cc49ce8625032909ae461838f12a109568528f3c843b3f6c64540bb87d602ea090c38d1672357c42d8d52813302640904207841200e20e3c4b103923bea0e0c3c91631064e8a3861b2215055619584fc8267092c63e4121a11230e2060c24d018104761678b0b07962df2014c1170051019e01a820680430084033402b89ea00aa083c5e70901019e017806681cf2d848658d368137038478e8629015901c62b38b888037006c007805480af159c20e828e80ab005c01e801b00770df4329812104a21f4413980e70435006e01e8017002a1c8c04d803b00aa025c03888d108f208ac3a883370e16022c34a80570035022e645838d023901c604d803b00aa00f40ef83ad0779015604d803d002a001c391805511a208ac38580970ea201c41ad8727003621bc34a86eb0ebe041c08e4071813600ec01e8723002a015423c808b01be005c04b82c104561c2c003862306da01c208eca95191501c6311927d06e201c204cc38d2159022e3918017013600ec02a803d002a11e404b80070116015e1b6805706b5022e20d822b0e161c8c468872710de1a5c375875f0132041c1b3808b0265041e1c683910a66041c08dc14119150266115870b0e4611e4160805706e20bba045d3252031015601d809b248600f400a805503be0c22038c37b10e500ee01d803d002a0b94045803b80e200f400a80070e461c0c01d815511a208ac46c870b03261c9c43486a5083a09ac284834b191614dc34a801a807701c404d801700aa00ec37d86fd0bd61a3c37a8d150132224c10e83a5038e4aa204cc03b0dfa1bec3478fa9062a0b1405080990b95015604d803d002a001c38182a302360efc1b881c306f621cc385859b10aa0152038c03d002a01c417280710117026c01e801503be0742038c1c10836026c01e8015000e1c8c045815511a208ac038870b0e4e21a443786a50ebe14240c9828f0696322c31a853681171c8c01e83bf0136070404b801503261a3c20d8007044e09541e18869023a1d9c35282f307f20cc416282d30116241a1e1c727139e49a46fc8e151c0e2e2c6e4411d90d221bc352875f06621af435f811d1df213621dfc1df0135070600a803d0546106c04d800703820dc40e181d106f621cc385828f1ed23162172c56702a9070639181df2021046e172809a8133046c0e08098877b1a3c1eb938b2206002a198c331071a1ca202bc423085613cc2ba84831016015a10ec02f0106224a02bc423043a015a1d2c68f007617ac2e580a111250e863418681175904ce0998c34845720e4420409b807a026c115436d802a15cc2b68a9114c10d6e2ad857311120e3452e42c18e46234407886812031026e04d803d002e0054160835b03260db21bdcc29071a13ea1b6c015000e0394016830906190d9e09b8d5f1ab618d469e435b807a005400b809b05260d6c5d8838d0ab631a21adc03d0582005c00a819301360a4c1a0c02d000e0c3679d82ef844e21ca160c015007a026c00b80e505de0c2400382271e760b02184d1a1071a0b8a177c09b0b4a1a1c32e8a72858300b443983ab054714ec15142bf8e1a1c2c4f242b5a6f2))) (q (ReplayFast.packedGroup 6 0x15c1728262813716942c1840d0366108c28b4093809a011c01d8011017a0904016805d024e095443486a50506024c3418121191d024e86c82ee80bb160c015404d817a07ac023c03b096a02f401d80470642017400d865d0d0e131402684df0ba9017605e80470642136c2624047817a079402e87210fe209c4693803b017a0b9c023801b043200441f8888d0e060d9443487c70d4a166c12e80f101b23d9a02ec03b008e006c0dc8d2704e2017400d821900221c8c1f882b306161c9c439886904ba03c406c87c70d4a3d9a02ec03b008e006c0dc82711a4e088c11980110e0606cc1f8830b178e21cc9448887065e0d642db810d012a1d540de4047817a079402384ff007602f42d3868d13ea09c4693801107e2223427f870306ca21a4352859b01b2240a023c0bd03ca00ec05e805d008e2ab41c78c5a80bb02f42d3868d13ea09c4693803b00221c0c02e82e707e22f4c2cd8869111a0d9202ec0bd0b4e1a344fa8d270076004439183f10616011c15982710e061c9c43486a50b360364341817f071e2db2023c68d0b4e1094161901524ea011a01dc05d0126026c329815f0075026e04d865d0d0e49b404980bd1eba017404b82930ffe02a42be80c181ee019c039409b817a3d7402e809321a24bac04d81330afa03dc02f80671e7203741128d870b361f9c6028f5d03d2388c06680c107f501ce02f815d0afa1da4091807300721e04204860304d217f206ec13300be15f434680af2476077c3b440af8d1a01cc01c84c1084209a4301408d8aea0232049c0af053602bc04980bd1eba017413d8c911bda197434392eb1baa2ff48688f0f1e72153c1a440af815e1c7c12886530fa2179c247847d04a24f3c3548373048a06140b140af812601747ae8e231eba386c0578f5d1e72361c32390d1058e04d2057cf5d180902a646883a50c2204f431081c4813701740ec409380ba02f42d2823701260a6c32e8687277a0ae493683dd206e10341df83a5077a234421880970c22026c04a8e6d10fd024e05e82371922017405e823725d6024c38f82510ca600ec2f3869b02a24b5410c8233027e11fc6918e35065204342c183c3069e0e941d687c504fa1fe41d383cd0789024e02e80bd046e4bac04985830056077c0ff82250e0e361c7118b631c36301419b8dad0c8e0bdc04a93f7087639aa049c0bd046e0174808405f8b4a190202ec0bd02f6017c02e865d0d0e024c0f580a90f3e175202fc1e509ce0f5c1f8829303d63ce4310813d04020f448688b63044a037400080af058e1a8c02f81f920bd037614480dd09de093c5f340dd844a08e404a80dd154508e652780dd8ad20372100c1e507e20a4c0f5813d09ce18842d3868d058e1a8c749874a80bf0b1c9558dfd1bee2f9c02f8d2483f3066c5438d1b0b6a15a411c417b817a05ec190865d098a137c066824d03d632aa0e2c0950002038675680e1220209da0dcd0d507be4f1c0dc417b817a07ac05e8f5d07e205ec2c782b303ca04f40d8c621033b0b1c351908482f702f40f28f5d192202f40bd81ff07e23d747118c051bda2b7470d8b631b5a10c42ae810f09a6025400080db02f240f42ef903a82f73d741f8868d084a080416192d302f20b1c35182951bda386c9b084312259046e0e1811c81db1c9c437875f0389039e9558707058e0346710936105c6386a05ec0bd01a2039c04c801101da0c141d981d11c0e2f7c38582ef033a06c2076c0e71eba046c06880bd0a8e1a1c32e8bdf00220c2414d83dd280203b42c4917d07f210c436181b081db039c06883090022095443480bd0236151c32e8bdf01321c0c10d8bc30581039e07380ed053607e2073c0bd0236383205ec0bd01a215b40088f5d01ce05ec04b805d02e60a0c385830d0cfe08720c1c6870cba49b485084c1007105ee07380d102361de2073c0bd01ce03b6049865d01da057e119815e81cf02f4068801102360fc407381c302f6323c70c8d37071e1c2c39c8adb0766374c33b818281cf0fc405e80d10ada0044381811b191e38641c789cf15b621a4123867701cd02f605e80d10ada00447ae829b0cba1a1c04b830b07ba07e486c83330b123d7c8be8873069610c40b9434b826e19fc5b7433381a23d7405e865d064a025c14d81f921b200442b6830b0e4e21a438182a305810c9610d8591005507e632e832121d61ab43cc9377049a4ff40fc8caa8437086c2f580aa817b046c06880110ada499405e8f4480bb49ac327837d00ba057e12884ad067e360431c40ed8cba1a1c04990eb02be1304076415f84661c8431c833f02be4ddc1bb40d181a20f8a14dc71f24d6193c14d42e38bca1b6214dc2510d3508567ae8e2281a33d740688c9082b3194c82640d182363d7406892eb03b208542a585610aaa0a6c04b865d02b2208c0ae830504a6019c8cb8ec50c7213e41cb41598d0e197493693bd206e00e426681590a71085686887071c46025c32e868724da30147028b63211e36b410d8dd509de085441d407980f245fa10dc4c1099a1e4a0eccf5d2021034608d8f5d03b203442b085550536478c049865d0d0e0ccc04b92bb0436208a14dcdd1076637a2068c1d903ba3d7408d81d91c4638145b191e3012619743438d3904324aec10d80d11ba9086e1198223206e13340d986690c7107667ae811b03b1085633f8e2083b3) (q (ReplayFast.packedGroup 6 0x16c4b8802c807b00c40bc80250112021c5108a13045227aa016c01100620564026803b00b600f400890df146200940448083024e00b416784690e4e21a443786a50d2e24ec3eb85a70d1a1f5425b84cf083646644a0838d135100f600890df11f2077c008803d004a28c401682cf0ab60c3202dc04d00b600440a180970121016e026803b002200c40ac805f00223d7401280c30112020c274805b059e11a4038841b083a0b1202fc0110062056400888f90b3e017a02dc05b1425017e008803d004a286402d8309005a4e94186405b944227ac51481411409013601d81eb009a094438f8011004a194c3e88ea3085e016c0ae9331236a4f3c1d9832124d6131420d84cf189a152c50093e313b9016e02682510e3e194c75188ef002101360f58f5d002201340ae808705a2021486a80c907661ab487588b7146239e44ce8031087200942e08541031621ca026c0111eba021486a80c90d5a43ac04382d11cf222dc4ce8025009a0afc43983310441013645b80e7129500ee00a803a807b3a54155867d143d00ee0088f5d04d628c2008c01500b6004401d81df007a0044273803b03ca404201dc03d002200ec007868f009a15f409980c0809b013401e801109ce4042026c03d002200ec02f8092802300ec01e804d002208b4007801b011602941da80730266019a045c03b007a0134116801b00be1de4026803b007a08b400d805f001e004403980e503a205cc38580f080e702643a8822b011615b411a925c80bf08b43478313076a028c06c87d300e609b409985cb015d013601d803d045a003c02f924d01ca4e14099822d009a0294033c5af034a3452026c22d009a027c0fa405f807600f40268067001e3d74364805f11a2073432386c9075a179434a867108ea35b2033c03b007a0134007822d013e3d74050859303e6019c07580c506220c1c13082bb263e0dca050ca4b0dea2382026c2d1017a0134189822d05a241841da868f001e13840e687d3068e0fcc125824d01ba028407b859300ce0b4c2e5836b07a503de1d1829681bb1a3c11687d301b3093412582d10e421fc414b404d85a2013405ec13303aa091c14b404d876a028c116831301d60b44830868f001e1f4c125824d009a24ac31088010b260672026c3b5014608b418980eb0e422ecc0268138817718bc05d40738e420cf201ec03d00b700ec0a18097075500f601e803b045a01cc00d804900b607ac093800f005a004405e81370fd21e3433d86b704f2031418640bd807608b4007803d00b607ac039801b0092049c0168779045a006c2d38049002207ac347800f0e4e21a43528e0902e63a6c20d80ed043901ce01e805b21be01cc711406184f20182039c03d00b6437c6f6803d00b6437c05e9133007a016c05e80d9007607ac86f868f001e08b430185e31c4219ec03940d9807a016c86f80d90cf6388206cc03d00b6437c0f580bd083637548688367127102f601e803b00b607ac86f868f001e08b42c1805d124a0ad4215842301360cfc9dd828d04f202f470d8c911c420b1c38382e2817b0ee482c8c2c80e73ce46ea8c911e1e43441b3835a80b73d7401d800f007a02f4411805b00e637a46da8de118ca00443f489cf03ba21a45a586a5269e106c06c407380e6004402d8f5d017a208c01d800f1bbe0c2c6f18de7046a1c9a039c05b1eba37b202dcf5d017a1624411803b001e08b402d801b09c207340398da91ba2382c70b929108621ed48ba4073845a006c039405b81ba016c05e803b007a03dc20d80d90ef103de00880711ba5037610a805b807600f405e8f5d10460374008870d0e4e21a4352868f001e08b402d84ed0a02106c30180d90dea0514078c30d0cf6087206ecf5d007601ce00780731c350366347822d0c061bbc37e92d305a207743f88374817b3d7401d822d007a012400d8ded007600f47ae822d0092006c711803b045a00f4024801b1eba003c70d8f5d007a00ec1168049003601ce70781411c41016e6e28dc90282373a01ec03d007608b40078f5d00e6006c06c85a900b602f206cc03b045a01cc00d803d1eba003c04980bd80be0efc3ad88d10c8e134c19d83ac81271a3c18982d110c607b410f83b080e700f47ae803b0b4e016c808405f84560ef202dc68f045a0b443e9933f0e9501562d9859c809b0b440808296807b00ec01e8f5d045a006c02d403d9eba00ec01e80a5076a404201ec03d03e5011e26b88710ea606aa01ec04700760c4c11682d1007a418402d4047808e0c542a9803b0b1a003c026813d101a16fc31b9080809b154c09e858d0361011e01d8313045a0b4401590610b2100ee0238055017a15f4026803b0e46065402f8067012e04cc07b868700e5017e05e804703be024c05e804700aa05742be803b003604140998781243207fc02690d900be07a40ca80110e06089c0ab806701ee18e478a83d300e610240918339263a19e42fb80cd09ca099412d82950b62166c43b86a305e21f9c42a881b079a0a0c19a869f02620ac43ef83f6812702f402a8047009a06542be806701ee037202ac0bd01260134023803b0e461974343829b012e49b413d80550466026c15180a9824e0d02049c0bd008e077c02680470076004405e8093003608cc111809b024e0954434886f0d4a1d7c05480f1071a0e8409040a9a1b21c0c2cd82bd0fca) (ReplayFast.packedGroup 6 0x3e1c231907a80b71a3400f8017001602e406e90eb0642428436b84dd259232ac3ba863305b204f402d80e5041641d47c384512105013e005808d0b5e1a34027900b1835023600f868d0b5e013c005838f1a0501de00f800b01b20e2c00a8c1c806f02ac21288f901bd007e0058a7e802f005c01b8a3f002e01dc552801f0b4e1cac37682fa80ef01dc046806700bf002c02f408d815e01de00b8a5100ee007e00f801715b901de01b848b01c2005404a827f027a18dc000401f8e46019c013872300163c1c00bc0d500ee1cbc0058017003e209c4a5401f80ee1cbc03381ed011a4b2400f804300ee1cbc06a801700ce07b43c58e97006e0d1c07380dd001603c404a83b50d39023600b80770e5e019c06a81ed006e21ec0568401011a188409e839c815b002c34e80dd015a03c404a80e701d63a5c0ba817d0f663db2078c00b24e63142075c00b01ce3a5c2ba87b31ef205c480940e78c421ba200bc0770e5e019c06a81ed006e0374005838f071224842b9801710f62d9407380ad1816025400380d500ee00dc7bd904f02ee15d437440e78802001c1b14017a5921e7c00f8043002d035603b872f004e019a03bc0d5004e01dc07380eb07023242075c0e700ee002c68140e781ce0e3c005900a81cf009c06a40dd81ba0e041c48015161103760058b1d071e005457d407781aa00dc005827f246e1cac01386ef027a037403b8b17162a2c4c57d8431022610ec83b864716360c843ba89c305f2131203bc0dd0016336c005923701ba33dc00580d5246e009c01b827f027a0374072873100ee10c421d90770c8e340203bc0e3006e009c09e800b06421dd43058347087601dc5c18b87170a2e3420e8431086e41aa072c111021e303203bc3210c16000404a8cb3197210c483b9069053e419c87586a100ed03761c080d5004e31a413f80d5004e0e0462f838101aa009c91b80dd0862321206ec4ed029a00dc06a80270e62152c3958709070214b440e86a50c2a2c2a06ac03700ce1cc413f872b0e2e152c384801501aa002c06c838b183903660058cb081ab0e041c28aff186630d461d84ed0c2a053421882e880f301e40058c1d01a70e14621407980160e041c58cb0806f079403380370bbe1cc2032c01514d100de01b81e50016470c1f682e105d632aa01bc72b0de61cc413f80370016079403280d3075e101439681e305ba32aa032c1e501b21cac398827f006e1cbc21d800b02ce019448d804c80cb079406c872b0e6209fc01b872f0876002c03280bf027612841e7843105963af47c140658e5e09fc398854b0e5600dc21d80d903c6398c0f281b50e1204340e481bf108e002c03c804d00ca0f3a026c213009a450c2288fb880cb068c20d8065001612842f984ed0862141440787150a5a05c40a38f991ee604a47e88f9d0c8e01ec06a927f034e3ecc16a8fae81b31cc421b872b0dde03163d786008143028453d40c18016110a05ec00b059902ee19084c48173196c059c72b0e621bbc38c80ab0b1502be39586ef0c1102a677f82ed040502962c985ad0f11020e09e813901fe145a027d0090e55010e2608639062100de38b871d0b1d00d62a78ec28047002c164400980121002009c00b002a0b22004c0110dee1bb437a86f9001e0eac11686a301064f6c0048042802300440ed822d018a0b540754011814a16bc3478011002a013c01b803500461084009883f23ba177c20b873b146e4ce2027c011014a1a3c02791dd01664e02027c0a50d1e235c008868f109100460548011014a0dbc0a290f51ec6013a054c5af012e3b4432d86f527d5028e9d0874a8107180c3a2870080a30054028406f8016408a028c5e100a2002c0d4801c80a3338402885e10b521ee48978083161231cc6288c5d09de1074037890b045a2dea037d12f18a21ee462e841d0bc231cc27787370b522c2479c862103d63d6c645867d08ea01bc2da81b72199020e2f087b9014644bc041841d1b59020e02885e10b521ee489780af015236e45a78117010620642848507045e15a42758ac3232a07ac67240af9eb60dec04983c903d6053c51e813d0c4217e417e40a98f7201442f085a9225e02a431081eb121e028c08b837f00162c72054c5a9010620649d980a3801606a4811408384321d543ab834f00160cac116808280a317843a487b9225e197415280b9218a47540288772814329941bf8a9680ab13c402a409f8f761ad204cc3d916f5024e1ed8f131611024600782d1076a0c4c11680cb0249022e670866103221dd2042c66101c5020e58e8b93240a32fa02dc05b0ad6333c2b28cee80e7120c8e6841880e304640b7820480cf0054808405f862624b202dc56b14f9013623184491f6900f606384e280772b442188abc80633e54137402d884a4f52008c313045a03aa005c01101120324016873b00160fac0138011019200b439d8089001601341f5402d802a00ec026802d007a00440ca80c900623ea41c8403d80220574064803d04a246ec9d7403d80be0044926815d007a0044043843306e2197401280310872019c0e8846903ee015c14787d70836503c37d805a80cf28c4008405f8022032445d8011006210e40ae8fa90176016e2e08aec807b00c421c84ba805b00b414d804d0076016c016805f0022437c04384330752226c32e80c90d5a025c054803c80bf)))) (q (q (ReplayFast.packedGroup 6 0x4edc30240038cb6016c132868724da0c3c0a1865504ae0c840518019005a0fa416f8002805b016c05183230642006401681f4800710bc026800303de03fc0368fbd08a2456a02dc65b00321a1c36b805b01d24dc439586ed0dde0de44e1405b8d0e196c793827500b609da082c5770e9d00c60eb803082070fb42cc410198fe2dd46408683000e3b1c373800b109a08f207fc1af032501c6211807081cb046c3394031806238e2069c02b003219740198590817f045c08a834e816b493405f40858b0a0b5a040c58105ad01f603e8081010a381432f924d016a37cc6ec8e031be23c9c6fc81411bfd02d68d58dd9002a31d405a814310f236ec67386ef0656465c10c84fd16a207746cd40c5845a0682042c01518ea002c9674081802a007c562407d80fa2b142b9856f0aba38146f884e71bb101f62a5807d05ae381203ec54b1402159c2b6855b1b7637c46ec80c50956088c04d4065801a019456e407b802e17e416d405198a22c2404a8b7a808727d46174031801601440218031071a005448f405180620e1c021c043001625fc1c180308087253c01380430062002c1c18958806300c400a894e80630144018837f136901e600a801e80a3002c4bf4043802a249a01ac01f14d100c601a81e5006a28bc0138043129e021401882d70af6161c2a5807923720144040407980fa01ec462888f00f22412042d2bd12210146028888b211622b2028c07d00f6044c4c1805111ba20643aa847a810301f403d88d3114226e403cc23108f5010e01a8a2f05ae161c2c08027008500c616b80270b02161c0188043803e2292018c2d70a96161c2bd8027008600c40f2888a80870f2c021879b102601e408b850309da007c455407994d2185449a404380fa01ec23d91ff037500d65048a2f004e0b5c2a5807d006a010c03c801f114a15dc45584f10b66128c412876f0a52034a03cc94f010201f4430882b0eb2209440982d70a9620844c18665022e0abc44c888b06de01e2021c035003e22b201ac9ff05ae1614156924d02d6152c03e808100f6021441587550eb200d415780e501fe272c410847b00861b6c46d40ff85ae16144ed85b309e2493416b8585010a20943b7854b00fa0204410841b1dc614a450b4035810a20943b78935006a24ba072c085104a1dbc4c5898d006b16cc01a80d39e4e285a042c07d010221848d289ca8087010c9268079883a2282021c41d137100c6013801e805b1a1c925401f803e0e041c4804301a61954330800b00f21dd404288790e3200b42e3816b0876059c64580e518d205346428b7d185e10c413e909f091200c2072c08503864fa2069c01f0702034c016801f07020e240218f27173a1c6407280ff1915039600f838101c903fe642814118d100b60b5802d003e0e041c4865f0085007e07f816b003d03fe0b5865f0019032e921849f00ce002c06540f780720c6c9f940f18c7a323a075c92500224aaa073c3d516f5031e06384e881cb009c64740e38952138206ec4f101b9020e06285a50e46038403380170bf2009c041877681c3002c1ae40df90e6002c82d40dd8ab214aa06cc37f0019020e02c808281ab2a1c0058a6b00cb0e0c03240838106147a062c699003502fe0138a6880bb23e402e40b980160bfa059c00b180500ae47c802a806723e410d402180660082058c685050102be1798681029102b611680110035022e32a808a8153197407140a586260b441169060814708fc263409d80160622048c707078e1a0c2da408d802a02f2044c10f16a501de340810880e714c41f2801c80b720c40544051883a3a7200cc65d00321a1c02885df0ef9006634380510bbe1b5c2ed8089003221fa028c68700a217642e9877d0dae1b3c044801904850146343912f00a201cc34391dd00b6121400c86d080e317a4301406b801616e202dc68709b6177405140538522368c797404f845a003c005816c80870054648402d801a005c0168381159500b600b801518fd0036006800b002e33c200fc00b05fe340a006c077004e003439586ef003e02c4062401f801600b4006801f009e010c39880170e9e0e6c15492370016059c05f829d0876068a027c72b0dde1bb400b874f0e621a1c214400d805a01dc00b8369003e00b402d8077002e002c270856f00860034027805300d61ecc83d406b82ee02c47ee405380164e3c00b85910b260a7428780910856014c5f281f080a7002c00b80c7063e07840b0810327d20fcc1508852809f005c778804f068e014c0d185350b21013e0279169208a12448c2404f802e002c2c8853503461ecc05291f0801b005c270801f00b600341a380b1241201c490c806b0b22164c279851d00e21d247f48482801b005c270801f00b621ec05f810d001a0a74027400d802e138400f81a3243249d4006405b8016302c1c78cbe809f002c83d82b7241242fc0b8831c808713440a5402d80ee007c00b800b0982013c02d802d0b5604f40598593254a0374072808d21063d8c21c907b089241d2016c0170166005c03b804f00b60274021801f0ade1304346800b01ba02340568793015600b427b832501f21bbc11684390a9216c405781970b9a20d4435836518364aac3838594815f001c70d864719fd02b600f80dd002e002c09e80e50b263a3c3a5408d8d1a0b6475c813d01ca164c84187af1ec6) (q (ReplayFast.packedGroup 6 0xbcc16e83270c8607ac0e9810d00a216d46848743017e029c05880ac819b10ac005804501f2108c01c82490199036e00587b2816f0104005804501f210ac2e59196813b010400580450856108c07c87b3030200e410786f9003a1d2c2fa82728083007424f80190051007600e800b056d007628885150b5616b43a3874904a6180c2fe864301ca02749f88041016e005413385ab00fa127c2d284e1021a16b4028810902161cdc3518101017a0074825829f227502de00584f30e3a0a8407e820906a20d0a04ec51104a614543a48f60808316b43a485150a22094c30185a50b56039427085fd0e8e13cc02080270ca609a413380b707fe0f8404e848701b61e3a04ec1e7039d010624f800b0a22094c07285ab021616b49f8807d0e92145430185a509c2043439b804103e604bc028809d0b6a1d4c24685cf0b624c743ee40e58a2a270a06bc1e1031d02f608a80bd0085032e09480ba817b0404171406f98de0392035c5551375018600881c2803b029c06b85a0802303ac47d804f008600ac008807d108a0072008c3a30021015623a809680230794027801100c2181c08086a309c204340ee892b0b26464200ec0110e6a027405e806b001e11d408a895f0bca1a545c5866f00aa01bc00e80cb1ac503ae33c80eb009e492a06ac4750085017e02f809501a9043e0f2810f02660c0c00a86368267079400a8133026b00ac08b805c8267043c0394131802e00a2087c08102490306060810f017104a64b480a2824f020c2d9802c824b07ac0144007814a001a036c01f00d9034e00180d28143002c050412387fa30f2050c01f01410486005929a80a31c1c0288e70809b438c026411d8702046a030c00f0229001e003806080a7001c0294051800e0142073c00701cd046e0038adc81d7001c0754099800e026208ac0071c35044e003833681a3001c0684093800e024a088c00706d901060038040821b001c0e6410b800e0892084c00702d1041600386c6819f001c0674101800e0b1a06bc00701ad03fe003892481eb001c9b040f1800e4342076c00713810396003894a81c3001c47540df800e28a206cc007146103560038cbe818b001c5e540c1800e314205fc0071b5102ee0038d988173001c5a040ad800e2d7a055c00717ad029e0038c008147001c5f7409f800e245204dc0071c45025e0038dac8113001c69c4083800e383a03dc0071a0501ce0038dd480cb001c5d4405f800e2e4a02ec00716c5015e0038bdc809b001c5bd4047800e2c72021c0071c4100ce0038c04805b001c6f6402b800e3242014c065000f002c0034017802e0b5a00ec707078221da00cc579105d005e2c3865f002d00260ad853d040d001e00a872300120064003854b0ada4b2c015801b0139001e39180150012197401680070066007400dc6870032197420740078012001c00a8723012e006c6458015000e0024391809721ce006e00c804f003a02ec267801b070603d46688b95163e19fc014401b98fe3b2c1f74009800e00541aa801b00ae017c0048043008e017407888730e1e013202ec383009a19ec680404d90e61b842f88cd11ce6179c20d8356808f322c95383830e4e332c675804719f1010e00a805f000e006c02b8355003a233402685f1008601cc6454043803623342f8801d009a16ac21280150012017c346800700860e0c64780ed0201010e00d88cd0be20074026801500be001c02b8355062d002602f801b0d1a001c00a801f0b4e0024466842500ba17c453480c1070629e40768a768013006c2d3868d0012017c00a800700ae0d54070804319164a9c039c383171e4b6c67c404380e6010c60e407387062c7c68080a719a1017e00d854b0056022202bc05700be152c01592ca80bf0074072800f015a0b4413c807300be323c1e4885880e7322c1c181c080bf1adc4088cf680af1a342d3800913ea19ca026c0c500bd006e00e80150e46006c116804d00ae1cec03d81c3023a0054391801d0036013402b873b00f608b42708bc706aa001c055807280f71694051874a80af013400d8223045a08cc10c801d000e005400f8723120206cc02b809f013601ec00b8a6901aa020c0868653065a152c0cc834e813f0054026800709c2027c055c56d0601027e00e801b045a015c6938bc700e7414443980df0be2496c05c8cc10ca615e4269918e80af007c325827107060774534404d803608b45e38007002a027c965804d1a4e19cc439870f00ad013600a801b045a027c05c8bc7003a079c05583ff003608b40e18219002a01cc95b88cb009a2772055c3fd258a1f32051c5f703d600b204fc01d002a07ac05c4043823a1c3c1c18c8f00864b9c5be4089802a159c88492e480af33446608c1d172a0f1c02b406d81b229a2032c07915b9018600782d100c2386a02dc65d0fd9014e0448c7e809b001c2b3805710e61b8c3878cb5162202fc605402d803e0192001c0030032469c2e140038cb6006439880030afe0412001c05b0642050c61e865b00b60c8419186870e6249b418781430caa095c016872b0dde08cc21d8003009a061c0c680a30d0e196c93680530e561bcc378814304ae006412f885f076e042c27182110306451c04f839312a9013632d80190d0e162c42f80ab09c500b632d86870059000e343865b24da016c18781430caa095c3988003005b) (ReplayFast.packedGroup 6 0x1e2c00d400d800a16b416b80270b0a0204000800d0e9601f42de81e1139a006e01f800f803e004a006c00500020b5c2c285f51062059c2898081246e1ed40f089cd0eea038c00d802507fe096400282d7004e161400f800d14d20074007845108c641cc1a690fa801f003c1af820c804b0bac0918912803b001416b8585001a009c00f800100763e3c1af8fb48037001416b85f50b0a07844e685fb04e50066793800480274c8456540118dde503a007d0bb0896430a004c2d70009000e0018004800f197c002c013003a0014000802d000e0014000807d024e002c00d8083013601ec26b806b01ba066c08d81dd00b9001e0448009001e001a004c0610036009404980110216002402180f10b6a1d0c041809b012e00cc02e88d508ea01f2004c0250011004600288cd000d0026383802a800f001c0048321003a1a1c875865d2721001e00280070013007408086a3000a000421d807d024e16f40899180800f0004069400580260014013802a800b004c0248009000a01940188345007204443838019008604142cb8733000d001602083c900220012020c013000a03c4383803100320102002c0f10092011401c8707068a006404980a3000a325c023404981e200e402e8049006202443a68073008a045c69a808280930a640248005005901260048088808b0074009400980721c1c00c83bb0e7200c42db87570b2e1ac41968399068a1abc022807300120174019834f043201dc07a809711ee02f2020c5970e660102023c039068a02ac04c8d3500ad011600c86750e66004c0188041800e010a01cc0790236077400940318026026c00dc07921d6006c08d4025804e004a00cc0430cfe00640128031009e0132018c05b00650096021867f003202a40194019808619fc01280a700621cfc3a0800f003100c6012808c805f3a6c3558022804b19ec02140238862191c233401d83d604c2008c01100b90066054809b008619ec05e827905a1001600281c300f2077c08d40058032002c002801300f643ac08e801b8642036418c4019813600141a2802301e200143838345012600cc3418001024a020c9968f54801304d40394005802a00aa000c49f00323a5c5d9801b09c2043400e80410af201fc142874900fa10ac21180010bfe00e40218483020e46242e5847501d9000600c8041050a01fc0cf849f00322ecc74b801b09c2043400e8041050a01f4211800524860004116890920920024861801501263d5c0b585212312010c079810b0e6e11dc23a80b9017e02ec0628d0905ea023c01892448013056c0d6863921d206dc0704005803201041428025084618e40ad801900820a142bc8e9709e617048eb40018032010403f8285084610ac3a3849f248615e400e8e971766006c08684e1001613cc83f802f20f600942269073000a418c01c800920ae08b4025800106c2017c02340398032010403f87490af200742ff81070c6100be7c2907b08ca41fa014cf8520fe1144839401d893e006400e807f0051007624f8019005e17e400e402f80fa16b43a48643093e006474b8bb3003604342708071002a00bc022804900a200e414283b50086120c23a8119207e0254073405180322ecc24f809680730124321802f008a127c00c80150e92006c5d98e970072323c028900d014d014608684e1012a00041a6901c8073106c24f8019002a01f439b8e971766006c0868681007231fc38383c90196342417987be8073127c00c801500fa1cdc2d68e971766006c08684e1007200ac3df8707079202ba01cc7370126014401c4049893e16b402e404580322ecc2d6849f002a1d24038801b1d2e011454182850a96046c86280430906045402480cf00a601a40604049803201f424f8e971766006c08684e100aa41e2022c0190b5a2ecc209403981aa1dc2017c015093e008a00dc65d0032127c00d801d850a00a200dc49f003615e4014401b8856006474b849f0052007438e85c100323a5c343903714be006c3a384f31766002c2a1853f0012021c06180c9008a4dc41908102803b006474b868714be2ecc42f803d04761ab43fe401b86fa0a2c21c85c11f3d006624f8029093e0074017805924860e7c08f80190846006c111822d0c721534880809f018603b407080df09ca01f4021809509a611d481f401b803a0064211849f023e04bc1cf802f001618e400d902c805f00bc01c80410af2094c8cb40398072012402040398072127c033849f007204bc0114039805e127c03c811b0af200e498e81eb0b8100e624f8079023607ac08684e109e648241f982a70b82007400c857909e647544b3402f801600bc92187b2805f002c3d980f9080e127c021801d001600e43d98019084604b40c08579013a03e42798063005e168c07b853d121201f4241806f012e017423a809520823dd4227903880df127c01940638e6a0064211849f03fa021c07680e100fa11d4031809f0d1e07ea031c06f0e0e018a04ec00b00921eca020c49f005100e624f809d00821094215835301b6490c08880b700721a3c0fd802b001e09e438380ff017900e624f809d008210941a980db2486044405b800b084613cc085803917b64e04153810100561c1c0684039893e02dc0208425021610ac04e835301b6490c9f881110302002c02280f90b96041421180390836033410b87c104e6))) (q (ReplayFast.packedGroup 5 0x2c66d91150009008600580031a0100260028003003a197c004401d80023612004c0050002006c00c80090afe358c2c28d5709da0054309854b001635ec6588c43086200bc323832b22f2106c20e83e7281e369c7ac802480370014000801500f2197c0368a9a8027135c98940118e560012007c0150002048463f400d8002005400590e480030014000801702a6000400780131ba60014052800d002e00040078dc5006e0f2400984d717a6459c013400f800a004c005801d001a0b5c2a5865f173a1bbc007841b0022006c5b08d01006236aa00dc005249a006400787b50836197c16b818d002e006c0158e071bbe191c218907680370014926800d05ae152c26b852f00650046002924d0032003c3da841b0cbe0b5c0c681910026002c00b800d0002122c2708def0256086400884d3004600a408b80328023001400980170916138416b818d0322383401684d10051003e0028b9d0de6029432f82d70322004c926800b002e006400e800d0a9600840078011043210740e5828707fa0ebc00d8783006a2d52008c0050016007400682d70a96197c008800f1686363c660821902a900de000801d169100d65b08033803a135c5a680050032007416b854b005e2d62011c005003a005c5aa80011b8a00ac009924d0016006400682d70a9614243c1881506561a5c6698ce9004633b2018c32b0d1a46bc3c1402d803a00340008dd3022e2d82015c10f003a00340008dc5022e2d52013c0050002003438382d70a9638fc6e240258e261a542f284310a45007600281e5000207740a9401b865a0cac64e400f800a1e44395400d801e0034009c0130009003600d80051e4e0054007830318fe00040068c5e80370054000801b083a317a00dc01518a6006400a800118be006c20d8011800a2e7432f8010803700540018017001a31fa00bc01700090036002800d05ae152c00a8c69191e321426b802e8027050c045400f802a00d2006c005002a007c05a4001800a197c002800105ae16140409363000a0b5c2c2800101020594793883127d2214a000c005000e00342d682d7004e161404080010e5648dc378851d0036004c06b81c700fa4f142e1800f0039004e0128005003616b400680070e561bc428e82d7004e16140408001241201f42de801f002603ec8b5919308ba3f7a012c0050b5a0034003872b0de2147491b883105ae16140f0878b0ee9006e00285ad000e006c4188081004a1fec3658395007a233a012c005000e020401b84e0803b00747e58fdf087e3f5200ec01d08ae112c8b1401da2d611148bb401b800a00342d682d7004e161404080010dee01f428e85bd03c2) (q (ReplayFast.packedGroup 3 0x12003c00f045a001c001801700110006007822d000e000c00b80010036002606380088003005c0078003002a1e7c0748000801f001c00785ff0dde0042007c01700061a3400740098012214a007c00f09c2004c002401b802a00060008004801303bc004400d801e135c6478d0106fe0072000c01f000229a426b800c80030004050400d800202ca004c001064d00160028009003602140064009800a3c9c002801500060024010837f191e006c6428647249a197c634854f086200bc8bc841b083a0f9ca078c528043001479380050cbe008c2a785210042002c67b8431005e191c8bc841b083a0f9ca078cc08047) (ReplayFast.packedGroup 1 0x160064000800700ea000c00b800909d20012004c0170006005400640078006005c00a8007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41920 : (runProg 6 (evenMask 217) (s41920,get4 s41920 0) p41920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h80 h84 h94 h100 h103 h109 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s41920 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z6897,(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,Z5310,Z1659,Z1659⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z5835 u109 109),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,Z7167,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,Z4813,Z1038,Z1038⟩,⟨Z1897,Z5409,Z1897,Z1897⟩,⟨(R u62 Z2786 62),Z6120,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4216,Z7569,(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z4941,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2157 u46 46),(R (R Z5507 u63 63) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6480,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z574,(R (R Z4368 u63 63) u127 127),Z7831,Z574⟩,⟨(R u28 Z1397 28),Z5209,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2280,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2280,Z2280⟩,⟨Z3388,Z6740,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3733,Z6957,(R u65 Z22 65)⟩,⟨(R u84 Z892 84),(R Z4716 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u114 Z1744 114),Z5329,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2645,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2645,Z2645⟩⟩,⟨⟨Z290,Z4007,Z7232,Z290⟩,⟨Z1080,Z4856,Z1080,Z1080⟩,⟨Z1955,Z5433,Z1955,Z1955⟩,⟨Z2858,Z6204,Z2858,Z2858⟩⟩,⟨⟨Z472,Z4256,Z7654,Z472⟩,⟨(R u84 Z1226 84),Z4966,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2189,(R (R Z5562 u109 109) u117 117),Z2189,Z2189⟩,⟨(R u121 Z3060 121),Z6584,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z620,Z4432,Z620,Z620⟩,⟨Z1459,Z5228,Z1459,Z1459⟩,⟨(R Z2319 u46 46),(R (R Z5746 u63 63) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3491,Z6778,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,Z7023,(R u1 Z38 1)⟩,⟨(R Z938 u20 20),Z4768,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1820 36),Z5350,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2665,Z5980,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4046 u63 63) u127 127),Z7284,(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R Z4880 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2908,Z6272,Z2908,Z2908⟩⟩,⟨⟨Z491,Z4296,Z7775,Z491⟩,⟨(R u121 Z1280 121),Z5010,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z5603,Z2237,Z2237⟩,⟨(R u62 Z3192 62),Z6644,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 Z680 80),Z4548,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u62 Z1513 62),(R Z5260 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z5771,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3547,Z6855,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3839,Z7100,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1003 84),Z4792,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u36 Z1836 36),Z5383,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u84 Z2710 84),Z6048,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z363 71),Z4096,Z7379,(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z4922,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5484 u109 109) u117 117),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z2940 57),Z6408,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4330,Z7799,(R Z540 u79 79)⟩,⟨(R u28 Z1349 28),(R (R Z5055 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2253 36),Z5623,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3337,Z6696,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z798 80),Z4596,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1581,(R Z5287 u109 109),Z1581,Z1581⟩,⟨(R Z2501 u128 128),Z5808,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3610,Z6876,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3675,Z6901,(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R (R Z4671 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5314,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2614,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2614,Z2614⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3974,Z7175,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,(R (R Z4825 u63 63) u127 127),Z1047,Z1047⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5413 u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u126 Z2812 126),Z6144,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4224 u109 109),Z7602,(R u65 Z431 65)⟩,⟨Z1210,Z4950,Z1210,Z1210⟩,⟨(R Z2162 u46 46),(R Z5513 u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3018,Z6500,Z3018,Z3018⟩⟩,⟨⟨Z581,Z4382,Z7835,Z581⟩,⟨(R u28 Z1404 28),(R Z5214 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2289 u100 100),Z5714,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3424,Z6751,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,Z6974,(R u65 Z26 65)⟩,⟨(R u84 Z901 84),Z4724,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u114 Z1757 114),(R Z5336 u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2651,Z5890,Z2651,Z2651⟩⟩,⟨⟨Z295,Z4014,Z7258,Z295⟩,⟨Z1089,Z4861,Z1089,Z1089⟩,⟨Z1962,Z5438,Z1962,Z1962⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6220,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z479,Z4264,Z7661,Z479⟩,⟨Z1235,(R Z4975 u117 117),Z1235,Z1235⟩,⟨Z2210,(R (R Z5571 u63 63) u127 127),Z2210,Z2210⟩,⟨Z3105,Z6597,Z3105,Z3105⟩⟩,⟨⟨Z625,Z4452,Z625,Z625⟩,⟨Z1470,Z5233,Z1470,Z1470⟩,⟨(R u126 Z2390 126),Z5750,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z6812,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,Z7029,(R u1 Z42 1)⟩,⟨(R u84 Z944 84),(R Z4776 u109 109),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u36 Z1824 36),Z5366,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2674 36),Z6004,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z325 71),Z4058,Z7289,(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z4887,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z5468,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2916,Z6288,Z2916,Z2916⟩⟩,⟨⟨Z499,Z4306,Z7781,Z499⟩,⟨(R u28 Z1291 28),(R (R Z5020 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2241,(R (R Z5607 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u126 Z3207 126),Z6660,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z689 80),Z4554,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u62 Z1519 62),Z5265,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2459,(R (R Z5782 u63 63) u127 127),Z2459,Z2459⟩,⟨Z3566,Z6859,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,Z7121,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1012 84),(R (R Z4798 u63 63) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u36 Z1840 36),(R (R Z5389 u63 63) u127 127),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2731,Z6068,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z367 71),Z4112,Z7390,(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z4927,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2081 u100 100) u103 103),Z5489,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u57 Z2947 57),Z6428,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4340 u109 109),Z7808,(R Z545 u79 79)⟩,⟨Z1378,Z5195,Z1378,Z1378⟩,⟨(R u36 Z2257 36),(R (R Z5628 u109 109) u117 117),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3353,Z6712,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z802 80),Z4614,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5814,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3620,Z6881,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,Z6912,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4700,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R Z5319 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z5863 u117 117),Z2623,Z2623⟩⟩,⟨⟨Z263,Z3986,Z7185,Z263⟩,⟨(R Z1072 u117 117),Z4831,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1931,(R (R Z5417 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u126 Z2818 126),Z6160,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z453,Z4243,Z7622,Z453⟩,⟨Z1217,Z4955,Z1217,Z1217⟩,⟨Z2175,(R (R Z5520 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u57 Z3032 57),Z6516,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 Z590 80),(R Z4392 u109 109),Z7845,(R u80 Z590 80)⟩,⟨(R u28 Z1413 28),Z5219,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2293 u100 100),(R Z5725 u109 109),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3430,Z6758,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,Z6988,(R u65 Z30 65)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z4732 u63 63) u127 127),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u36 Z1773 36),Z5341,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2657,Z5926,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z302 7),Z4022,Z7264,(R u7 Z302 7)⟩,⟨Z1102,(R (R Z4867 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1972,(R (R Z5442 u63 63) u127 127),Z1972,Z1972⟩,⟨Z2882,Z6240,Z2882,Z2882⟩⟩,⟨⟨Z483,Z4276,Z7680,Z483⟩,⟨(R u121 Z1265 121),Z4980,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,(R Z5581 u117 117),Z2221,Z2221⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6612,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z650 u109 109),Z4464,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1496 u94 94),Z5238,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2401,Z5754,Z2401,Z2401⟩,⟨Z3519,Z6830,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,Z7041,(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R (R Z4783 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z1828 36),Z5371,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u114 Z2694 114),Z6020,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z335 7),Z4072,Z7330,(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z4897 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2041 36),(R (R Z5472 u63 63) u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2926 u128 128),Z6360,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z515,(R (R Z4312 u63 63) u127 127),Z7789,Z515⟩,⟨Z1322,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1322,Z1322⟩,⟨Z2245,(R Z5613 u117 117),Z2245,Z2245⟩,⟨Z3320,Z6676,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z719 7),Z4578,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1555,Z5270,Z1555,Z1555⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5786,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3585,Z6864,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3863,Z7148,(R Z162 u20 20)⟩,⟨(R u84 Z1019 84),Z4803,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1874,(R Z5394 u109 109),Z1874,Z1874⟩,⟨Z2740,Z6081,Z2740,Z2740⟩⟩,⟨⟨Z387,Z4192,Z7508,Z387⟩,⟨Z1177,Z4932,Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R (R Z5493 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z6444,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4352,Z7821,(R u28 Z554 28)⟩,⟨Z1387,(R Z5200 u109 109),Z1387,Z1387⟩,⟨Z2261,(R Z5634 u117 117),Z2261,Z2261⟩,⟨Z3373,Z6723,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R Z4620 u63 63) u127 127),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1606,(R (R Z5297 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u114 Z2592 114),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3649,Z6888,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,Z6928,(R u1 Z18 1)⟩,⟨Z864,(R (R Z4708 u63 63) u127 127),Z864,Z864⟩,⟨(R u65 Z1704 65),Z5324,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2631,(R (R Z5867 u63 63) u127 127),Z2631,Z2631⟩⟩,⟨⟨Z269,Z3995,Z7225,Z269⟩,⟨Z1076,Z4836,Z1076,Z1076⟩,⟨(R Z1949 u46 46),Z5426,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2848,Z6184,Z2848,Z2848⟩⟩,⟨⟨Z461,(R (R Z4251 u63 63) u127 127),Z7634,Z461⟩,⟨Z1222,(R Z4962 u117 117),Z1222,Z1222⟩,⟨(R Z2185 u122 122),Z5544,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3047 121),Z6532,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z606,Z4416,Z606,Z606⟩,⟨Z1447,Z5224,Z1447,Z1447⟩,⟨Z2310,Z5736,Z2310,Z2310⟩,⟨Z3447,Z6762,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7016,(R u65 Z34 65)⟩,⟨(R u114 Z909 114),Z4742,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5345,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2661,Z5960,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z308 7),Z4038,Z7275,(R u7 Z308 7)⟩,⟨Z1114,Z4873,Z1114,Z1114⟩,⟨Z1976,Z5459,Z1976,Z1976⟩,⟨Z2897,Z6252,Z2897,Z2897⟩⟩,⟨⟨Z487,(R Z4284 u109 109),Z7725,Z487⟩,⟨(R u121 Z1274 121),Z4988,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,(R (R Z5586 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6628,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4519,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u62 Z1504 62),Z5244,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2426 u63 63),(R Z5766 u109 109),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3525,Z6851,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,Z7049,(R u65 Z69 65)⟩,⟨(R u84 Z997 84),Z4788,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1832 36),Z5377,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u84 Z2701 84),Z6031,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z341 7),Z4086,Z7339,(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z4901,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,Z5479,Z2054,Z2054⟩,⟨(R u57 Z2933 57),Z6384,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z522,Z4319,Z7793,Z522⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5050 u63 63) u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2249,Z5618,Z2249,Z2249⟩,⟨Z3324,Z6683,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4586 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1577 u63 63),(R (R Z5276 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u80 Z2489 80),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3596,Z6868,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z194,Z3874,Z7158,Z194⟩,⟨Z1023,(R Z4809 u117 117),Z1023,Z1023⟩,⟨Z1888,(R Z5399 u117 117),Z1888,Z1888⟩,⟨Z2772,Z6096,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z415 65),Z4200,Z7534,(R u65 Z415 65)⟩,⟨Z1198,(R (R Z4936 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u121 Z2123 121),(R Z5503 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2960 121),Z6464,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z561,Z4362,Z7825,Z561⟩,⟨(R Z1391 u92 92),Z5205,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2272,Z5645,Z2272,Z2272⟩,⟨Z3382,Z6727,Z3382,Z3382⟩⟩,⟨⟨Z811,(R (R Z4636 u109 109) u117 117),Z811,Z811⟩,⟨(R u28 Z1617 28),(R (R Z5306 u63 63) u127 127),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u114 Z2602 114),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3661,Z6893,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z6898,(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z4666,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1663 1),(R (R Z5311 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,Z7168,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1041,(R Z4818 u109 109),Z1041,Z1041⟩,⟨(R (R Z1919 u103 103) u109 109),Z5410,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u62 Z2787 62),Z6124,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4218,Z7572,(R u65 Z427 65)⟩,⟨Z1206,Z4945,Z1206,Z1206⟩,⟨(R Z2159 u46 46),(R (R Z5508 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6484,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z576,Z4369,Z7832,Z576⟩,⟨(R u28 Z1398 28),Z5211,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2281,Z5650,Z2281,Z2281⟩,⟨Z3390,Z6741,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,Z6968,(R u65 Z23 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u114 Z1746 114),(R Z5332 u109 109),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2646,(R (R Z5872 u63 63) u127 127),Z2646,Z2646⟩⟩,⟨⟨Z292,Z4010,Z7234,Z292⟩,⟨Z1082,Z4857,Z1082,Z1082⟩,⟨Z1957,Z5434,Z1957,Z1957⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6208,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z473,Z4260,Z7655,Z473⟩,⟨(R u84 Z1227 84),Z4968,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2196,(R Z5563 u109 109),Z2196,Z2196⟩,⟨Z3071,Z6588,Z3071,Z3071⟩⟩,⟨⟨Z621,Z4436,Z621,Z621⟩,⟨Z1461,Z5230,Z1461,Z1461⟩,⟨(R Z2320 u46 46),(R Z5747 u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3498,Z6806,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,Z7025,(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z4773,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1821 36),(R (R Z5351 u63 63) u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2666,Z5984,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4048 u63 63) u127 127),Z7285,(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),(R Z4881 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),Z5464,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2910,Z6276,Z2910,Z2910⟩⟩,⟨⟨Z492,(R Z4300 u117 117),Z7777,Z492⟩,⟨Z1282,(R (R Z5011 u63 63) u127 127),Z1282,Z1282⟩,⟨Z2238,(R Z5604 u117 117),Z2238,Z2238⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6648,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4550 u63 63) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u62 Z1515 62),Z5261,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z5772,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3550,Z6856,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,Z7102,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1006 84),Z4794,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u36 Z1837 36),Z5385,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2722,Z6052,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z364 71),Z4104,Z7383,(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z4923,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5485 u109 109),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u57 Z2941 57),Z6416,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4332,Z7800,(R Z541 u79 79)⟩,⟨Z1352,(R (R Z5056 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2254,(R (R Z5624 u63 63) u127 127),Z2254,Z2254⟩,⟨Z3341,Z6700,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z799 80),Z4603,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1584,(R (R Z5288 u109 109) u117 117),Z1584,Z1584⟩,⟨Z2507,(R (R Z5810 u63 63) u127 127),Z2507,Z2507⟩,⟨Z3611,Z6878,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,Z6905,(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R (R Z4672 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z5316,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2618,Z5850,Z2618,Z2618⟩⟩,⟨⟨Z247,Z3975,Z7177,Z247⟩,⟨Z1049,Z4827,Z1049,Z1049⟩,⟨Z1924,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1924,Z1924⟩,⟨(R u126 Z2813 126),Z6148,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z436,Z4228,Z7603,Z436⟩,⟨Z1212,(R (R Z4951 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2164,Z5514,Z2164,Z2164⟩,⟨(R u57 Z3020 57),Z6504,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z583 80),Z4383,Z7838,(R u80 Z583 80)⟩,⟨(R u28 Z1406 28),Z5215,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2290 u100 100),Z5715,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3425,Z6755,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,Z6976,(R u65 Z27 65)⟩,⟨(R u84 Z902 84),(R (R Z4728 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u114 Z1758 114),Z5337,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2652,Z5902,Z2652,Z2652⟩⟩,⟨⟨Z296,Z4015,Z7261,Z296⟩,⟨Z1090,(R Z4864 u117 117),Z1090,Z1090⟩,⟨Z1963,(R Z5439 u117 117),Z1963,Z1963⟩,⟨(R (R Z2876 u103 103) u127 127),Z6224,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z480,Z4272,Z7671,Z480⟩,⟨(R u57 Z1239 57),Z4976,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,(R Z5577 u117 117),Z2212,Z2212⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6600,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z631,(R Z4456 u117 117),Z631,Z631⟩,⟨Z1472,(R (R Z5234 u63 63) u127 127),Z1472,Z1472⟩,⟨(R u126 Z2391 126),(R (R Z5751 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z6817,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3822,Z7030,(R u65 Z62 65)⟩,⟨(R u84 Z945 84),Z4779,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1825 36),Z5368,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2683 36),Z6008,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z328 71),Z4060,Z7320,(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R (R Z4888 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z5469 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2920,Z6292,Z2920,Z2920⟩⟩,⟨⟨Z500,Z4308,Z7783,Z500⟩,⟨(R u28 Z1300 28),Z5026,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2242,Z5608,Z2242,Z2242⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6664,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u80 Z691 80),Z4555,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u62 Z1520 62),Z5266,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5783 u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3570,Z6860,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,Z7145,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1015 84),Z4799,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u36 Z1844 36),(R Z5390 u109 109),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2732,Z6075,Z2732,Z2732⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4116,Z7392,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1172 71),Z4928,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z5490 u117 117),Z2083,Z2083⟩,⟨(R u57 Z2948 57),Z6432,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z546,Z4342,Z7809,Z546⟩,⟨Z1381,Z5197,Z1381,Z1381⟩,⟨Z2258,(R Z5629 u109 109),Z2258,Z2258⟩,⟨Z3355,Z6713,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z803 80),Z4616,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5294 u117 117),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R Z5815 u63 63) u127 127),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3644,Z6884,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z6913,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4704,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5320,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2625,(R Z5864 u117 117),Z2625,Z2625⟩⟩,⟨⟨Z265,Z3988,Z7212,Z265⟩,⟨(R Z1073 u117 117),Z4833,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1937,Z5418,Z1937,Z1937⟩,⟨Z2825,Z6168,Z2825,Z2825⟩⟩,⟨⟨Z456,Z4244,Z7624,Z456⟩,⟨(R u84 Z1219 84),Z4956,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2177,(R Z5534 u109 109),Z2177,Z2177⟩,⟨(R u57 Z3033 57),Z6520,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4408 u117 117),Z7846,(R Z596 u92 92)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5220,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R Z2294 u100 100),(R Z5730 u109 109),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3443,Z6759,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,Z6990,(R u65 Z31 65)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4734,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1791,Z5342,Z1791,Z1791⟩,⟨Z2658,Z5930,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z303 7),Z4024,Z7265,(R u7 Z303 7)⟩,⟨Z1103,Z4869,Z1103,Z1103⟩,⟨Z1973,Z5455,Z1973,Z1973⟩,⟨Z2884,Z6244,Z2884,Z2884⟩⟩,⟨⟨Z484,Z4278,Z7682,Z484⟩,⟨(R u121 Z1268 121),Z4981,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,(R Z5582 u117 117),Z2222,Z2222⟩,⟨Z3124,Z6616,Z3124,Z3124⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4466 u63 63) u127 127),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1497 u94 94),(R Z5239 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2402,(R Z5757 u117 117),Z2402,Z2402⟩,⟨Z3521,Z6832,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,Z7044,(R u65 Z66 65)⟩,⟨Z958,Z4784,Z958,Z958⟩,⟨(R u36 Z1829 36),(R (R Z5372 u63 63) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6024,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R u7 Z337 7),Z4079,Z7332,(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z4898 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2042 36),Z5474,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2928 u128 128),Z6368,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z517,Z4313,Z7790,Z517⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5040,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2246,Z5614,Z2246,Z2246⟩,⟨Z3321,Z6677,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4580,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1564,(R Z5273 u117 117),Z1564,Z1564⟩,⟨(R u80 Z2484 80),(R (R Z5787 u63 63) u127 127),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3586,Z6865,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3866,Z7153,(R u84 Z181 84)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4805 u109 109),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1876,(R Z5395 u109 109),Z1876,Z1876⟩,⟨Z2741,Z6084,Z2741,Z2741⟩⟩,⟨⟨(R u1 Z389 1),Z4194,Z7510,(R u1 Z389 1)⟩,⟨Z1182,(R Z4933 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2112 121),(R Z5499 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z6448,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z555,(R Z4356 u117 117),Z7822,Z555⟩,⟨(R Z1388 u92 92),Z5201,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2262 36),Z5635,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3375,Z6724,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R Z4624 u109 109),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R u28 Z1607 28),(R Z5303 u117 117),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u114 Z2596 114),(R (R Z5828 u109 109) u117 117),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3651,Z6889,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z6931,(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4709 u117 117),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1712,Z5325,Z1712,Z1712⟩,⟨Z2632,(R (R Z5868 u63 63) u127 127),Z2632,Z2632⟩⟩,⟨⟨Z270,Z3996,Z7227,Z270⟩,⟨Z1077,(R (R Z4837 u63 63) u127 127),Z1077,Z1077⟩,⟨(R Z1950 u46 46),(R Z5427 u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2849 u63 63),Z6188,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z467,(R (R Z4252 u63 63) u127 127),Z7637,Z467⟩,⟨Z1223,Z4963,Z1223,Z1223⟩,⟨(R Z2186 u122 122),Z5549,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3048 121),Z6572,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z609,(R (R Z4418 u63 63) u127 127),Z609,Z609⟩,⟨Z1449,Z5225,Z1449,Z1449⟩,⟨Z2313,(R (R Z5737 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3454,Z6770,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3784,Z7017,Z35⟩,⟨(R u114 Z910 114),Z4748,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5347,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2662,Z5964,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z314 7),Z4040,Z7276,(R u7 Z314 7)⟩,⟨Z1121,Z4874,Z1121,Z1121⟩,⟨(R u7 Z1981 7),(R Z5460 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2899 u64 64),Z6260,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z488,Z4286,Z7726,Z488⟩,⟨(R u121 Z1276 121),Z4989,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z5598,Z2233,Z2233⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6632,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4524 u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1507 62),Z5245,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2427 u63 63),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3531,Z6852,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,Z7056,(R u65 Z70 65)⟩,⟨(R u84 Z999 84),Z4789,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1833 36),Z5379,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u114 Z2703 114),Z6032,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u7 Z344 7),Z4087,Z7342,(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R (R Z4902 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,(R (R Z5480 u63 63) u127 127),Z2070,Z2070⟩,⟨(R u57 Z2935 57),Z6392,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z523,Z4320,Z7794,Z523⟩,⟨Z1341,(R Z5052 u117 117),Z1341,Z1341⟩,⟨(R u36 Z2250 36),Z5620,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3326,Z6684,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z795 80),(R (R Z4587 u63 63) u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1578 u63 63),(R Z5277 u109 109),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u80 Z2493 80),(R Z5798 u117 117),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3606,Z6869,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,Z7163,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1027,Z4810,Z1027,Z1027⟩,⟨Z1893,Z5400,Z1893,Z1893⟩,⟨(R u62 Z2774 62),Z6100,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4201,Z7547,(R u65 Z418 65)⟩,⟨Z1202,Z4937,Z1202,Z1202⟩,⟨(R u121 Z2125 121),(R Z5504 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),Z6468,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4364,Z7827,(R u28 Z562 28)⟩,⟨(R Z1392 u92 92),Z5206,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2274,(R (R Z5646 u63 63) u127 127),Z2274,Z2274⟩,⟨Z3384,Z6729,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),(R Z4644 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5307 u117 117),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u114 Z2605 114),(R (R Z5832 u109 109) u117 117),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3663,Z6894,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,Z6899,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4668,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),(R (R Z5312 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u114 Z2612 114) u122 122),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,Z7169,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z4822 u117 117),Z1044,Z1044⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R Z5411 u63 63) u127 127),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u62 Z2792 62),Z6128,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4219,Z7574,(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),Z4947,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2160,Z5510,Z2160,Z2160⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6488,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 Z577 80),Z4372,Z7833,(R u80 Z577 80)⟩,⟨(R u28 Z1400 28),Z5212,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2284,(R (R Z5651 u63 63) u127 127),Z2284,Z2284⟩,⟨Z3413,Z6743,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3737,Z6971,(R u65 Z24 65)⟩,⟨(R u114 Z897 114),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 Z1755 114),Z5333,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2647,Z5878,Z2647,Z2647⟩⟩,⟨⟨Z293,Z4011,Z7235,Z293⟩,⟨Z1084,(R (R Z4858 u63 63) u127 127),Z1084,Z1084⟩,⟨Z1960,(R Z5435 u109 109),Z1960,Z1960⟩,⟨(R (R Z2873 u117 117) u127 127),Z6212,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z476,Z4262,Z7658,Z476⟩,⟨Z1228,Z4969,Z1228,Z1228⟩,⟨Z2198,(R Z5564 u109 109),Z2198,Z2198⟩,⟨(R u28 Z3091 28),Z6592,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z623,(R Z4440 u109 109),Z623,Z623⟩,⟨Z1464,(R Z5231 u117 117),Z1464,Z1464⟩,⟨(R u126 Z2386 126),(R Z5748 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z6809,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,Z7027,(R u1 Z40 1)⟩,⟨(R Z942 u20 20),Z4774,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1822 36),Z5364,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2671,Z5988,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z319 71),Z4055,Z7287,(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z4882 u63 63) u109 109) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5465 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2911,Z6280,Z2911,Z2911⟩⟩,⟨⟨Z493,Z4302,Z7778,Z493⟩,⟨Z1288,Z5018,Z1288,Z1288⟩,⟨Z2239,Z5605,Z2239,Z2239⟩,⟨(R u126 Z3197 126),Z6652,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z683,(R (R Z4551 u63 63) u127 127),Z683,Z683⟩,⟨(R u62 Z1516 62),Z5263,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R Z5773 u63 63) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3563,Z6857,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,Z7106,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z4796,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z1838 36),Z5387,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2723,Z6056,Z2723,Z2723⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4108 u117 117),Z7384,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1167 71),Z4924,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5486 u109 109),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z2943 57),Z6420,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z543,Z4334,Z7801,Z543⟩,⟨Z1358,Z5193,Z1358,Z1358⟩,⟨Z2255,(R Z5625 u109 109),Z2255,Z2255⟩,⟨Z3351,Z6704,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z800 80),Z4604,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1590,(R Z5289 u109 109),Z1590,Z1590⟩,⟨(R u57 Z2518 57),(R Z5812 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z6879,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,Z6909,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z4693 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5317,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R (R Z5851 u63 63) u127 127),Z2619,Z2619⟩⟩,⟨⟨Z259,Z3976,Z7179,Z259⟩,⟨Z1054,Z4828,Z1054,Z1054⟩,⟨Z1925,Z5415,Z1925,Z1925⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6152,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z440,Z4236,Z7612,Z440⟩,⟨(R u84 Z1213 84),Z4952,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2171,(R Z5517 u117 117),Z2171,Z2171⟩,⟨(R u57 Z3021 57),Z6508,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 Z585 80),Z4387,Z7843,(R u80 Z585 80)⟩,⟨(R u28 Z1407 28),Z5217,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2291,(R (R Z5716 u63 63) u127 127),Z2291,Z2291⟩,⟨Z3427,Z6756,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,Z6978,(R u65 Z28 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R Z4730 u63 63) u127 127),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R Z1760 u100 100),Z5338,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2655,Z5910,Z2655,Z2655⟩⟩,⟨⟨Z297,(R Z4019 u109 109),Z7262,Z297⟩,⟨Z1100,Z4865,Z1100,Z1100⟩,⟨Z1969,Z5440,Z1969,Z1969⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6228,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z481,Z4274,Z7672,Z481⟩,⟨(R u57 Z1242 57),Z4977,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z5578,Z2213,Z2213⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6604,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4460,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1487,Z5236,Z1487,Z1487⟩,⟨(R u126 Z2393 126),(R (R Z5752 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,Z6820,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z7031,(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R Z4780 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1826 36),(R Z5369 u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2688 u20 20) u50 50),Z6012,(R (R Z2688 u20 20) u50 50),(R (R Z2688 u20 20) u50 50)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4062,Z7328,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u7 Z1137 7),Z4895,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z5470,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2923,Z6352,Z2923,Z2923⟩⟩,⟨⟨Z503,(R (R Z4310 u63 63) u127 127),Z7785,Z503⟩,⟨(R u28 Z1302 28),(R (R Z5028 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2243,Z5610,Z2243,Z2243⟩,⟨Z3318,Z6668,Z3318,Z3318⟩⟩,⟨⟨(R Z703 u94 94),Z4562,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1553,(R (R Z5267 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5784 u117 117),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3581,Z6861,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,Z7146,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4800,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1871,(R Z5392 u109 109),Z1871,Z1871⟩,⟨Z2735,Z6076,Z2735,Z2735⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4118 u63 63) u127 127),Z7394,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1174 71),(R Z4929 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z5491,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),Z6436,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z548,Z4344,Z7810,Z548⟩,⟨Z1384,Z5198,Z1384,Z1384⟩,⟨(R u36 Z2259 36),(R Z5630 u109 109),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3357,Z6714,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4618 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5295,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z6885,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,Z6914,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z4706 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z5322,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2626,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2626,Z2626⟩⟩,⟨⟨Z267,Z3990,Z7220,Z267⟩,⟨(R Z1074 u117 117),(R Z4834 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1945 u46 46),Z5421,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2826,Z6172,Z2826,Z2826⟩⟩,⟨⟨Z458,Z4248,Z7627,Z458⟩,⟨(R u84 Z1220 84),Z4957,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2180,(R Z5538 u117 117),Z2180,Z2180⟩,⟨(R u57 Z3034 57),Z6524,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,Z4410,Z7847,Z599⟩,⟨(R u28 (R Z1419 u20 20) 28),(R (R Z5221 u63 63) u127 127),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2306,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2306,Z2306⟩,⟨Z3445,Z6760,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,Z7004,(R u65 Z32 65)⟩,⟨Z907,Z4735,Z907,Z907⟩,⟨Z1805,Z5343,Z1805,Z1805⟩,⟨Z2659,Z5942,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z304 7),Z4030,Z7266,(R u7 Z304 7)⟩,⟨Z1105,Z4871,Z1105,Z1105⟩,⟨Z1974,(R Z5456 u109 109),Z1974,Z1974⟩,⟨Z2885,Z6245,Z2885,Z2885⟩⟩,⟨⟨Z485,Z4279,Z7683,Z485⟩,⟨(R u121 Z1270 121),Z4984,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R (R (R Z5583 u63 63) u117 117) u127 127),Z2224,Z2224⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6620,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z652,(R (R Z4467 u63 63) u127 127),Z652,Z652⟩,⟨(R Z1498 u94 94),Z5240,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2423,Z5758,Z2423,Z2423⟩,⟨Z3522,Z6849,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,Z7046,(R u65 Z67 65)⟩,⟨Z961,Z4785,Z961,Z961⟩,⟨(R u36 Z1830 36),Z5373,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2697,Z6028,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z338 7),Z4082,Z7334,(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z4899 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,Z5476,Z2044,Z2044⟩,⟨(R Z2929 u128 128),Z6376,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z518,Z4316,Z7791,Z518⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5041 u63 63) u127 127),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2247 36),Z5615,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3322,Z6680,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),Z4582,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1565,Z5274,Z1565,Z1565⟩,⟨Z2485,(R (R Z5788 u63 63) u127 127),Z2485,Z2485⟩,⟨Z3589,Z6866,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3868,Z7154,(R u84 Z184 84)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4806,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1879,(R (R (R Z5396 u63 63) u109 109) u127 127),Z1879,Z1879⟩,⟨Z2743,Z6088,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z392 1),Z4196,Z7518,(R u1 Z392 1)⟩,⟨Z1186,Z4934,Z1186,Z1186⟩,⟨(R u121 Z2117 121),Z5500,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),Z6452,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4358,Z7823,(R u28 Z556 28)⟩,⟨(R Z1389 u92 92),Z5203,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2269,Z5636,Z2269,Z2269⟩,⟨Z3376,Z6725,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4632 u109 109),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1608,Z5304,Z1608,Z1608⟩,⟨(R u114 Z2598 114),(R Z5829 u109 109),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3653,Z6890,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,Z6954,(R u65 Z20 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z4711 u117 117),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u36 Z1723 36),(R (R Z5326 u63 63) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2634,(R Z5869 u117 117),Z2634,Z2634⟩⟩,⟨⟨Z271,Z3998,Z7229,Z271⟩,⟨Z1078,Z4850,Z1078,Z1078⟩,⟨Z1951,(R (R Z5430 u63 63) u127 127),Z1951,Z1951⟩,⟨(R Z2850 u63 63),Z6192,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z469,Z4254,Z7639,Z469⟩,⟨Z1224,Z4964,Z1224,Z1224⟩,⟨(R Z2187 u122 122),(R (R Z5550 u63 63) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3058 121),Z6576,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z615,(R (R Z4420 u63 63) u127 127),Z615,Z615⟩,⟨Z1450,Z5226,Z1450,Z1450⟩,⟨(R Z2316 u46 46),(R Z5743 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3458,Z6772,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,Z7018,(R u1 Z36 1)⟩,⟨Z917,Z4749,Z917,Z917⟩,⟨(R Z1817 u103 103),(R Z5348 u117 117),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2663,Z5968,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z315 7),Z4042,Z7278,(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),(R (R Z4875 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),Z5461,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2900 u64 64),Z6264,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z489,Z4288,Z7727,Z489⟩,⟨(R u121 Z1277 121),(R (R Z4990 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2235,Z5599,Z2235,Z2235⟩,⟨(R u62 Z3183 62),Z6636,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4540 u117 117),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u62 Z1509 62),(R (R Z5246 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z5769,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3545,Z6853,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,Z7064,(R u65 Z71 65)⟩,⟨(R u84 Z1000 84),Z4790,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u36 Z1834 36),Z5380,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6036,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4091 u109 109),Z7364,(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R (R Z4903 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,(R Z5481 u109 109),Z2072,Z2072⟩,⟨(R u57 Z2936 57),Z6400,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z529,Z4326,Z7796,Z529⟩,⟨(R u28 Z1346 28),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2251 36),(R Z5621 u117 117),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3333,Z6688,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z796 80),(R (R Z4588 u63 63) u127 127),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1579 u63 63),Z5283,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u80 Z2495 80),Z5800,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3608,Z6874,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,Z7164,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z4811,Z1032,Z1032⟩,⟨Z1894,Z5401,Z1894,Z1894⟩,⟨(R u62 Z2780 62),Z6104,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4204,Z7562,(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),Z4938,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2131 u109 109),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2962 121),Z6472,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4366 u63 63) u127 127),Z7828,(R u28 Z566 28)⟩,⟨Z1393,(R (R Z5207 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2275,(R Z5647 u117 117),Z2275,Z2275⟩,⟨Z3385,Z6731,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1640 80),(R Z5308 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R u114 Z2607 114) u122 122),(R (R Z5833 u109 109) u117 117),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3665,Z6895,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,Z6900,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z4670 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z5313,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R (R Z5846 u63 63) u127 127),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3966,Z7174,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z4824,Z1046,Z1046⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5412 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6136,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4220,Z7598,(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z4949,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2161 u46 46),Z5511,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6492,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 Z579 80),Z4380,Z7834,(R u80 Z579 80)⟩,⟨(R u28 Z1401 28),Z5213,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2287,(R (R Z5652 u63 63) u127 127),Z2287,Z2287⟩,⟨Z3422,Z6744,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,Z6973,(R u65 Z25 65)⟩,⟨(R u114 Z899 114),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1756,Z5335,Z1756,Z1756⟩,⟨Z2649,Z5886,Z2649,Z2649⟩⟩,⟨⟨Z294,Z4012,Z7245,Z294⟩,⟨Z1088,Z4859,Z1088,Z1088⟩,⟨Z1961,Z5436,Z1961,Z1961⟩,⟨(R (R Z2874 u103 103) u117 117),Z6216,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z478,Z4263,Z7659,Z478⟩,⟨Z1232,Z4974,Z1232,Z1232⟩,⟨Z2207,(R (R (R Z5565 u63 63) u109 109) u127 127),Z2207,Z2207⟩,⟨(R Z3092 u64 64),Z6596,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z624,Z4444,Z624,Z624⟩,⟨Z1469,Z5232,Z1469,Z1469⟩,⟨(R u126 Z2388 126),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,Z6811,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,Z7028,(R u1 Z41 1)⟩,⟨Z943,Z4775,Z943,Z943⟩,⟨(R u36 Z1823 36),(R Z5365 u109 109),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2672 36),Z5996,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z321 71),Z4056,Z7288,(R u71 Z321 71)⟩,⟨Z1129,Z4886,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z5466,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2914,Z6284,Z2914,Z2914⟩⟩,⟨⟨Z497,Z4304,Z7780,Z497⟩,⟨(R u28 Z1290 28),Z5019,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2240,Z5606,Z2240,Z2240⟩,⟨(R u126 Z3198 126),Z6656,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z687,(R (R Z4552 u63 63) u127 127),Z687,Z687⟩,⟨(R u62 Z1518 62),(R Z5264 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2454,Z5780,Z2454,Z2454⟩,⟨Z3564,Z6858,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,Z7111,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1009 84),Z4797,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u36 Z1839 36),Z5388,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2729,Z6060,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z366 71),Z4110,Z7387,(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z4926,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u103 103),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2945 57),Z6424,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4336,Z7804,(R Z544 u79 79)⟩,⟨Z1359,Z5194,Z1359,Z1359⟩,⟨(R u36 Z2256 36),(R Z5627 u109 109),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3352,Z6708,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z801 80),Z4610,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1600 u79 79),(R Z5290 u109 109),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3615,Z6880,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,Z6911,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z4696 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z5318,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,(R (R Z5852 u63 63) u127 127),Z2620,Z2620⟩⟩,⟨⟨Z261,Z3983,Z7184,Z261⟩,⟨Z1060,Z4829,Z1060,Z1060⟩,⟨Z1928,(R (R Z5416 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6156,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z452,(R Z4240 u117 117),Z7615,Z452⟩,⟨(R u84 Z1215 84),Z4953,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2173,Z5519,Z2173,Z2173⟩,⟨(R u57 Z3022 57),Z6512,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z587,(R Z4390 u109 109),Z7844,Z587⟩,⟨(R u28 Z1410 28),(R Z5218 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2292 u100 100),(R (R Z5724 u63 63) u127 127),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3428,Z6757,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z6980,(R u65 Z29 65)⟩,⟨(R u84 Z904 84),(R (R Z4731 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,(R (R Z5339 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2656,Z5918,Z2656,Z2656⟩⟩,⟨⟨Z298,(R Z4020 u109 109),Z7263,Z298⟩,⟨Z1101,Z4866,Z1101,Z1101⟩,⟨Z1971,Z5441,Z1971,Z1971⟩,⟨Z2878,Z6232,Z2878,Z2878⟩⟩,⟨⟨Z482,Z4275,Z7674,Z482⟩,⟨(R u57 Z1248 57),(R (R Z4978 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,(R (R Z5580 u63 63) u127 127),Z2220,Z2220⟩,⟨(R (R Z3121 u92 92) u122 122),Z6608,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4462,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R Z1495 u94 94),Z5237,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2394 126),(R Z5753 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,Z6822,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,Z7032,(R u65 Z64 65)⟩,⟨(R u84 Z950 84),Z4782,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1827 36),Z5370,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u114 Z2693 114),Z6016,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z334,Z4064,Z7329,Z334⟩,⟨(R u7 Z1139 7),Z4896,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5471,Z2030,Z2030⟩,⟨(R Z2925 u128 128),Z6356,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z514,(R (R Z4311 u63 63) u127 127),Z7787,Z514⟩,⟨Z1313,(R Z5034 u109 109),Z1313,Z1313⟩,⟨(R u36 Z2244 36),Z5612,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3319,Z6672,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R Z4576 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,Z5268,Z1554,Z1554⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3582,Z6863,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z7147,Z141⟩,⟨(R (R u84 Z1018 84) u92 92),Z4802,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1873,(R (R Z5393 u109 109) u117 117),Z1873,Z1873⟩,⟨Z2738,Z6080,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4120 u63 63) u127 127),Z7503,(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z4930,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z5492,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6440,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4350,Z7813,(R u28 Z549 28)⟩,⟨Z1385,Z5199,Z1385,Z1385⟩,⟨(R u36 Z2260 36),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3372,Z6722,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R Z4619 u63 63) u127 127),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5296,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2548 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z6887,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,Z6920,(R u1 Z17 1)⟩,⟨Z859,(R (R Z4707 u63 63) u127 127),Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5323 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,Z5866,Z2630,Z2630⟩⟩,⟨⟨Z268,Z3992,Z7223,Z268⟩,⟨(R Z1075 u117 117),Z4835,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1948 u46 46),(R Z5423 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2837,Z6180,Z2837,Z2837⟩⟩,⟨⟨Z459,(R (R Z4250 u63 63) u127 127),Z7628,Z459⟩,⟨(R u84 Z1221 84),Z4961,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2183 u122 122),(R (R Z5541 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3046 121),Z6528,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z602,Z4412,Z7849,Z602⟩,⟨(R u28 (R Z1420 u20 20) 28),Z5222,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2308,(R Z5734 u117 117),Z2308,Z2308⟩,⟨Z3446,Z6761,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,Z7012,(R u65 Z33 65)⟩,⟨(R u114 Z908 114),Z4738,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5344 u109 109),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2660,Z5956,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z306 7),(R Z4036 u117 117),Z7267,(R u7 Z306 7)⟩,⟨Z1108,(R Z4872 u117 117),Z1108,Z1108⟩,⟨Z1975,Z5457,Z1975,Z1975⟩,⟨Z2888,Z6248,Z2888,Z2888⟩⟩,⟨⟨Z486,Z4280,Z7724,Z486⟩,⟨(R u121 Z1271 121),(R Z4987 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,(R (R Z5585 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6624,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z657,(R (R Z4468 u63 63) u127 127),Z657,Z657⟩,⟨Z1499,(R Z5243 u117 117),Z1499,Z1499⟩,⟨(R Z2425 u63 63),Z5759,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3524,Z6850,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,Z7048,(R u65 Z68 65)⟩,⟨Z969,Z4786,Z969,Z969⟩,⟨(R u36 Z1831 36),Z5375,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u84 Z2699 84),Z6029,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4084,Z7337,(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2047 36),Z5478,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2930 u128 128),Z6380,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z519,Z4318,Z7792,Z519⟩,⟨(R (R Z1339 u94 94) u122 122),Z5048,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2248,(R (R Z5616 u63 63) u127 127),Z2248,Z2248⟩,⟨Z3323,Z6681,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),Z4584,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1574,Z5275,Z1574,Z1574⟩,⟨(R u80 Z2487 80),(R Z5794 u109 109),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3593,Z6867,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3873,Z7156,(R Z189 u100 100)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4808,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1885,Z5398,Z1885,Z1885⟩,⟨Z2744,Z6092,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z398 1),Z4197,Z7520,(R u1 Z398 1)⟩,⟨Z1197,Z4935,Z1197,Z1197⟩,⟨(R u121 Z2119 121),(R (R Z5502 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),Z6460,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4360,Z7824,(R u28 Z560 28)⟩,⟨(R Z1390 u92 92),(R Z5204 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2271,(R (R Z5637 u63 63) u127 127),Z2271,Z2271⟩,⟨Z3378,Z6726,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R (R Z4633 u109 109) u117 117),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u28 Z1611 28),Z5305,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u114 Z2599 114),(R Z5830 u109 109),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3656,Z6892,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z6955,(R u65 Z21 65)⟩,⟨(R u84 Z891 84),(R Z4712 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,Z5327,Z1743,Z1743⟩,⟨Z2642,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2642,Z2642⟩⟩,⟨⟨Z289,Z4000,Z7231,Z289⟩,⟨Z1079,Z4852,Z1079,Z1079⟩,⟨Z1954,Z5432,Z1954,Z1954⟩,⟨(R Z2851 u63 63),Z6200,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z470,Z4255,Z7641,Z470⟩,⟨(R u84 Z1225 84),(R (R Z4965 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2188 u122 122),(R (R Z5558 u63 63) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3059 121),Z6580,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z618,Z4428,Z618,Z618⟩,⟨Z1455,(R Z5227 u109 109),Z1455,Z1455⟩,⟨(R Z2318 u46 46),Z5744,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3489,Z6775,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,Z7022,(R u1 Z37 1)⟩,⟨Z932,(R (R Z4750 u63 63) u127 127),Z932,Z932⟩,⟨(R u36 Z1819 36),Z5349,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2664,Z5976,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z316 7),Z4044,Z7283,(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),(R (R Z4879 u109 109) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),Z5462,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2904 u64 64),Z6268,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z490,Z4294,Z7728,Z490⟩,⟨(R u121 Z1279 121),Z5005,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,(R Z5600 u109 109),Z2236,Z2236⟩,⟨(R u62 Z3188 62),Z6640,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u80 Z679 80),Z4544,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u62 Z1510 62),Z5258,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5770 u117 117),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3546,Z6854,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,Z7067,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),(R Z4791 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1835 36),(R (R Z5381 u63 63) u127 127),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6040,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4092 u109 109),Z7367,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1161 71),Z4921,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,(R Z5483 u109 109),Z2076,Z2076⟩,⟨(R u57 Z2938 57),Z6404,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z535,Z4328,Z7798,Z535⟩,⟨(R u28 Z1347 28),Z5054,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2252,Z5622,Z2252,Z2252⟩,⟨Z3335,Z6695,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z797 80),Z4594,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1580,(R (R Z5284 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u80 Z2498 80),(R (R Z5801 u63 63) u127 127),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3609,Z6875,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,Z7165,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1034,(R (R Z4812 u63 63) u127 127),Z1034,Z1034⟩,⟨Z1895,(R (R Z5402 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u62 Z2781 62),Z6108,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4214,Z7563,(R u65 Z422 65)⟩,⟨(R Z1204 u20 20),Z4939,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2136,Z5506,Z2136,Z2136⟩,⟨(R u121 Z2963 121),Z6476,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4367 u63 63) u127 127),Z7830,(R u80 Z573 80)⟩,⟨(R u28 Z1395 28),Z5208,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2278,(R Z5648 u117 117),Z2278,Z2278⟩,⟨Z3386,Z6739,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R u114 Z2608 114) u122 122),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3666,Z6896,Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41920 ok41920)
