import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31599 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 8633995055385167888428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 936836691275677728) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7453376422963449479230) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 837769594302578742) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531386436) (lf 6493920523659648335884) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7584194667)) (node (node (lf 117110136348821) (lf 92369177608216) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833321) (lf 126458065109076) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 8781559987581718446100) (lf 14430150867) (lf 14430150867)) (lf 974947)) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 8120508441) (lf 981902373222563926) (lf 8120508441) (lf 8120508441)) (node (lf 1794139) (lf 7674701306558673305632) (lf 1794139) (lf 1794139)) (lf 3293443))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 100617059377319) (lf 1035922480349102124) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583311200390) (lf 1071971068376105040) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214782563297027211302) (lf 936857580050448454) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731785) (lf 3359091) (lf 2214731785) (lf 2214731785)) (node (lf 59926403964965) (lf 963870382527004726) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449747535) (lf 7453232280287582666764) (lf 7449747535) (lf 7449747535)) (lf 69826572574767)) (node (node (lf 819738705199775878) (lf 119856968712216) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282388643) (lf 15704342628) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486509076) (lf 7453277321781414592534) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 135255098540210)) (node (node (lf 2214846487) (lf 9371999917527620468764) (lf 2214846487) (lf 2214846487)) (node (lf 1532085) (lf 1008926171352268890) (lf 1532085) (lf 1532085)) (node (lf 1826911) (lf 7453367401470543560740) (lf 1826911) (lf 1826911)) (lf 3260687))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 12080414772) (lf 26940786663433) (lf 26940786663433)) (node (lf 663621) (lf 7453223270889304653832) (lf 663621) (lf 663621)) (lf 6913040425)) (node (node (lf 7674638256168252833928) (lf 3359103) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 8781559983183671934988) (lf 16040714439) (lf 16040714439)) (lf 132507192058031)) (node (node (lf 2214797333) (lf 9371909843336049639448) (lf 2214797333) (lf 2214797333)) (node (lf 3691405351) (lf 981896877006602316) (lf 3691405351) (lf 3691405351)) (node (lf 122609976631495) (lf 738675007189975066) (lf 122609976631495) (lf 122609976631495)) (lf 17114783959)) (node (node (lf 10625756950164884652048) (lf 131952670539816) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911309487) (lf 1053965466160939104) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862871) (lf 8191264187117543702566) (lf 140202833862871) (lf 140202833862871)) (lf 3244315))) (node (node (node (lf 81000833945388945089052676) (lf 3359067) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792726454291169416) (lf 963869284357554228) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129206509478091) (lf 882780299661443080) (lf 129206509478091) (lf 129206509478091)) (lf 59930565173291)) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 102262635266106) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 747678907909849108) (lf 123709085556881) (lf 123709085556881)) (lf 7584211053)) (node (node (lf 87971199090824) (lf 8633850931400998748188) (lf 87971199090824) (lf 87971199090824)) (node (lf 135801968320663) (lf 963886876543598676) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 8191264180520473935898) (lf 6510288983) (lf 6510288983)) (lf 14093884496544902529086)) (node (node (lf 6644129827) (lf 7527091331768779194412) (lf 6644129827) (lf 6644129827)) (node (lf 13624713411) (lf 1144042956669255786) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 7453340386469849055280) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195173)))) (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 954857687056285740) (lf 99517145063587) (lf 99517145063587)) (node (lf 14228750533) (lf 909818392448942118) (lf 14228750533) (lf 14228750533)) (node (lf 1053968771877191842) (lf 7674755366246876266558) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1187975) (lf 3539301) (lf 1187975) (lf 1187975)) (node (lf 129205167055019) (lf 119858981978166) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724082885) (lf 7453151215494289850380) (lf 114912724082885) (lf 114912724082885)) (lf 7584194661)) (node (node (lf 954862087519273109) (lf 8043591147639215128600) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8855234388183685070992) (lf 139652204838996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698602707) (lf 6272586621870053474326) (lf 14698602707) (lf 14698602707)) (lf 1007699)) (node (node (lf 18143888187405) (lf 8043735265026314502172) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405189057927249944) (lf 1008923970986836054) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 12765696389844703002698) (lf 7453376406470775062560) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3162431) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 1080958476622889004) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 630578720528236552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941383) (lf 1071967769371279434) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5436088337) (lf 3539315) (lf 5436088337) (lf 5436088337)) (node (lf 11068532859376786292748) (lf 1053942375477182518) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989319) (lf 7453277316283856453644) (lf 6375989319) (lf 6375989319)) (lf 69826438291535)) (node (node (lf 963870385950048390) (lf 128653061865496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 6863008549520194945170) (lf 15436021862) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117112082825364) (lf 7674701301061115166742) (lf 117112082825364) (lf 117112082825364)) (lf 958517)) (node (node (lf 4228112411) (lf 98967321215016) (lf 4228112411) (lf 4228112411)) (node (lf 1482909) (lf 9371981937213971415130) (lf 1482909) (lf 1482909)) (node (lf 69825498701911) (lf 8191264186018032074788) (lf 69825498701911) (lf 69825498701911)) (lf 3195157))) (node (node (node (lf 83572548509830) (lf 3457357) (lf 83572548509830) (lf 83572548509830)) (node (lf 2751782921) (lf 12080578612) (lf 2751782921) (lf 2751782921)) (node (lf 565257) (lf 7453277314084833198088) (lf 565257) (lf 565257)) (lf 843817)) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 918836585276473402) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434573) (lf 7010438369321756573716) (lf 62127843434573) (lf 62127843434573)) (lf 131407411994831)) (node (node (lf 2214797321) (lf 9371927857734559154200) (lf 2214797321) (lf 2214797321)) (node (lf 3691307031) (lf 1053954470105088076) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068439) (lf 765696604954247194) (lf 135804653068439) (lf 135804653068439)) (lf 16577650871)) (node (node (lf 88521156264080) (lf 1080956277062664232) (lf 88521156264080) (lf 88521156264080)) (node (lf 105015844192430) (lf 1080990361923141732) (lf 105015844192430) (lf 105015844192430)) (node (lf 140202699612367) (lf 7231979454286396899370) (lf 140202699612367) (lf 140202699612367)) (lf 3375389))) (node (node (node (lf 112711552868493) (lf 3490139) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768366002312) (lf 8634085131775761973300) (lf 96768366002312) (lf 96768366002312)) (node (lf 120410416439491) (lf 7674755336560062316552) (lf 120410416439491) (lf 120410416439491)) (lf 109412288176133265261609034)) (node (node (lf 46732801155093) (lf 1106020) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 9371999934020294885434) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 792714904183635988) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7584194641)) (node (node (lf 50031738724379) (lf 100066027552796) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986125593821334) (lf 1008922872817385556) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973401625) (lf 1071941381092212762) (lf 5973401625) (lf 5973401625)) (lf 140204310388927)) (node (node (lf 15235063971) (lf 837764096744439852) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 666609718516678668) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 7453376415266868084784) (lf 123710025113761) (lf 123710025113761)) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 98967590576290) (lf 8634058105779951190060) (lf 98967590576290) (lf 98967590576290)) (node (lf 6912925767) (lf 909823890007081008) (lf 6912925767) (lf 6912925767)) (node (lf 7315693637) (lf 936853182003937342) (lf 7315693637) (lf 7315693637))) (node (node (lf 1695879) (lf 3441003) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 128655075131446) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114362968260804) (lf 8781316788803793485836) (lf 114362968260804) (lf 114362968260804)) (lf 7315693613)) (node (node (lf 84023517438318590189256710) (lf 819738703118647320) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 14362280022) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 8191048005539336503318) (lf 14698569875) (lf 14698569875)) (lf 679987)) (node (node (lf 1279039888305586188) (lf 981870488727535644) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11585104751532957909034) (lf 1144031961552814166) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066955) (lf 8191264183819008819232) (lf 122610245066955) (lf 122610245066955)) (lf 3178765))) (node (node (node (lf 73735) (lf 3309887) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 102266661453876) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4765294601) (lf 5682272789415183171592) (lf 4765294601) (lf 4765294601)) (lf 1108016365720846534)) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 11879686315) (lf 1035927977907241014) (lf 11879686315) (lf 11879686315)) (node (lf 14027448523) (lf 855760900920426508) (lf 14027448523) (lf 14027448523)) (lf 110621361578709332299202606)) (node (node (lf 1677910037) (lf 7822338305145354944536) (lf 1677910037) (lf 1677910037)) (node (lf 3557072917) (lf 139653681234026) (lf 3557072917) (lf 3557072917)) (node (lf 48934106587159) (lf 7674755344256643710998) (lf 48934106587159) (lf 48934106587159)) (lf 8121147447)) (node (node (lf 6375858207) (lf 8633895973994342301736) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148511) (lf 9372026973210245202010) (lf 34638576148511) (lf 34638576148511)) (node (lf 105784551419033653416149022) (lf 7453250308979743342630) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162391))) (node (node (node (lf 221195) (lf 3375445) (lf 221195) (lf 221195)) (node (lf 3288670217) (lf 8486421107193269551156) (lf 3288670217) (lf 3288670217)) (node (lf 729097) (lf 7305766411889671651336) (lf 729097) (lf 729097)) (lf 8120999977)) (node (node (lf 12013707411) (lf 810731504870522904) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 954865383637680186) (lf 4228243495) (lf 4228243495)) (node (lf 7583965261) (lf 693635712381304852) (lf 7583965261) (lf 7583965261)) (lf 140203773452463)) (node (node (lf 88520954929301) (lf 83570937593880) (lf 88520954929301) (lf 88520954929301)) (node (lf 30239992635415) (lf 8634112166567665778764) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 7453340374375221149722) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1007723)) (node (node (lf 123156108083344) (lf 1080956277599633448) (lf 123156108083344) (lf 123156108083344)) (node (lf 1144019321196298414) (lf 1144042956669141092) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1144037465621479630) (lf 8781505956480817807402) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3490077))) (node (node (node (lf 918828892453732493) (lf 3244383) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 58827831877675) (lf 1144013269855141940) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053955576194228418) (lf 936823495189987336) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 131407411962027)) (node (node (lf 83418980840614172431630340) (lf 16107233392) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11215841098488869093392) (lf 13691027532) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080987069898653840) (lf 8191210134026410508308) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16175186096)) (node (node (lf 85232590831888008332066826) (lf 112160655638556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691421721) (lf 1080980466318475348) (lf 3691421721) (lf 3691421721)) (node (lf 53332287332377) (lf 747685504979615776) (lf 53332287332377) (lf 53332287332377)) (lf 140204243140798)) (node (node (lf 12013887651) (lf 123156845821996) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 909804098797781004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709957996704) (lf 8191264192615101841456) (lf 123709957996704) (lf 123709957996704)) (lf 3309863)))) (node (node (node (node (lf 1597603) (lf 3178809) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 1008900882584829996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118211393151171) (lf 999903578733396030) (lf 118211393151171) (lf 118211393151171)) (node (lf 7449927719) (lf 891820484265033796) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 918834386253217846) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 693631314334793740) (lf 1695823) (lf 1695823)) (lf 69826572574827)) (node (node (lf 100615582834835) (lf 837753101628162072) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550840499) (lf 139652607492186) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 738672808166719510) (lf 48933972254741) (lf 48933972254741)) (lf 2023603)) (node (node (lf 10805813389) (lf 85769960849436) (lf 10805813389) (lf 10805813389)) (node (lf 12819325083) (lf 9372026971011221946454) (lf 12819325083) (lf 12819325083)) (node (lf 122060489244826) (lf 7453250307880231714852) (lf 122060489244826) (lf 122060489244826)) (lf 3293453))) (node (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (node (lf 2751782949) (lf 116560312827956) (lf 2751782949) (lf 2751782949)) (node (lf 729159) (lf 7453178234893030866952) (lf 729159) (lf 729159)) (lf 1108016365720617126)) (node (node (lf 14026940553) (lf 3441021) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 116560715481146) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 891789697939456012) (lf 13893198023) (lf 13893198023)) (lf 132507192090831)) (node (node (lf 1677910025) (lf 954846691940007960) (lf 1677910025) (lf 1677910025)) (node (lf 99517816152213) (lf 8486457149184428113996) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 999881586957287446) (lf 52232641372183) (lf 52232641372183)) (lf 7986798679)) (node (node (lf 53328528777241) (lf 116559507521576) (lf 53328528777241) (lf 53328528777241)) (node (lf 11732412989545260630046) (lf 123153356193888) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195735) (lf 7453367402570055188518) (lf 123710025195735) (lf 123710025195735)) (lf 3293463))) (node (node (node (lf 42333143965709) (lf 3359063) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318121824421) (lf 8043735278220454035508) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291233317385855918090) (lf 8781505937789120135176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 991273)) (node (node (lf 14161207443) (lf 954848891969896476) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 9371927876426256826426) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 7305649324896429572116) (lf 123709085573325) (lf 123709085573325)) (lf 9372026984762365821102)) (node (node (lf 720660063086346376) (lf 6715371533333206204444) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841239) (lf 1080976068808933452) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348821) (lf 7453376403172240179226) (lf 53332287348821) (lf 53332287348821)) (lf 2089087)) (node (node (lf 2886000675) (lf 810742497637990444) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1053968764695822438) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 909820589123387434) (lf 53332690018385) (lf 53332690018385)) (lf 3244321))) (node (node (node (lf 385041) (lf 3375457) (lf 385041) (lf 385041)) (node (lf 90068884532266470469812234) (lf 1080962874669400116) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1679437) (lf 5903624713299868942348) (lf 1679437) (lf 1679437)) (lf 130857656139946)) (node (node (lf 117110136283283) (lf 1144034160575987719) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524526761) (lf 117661971955796) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704933443) (lf 891794095985967124) (lf 5704933443) (lf 5704933443)) (lf 974965)) (node (node (lf 102265051635858) (lf 123155772080156) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120623129) (lf 1035944470581657684) (lf 8120623129) (lf 8120623129)) (node (lf 8120967257) (lf 792721501253402656) (lf 8120967257) (lf 8120967257)) (lf 3187075)) (node (node (lf 29139809902627) (lf 131952938975276) (lf 29139809902627) (lf 29139809902627)) (node (lf 5704884293) (lf 84670650449946) (lf 5704884293) (lf 5704884293)) (node (lf 7181475939) (lf 7305793463174249873470) (lf 7181475939) (lf 7181475939)) (lf 3244331))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 8855355984270085161004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 116561924366530) (lf 909817292534661156) (lf 116561924366530) (lf 116561924366530)) (node (lf 15504007331) (lf 7674737351848366751806) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 3424613) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 112162400469046) (lf 129204227498147) (lf 129204227498147)) (node (lf 12249124497688531386380) (lf 7010429357724455305228) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7315742821)) (node (node (lf 810733705035423890) (lf 774702706844860440) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 132503030833297) (lf 128657088397396) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 936830092259754004) (lf 14698586323) (lf 14698586323)) (lf 974931)) (node (node (lf 18143888236565) (lf 10469965852) (lf 18143888236565) (lf 18143888236565)) (node (lf 1405152774043533336) (lf 8855419057754612645974) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 52232909905947) (lf 855771896036704288) (lf 52232909905947) (lf 52232909905947)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 3473723) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 8855491092258906521644) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035941177349128326) (lf 1071978764957499486) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526599) (lf 936859779073704010) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473609) (lf 3424627) (lf 3288473609) (lf 3288473609)) (node (lf 59926403964941) (lf 963870383869182006) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302214727) (lf 747674509863337996) (lf 5302214727) (lf 5302214727)) (lf 69826438324327)) (node (node (lf 963853893275631750) (lf 123155503644696) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12282388627) (lf 16107044964) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 792716003695263766) (lf 117112149942421) (lf 117112149942421)) (lf 991349)) (node (node (lf 4228128799) (lf 1080949680529866780) (lf 4228128799) (lf 4228128799)) (node (lf 1532077) (lf 119854821310554) (lf 1532077) (lf 1532077)) (node (lf 53332690034775) (lf 7453376408669798318116) (lf 53332690034775) (lf 53332690034775)) (lf 3293455))) (node (node (node (lf 79790579942186610048679940) (lf 3244363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670247) (lf 126455917625396) (lf 3288670247) (lf 3288670247)) (node (lf 5436383241) (lf 7453232278088559411208) (lf 5436383241) (lf 5436383241)) (lf 8121098343)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 131953878499386) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 936825694213242892) (lf 16040845519) (lf 16040845519)) (lf 140203907735759)) (node (node (lf 1677893641) (lf 8265123213309972791320) (lf 1677893641) (lf 1677893641)) (node (lf 3691405335) (lf 1008918473428697164) (lf 3691405335) (lf 3691405335)) (node (lf 118211661586583) (lf 7453232287984164061210) (lf 118211661586583) (lf 118211661586583)) (lf 17114783927)) (node (node (lf 10625756950164884619280) (lf 11275272232) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866551) (lf 1080987063925211232) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862863) (lf 8781559997477323096102) (lf 140202833862863) (lf 140202833862863)) (lf 3277083))) (node (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768366002340) (lf 981883681524891700) (lf 96768366002340) (lf 96768366002340)) (node (lf 120410282221763) (lf 7453376393276635529224) (lf 120410282221763) (lf 120410282221763)) (lf 59930564976683)) (node (node (lf 15944596496403) (lf 12483354682) (lf 15944596496403) (lf 15944596496403)) (node (lf 16040452267) (lf 1144016568390025274) (lf 16040452267) (lf 16040452267)) (node (lf 132505178579089) (lf 7453250299084138692628) (lf 132505178579089) (lf 132505178579089)) (lf 7584211025)) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (node (lf 855784546461073558) (lf 981901275053113428) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769431) (lf 8781559990880253329434) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544902398014)) (node (node (lf 11208532131) (lf 819749696892747820) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1144046255204139120) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 855780692129726512) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227941)))) (node (node (node (node (lf 548899) (lf 3260721) (lf 548899) (lf 548899)) (node (lf 810742502202319010) (lf 8634040091381441675308) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 909820591069544490) (lf 1630279) (lf 1630279)) (node (lf 7315693667) (lf 909831584239665214) (lf 7315693667) (lf 7315693667))) (node (node (lf 1433745) (lf 3424615) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 123157516910646) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082829) (lf 7674512144379207122956) (lf 114912724082829) (lf 114912724082829)) (lf 7584194637)) (node (node (lf 1237015) (lf 810731503863889944) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328720) (lf 119861129461846) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 7010456384819777716246) (lf 14430134467) (lf 14430134467)) (lf 1007667)) (node (node (lf 1279039888305635348) (lf 954848890963263516) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1531963) (lf 8855446079352376918102) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 891800693055733792) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3211583) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 1144008871808794668) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436399685) (lf 7010429355525432049672) (lf 5436399685) (lf 5436399685)) (node (lf 135805726941351) (lf 1071971067906162768) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5436219409) (lf 3252619) (lf 5436219409) (lf 5436219409)) (node (lf 11068532857727317475340) (lf 1080963973644058678) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 792710506137124876) (lf 7449731143) (lf 7449731143)) (lf 110621361578709332567834670)) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 855766398478565398) (lf 117112082825364) (lf 117112082825364)) (lf 2023543)) (node (node (lf 6375596059) (lf 810740299956912168) (lf 6375596059) (lf 6375596059)) (node (lf 1417373) (lf 1053962167626055770) (lf 1417373) (lf 1417373)) (node (lf 52232909938767) (lf 8781559996377811468324) (lf 52232909938767) (lf 52232909938767)) (lf 3227925))) (node (node (node (lf 92368641532038) (lf 3490125) (lf 92368641532038) (lf 92368641532038)) (node (lf 3288670245) (lf 139650057355316) (lf 3288670245) (lf 3288670245)) (node (lf 729169) (lf 792708307113869320) (lf 729169) (lf 729169)) (lf 8121098341)) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 918836586618650682) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 7453160227091591118868) (lf 6510223439) (lf 6510223439)) (lf 131407411994799)) (node (node (lf 48930482233353) (lf 1008889887468552216) (lf 48930482233353) (lf 48930482233353)) (node (lf 7986405415) (lf 1080976068271964236) (lf 7986405415) (lf 7986405415)) (node (lf 135804116066455) (lf 7453277323980437848090) (lf 135804116066455) (lf 135804116066455)) (lf 1144050110474928310)) (node (node (lf 1008894837687255184) (lf 92367030616104) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 139650796044470) (lf 126451891093604) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699579599) (lf 7453340383171314171946) (lf 140202699579599) (lf 140202699579599)) (lf 3391773))) (node (node (node (lf 94568470151309) (lf 3539291) (lf 94568470151309) (lf 94568470151309)) (node (lf 96768365985928) (lf 1008905280631341108) (lf 96768365985928) (lf 96768365985928)) (node (lf 129206509461699) (lf 909801897425715208) (lf 129206509461699) (lf 129206509461699)) (lf 109412288176133265261412394)) (node (node (lf 46732801187861) (lf 15436144742) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 1080966173204283450) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118928) (lf 7231979442191768993812) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 7583965233)) (node (node (lf 32437673615379) (lf 102265050841116) (lf 32437673615379) (lf 32437673615379)) (node (lf 1107989974220062870) (lf 9371954912317672259668) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882073) (lf 7453223284083444187168) (lf 66526426882073) (lf 66526426882073)) (lf 140203773386943)) (node (node (lf 11476983971) (lf 9371783753541599313964) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 738667312957390860) (lf 15235342531) (lf 15235342531)) (node (lf 15101313232) (lf 891809489148756016) (lf 15101313232) (lf 15101313232)) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3473717) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 981879284820557868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151012419) (lf 909831586185822270) (lf 56630151012419) (lf 56630151012419)) (node (lf 6778560549) (lf 8781587032269226901566) (lf 6778560549) (lf 6778560549))) (node (node (lf 1695919) (lf 3457387) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 131953610063926) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114362968260748) (lf 7453160222693544607756) (lf 114362968260748) (lf 114362968260748)) (lf 7315497005)) (node (node (lf 84023517546404981246148614) (lf 102264782405656) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 139652339056726) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 7453205264187376533526) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 111830139851395718072385586)) (node (node (lf 88521223397525) (lf 8634085118581622439964) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751532957909018) (lf 1035945570093285462) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245066907) (lf 8781559994178788212768) (lf 122610245066907) (lf 122610245066907)) (lf 3195149))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 7822257255745224917044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352519) (lf 7010438362724686807048) (lf 5973352519) (lf 5973352519)) (lf 1108016365720846502)) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (node (lf 11611234469) (lf 1053942376416755766) (lf 11611234469) (lf 11611234469)) (node (lf 14027448519) (lf 8191210129628363997196) (lf 14027448519) (lf 14027448519)) (lf 110621361574202983892762670)) (node (node (lf 18143619768329) (lf 918817894920978456) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363716796102272647188) (lf 16107110512) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232775721031) (lf 909809594007109654) (lf 52232775721031) (lf 52232775721031)) (lf 8523800679)) (node (node (lf 1318945) (lf 819747499211669544) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 1144034160576233562) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 7453277330577507614758) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211543))) (node (node (node (lf 352267) (lf 3424597) (lf 352267) (lf 352267)) (node (lf 401449) (lf 8633995059783214399540) (lf 401449) (lf 401449)) (node (lf 1663051) (lf 7453340364479616499720) (lf 1663051) (lf 1663051)) (lf 827433)) (node (node (lf 14161191059) (lf 954846692946640920) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 963872582892437562) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 7453205263087864905748) (lf 62128917192781) (lf 62128917192781)) (lf 9372026984762366017742)) (node (node (lf 84122774184073) (lf 1053925883742339096) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307581975) (lf 1035940072535146572) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108003719927611542) (lf 855768597501820954) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1007707)) (node (node (lf 1335331) (lf 98967589650476) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 131949449314404) (lf 1597507) (lf 1597507)) (node (lf 1144037465621446862) (lf 7453367404769078444074) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3522845))) (node (node (node (lf 112161730035853) (lf 3277151) (lf 112161730035853) (lf 112161730035853)) (node (lf 90067113590792198824411146) (lf 8634112153373526245428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173398221003) (lf 999873890375893000) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 131407411765419)) (node (node (lf 99516071190675) (lf 983047) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 128656551526476) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 7453367392674450538516) (lf 1728595) (lf 1728595)) (lf 132507124760752)) (node (node (lf 85232590957989897477251082) (lf 116558702215196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120623157) (lf 116556286427220) (lf 8120623157) (lf 8120623157)) (node (lf 8120901717) (lf 7453250305681208459296) (lf 8120901717) (lf 8120901717)) (lf 140203706269886)) (node (node (lf 15235113123) (lf 11543543852) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 909811794976522266) (lf 1613893) (lf 1613893)) (node (lf 15101198496) (lf 8781560002974881234992) (lf 15101198496) (lf 15101198496)) (lf 3326247)))) (node (node (node (node (lf 106663500726406) (lf 3227961) (lf 106663500726406) (lf 106663500726406)) (node (lf 88859811120685952352403462) (lf 1053936877919043628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486173379) (lf 936857581996605510) (lf 127007486173379) (lf 127007486173379)) (node (lf 7986798631) (lf 936856480538820676) (lf 7986798631) (lf 7986798631))) (node (node (lf 2214731789) (lf 3309935) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 918834387595395126) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 7453205258689818394636) (lf 5436465227) (lf 5436465227)) (lf 69826572574823)) (node (node (lf 118207768879251) (lf 112160387203096) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170915) (lf 15033204832) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623812) (lf 7453232285785140805654) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1859795)) (node (node (lf 10537312397) (lf 8634112140179386712092) (lf 10537312397) (lf 10537312397)) (node (lf 105015911276715) (lf 1144031961552978006) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489179290) (lf 792723700276658212) (lf 122060489179290) (lf 122060489179290)) (lf 3162383))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 117659824472116) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973270537) (lf 693629115311538184) (lf 5973270537) (lf 5973270537)) (lf 9076870067985174806694)) (node (node (lf 11879587985) (lf 3473789) (lf 11879587985) (lf 11879587985)) (node (lf 11879686285) (lf 123157785346106) (lf 11879686285) (lf 11879686285)) (node (lf 14966972619) (lf 7674755338759085572108) (lf 14966972619) (lf 14966972619)) (lf 132507192090799)) (node (node (lf 48929945346057) (lf 8043744270026546003992) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148056213) (lf 8855392030659290234956) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038939215151174) (lf 7453205266386399789082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986798647)) (node (node (lf 53328528777233) (lf 117659019165736) (lf 53328528777233) (lf 53328528777233)) (node (lf 11732696719070832476190) (lf 1144037459110953056) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025195727) (lf 7453376409769309945894) (lf 123710025195727) (lf 123710025195727)) (lf 3326231))) (node (node (node (lf 42333143932933) (lf 3408215) (lf 42333143932933) (lf 42333143932933)) (node (lf 92919941079177) (lf 954862083760619572) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233317385788735498) (lf 7305793433487435923464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1925227)) (node (node (lf 12013756563) (lf 11543085063) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 1008908577824047162) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595533) (lf 7453223277486374420500) (lf 132505178595533) (lf 132505178595533)) (lf 9372026984762097385646)) (node (node (lf 87971199107220) (lf 92369446043676) (lf 87971199107220) (lf 87971199107220)) (node (lf 100617327796375) (lf 1144026463994839116) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 891797394520850458) (lf 5973401685) (lf 5973401685)) (lf 69826975227999)) (node (node (lf 3422871587) (lf 8633886968994110799916) (lf 3422871587) (lf 3422871587)) (node (lf 6644359235) (lf 1080990362460094566) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018337) (lf 8191264189316566958122) (lf 53332690018337) (lf 53332690018337)) (lf 3277089))) (node (node (node (lf 647185) (lf 3408225) (lf 647185) (lf 647185)) (node (lf 90068884532267569981440010) (lf 1144013269855305780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 6051198665889813790732) (lf 44535388921869) (lf 44535388921869)) (lf 130857655943338)) (node (node (lf 99516339658901) (lf 6862891440528599253016) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 119860995244116) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 8191246162823429537812) (lf 5704933395) (lf 5704933395)) (lf 958563)) (node (node (lf 119857237680274) (lf 10469802012) (lf 119857237680274) (lf 119857237680274)) (node (lf 3557105689) (lf 1053958869091172436) (lf 3557105689) (lf 3557105689)) (node (lf 6510288921) (lf 7231979448788838760480) (lf 6510288921) (lf 6510288921)) (lf 3195139)) (node (node (lf 29140078370853) (lf 11543707692) (lf 29140078370853) (lf 29140078370853)) (node (lf 6778626117) (lf 855771897982861344) (lf 6778626117) (lf 6778626117)) (node (lf 7181492323) (lf 7453367415764194721854) (lf 7181492323) (lf 7181492323)) (lf 3260715))))) (node (node (node (node (node (lf 155659) (lf 3178801) (lf 155659) (lf 155659)) (node (lf 88255274414891845003001860) (lf 918828890037256236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13691822274) (lf 909817292937314340) (lf 13691822274) (lf 13691822274)) (node (lf 15772442819) (lf 891817185730150462) (lf 15772442819) (lf 15772442819))) (node (node (lf 647215) (lf 3457381) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 116560447045686) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124496039062568972) (lf 7231790286609372577804) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7315742797)) (node (node (lf 954848893111279762) (lf 6862999526919656341528) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 132503030800529) (lf 131955623329876) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916739) (lf 999880487445659668) (lf 14295916739) (lf 14295916739)) (lf 974899)) (node (node (lf 18143888236557) (lf 139648446742556) (lf 18143888236557) (lf 18143888236557)) (node (lf 11511308763640348606488) (lf 981902374564741206) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 52232909840411) (lf 7453367399271520305184) (lf 52232909840411) (lf 52232909840411)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3506491) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 1053936878858616876) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 5460866824533992112136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526567) (lf 8781587038866296668234) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957257) (lf 3473779) (lf 5435957257) (lf 5435957257)) (node (lf 59926672416781) (lf 9371909859828724056118) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 7453250294686092181516) (lf 6375989323) (lf 6375989323)) (lf 61030076833871)) (node (node (lf 7896026202252887867526) (lf 10201366552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824099) (lf 983140) (lf 12550824099) (lf 12550824099)) (node (lf 14295908548) (lf 7305766419586253045782) (lf 14295908548) (lf 14295908548)) (lf 958565)) (node (node (lf 6375612447) (lf 1144000075715772444) (lf 6375612447) (lf 6375612447)) (node (lf 1532061) (lf 1144034160576069722) (lf 1532061) (lf 1532061)) (node (lf 53332690034767) (lf 7674755351953225105444) (lf 53332690034767) (lf 53332690034767)) (lf 3326223))) (node (node (node (lf 92919001391241) (lf 3342667) (lf 92919001391241) (lf 92919001391241)) (node (lf 2751782921) (lf 128654940913716) (lf 2751782921) (lf 2751782921)) (node (lf 729157) (lf 7453250292487068925960) (lf 729157) (lf 729157)) (lf 925799)) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 12483231802) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 999876089399148556) (lf 1712209) (lf 1712209)) (lf 140203907735727)) (node (node (lf 48929945329673) (lf 8634058094784834912280) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309031) (lf 1008918474770874444) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068487) (lf 747682206444732442) (lf 135804653068487) (lf 135804653068487)) (lf 16577781975)) (node (node (lf 123705863938201) (lf 918826691014000680) (lf 123705863938201) (lf 123705863938201)) (node (lf 140200551866543) (lf 9372026976508780085344) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245099727) (lf 7453277332776530870314) (lf 122610245099727) (lf 122610245099727)) (lf 3293467))) (node (node (node (lf 81000834017453136398098442) (lf 3440987) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 792726454291169416) (lf 8634058110177997701172) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129206375243971) (lf 7674737322161552801800) (lf 129206375243971) (lf 129206375243971)) (lf 61030076801099)) (node (node (lf 29139004497941) (lf 14228185172) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 1035930176930496570) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353681) (lf 765693306419363860) (lf 132506252353681) (lf 132506252353681)) (lf 7584210993)) (node (node (lf 32437673631771) (lf 8043591149838238384156) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107989974220161190) (lf 1008922871475208276) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348761) (lf 936833390794637338) (lf 53332287348761) (lf 53332287348761)) (lf 14093884496544365527102)) (node (node (lf 11476967587) (lf 8633895976193365557292) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 909801899371872264) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457250336) (lf 7453367408067613327408) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260709)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569275629730) (lf 963864886311043116) (lf 94569275629730) (lf 94569275629730)) (node (lf 6912794691) (lf 909820591472197674) (lf 6912794691) (lf 6912794691)) (node (lf 6778806341) (lf 8191264200311683235902) (lf 6778806341) (lf 6778806341))) (node (node (lf 1695889) (lf 3359083) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 12214632502) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 112713566560397) (lf 666609716570521612) (lf 112713566560397) (lf 112713566560397)) (lf 7584194605)) (node (node (lf 47832447000599) (lf 100065759117336) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961229026295952) (lf 123159664394326) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 7453178242589612261398) (lf 14430134419) (lf 14430134419)) (lf 811091)) (node (node (lf 1279039888305635340) (lf 963856090218020892) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576050203) (lf 1008923972329013334) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844702937114) (lf 7674755349754201849888) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260681))) (node (node (node (lf 4630683653) (lf 3244351) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 100067638165556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973270597) (lf 7453151213295266594824) (lf 5973270597) (lf 5973270597)) (node (lf 131407143297191) (lf 1071978764487606360) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731940489) (lf 3449251) (lf 9731940489) (lf 9731940489)) (node (lf 11068532859376786243596) (lf 100063612010550) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 7231979437793722482700) (lf 7449862223) (lf 7449862223)) (lf 110620845065368920025317422)) (node (node (lf 18143619768341) (lf 10201530392) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187621) (lf 131957099724906) (lf 3557187621) (lf 3557187621)) (node (lf 14295793812) (lf 8191210135125922136086) (lf 14295793812) (lf 14295793812)) (lf 8523817079)) (node (node (lf 4228112407) (lf 6863008542915004121128) (lf 4228112407) (lf 4228112407)) (node (lf 102266662387868) (lf 9371999951612480929882) (lf 102266662387868) (lf 102266662387868)) (node (lf 69825364451415) (lf 8191291207615796346916) (lf 69825364451415) (lf 69825364451415)) (lf 3277077))) (node (node (node (lf 92369178402950) (lf 3408207) (lf 92369178402950) (lf 92369178402950)) (node (lf 26940786647049) (lf 7822338320538517733428) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973352457) (lf 8781442887394336833544) (lf 5973352457) (lf 5973352457)) (lf 925797)) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 9371864826031473524794) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 675621313871790100) (lf 62128917192783) (lf 62128917192783)) (lf 140203773485263)) (node (node (lf 5972959257) (lf 9371954879332323426328) (lf 5972959257) (lf 5972959257)) (node (lf 7986405399) (lf 112158239916108) (lf 7986405399) (lf 7986405399)) (node (lf 1108007568553951430) (lf 792718202718519322) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 991321)) (node (node (lf 123156108116120) (lf 1035920281325846568) (lf 123156108116120) (lf 123156108116120)) (node (lf 139650796044462) (lf 1080992560946430052) (lf 139650796044462) (lf 139650796044462)) (node (lf 1008928926708973774) (lf 7674701312056231444522) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440925))) (node (node (node (lf 112160656195725) (lf 3162463) (lf 112160656195725) (lf 112160656195725)) (node (lf 1400875) (lf 1053941275965554740) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 8191264170624869285896) (lf 129207314768067) (lf 129207314768067)) (lf 109412288167125515646877738)) (node (node (lf 83417800140907063963435012) (lf 15435874315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 1144016568390189114) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609906966672) (lf 7453340371076686266388) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507191877809)) (node (node (lf 50031738740763) (lf 7822257242551085383708) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 1035944469373681748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 738678305724858400) (lf 6510288981) (lf 6510288981)) (lf 140204243271902)) (node (node (lf 12013854883) (lf 112161729380396) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 855760903269236748) (lf 14161633475) (lf 14161633475)) (node (lf 15101313184) (lf 7674755358550294872112) (lf 15101313184) (lf 15101313184)) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1008900881242652716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 909831586588475454) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 999903577189843006) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 113261375783046) (lf 3244399) (lf 113261375783046) (lf 113261375783046)) (node (lf 1053944579064422562) (lf 12214796342) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 112713499443340) (lf 675616915825278988) (lf 112713499443340) (lf 112713499443340)) (lf 1957999)) (node (node (lf 84023517546408279848181766) (lf 7822257240352062128152) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959873587) (lf 14630551642) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 720658409657204758) (lf 1744981) (lf 1744981)) (lf 2023651)) (node (node (lf 88521223348365) (lf 1008892086491807772) (lf 88521223348365) (lf 88521223348365)) (node (lf 11585104749883086422042) (lf 1053959968602800214) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 1071944679627096096) (lf 122610245001371) (lf 122610245001371)) (lf 3244301))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 837768494790950964) (lf 1384489) (lf 1384489)) (node (lf 663623) (lf 7453160220494521352200) (lf 663623) (lf 663623)) (lf 1071983720075411622)) (node (node (lf 10805715081) (lf 3391869) (lf 10805715081) (lf 10805715081)) (node (lf 11611234445) (lf 1080963974181027894) (lf 11611234445) (lf 11611234445)) (node (lf 14966989007) (lf 7453367388276404027404) (lf 14966989007) (lf 14966989007)) (lf 132507192090855)) (node (node (lf 2214797335) (lf 8043735262827291246616) (lf 2214797335) (lf 2214797335)) (node (lf 12148170917) (lf 139654083887216) (lf 12148170917) (lf 12148170917)) (node (lf 52232775720983) (lf 8781559988681230073878) (lf 52232775720983) (lf 52232775720983)) (lf 8523800663)) (node (node (lf 18144022470681) (lf 102265856147496) (lf 18144022470681) (lf 18144022470681)) (node (lf 69823216705583) (lf 1035951066443448416) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424395685918) (lf 7231979452087373643814) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227927))) (node (node (node (lf 614411) (lf 3490133) (lf 614411) (lf 614411)) (node (lf 3288670217) (lf 918833288083767348) (lf 3288670217) (lf 3288670217)) (node (lf 58829979623499) (lf 7674701293364533772296) (lf 58829979623499) (lf 58829979623499)) (lf 991345)) (node (node (lf 10403111059) (lf 810733703893778460) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 8634058113476532584506) (lf 7449600047) (lf 7449600047)) (node (lf 7584096337) (lf 720657310145576980) (lf 7584096337) (lf 7584096337)) (lf 9372026984762366017710)) (node (node (lf 88520954929289) (lf 1080947481506611224) (lf 88520954929289) (lf 88520954929289)) (node (lf 65425170161703) (lf 8855491109851092566092) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568553853078) (lf 8191210137324945391642) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1007675)) (node (node (lf 2617548835) (lf 7527082324569524437036) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1144046255204073572) (lf 4765294659) (lf 4765294659)) (node (lf 1144036915530088654) (lf 7453376411968333201450) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3178785))) (node (node (node (lf 139275) (lf 3318163) (lf 139275) (lf 139275)) (node (lf 90068884478223274941366282) (lf 1035926878395613236) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173263995074) (lf 5534689831825006821388) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 129207851638955)) (node (node (lf 117108257235091) (lf 1106040) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914795126800) (lf 131955086458956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 882786896731209748) (lf 5839167571) (lf 5839167571)) (lf 132507124760752)) (node (node (lf 85232590957988797898440714) (lf 117658213859356) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3691323417) (lf 1144030862041186388) (lf 3691323417) (lf 3691323417)) (node (lf 5973385241) (lf 765699903489130528) (lf 5973385241) (lf 5973385241)) (lf 1148553160883421374)) (node (node (lf 8338730055520019054755) (lf 126455380754476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412128323) (lf 909811795379175450) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 936845485422542896) (lf 1859683) (lf 1859683)) (lf 3162411)))) (node (node (node (node (lf 872488965) (lf 3277113) (lf 872488965) (lf 872488965)) (node (lf 100616656707747) (lf 1080958476085919788) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023044291) (lf 936859781019861066) (lf 127008023044291) (lf 127008023044291)) (node (lf 6912794663) (lf 8191291225207982391364) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288473613) (lf 3342703) (lf 3288473613) (lf 3288473613)) (node (lf 59926672416811) (lf 954863183272247350) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465223) (lf 720652912099065868) (lf 5436465223) (lf 5436465223)) (lf 62129856897103)) (node (node (lf 118209782161559) (lf 116558433779736) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170899) (lf 15033368672) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 7453250300183650320406) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1859763)) (node (node (lf 720662262378037388) (lf 1035913684256079900) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911211163) (lf 1008926170010091610) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410617757850) (lf 7231979450987862016036) (lf 120410617757850) (lf 120410617757850)) (lf 3211535))) (node (node (node (lf 1368199) (lf 3260743) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 119858847760436) (lf 2751782949) (lf 2751782949)) (node (lf 581641) (lf 7453205256490795139080) (lf 581641) (lf 581641)) (lf 8121016421)) (node (node (lf 14027071633) (lf 3506557) (lf 14027071633) (lf 14027071633)) (node (lf 11611185293) (lf 12483067962) (lf 11611185293) (lf 11611185293)) (node (lf 16040714443) (lf 909804096448970764) (lf 16040714443) (lf 16040714443)) (lf 140203907735783)) (node (node (lf 5972893719) (lf 8265105198911463276568) (lf 5972893719) (lf 5972893719)) (node (lf 99517749035156) (lf 954875279242330188) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215151126) (lf 720660608680460314) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986667575)) (node (node (lf 10625473221738958618640) (lf 11275108392) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11732696719070564040734) (lf 8634112177562782056544) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862875) (lf 7674755353052736733222) (lf 140202833862875) (lf 140202833862875)) (lf 3162395))) (node (node (node (lf 42334217805837) (lf 3424599) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121824393) (lf 954862085102796852) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813212455107) (lf 7453367386077380771848) (lf 113813212455107) (lf 113813212455107)) (lf 61030211084363)) (node (node (lf 14161240211) (lf 12080701492) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 1008908579166224442) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353743) (lf 738671708655091732) (lf 132506252353743) (lf 132506252353743)) (lf 9372022478413690945710)) (node (node (lf 84122707067016) (lf 8633832917002489233436) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015642742935) (lf 8265105231896812109908) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 7674755346455666966554) (lf 66526426882133) (lf 66526426882133)) (lf 69826438225983)) (node (node (lf 6644097059) (lf 810742498980167724) (lf 6644097059) (lf 6644097059)) (node (lf 97322144410151951708749891) (lf 1144040757646000230) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332689952801) (lf 8781559999676346351658) (lf 53332689952801) (lf 53332689952801)) (lf 3293473))) (node (node (node (lf 385035) (lf 3440993) (lf 385035) (lf 385035)) (node (lf 96218878664867) (lf 102266795671606) (lf 96218878664867) (lf 96218878664867)) (node (lf 59928551710733) (lf 6124985642184786214924) (lf 59928551710733) (lf 59928551710733)) (lf 129207784521898)) (node (node (lf 117108525703317) (lf 85772107743256) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849705) (lf 123159530176596) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107619411) (lf 7674755343157132083220) (lf 6107619411) (lf 6107619411)) (lf 958547)) (node (node (lf 119859250954395) (lf 126454307012636) (lf 119859250954395) (lf 119859250954395)) (node (lf 8120606761) (lf 1080980466855444564) (lf 8120606761) (lf 8120606761)) (node (lf 66526963769369) (lf 7305766425083811184672) (lf 66526963769369) (lf 66526963769369)) (lf 3227907)) (node (node (lf 55528357437477) (lf 139649520484396) (lf 55528357437477) (lf 55528357437477)) (node (lf 6778691653) (lf 909815093511405600) (lf 6778691653) (lf 6778691653)) (node (lf 6913024067) (lf 7674728344649111994430) (lf 6913024067) (lf 6913024067)) (lf 3309867))))) (node (node (node (node (node (lf 286731) (lf 3211569) (lf 286731) (lf 286731)) (node (lf 95119098552483) (lf 954857685714108460) (lf 95119098552483) (lf 95119098552483)) (node (lf 14228693186) (lf 909818392046288934) (lf 14228693186) (lf 14228693186)) (node (lf 15772442787) (lf 8191246185913173721150) (lf 15772442787) (lf 15772442787))) (node (node (lf 81605370723245044590002182) (lf 3506533) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361715875) (lf 117659958689846) (lf 129204361715875) (lf 129204361715875)) (node (lf 12249124497688531337228) (lf 7305577262904345001996) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7315742765)) (node (node (lf 954862087519248530) (lf 98966247473176) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 797232803100295312) (lf 14228062292) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916691) (lf 1071938082557329428) (lf 14295916691) (lf 14295916691)) (lf 1007715)) (node (node (lf 15944730714125) (lf 918820093944234012) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405189058061467672) (lf 9371927891819419615318) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 50033349713947) (lf 882793493800976416) (lf 50033349713947) (lf 50033349713947)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360931) (lf 9371999926323713490988) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035945575865442438) (lf 7453115184498247565320) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 127008828350631) (lf 999910174259609674) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288604689) (lf 3506547) (lf 3288604689) (lf 3288604689)) (node (lf 11068532859376786292772) (lf 1008906378800791606) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731147) (lf 765688908372852748) (lf 7449731147) (lf 7449731147)) (lf 69826438324303)) (node (node (lf 963870386017198214) (lf 126454038577176) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12550824083) (lf 17046683748) (lf 12550824083) (lf 12550824083)) (node (lf 14295908500) (lf 7453340372176197894166) (lf 14295908500) (lf 14295908500)) (lf 958549)) (node (node (lf 2080595991) (lf 774711502937882664) (lf 2080595991) (lf 2080595991)) (node (lf 1482925) (lf 1035947769116541018) (lf 1482925) (lf 1482925)) (node (lf 69825498701915) (lf 909817290588504100) (lf 69825498701915) (lf 69825498701915)) (lf 3178773))) (node (node (node (lf 756688309946753158) (lf 3391821) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 335911) (lf 131953475846196) (lf 335911) (lf 335911)) (node (lf 5973254153) (lf 7010555456314998652936) (lf 5973254153) (lf 5973254153)) (lf 991335)) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412365) (lf 1071933684510818316) (lf 53331750412365) (lf 53331750412365)) (lf 140203773485287)) (node (node (lf 5972893717) (lf 981868289704280088) (lf 5972893717) (lf 5972893717)) (node (lf 4228309015) (lf 1035940071327170636) (lf 4228309015) (lf 4228309015)) (node (lf 122609976533143) (lf 7453250302382673575962) (lf 122609976533143) (lf 122609976533143)) (lf 16577781943)) (node (node (lf 123705863905425) (lf 1035920280117870632) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551833775) (lf 1144037459111116896) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612375) (lf 792726998811541546) (lf 140202699612375) (lf 140202699612375)) (lf 3326235))) (node (node (node (lf 95118293082253) (lf 3473755) (lf 95118293082253) (lf 95118293082253)) (node (lf 92919873962120) (lf 1008905279289163828) (lf 92919873962120) (lf 92919873962120)) (node (lf 129207314784459) (lf 891787498916200456) (lf 129207314784459) (lf 129207314784459)) (lf 61030076604459)) (node (node (lf 46731190542357) (lf 15033491552) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 1053944575440011322) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898670284) (lf 7453277320681902964756) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 62129856716849)) (node (node (lf 32437539397651) (lf 810733702887145500) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220161174) (lf 8634085149367948017748) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901719) (lf 999883785980543002) (lf 8120901719) (lf 8120901719)) (lf 140204310388959)) (node (node (lf 12013838499) (lf 819749698234925100) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 909801899774525448) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 882802289893998640) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 98967322140834) (lf 981879283478380588) (lf 98967322140834) (lf 98967322140834)) (node (lf 6912860231) (lf 909823889604427824) (lf 6912860231) (lf 6912860231)) (node (lf 59930162520101) (lf 8781560010671462629438) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1433735) (lf 3391851) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 126456051843126) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114912724033677) (lf 8191020978444014092300) (lf 114912724033677) (lf 114912724033677)) (lf 7315693645)) (node (node (lf 84022336846697872777953286) (lf 819738701776470040) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 14362116182) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 693636811892932630) (lf 14698569923) (lf 14698569923)) (lf 811059)) (node (node (lf 1279038238836817932) (lf 8634058096983858167836) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 32439015923739) (lf 117655798054998) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696388194831515674) (lf 909815091565248544) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 819754096281436212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 581701) (lf 666607517547266056) (lf 581701) (lf 581701)) (lf 135805189808295)) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 1144014369366769718) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465414) (lf 7453340366678639755276) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 110621361578709332567638062)) (node (node (lf 13745439023113) (lf 139648178307096) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187605) (lf 15704457322) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 7453376400973216923670) (lf 1761367) (lf 1761367)) (lf 8121147479)) (node (node (lf 6375596055) (lf 100066832859176) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 1080983765390327898) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 999889283538681892) (lf 69825364451407) (lf 69825364451407)) (lf 3293461))) (node (node (node (lf 106507) (lf 3342673) (lf 106507) (lf 106507)) (node (lf 335909) (lf 918833286741590068) (lf 335909) (lf 335909)) (node (lf 663561) (lf 7231979435594699227144) (lf 663561) (lf 663561)) (lf 991333)) (node (node (lf 10403094675) (lf 702645113813434392) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 954865382295502906) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 7453178241490100633620) (lf 6510223437) (lf 6510223437)) (lf 140203773452495)) (node (node (lf 5972893705) (lf 1080947480969642008) (lf 5972893705) (lf 5972893705)) (node (lf 34638307680295) (lf 1144026463994675276) (lf 34638307680295) (lf 34638307680295)) (node (lf 999917328870719638) (lf 7231979445490303877146) (lf 999917328870719638) (lf 999917328870719638)) (lf 1040507)) (node (node (lf 123156108116112) (lf 1053934679835361320) (lf 123156108116112) (lf 123156108116112)) (node (lf 139650796011694) (lf 128650914381924) (lf 139650796011694) (lf 139650796011694)) (node (lf 1144037465621479638) (lf 855777393594843178) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3473693))) (node (node (node (lf 112161729937549) (lf 3211615) (lf 112161729937549) (lf 112161729937549)) (node (lf 32438747504683) (lf 98964100382772) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982156300482) (lf 8781559980984648679432) (lf 981897982156300482) (lf 981897982156300482)) (lf 131407411962059)) (node (node (lf 83418980732527781374738436) (lf 16107044871) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695672337) (lf 116561923440716) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670224) (lf 855765298966937620) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16175186128)) (node (node (lf 85231410240267290920763402) (lf 9371783744745506291740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691421737) (lf 1053958868151599188) (lf 3691421737) (lf 3691421737)) (node (lf 66526963769429) (lf 7453232291282698944544) (lf 66526963769429) (lf 66526963769429)) (lf 140204243271870)) (node (node (lf 15235080355) (lf 116559775957036) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 909804098395127820) (lf 15235375299) (lf 15235375299)) (node (lf 123709957996704) (lf 909823887658270768) (lf 123709957996704) (lf 123709957996704)) (lf 3260711)))) (node (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 8634085127377715462188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 104461457096766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 7674737355146901635140) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3260783) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (node (lf 114362968211596) (lf 7453178237092054122508) (lf 114362968211596) (lf 114362968211596)) (lf 62129856929895)) (node (node (lf 84023517546408279781031942) (lf 8633913979596758794264) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 14630715482) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 7453223278585886048278) (lf 46734814781461) (lf 46734814781461)) (lf 2023635)) (node (node (lf 10805813397) (lf 1053928081826021404) (lf 10805813397) (lf 10805813397)) (node (lf 12819325099) (lf 1080981566367072342) (lf 12819325099) (lf 12819325099)) (node (lf 122060489244874) (lf 7453232293481722200100) (lf 122060489244874) (lf 122060489244874)) (lf 3260685))) (node (node (node (lf 581639) (lf 3457347) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 112162266251316) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436399625) (lf 675614716802023432) (lf 5436399625) (lf 5436399625)) (lf 1108012517094375590)) (node (node (lf 11879456905) (lf 3416479) (lf 11879456905) (lf 11879456905)) (node (lf 11879686309) (lf 1144014369366933558) (lf 11879686309) (lf 11879686309)) (node (lf 16040730831) (lf 7453376395475658784780) (lf 16040730831) (lf 16040730831)) (lf 140203907735787)) (node (node (lf 48930482233367) (lf 8265096191712208519192) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170901) (lf 17046683768) (lf 12148170901) (lf 12148170901)) (node (lf 48934106488855) (lf 936831191771381782) (lf 48934106488855) (lf 48934106488855)) (lf 8523800631)) (node (node (lf 53328528793629) (lf 8633913988392851816488) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216705567) (lf 1053965465221365856) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658223678075989245982) (lf 7453340380972290916390) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277079))) (node (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (node (lf 335881) (lf 9371864822732938641460) (lf 335881) (lf 335881)) (node (lf 99740291179273090748661770) (lf 855758701897170952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 925737)) (node (node (lf 12013723795) (lf 10470088732) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 981886981401952314) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487312) (lf 7231862348601457147924) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8855513644349823500462)) (node (node (lf 88520954912905) (lf 1143997876692516888) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841255) (lf 1053954471044661324) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 882790195266093082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 208915397509228)) (node (node (lf 2885984291) (lf 7822230229749414133804) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 139646433427556) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 7674755355251759988778) (lf 1843297) (lf 1843297)) (lf 3211553))) (node (node (node (lf 253969) (lf 3342687) (lf 253969) (lf 253969)) (node (lf 90068884532267570048622602) (lf 9371999930721760002100) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053962173398212802) (lf 5682263784414951669772) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 130857656139978)) (node (node (lf 117108525670547) (lf 983051) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914795094032) (lf 13691191372) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107603027) (lf 7453376399873705295892) (lf 6107603027) (lf 6107603027)) (lf 16174940336)) (node (node (lf 85232590957989897410068490) (lf 119857237147676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120623145) (lf 8634112170965712289876) (lf 8120623145) (lf 8120623145)) (node (lf 66526426865689) (lf 7453277327278972731424) (lf 66526426865689) (lf 66526426865689)) (lf 3162371)) (node (node (lf 1351717) (lf 128654404042796) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 84670247796762) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 999895880608448560) (lf 6913040483) (lf 6913040483)) (lf 3195179)))) (node (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 127004935774371) (lf 94566053871660) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023109831) (lf 999913474338046032) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808136231) (lf 7674755370644922777670) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 3482023) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 954863184614424630) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 7453223273088327909388) (lf 6376005711) (lf 6376005711)) (lf 69826572574799)) (node (node (lf 118209782145171) (lf 117657945423896) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856883) (lf 15435874404) (lf 12550856883) (lf 12550856883)) (node (lf 12544308434414017740820) (lf 765694405930991638) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1728691)) (node (node (lf 2214846491) (lf 1053928082765594652) (lf 2214846491) (lf 2214846491)) (node (lf 855786745484361882) (lf 8855446081551400173658) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 7453340379872779288612) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244303))) (node (node (node (lf 1630343) (lf 3342663) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 123157382692916) (lf 3288670247) (lf 3288670247)) (node (lf 5973352517) (lf 720650713075810312) (lf 5973352517) (lf 5973352517)) (lf 843877)) (node (node (lf 14027202705) (lf 3539325) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 126456320278586) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 8191264172823892541452) (lf 14966972615) (lf 14966972615)) (lf 132507192058063)) (node (node (lf 18143619751945) (lf 963853891194765336) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 963882478497087564) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 7453223280784909303834) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17114783975)) (node (node (lf 87046200935750735069642768) (lf 128654135607336) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 96114251522628260181950494) (lf 1035951067651424352) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025162959) (lf 909818390100131878) (lf 123710025162959) (lf 123710025162959)) (lf 3195163))) (node (node (node (lf 80999653353768227677749252) (lf 3490135) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121808009) (lf 963869283015376948) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416455883) (lf 7674728314962298044424) (lf 120410416455883) (lf 120410416455883)) (lf 61030211084331)) (node (node (lf 7748434236364146507923) (lf 954862086109429812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 1080966172667314234) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353741) (lf 7453232284685629177876) (lf 132506252353741) (lf 132506252353741)) (lf 1974385)) (node (node (lf 87971199107208) (lf 94568469331996) (lf 87971199107208) (lf 87971199107208)) (node (lf 135802505322647) (lf 8634040113371674230868) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603545) (lf 909811793030365210) (lf 48934106603545) (lf 48934106603545)) (lf 14093884496544902529118)) (node (node (lf 3422904355) (lf 100067101294636) (lf 3422904355) (lf 3422904355)) (node (lf 13356277955) (lf 1080992561483350122) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 999892582073565226) (lf 53332287299617) (lf 53332287299617)) (lf 3178789))) (node (node (node (lf 385031) (lf 3490145) (lf 385031) (lf 385031)) (node (lf 129204361732267) (lf 8633913996089433210934) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388872717) (lf 6272559594774731063308) (lf 44535388872717) (lf 44535388872717)) (lf 1071985919098699946)) (node (node (lf 117110136316053) (lf 702645112806801432) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318390276241) (lf 14227898452) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107586627) (lf 909808494495481876) (lf 6107586627) (lf 6107586627)) (lf 1007735)) (node (node (lf 119859250946194) (lf 128653330300956) (lf 119859250946194) (lf 119859250946194)) (node (lf 8120606745) (lf 1144030862041350228) (lf 8120606745) (lf 8120606745)) (node (lf 8120901657) (lf 7453340377673756033056) (lf 8120901657) (lf 8120901657)) (lf 3260675)) (node (node (lf 55528894341157) (lf 918828888695078956) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 909815093914058784) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 882809986475393086) (lf 15772475619) (lf 15772475619)) (lf 3375405))))))
set_option maxRecDepth 524288 in
private def p31599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x349c16280a3048204e47e9c1a71fa30d2476c4fcf8fda22ac4164fcd848a31227e5cfc90b362a227e4c345068e346a7e3cd431aa230e46a58d0d05a209041a980a3027206b476c4845906621127adc8af0f793cbe0068f5b0fe11de605380551e5e177c3bc879a9f8b0314096810e9def031477b404b8072012a7e1c11901bd3cf679e827a8b0f161c7224fa9806a3ea27e0c0b51dd91e863d080869e5f126c7974f7f806a3dfa7dfc0bf1f7b12cc04a4fbb817e12d404a4f199e32018a7dcc23500953b4601d8ed09f6f054c02347ad91321eb241ccee710713ed60c081c89f670a5c1784fb19ece070a77ecefd010d3ebe1658ec29f5b02fc7d54ba988222ea2420c8b110813eae16b80949f530d1410d4303860602527d3c75d0b6d3bfe0438eff02213e9601e82d901293e860d480511f413e8e1a28ec29f4303241a98f309f3f09ec004816e8ccb19947224f9d803a018a7cdcf330ff11e963d280869f3300c409981109f2f1e6c0434ec79d8e08527cac1391db13e0e7c180869f2700c411d802100853e461c683b89f1f3ccc4044f8d891e01b27c5c3df08413e2609980a104820b1476cc0311e1621d43f882130012000c76c4f0b80621e3c3dc8f0a9dfb3bf410c4f878eba0ef27c2c087077a3e0e3d0882f913220ba7c0c297060d3dfe06481a700a60e341a9816f1ee63c043e04ee3801a021c771877a9efb21d43fe4f7b835201447bd483f906620fa7bdc3b902de20c47bcc8750f893c6678c80869eef1e740434f359e6a06f27bacf330f293dce064810e84e70e341394f7189fa168c2c54f6f8b462eea7b6c2db07993dae02982729ed32314410c8b710413d9e78087d89ecb22643fd4f6384ea3d8602f8f5f8ffa21d43cc4f5d81620ae4183484f81620ae403547858f0a213a7adc8750f013d6616c822a9eaf2314431c8b710c53d5678087f88f471e8c0434f5390be22044654e838fea3a0c1784f5184420d927a7c22506c91d8e39a85a90ec53d361b98b2e9e9700e47884f49862a0ecc1c94f47815e3be2026c15500993d1625b80949e870cc41004f41815a01aa79fc2751e7b021c77187f69e7722bc3fa4f3983b2187c10d4f3791561fb279ac7d91e6722ac3c54f2b806a09047954f318066021c77f81169e5f02ac043481f9186207a796c7f71e0e0bca795c01f00853ca645887929e4f3af41794e458e261d5c72288a09e4b23043b14f238e463abc460c7571c8a2302790c0b300d53c7e029803503b23c5413a87eb1e3b22c43fb4efd9dfa1fb278dc0351e293c663cd88af0f211e1604387850f491e7e3cf8086907722ac41d4f178fd23c560ec82149e2706540e44f1182560122787c3d90a72105a786c033003a026409c8ef29e17010c000810e85eb02ac25082f49e13017c17887931e0f22c44034f0589620252781ceff010d3bee77d80869e0322ac3da4eff8f6a3bf6455879e9df71e8473d810e85eb021c37387a305ea1e0e3c1880c9df306540354ef780660cc40988383021e206477ac8af0f613bce0218ebb810e3aec3c34ef191321f0a76aced50fd13bbe0d3810e9ddb00e40244eeb915e1fa2774c039008d3b9e45887be9dcb021c3df8ee391621e723bcc7790faa06fa76fc0530586029c76f4ee1806a08fc10981bd0fd222bc3ea4edf837a021c75d87d49dbb03340904edb8f6e22643f74ed9821e010c76bc7b11dab22bc3c34ed391621ea2768c15500913b3e0eb8ecd866200ac1004ecb8f061fc2764c2e506d1223e46288b7111d3b1e3f880870f061e8a762c2e105213b0e0ec82129d8303540bf4ebf85e23af604388051d7722bc3cd404d8072013275cc4bf0bd53ade35e876e83db07b40f787209d6b06e42f14eb3823a0da2758c16903153abe3968e9e9d5b02f40e74eab8e72104429d4ea9879a024c2e94ea783ce006a752c7370ec53a8e2808ea181fa149a74fc74f0ec53a7626286ee9147228c38947cd8f9a214e45688529d37036c3904e9990d2220441248619186218242cc8c310b1204645688109d2f005400b860889e30b7c14744e789ce02342784e958e4e156c27a851a9d270794159828c9d23151c2a080de9d1f00e405b825f008d0ce619c80d1020539761f38e5c9d1b12e41f384769d170544744c0cd02053a1e7438c71086a319a743c44b08723192742c2f30fd23a0e45788049d0312fc2a385cc905322bc41441cb811a072a73fc03f08461d142104e7d807202d40ab80489cf722643db4e798122006a73bc757110622b445c41e783ce07a4390454f8e8a153c01f84b9084539d601f84b9084139ce25d84769ce302d40aa81c89cdf1bbc37b82dd1cdb130c04a4e6b8e2a1c6c2a84e69896a1732436c8af10d9399e0a880cd020939964fd83a31589398e2f484b509dd398601c80b704be012a72fc0bb0615397625c846e8aab155438b854e9cb715442a787451cb139361f08e4c9cb312cc72bc03f07be108a72ac0390172012a729c5e9096a1742728c0390966108a727c03901720122726c489096211ba725c4b3084139262c48e478eae2184722c8c31165390e17182909c8307ac1464e3f8ea61a4c71ec2a71c771d5c400889f117538e638f8717044a0da22c7c75308aa163a71bc8c3118138d62828507003538ce0f582df04652c362b38579161938c65888561163938be26884d51689) (ReplayFast.packedGroup 6 0x14c0ec838d04f61fdc458879d0ff222ac3f6877d035200d40638fdb030630f40518241003e021c78a800d0932185c1e9840d084636221ddc2c700a607641c6827b0fee22c441588070f3a1fe445587ed035200d401d8c2d014609040438f1505ee0eec24c86170dbe1a743ac8d010db6022c7ef8120a02b0b1c01d8c431a8635bc05181a9071a404c76e8cdea02704fc0c190118f7e06f2801c053058e3c44097900303b2401c0958151201e22ac3fc827b071a30e466790091daa402a807c2c7201b1fb4805c035068a3f34761500981463caa803c199200b02bc0e45003815e014c1638f11025e310c6a18031014606a41c690030256054466f8251003e031c0218787115e1ef43fa816f03023f1a801c03b0242033466f8251003e030c1c681a9014600c405780531fbe075c6cb9001030205bc3e088ab0f16010c0a28dbea00302bc7ffc2bd00d53f7e061838d00a60b1c13d8fdb0fee0604458806b100e3eca788cf111a963f7c6d94ffd807605540904fdf9b8a0b447c8c05103b20e3413d87f7116220ac0d483451f213c460978fdf1e22351c3d88d731ffa32940c2834512d23ffc0a9819c9fff00ec4868141024203346714ffd9ae6029c6a381a9006a0b1c0568345047e0124095815319c6060c0de87d90fb622ac44c87ed101608647f3c64505ed012601d80489e230b1c02981d90f623c447f38c971a760a6c13a87f71162201c11f8ff49ff7027414d81850ff93fe606180cd1fb63fde7fb8185030632227fbcc9b030e334a3fec053071a09ec3fe88750f323f6c000805e9feb0b1c7f44f1183b200d4163803b015a3f9c69d81a3014e0d1411f8ec30fda22ac7888ff09fcf07640298035058e0e3413d87f911561fb41a28fe69f471fe445587ed006a0b1c7d14fe9814e0bc27dac2750ffa21d43cc8fb500bd3f3e1a28fce9fb7014c0d4838d1fb605ba7efc2c71b62350c02981a9071a1ec46b780a71f3e328414d818504ee1ff443a87990f8a3fda7cfc0a7071a06a4163803b015a3f7c14b806b03021efc78881bc8f7f014c3ed87d7113222c43fd87bf1f3d3f7e163838d014e02b40d48053007609dc3fb88b10fae201c41582f11f2208d41ba8fb7037a060c66f4f079e0e1fda7b0cf6104ed1ec601d8155016a0122097c12f0f6236dc6f08d511b96349c16281a703b21edc6bf80a71fbe32bc0c28349026a3b827efcd510f6e35fc05381d90192069c02882c5015a0d2411f81351dc23fbc0ec82c5006a00e413a8f1f0ff21fdc30b88ab11621ed43ce8111010e14bc20a8499084e38023dbc1d90192069c02882c5006a1edc657829b04ea1fe445587ed06923f9a3dbc1d9058a00d41a4823f1d861fbc44c87ed0f6e22ac08787f9026209d467682971e8d1ec63d88d4b1b663714690805103520e3416881d906a63f7a3d8cfeb1fea3fa46a38d1d194a02743d88d73030a04d47f9c1a91ee63d9c0de47b1807202d478887b09fd30b1c02981d91fe63fa46864ff780be00040b74ff383b2014c01a82c706a63fdc1a981d900a600d4163838d1fe609ea7fbcc97053609d47f9cff30ff13fd61638db11a86346c650805303520e34064829b04ee1ff443a87c502de06140c38d6f1fdb39f466f4feb9faa011c6a38d1d0f6204f46ec47b186a63dcc3d888af103208fc1c3874d1bb13be632182f6808f0b1c7f58d0d035a0d4c0238fed1fea029c69d404783b2014c01a80ad007204ac02382351d861fb445587f904ea0a5c09a81311df234ea7fac353035a076401a82c71fda34ec7f88ff391561fb47f34ff180a602b43ec87f9037a09d47f7c1811f293fb60ec8053006a02b411f8ec30fe21fb443a88ab0f721fe40878275018a0a5c77ccef9199d3fae0ec8053058e3fa61c6827b0ff222ac3f68035058e3f247f3c23f1d853dce0d4803506a63dca7eac0ad007236c46a18d1b00a60e340d48fd50156029c6de8d6f1b7e3fa47888fe69fd3346c064838d015a0b1c7f48fc69fcf032401987f90ffa22ac43a87b50f8a04440bb852f0a6a16046e08e698bd239a27eacd1b019236c41c682c71faa04ac7f38fe983023f247bd4fe7807202b40238235058e01ac7e382971d053f5668d8033035236c41c680ad058e3f9c0c08fc71faa1fe27f3cd1b019200cc0d4838d00a605bc3e08fd591561ed47e48f72825f04bc7ea8d509fcb028c02180231bf60a5c037848f1e2f38242268e0a885300d47c584290f0e185c4578f169fc700641084f8b8086008c7c58dfa9fc3003c00b8422825f04bc6d98db11886350c68d8fc91f053f1e02982771f2b0a5c0354f839f0606a401882c71ee61ed4455882d1f213e0e09d8dbe9db316b42d58f83077d04be7e38fc905a200d47ca8c391a96351c68680a30482014c0ec81ad1f123b0c76c8d3b0fda04bc4558ccf0ff23d1c14b82749f2b0b4402881a91f2a0e340ec8fdf84f61fdc458882b1f213e567ca8dc49fbb00fc2144f9585a206a468e8c4504823e527edc7c304f53f662e885d31ecb14242ce47c39eca1f0a7ebc0bd09d53f1e7e38fd503523f247eb8db31b62310c68d82c704a2028c09c8f911e1620c643a88309faf06a41688fcd1fae31246908ca90272026476c4fd785a206a47e78d1d188a3e560518f949f9f0b4401a81a91f223f3c7614f799ef21fc27e6c23f1f993f566db8de118a6)) (q (ReplayFast.packedGroup 6 0x22a60278f9c91470b2c78f489f8eaa3d2244ec74f1d49010e01880428cd71d44335466d8ea219b2334c7510cd116363a9858c8b131d4c2c446158e4a18520b7c05102dd084e01a821280c7013c031427980a609e213ac05304e905c6028817082ef01440bb405f809e017a22bc05508ad105e01b841682e701440b94217806a085a10dc0350435085601a8214843300d410c41178066045a088c0330221044e0198112822b00cc08a410f8066043a22cc05508b10186027806080cb013c03243338e520cca290c7270a41147e393851e8a3b1c9c28e427b80a609ea22dc05508b51d7e3a7875e87231d541c8458b8ea6162a1cac75507290e4e3aa83928a371c9c28d47618e9e1d823b2c74f0ec909de029827682eb01440ba489b80763eda44cc8ad1145222e456888a90bb22b442e4883915a220a440c8b71151211e45b88468f9722dc3e5477d91561df240dc8ab10351f8e45587e28f5722ac3d54835915e3e5a3bbc8af0eed209e41a8826902f20d440b4803906a200a3e9c8350fa521fe440887e90d32204434485f9102217a42ac88110a9212e440884a8fa322043e843dd913e0f72449c89f1125212644f8848910b227c442478191861e02446c8c3111920ce419889c90ef20cc43b487590ea226a3f3c8750fcd21ce44c8872903b226440e47db91321f6a3bdc8b10ef51f8645887e08eaf22fc3ab48b3917a1d5a454c8b50ead229e4598756914b22ec3ab48a191721d5a389c8a90e2521364538712906f2294389478191421c4a257c84d095d0f7641b83dc801b1e04006477f8efe00323bec77d00191dee3bd800c8eef1ddc0064e75814200c479a4e63871a06a416683b8827f00c40cf80a3027e090400f81831e69392e01a8fae9c6703240198eee9003067c400480d807a3d623fac7531ee11d8e3a787628fdb00fc72547e9817a398a115c03d045508ce01e8232845f00f4117422d807a08b2118c03d0461108e01f8422824f00ec0934129807604a2092c03b0249048e01d8122884b00fc2124427807e109a210c03f08411f161f38e748f7b00f471947b5832a055c80247a9815a00e47dc80491a8616ac0568db12016021a3c5c2bd1b2d021e09580ad007236cc16180531d06021c0eb81811ffe365a2d5c0ad1dd90bd637286eb1b8636f4090c2e91e89021e06481a700660bc475f8809101a12644558875012a1ed43e282e9022205c46e1852f0b56160417a8dc11b7a17a42e64049825e021c6db8de11aa2372c162805103b204846bf80a7009232bc14d823f1d0501266f081211afe029c6a8819f1b96076402882c5006a3054609804918a609043c98ced203604ac7058e83052e113470480b31fca01ac3c5818111561f640de47938482029c0cf81d900a20b1401a80c7027e060c00f8f2b0f0e22bc3bb87bd0fd21fd40068793100101266f081211afe029c6a8819f1b9607641628035009204ac0a98ced047e060c0de8ff10fb622ac44c87ed10163f9c78a4049815a0122090cdcb03b235440288de1058a3b746768121195e027414d8025030e3d8a090cd511dba33b40638dcb03b201446f082c5006a305460980af0776314c0518241003e04840958f2b0f0e1e2445788b10eee1fa43fa87a9001a3c5476182750bfa1cec1a08297053a3c4603581810f3703bc27c8e4482433b746768d510776314c00f8de10146031c6e581d900a20b1401d8121002a40140c08e0b028a3cac3c38789115e22c43fa87a904ea03b414b8299065608446cf479382e23c5476182750bfa13fc1c7873b053a39121ddc0af1da1021e0978f110776403416380870f26350c61c8c971a8e34ec120804f0536076413a8f071fe91e4e0d48793006a1e6c6228ca51ae6028c120801d030a052479acf3500851e6e02882c7071a076413d879b04823e8a3cdc2c7187a3fec613479380a20b1c6d88c431ade32841c680a3030a007414d8f60810f403c6a38ca5188a3b746718143030e36c46228241014600d40d48051003e0b1c79587870f121e2c45788b111561e6c3c98809010e018417b847909321b7c2648fd71bad403e1638053201e350c61c8c9703b2028c120829b1d073a0c13a500f80a63b7416381a9071a40840ec827b0ff222ac8075023985a061c613502180a6328466f829b018e061c13b87c302dd3b7601d81511db90eee78883bb201b352c6d98fdf9b8a01441c682d103b23f7a400c051018e060c0b743bb9e2204bc01d82c70776351c6d88c450352028c12088011ae6403467180cd203604ac6ec8345135e2a441309021204602cc2268dd6a04701ac0c08ee10cfa074c80e5021840e407e33e901d8c0a006a80dc0cd203300ec0905017891e13aa806c0a3027e060c79a8f2a900336c412080a3058e02bc400812b02a2338c795878b11562024178900b852e400e0cc806a900336c401d8121019a338c6ec8145068a24323f8c89f10010eee1638f11025e400c1dd812b0fee403461c8d3b014609040d18d5f068a402c3f887e910ea22bc3ee8819038640562bc8386a01b076402982c7071a3f7e13d87f9115640323fbcc4308a236fa1ddd015077630e469d8345029224323cec1a30482028c0ec803500a60b1c09f8f2b0f0e1e2c45788ab0f361fd43ec8809010e09d40e181bd05ee0a5c26681811e4235721ddc03b0f3a3b741dd479d858e) (ReplayFast.packedGroup 6 0x38cc73d87a1093202541e382e91b8612b42508dc11b7a17a47ec4de1867e3c2466f8c0f1bc13c261618f470f6a132c14b8c43025605440518d1b034e3c2c7198f7d1cf609d43c68003008530460218ed71c65021e0438c4304a2021c6218c111bc320ac6cb4c1181460b0c010829903ae303c13a8cdf0ff2132c799812b00851ea63a085c10ed9021e12980470f6a337c0638039015e0b0c04381810776346c0d381310f5201ec0558dbd1b7e0bd460881110a5e14d429b8dc11b7639a43f6850f0b3930463d987b91dce21d40b7838b07920f2c17487590d5e370a607c2c305321e2e0158276810f1ed466f80af05863d04802806d052e055468d8087015636f42478db9005a1e2c13bc1d7066209d40a2c20100931f8c3fc404780920cfc13b8035008e05146f08d4b1b8a303c6088ca9059a0e340d4805103b209ec3fc87fb1e3a3cdc778882f04360efc3998f091aee061404d81730ffa3ddc2d782a30d523c3e460875e9e1337840ec81c119ce0b341c6833f04f61fe479b8213046a3f341b5c0b502ae3ba20e0c18710590516023827700920cfc0a2836b1a8e372c6528d730352061411f81c1188a00740a48e74838332946b98d47030a02740d48051181630347848f0f030a08fc04e82c500063bf415280090352014410c8ec30fd61fbc7758f291dce1f6c402806102e207040de88c30b4a134c0a68f1f91663c6643f85e09e1f08fc7878f15829a3762787c1bd0fb21f7440d8783070e190c4614f09847e0b1401a82131dc21fbc7658eeb02563bb43ed87a3100a02e40e08f091185051613b823f009209dc1b58d47008e32941b1809d0f62311400e81451d961e3c0218ebb829e37620a2cdcb194a0d8c62282c5067e084c10c800903aa3664257814519c6054406681230e920d940cb8338828b02740d48051058a00d40a181451d764022257c181030e338c0a88f0e828b007404e82c51dfa0a940d48c0b181a05143c387890f1e3d6c4148f290f0605c41de80610d5218742574145828a010a257c2f7077a13242d78881095d0dae13b82c5008e012419f81d906d6325c14d8f1504e90dae0ec82c506d63c563fc8f37047e084a3cecf371c950dae13d8275071a0a6c657404784ee011c1b58de11fbe352a1b5c04704ee012419f836b1a8e372c62281a90482028c3ce8d73027e338c78a812b1bb211346eb80b31e32000c73a804303021e3c791806a9e330b141098ee11dd606044028f1f00d53c560a4833f1156347412082c51e32084c00181d51e2a39d2791c7831e3f0a5c7fa4f19867e22ac68e80a30fde3b2c3ed878f037a3e4c78ac1811e1e36623cec0a30482372c0d48051058a00d419f836300761e74095811902a2338c80487870f1e3bac41488350f06084c10c83bd09320bdc0e986170eb21aa436f8ddd203e1b4a3cec33f0f3a0754786cd9910570664800479d8996338c12082c504263b2c3c78793028b05146ec4793a012338c265c19520090dae13b82c5008e00d4024833f00a607641b5879d18a6304c60a8d511afe090405188ab033e1e4c7258d2719da1fac3f78ecb00763c743ed878f0f4609d424c82991b3e132c095811d1f16382c21d8e0089973c3c0c0814901463c340df80b3099638223cec1d9058a0cfc3ce824118720e34731827b1e3a20aa3cec1d9058a0cfc72587eb0fde3c743ed881d04f609d41c68299187234ec69f80a30f3a22ac0d18ccf1a1a3c5409581c3202a357a78acf0f030206f40a58d5e9e1f033419c81230e920d921b5c1d9058a0cfc7878c530482392c3f58ecb1e3a1e3c13a82971e8e0dac6764f0f867e3f340ec82c51c961fac7658f1d0f1e09ec13a838d052e30e47a38ccf06d7050c804404784ee012419f80471bc2352c6e282cd071a06a40ec812f9e3209ea023c04704ee012419f812f06d635cc11f80a71a8e067c16285ab0256054c6718183037a1f643ee8f3710361e0c77cc2191df20e1a784c4cd1bad0dae16280ad03b20dac6a88d3b0346029c11f8e4b1e6e3d2c7f8436b847e0daa416c0c716190dae0ec82c51c961fac78e827b04ea0e3414b8d7f1e82067c0c085ab02563b82023c27700920cfc0238de11a963714166838d03b209ec3fc8f37042608d4026836386c61c641b54047815a011c6e58ed11fd5011e0568ed1008d1ede3a68386808f09dc0238d270f6e354213bc049067e350c6db8db11b660e34166882d19420a6c13b87fb105e398a416cd431b6e06a46d882cd071a36cc024833f1e1e310c0518f831a3600ec78a8d6f07723c24416882b19be206c78e80cd04f609dc0e981d7052e006c6cb8fe30656052412883829e2b350c7c18d1b014606a4166838d1e2a04ac0a88cdf04a2007c1dc80431e6620b278ad0051e2a065466f4f159e2a401278cc7fb105e0ee278acd43018e0b341c681811ef53c3e6a18db71b620b341c68db300920cfc7ea8f9f1ade39c43da818119be031c7bd4f0d80623f92784c19f20253b660d88ed89dc3029c7704e8385863a0a3fec2cd0ff93bf60278f089ddf013c78c4ec7806a3b1a761c0351df93a963a78f249c63013c786454f8a9e1542586c2cd1fb509ce029827291870b1c17b48bf895a3e9a45ec2d11f4122ee01b8f389173129478748b78e9e3c8a45acb0d1c6122c60d08fc4915f00fc7df48ad83423e62455c1a11f11))) (q (q (ReplayFast.packedGroup 6 0xd41618053125204ac5fe829d05362fbc5f88c89018e007c80487870f123ccc7758f3b0eee3b4c1098f1b04f617f41a583410f36185c1e984990826108c65b479b8f3e05943cd4c038a8e3f725fec12b03b20b0c45182750c2e1fe47998c0292531054006808703b23ed46448929067e392c765878f17fa4022494c08703b200347da841517fa24a27dac0a30586014c14d801d1f692ff60a18c889253011c0e483a507920ba433d8928882b003420a8f6317f93c462c08f109ec7053c6c74f11830205c25fec415001a021c0238bfd1e223d8a7e6ceeb1e763f1610982f504f53c460598f109ec73c8c68980cd1b1e3d8c7dfc2971f73066c0354f638076028c0ec80350586014c45182751e5a1fe47be8f631e6e1e8c10981ab08760cfc6c88d890a8e04a2788c44f1b192ffe3b585d48f8705bc3e1827a97fb10540068bff17fa028c04381d9006a0b0c029804719a6031c804801f0f0e1e247758f3b0eee3b4c1098f1b04ea09ec2fe833f0e760a5c14e838f1e221e6a7dbd019002a3ebe134820a9e230e2c0c0816500d620d404580b307a23634250849f1b261dac6c84415801a021c057841502563c4c0a18f109f4f079c1084f11814602244158cda882b401c4158414980b123c67e4c03a0123e9c67f844d087633f472c8cf6882b3dc40ec80350586014c7918d1702a2105466d8297053a031c804801f0f0e1e243bb8eeb1da6084c78d873b068217f46028c03015e3c427d3c0a32012010c0118cf29ee3028c16182990699105605181d905860d3413a8cdb0ff23ccc804400d810e0764029800d082a3dc464d829b013a3a0a7b8c12b1ee2025c04e8eed184d3dc60ec80531f3a3dc46134f9d82563f027c1c1d900a632ec7b8c29b1d051056006812b082a16ac61e479d8f3a1fe27acc3cb07921d04712c2e90ed9387e30e86191c3e3e647124415801a04ac20a84cb1eb110560578f4a85df187424e8ec6801b021c0068097013a0bbc64d8c271da23e7a177c00d015601ec04b80870586011c20a8c3d1b1a00e47c188a31e360bbc3f988330d5a3dc27c1c0390c3a18646c48d930966399a20ac087082a20ac7c14f8b8d5e31ba7c1c1d90586310414c82750ff23cdc109833f1f1630b476e8f829f17303c62044159cfa021c41584149bc33c8c6984c5d8e821db220ac41502aa3c8c68b8c0f1995105604b8eec801b021c0ec82c31bc2003464d8c3d053609d43fc8f7d1e6e1e64109833f082a3e2c791901b1a25105664d8ff71f12334a006c1d9006a0b0c0298f9d184e0a6c45182750c2e1fe47be8f011e6e1e64109833f1f463b7461a81a7019204443d1852f082a12646318fdd07a60f7c006802918b93e8e61390231f1230b27cece7d1f393e863f7881d07053e7605a8eed02aa3e7c14d8f9c9f3f3c8c6494f9d83b20b0c13a8f7d0f323c8c6658c931f3700940c3805e9f330ba47cbc4c101293e26012805e9bc3021c6f08f89187a02b47768f8b82a63d7a7c4c0af032a07240ab81511f073c8c61a4de1810e07640238de1187a02b47c18f2d052e01bc6c78f89091e11146c24f8988963632796c2c31e5a09d27c1c0ad00721bac3728d8d1ee304846c94f6389321a7404a82e91b253d8634488809ebf3c8c6894de19bc23d666168c0f105631027a4c67b160537866f08f39852e06647a04d2f9ca234ba79ace770c293cae6658f2386923c2e7258edb1c65399e17480949c630ba41e44de1810e30460ec8c0980a63a0a043c253010d133642f884c871302b402542f5867e0e2c1e441df90c216942c44087810e35bc05381df18860bd4053819f0292302414b84cd004636e41c4818100d602cc2278dbc8713052401880a705863b7c0de84990fba1e0c17b86df089e0e22266c031014e0b0c02980431cea1e1c3c6878f030220d43ed878300d6070c17b80b3099a36f2604c2c300a60bc474188090006301e7998042901f067c0c1801f1ce91e061ef84048a63123c03743899b7a02cc80b434d83ae00841a1c2751f36010a0efc0871ade029c02381df05eb32840c2829b0586014c77e80031d05078601381d700be3d7c13a41df9ade029c0cf8c09180e0b0c05685ab02560bd407081531b7e346c0ef82971e8206040de87dd0f060d0c17b41df8192029c044819f0586014c1788e831012202c0ef81e11e02206c3ed810f0222070c1a685310ac61e041c4880f06650bd66b780ad0072029c0cf82c319be060c0de87dd0f060bd417b434380720bd219cc29703023d02044c05305323c2a043c047010e328414d809d0112378411a80b506d6337c0c380c7004a017c3ca87ab1e0201347748d1b025638cc1b780ec8113328404e829b0586022466f8187004a3bf2044cca1013a0a6c6048c07058639f4621801d011204ac0a880431a3636fc3c387890f1e069c0648c111dea3cec794878306860d34088827500c60bcc29881e10d163912044c01d1e46365c04e829b05863cd4044808b017a36f47188d1b019a3b74091835f1e56033419c8e670a02079c390852507ca006a718c01d034e04e47188c11093e128419f8dc11b861dac1e74f35803a0724795c18100be1e547998043029e36fa792ced700853c8e04e829b00a63c2e0eb8e82810f094c0434de184a2310a043cde1010d0f8e1f283e30e413c26095833f0072055468d8033034e) (ReplayFast.packedGroup 6 0x209442488690902127c2c44d35806a0b14028823f188a00740218787106a12647758f5b1fa6347434e82130432002430b8d350246005c0668fdd19c637540c3849d095205c46eb8ddb0b0239a269ac617188a34d46ed849f0952375c6ea8e591ba6111c6ec4d358a8e18746ea469d988a0074021878f0f061e24769833f20323b740618ce3030e03b41988d351b31132e0068087058a351c11f80fb188a3f4c68e803b008e02bc34e81ab1bb639b46ee84cb02a2338c00f90090f0e1e247758edf0432185c30f8dd5097e151c7ee801707d60fa40948f1186be0d643904edf9a8e031c11f80511816303416283f71e19300e25f8c029d070b1430c86e50d590fde1a0834b0fc23b4c01a81d50662081410a877b01e217dc1fb861f09f21e4e1ee883689970b1411f8c451fa6347401d80af0d3a06ac6ed8e6d1bba1e4c26590050f0e1e243c78ce303023bac7698783018e007c07683311b3234d410c86170c3e04fc6ea4e6d85d239b209fc4bf027d34d6195833f1f663eda34ec0af058a08fc7e98d1d0076014401a869d02a2338c06390090f0e3d6c41a84991fc602546eb82e91bba12b42558ddb1baa17a42a38f110b991a7605782c5047e3f4c68e803b00a200d41d78793099640143c3878919c606047ad88351da6031c00f817102de126407680ef09ee025419782e90722377441284ad200d03ee0068d47016a1a7407d429d8662017c07687ab0f2903ee00680fb194a021c6a38047075e3f040aa81571a3a0a746714c0f869238cc3dacedb04310a760128187018e08fc6058c0d058a0d2471987b30f723b4c7738ecb01da03bc0b8816f0426086419784f70722077430d8fde81f702d40238087001a08fc6a382c501f60a7434ec1a701110a763da8ce3018e02d40288c0b181a00d41d7829d0426086400181dd03b610547bb879f1da63b9c780810f1a3a0554802818102e205bc077861b072213dc7ef44158072126404a82e90c32377214ec0b50fde39ec087808881f702d41a480899da23472006c08703b2003414d809d00a608fc741400d810e03ec64b823f011204ac14e800d029216ac61c429d825602bc2658ccf02863bb461c4089810e03ec11f8c9703b2014c0238415014e3a0c14b808918720a7434e8fb8853b08fc0ec80a700a63a0c14e82c5075e333c80487871dd63cec725827b06820e4c40f8bf517e6229a3cdc1531dd902260298e83052e3d040448d3f07521e6c7ed8d5e8d3b02cc2278d5c882b03ec64b8d3b010e08fc34e8c391ee2105234ec7b5199e08fc6078415905634fa09fc547084d03ee0438047082a03ec09f814d197904fe09f8929184d04fe11f8f9f033e06cc09f81811fee054c7d0413f847e029c16280351dbe06f43ec87dd0faa3cdc3c18f1b05ee1a7466082e917e103ee20a8087008e03ec69a81490482029c0ec8053027e3a0c14b8fb90166113c810502587be404a810c4511c453f5625f8420827f09040cf80a703b2014c01a8f23027e3a0c665829700763f540598cfd089a33fa7eac06b00de060476f8e751faa008c2478cf29a6b34d47c1c14d18d534d6053823f03b2014c7418297033e3c8c61a803b1a6a060403580b318d231ac2ef8f8303853e86066901902060cfc1958e1f9f42392a69ac23f014e0b1401a8edf037a12643ec87dd1e6e1e0c78d82f70c2e1a7436f8c6f05d2387c04a876b016631b424f8c6881f702b47a580fa982338a42568e2698131dac70f40fb882a021c02390211812409411f80ad033e029c0ec82c5006a3bb46088153052e0a6468b8f411dbe03ec7f881bd09323cdc3ee8f1b0f06185c17b86df0d3a34d4174879b0dad4096043823f1e46021a810c415010e06047a08297047e304280fc3491c6530260568087047e30220f0c29f03c1405e063880101da40561898390810f350c0438db0a027151c210500f9cf61dfa806c4511bdd3fae7f5849d007e37a2803c8690b113c4678881ce9fc73f8c24e803f1ba9400640f88a69fff0064202400d801a34ea7fdc1e704193d9e2ed8535037e3d9c0884e85858a18643728e8504293fae24c84a11fcf02541748df29fcb186430e8df31f3237a27f1c499094202541748ddc9fbf209c3894e1f85d21b6a604c415010e011c7768c0918220a5c14c806b00de060424783a91c3e1e6c0958c11052e01ac0c0819f03b20b0c7708f4d1489387e09580a7033e07641618cdb1b42031c0168ff10f56369c28c80ee98130764604829700d606040958039014e067c1618fdf0fb21f7479b87831e36387c17b4fdf814e06f27edc74d165d30460538c109813029c6044e1f8dd6387a7eac49919fa12847338d009f9b127c637876b18d93e0e04582c317e21f52712c33f07912ff671283c88f3719f43038210882b021c11f800c86870a5c037400d810e0764161800d014610541a18c9b0536007413a87f91e663d8c0214343882a003404380470686022c05e80a303b20b0c3cd8f8317fa0a6c13a8f2d1efa1e6426888a88f37028c0ec82c30f363f343c38eeb1e76084c13a833f05363b747cf4fcd8086007465d844d19791e6e161879b1f6b1e1c5f8c1d91f991e6e0519009008600746444343882a0034051808703b20b0c3cd8bf1025605447cf829b003a0d0a5fec14f19792fc60ec8fb51253114465e479b882a0034051808703b2)) (q (ReplayFast.packedGroup 6 0x2dc6a18cdf018e00ac198808704ee1ebc14b87e700de081424786131b7109e60c081831e82337c14b81531a3609e46df426f85b63eea101c3391b2e067c05b80391892080c1678dc304de337c0a98d1b1b7e03247b38d3484df075c063802b0662021c3d387af1eb61f9c400826f04010ce616d8d208407312416d80b70072075c2ef8cdf02a6346c10183388bbf075c0cf80b7018e00ac198808704ee1ebc76982970fce1f5c0378205037e184c6dc848f1b7a177c6df4c4985b6067c05b803900a206040c18f41109e337c14b8d9702a6075c68d8dbf189202141678dc304f234d67368dc084f303240cf85350bb604443d987bb1e3a21dc13c81690b61312601982751e3a3ddc101c499012901260eb82750092080a4e7c6db0db217fc33e4339833e014401980c90f421f0c73d838b1c4a38ca016c2cd071a00b46508185013621b2016c38d059a02dc4d689cf005a337c0a98d1b1f9203247bd402d871a031c4008339161a1f046cb81d300061eac12f802c939f0e34166818103063f1c66f87fb02a620bc4accfc91cc521b60cf9010853b00346d88d4312b23124650886d02aa055c68d8cdf053a01e467384cb804a132a14ec187019236fc16d80b7007234d41678dc3053a365c12f830d0e9a273c6a5c6b901290a76012829f053934d60f08ce79cc2365a436c2db016e3a3c0e481d11b2e06042eb886d013e393c6de486d853e009c0eb81e100be020404282cf0f2a1e446e18f010fc63cec436820104f20cc41c58cdf07920f3419f87590ed638cc6e08d1b0b6a0334297812298930b6c05b89ad02ae337c624807919ce365c690c25f1eb9339e0158ca99e7209da624cdbf0072025462482cf1b8612dc2608dbd086636ea624cd4302aa346c06481a7006600e404a849900a21e8478487a31de20f247be838b19523f1a4d6c0b71dd925666d88d43001a36dc1c68c491942339c6cb825f06d6013466f83631f92061c4d683a512b1339e0eb81c11fd931266a18db7035236c41c6800d189205540ab8d1b1f92337c064810f06721ecc6cb8ee7109e32a60c0816e989336c46a18db7001a3a3c6cb833919be301e15d8f468673075c16680c700562c3419c8276805b03b415c832b04150036006802d180e31240a78dee980f3e746bb814d1bdd132641987f2805b0034016900d18910bbe0668128827f3bac78d404780760482016c00d1b66091c00684c91aee36cc6e28047005a025c04d80a9195237b46f78dc500723f94451829700de123c2228de481f7185c211402d9b66352c7918d211aee067c0ec8051059600d4177815319ce031c0c187c3071600b46f7808d017237b42ef843f086606fc6f28de90faa0f7c41a80fb084100b60a98ce71bde04fc654802500720b2c603802d087237a2603c0351eee20d476987d501de15b40df413f807207641658035015a301c6f4802d106a3b1c3ea8617037e04fc2ed8df0805b0764165803509323fac04a8ded05d237cc2568df1027e151c30b87ed1e360f4c1ef87eb0ef600b46f24c0783b20b2c01a8c070f463b1c765861f1c9637cc19f8e30980f12642558fe685df36cc6a58f231a4235dc0cf81d900a20b2c01a85ab19520614776808d017237b460382ef1bd1301e41180fb0a8e20d46f88def0faa176c0df48238246005c210469d9e521f5a264c0b50992146611a804a89970a7c13b44c9801a37146d98d4b1e461ec469040fb893a127c6f485471be1021e015833101d90036006808701f60d0675d8c44854b0f8c20340fb9f3a3c546b94087810e003411f8d47008e03ec6b9819f054a31141a08ca5003a061473a4341858a08fc0cf83f70682375a1fbc44d1bb10d0605380b3068206040de8e750fba008c3c18dd305e20d0e2478342868302cc035806d052e123c1788dd31012008c60342a59ae6351c0cf80a7047e0b141d783f7030a06f43ec87dd1e6e206c3c18ef91a8e35cc05382c5047e132c80f8d1d033e06140de87d90f561f5c7948ee7006a01443ea88350fba1e0c17b82f1054a132419f83410d3913260c2815319c637640638025202e018407788230992146442484808d3b351c6b98185033e302c6069019018605bc20ad00107210fde162823f0996407c68e819f014e014401a8ca5015a0fdc34e815319c6060c0de87d90faa3cdc41a841504311a762d58ca487ef329405682c5047e132c80f8d1d0072067c05380511816303401a83af068216ac0a98ce3018e060c0de87d90fae1f743ea8f371dce1e0c41a880105e20bdc24c83910d1a025441182e90fe23774155802b07ed132e0cf80a70f723bd43c187d505e206f414b8181030a3d0465240fb810e003411f8d47058a011c07d8097014631140448039181e186430e8ddd1f32375207dc047010e003411f8d47058a03ec6228fd31a3a132c652801d00861e247698d350356376c34e81511bb2338c063818701de14646e98c451cd23b7a604c4c3181139a625f90248d3b08fc622801d00861e247698f290f0e3bac1628fd31a3a1a7410981d3001207546cc8e6919c6033409185471ee3376476fc43b1ba939a6622801d030e03b402f832b052e3eba69ac23f188a007402187891da63ca43c38f5b058a3f4c68e8051006a0ebc41a8d3502a2376467180c7030e05c40b780ed01de018402f84f7065e146434983911046) (ReplayFast.packedGroup 6 0x25424c85a48777067c0d38d12819700e416d80cb02aa39c474781d10776327c3548239012a12642e185a5035632fa354c3a50799169616581d900a600d43cf87a31e6e3df47e240cb85b60b2c0658181027e324c0ca882b1996345c063823904f3021c0fdcbf10f4d04fe16d82cb03b2069c06487c307160f2419f8f0b027e38ca065c2db059607240ab80cb1926332c4278f411a2e0a5c11c878a81970b2c0ec8035034e032c7cf901f027f08d43d983071e3a0a5c13a40cb8072014c7a08095052e126479f4001805a0b2c0ec8053006a003406580b7016202ec05f8c3918a630f46138d7718d20e340c287bf0f8609ec43681bf00023c743c88f77098e0182065c02d001a032c6a88c39027e34ec0d181fb192e09e468685a5068a06f40b987d88b4b07640c08189199e033444d8153046a097c0818d3f06560d14013829f04020e0c40e87e484f30d4c09f8d3b0346357c1238e4b0fde39ec3ed881d022a070c2b1838683f704fc69d81a3059607641a28ff102e73cdc0b941df8596076401a88b1005603143d987b91da63c7476580ed04ea07ec725413f859604fc0c08279192e077c0f08d0d1b7234fa13cc195199e0d1413c8d0d02aa013474782351a7e392c19887ef103a0e143a68d5e84f30d140ca8ccf035a031408787b91d9605ce1238e4a827f0b2c0ec8173192e077c68681551d1e34fc14f813e83bf0b2c0ec8353035a077c667836b046a097c7258d3f0fd60a7c78e827483bf0b2c0ec8053006a0094062810f0f661ee473d877b1d961e841e9821b0932104c30b84231ab105ce16581d9109e3d0469f8297027f08e413a83450f39032e01682cb03b2014c01a800d027e16946bb86a904f22f945f38c53187a0e3458687fd0f7e09ec06582a3037e1fec78e8ef11eee229c0ef817284f30b2c0f082791cc2367a13cc2cb03c207640e08f7f1bca37a40a98e8f04f235aa354c057059607640c081851fee30f46bf838d04f61fe478087e31ee6344c7fc815311363a3c08182351ad60cac013829f0401169616581d900a600d43fb85a518a60e340d481c10ffa3dfc13d8c2d052e30d43fc87fb1e3a3b7479b882f1eee0cfc10d83bf1c961aa411a8c6f05ba0c1a2d2c2cb03c216946cf825f009a37c22d2c2cb03b20e3458681c11efe09ec06187f91e6e16940aa8ffd1d1e0cfc66d8e4b046a0daa3fbc057059607640c081870f56314c811838d04f61fe47808f73186a05440e447ab8f5633b41b582351e4639c469347ab859607641c6827b0ff23c0479b8f731ce21696665836b046a3f24725413f805a0b2c0ec8053006a00343fb8d971aee04fc6298c3d071a3dfc3df827b186a06fc3fd8f1d0076175c7788f7702e612642c085a518da3a0404a8c6305ba12ac637413f827e32bc13c8c9a827f00b40068df30f3635dc6e28df31afe0b2c0ec8053006a33b4063813f1c1e0b743d58275052e0c1c185825f0dda367c70480870f4e3b4c7ad88350fae05c424f849d1c6206fa3d5c7f90f56021c6908d9e827f371467680c700960b2c11a825f027d38c62c085d71c1a3a047004df39b8a37c66e18d269bdb0b747ae4dc5859607641c68b0d1efe09ec06387f91e6e37946e28de984f2334a6f2c2791a25365e3fb802d03b2365c6298c27161a3dfc0638c35185a36c60a88f129b2f1fdc01682cb03b236c4657838d161a3dfc13d80c3018e324c3fc8ffd1912226c79b833f1b2d36c60cc8db0827f367c0438619027e1e9a6e1c5191e4536f606387ab1e02021c65d8d9f1b73097c0264db7859607641c68b0d1efe09ec06387f919963cdc6de804c9b2f08d472547f7805a0b2c0ec8053006a1fdc6dc8d771b2e314c1c68db69b2f0b2c0ec8dc31b2d37166de889a9b87060416581d91e820a5c13a87f91e02370c6bf818319da1e6c65d4dc383023d0414b804b1b83076416582750ff23cdc6dec2351b770d147254db98fee060401682cb03b2014c01a8db118a60e340d48db784f61fe478e8f011eee3dcc24c8c351b6700ec04a4db1805a0b2c0ec800d1b6232bc1c6827b0ff23c047b98e71192536c616581d9109e3d0414b82750ff23c0479b8e7119763dcc7e48d170472392a65dd01f1a4d1fde0c0802d001a1fdc65d8c27057622f265dc2cb03b232ec6cbccaf1fee0e3413d87f91e023dcc3cd8c929977060465d4d778352067c6bf48bd830201aa3fbc00d05ba0b2c0ec8053006a073c3fb85e9117a314c6378c6d071a06a42568f3c917b003416e81cf0bd20b2c02980351ce20d8c65d8caf198232fc649838d1f923f2c2568ed911791fde00682dd00a61fdc6cb8cbb18a635dc6374cbb9e820be402547f7801a32ec15d87f6825f0e340d48345025d365e0298caf198235de1c681a909423cf23fbcc691e8232ea016c02d0fed350e11a8d35856e0c1a68dc58102ed339e2f481ce994321b43c380430002000c586486d871a0b347ad8f3b049e002413d45df857601aa14ec267060d093e1c681a902dd00b6006802d049e339a13cc2cd071a21b2016cd431b620a746b7802d19420034673809b030a067c013829f00be080e3cb87db037900b60068d431b620a746b7802d1b6e067c01c89ad0672365c0eb820300f201ec0548dbd04de370413c85df02a6346c6df80c90a6a04443d98f1d04ea0a5c624c19b1e81177e19c8d9703ae)))) (q (q (q (ReplayFast.packedGroup 6 0x12b42558d1d1bae376c6ea854710461fb40a983d319c6031c3bd416b988a372c05b8d47069a05ac6908d98869b31141a683b19cc236621a6c2dd1bba024c622834503520b4405b8051006a075410987eb0fde3b2c7698e7b0f463dcc25684ab1a3a376c6ea85471046012c0a982f919c622f4151c0c7010d05ae1a282d103aa084c3f78e7b103a3dcc1c18d1d01970cc4011c79b19c50006016800d0002032c011816b192e091400e8bf517e60ebc16581d900861e1c7758f3b1c9609ec13a831507260a8c800416b848a008c0b587871f26010c69f801f109e066c667416b85b60b2c5f84023848a008c0d5819f05b60b2c0ec8053006a0ec41a683bb1936364400e80430f0e3bac79d8e4b1e3609ec19f8617071605ac1e887770ed60f4c6c9861f180636221eec4bf1fb90d361a683b1804606ac1d883dd032a00ec209826f089e0fd2209c82b1b510fd64158da487bb02c40d5819f05b60eec6c8803b1b6609bc25f8d8d086e36221d8c2db05963ed47c94023848a008c16582db1f6a010c00e8928869b0b6c16580bb17e21e1c021801d003e3e7c4ae8c888047091416580230f0e076479d827b07163bac725833f05b60f22011c2451f26010c011801f01620d3442782b900de066c679844f18090d3605882db0f1636e20cac82b1b71032e00080cb001a00b40ca8d51048a325c00e80430f0e3bac6dd41959aa20d3412281a31a760ec43c38f93008634fc00f884f032a333a1d8c2cb03b23bac79d8e4b076209ea1a6cd51069a34ec12280b1059607641a28e4b0fd61fbc78e87db04ea3fbc0de434d9aa20b2c0ec8245068a392c3f58ecb1e3a1e3c13a8043052e007c7a38cce83c31d042e0877081970004016800d019602c405d80bf1e2e35dc16581d9071a09ec12284288197000401682450195070664981c11995032e000802d059607640298035001a07841a681a91aee304c60a80cb195e007402187870f123bac79d8f291da6392c78d827b067e1cec1c7816502d63b74030877719da17f407784f907ea20dc30e83dc819706a46bb82cb03b2032c7a38ced018e007c02187870f123cec769827b02ca021c4158d9e869b0034016800103c20b2c0ec8053006a104c214827b0eaa0e341c78c13195e007402187870f121e3477588351e523b4c3ed8e4b1e36126419f873b069a33b476e8d7f030a01840df84790bae131c70484ed0dda1864707434d9eb60d32214c2cb00a600d43fc8f1d1e663cdc7bb80431e361264011801d081e185c65a8e57196d104e006802d0002078416584c90196104c6bf880f1f7233b2209c03b0596076402980351e8e33b4063801f00861e1c77588350eee3c6c24c83d30826025470082dd0852383c2a384ad1c19132616581d900a600d41c68ca104f606043fc8f1d109e3ccc79b8f771f26010c78d84990046103c30b8da11cae368a1a6c0c7030e1ddc0b8806101de17f420984ff07ea1e4a0f0c2cb03b20d34693838d194209ec0c087f91e663e4c0218d17003a07821a6c2cb1fa507864278c9281970a5c15c834d1b3d0006016800d0002032c61c87d5016e0b6c16581d903c20c1c14b82750ff23cdc725833f07460f220f0c4c91a1a1aac04180b705b60b2c0ec825f03c234ec0d28d610f7e392c78d833f0c320f3c3b58d6283c334fc738818103c2066464b44c989921f5611c8e611a7d132605b82cb03b21aac04181af1ac213243dfc2db0fd61fcc78e883304f609d41c58297079a0c2c3ac876b0dbe1abc6b146ab816e1f8a264c3491c95032e16d80cb011a02dc05880bb017e309c61e8c69030a132461a8247033e0b2c5f885a50faa128424e849f037e31bc6318c6d0bae151c3b585d28993067c16d82cb03b2014c01a80c90f860e2c1e483cd067e38cc73d87a109423f32065c2470196132461e819f040630d401d87be8993032c1658203186a00ec16d87991162309c0f08c411a86032c65f81ab18da0b2c16d8203186a2fc43c8803b1162132436f830b052e25747d144c98596370c0e786a90eb21dac63786190d56132478d4dc38bd231a42258c6a997f0b6c0658203186a1e2e01d878a92bb05440cbc197039122c616d82cb105602546208499047216940d58c6d1cda12fc6378c630c3e228c78d82970fe60c2c41986df0d591e661658181039205446169023109e310411c802b1f2a09da101c2471e45032e16d82cb0196015c3cc88b11b8607844ae82351136080c0cf8e611ad5080e16581e11cc208d46b58cdb004a080c7c0805e92bb0b6c1848cbf1ad50c2601c825f1136067404a895d056e0c2435c867a9b87015c16d82cb03b206040c28ff7019a226c0a9823504be040c6b5832b004e0a7c5f887df040122c63cc82cb116207841238e611b733c8c68b48b1830a370c68947999da20b6c16581d9116208d41b58307052e09d43fc8f7d1e021e647cd8d97a03e332a458c2db05962fc43c8886d03c204fc68b825f06d60c1c66582971f1121b60c081870392055c79540cb819621b445880cb10da326c65fc19f0fc521b601c82db059607640298035012a126465f823510da067c3d18f7d1f0209d265fc03905b6025424c82cb0fc6067c0d58d911cda09bc25f8d931b1a362430f8f1b0fe620cc37186ac916308e47308c9e90db0ce43fec2391ad51f9611c8d168fc700e43dfc2db0f17) (ReplayFast.packedGroup 6 0xf3419f875902e604ba011c2db03b201d403b8079012e00d40308ff70046031c3e18755071e091c03d83090112026c5f78c9f00560a8c13b87a705423d6c775877702e2392c78d84ff0e7617f472240899936132c6b5407b9f3e026c7af406185b6076403d8079012e01840aa8e711d1e1aa43ac83ab074a397c18383c90dbe08d419f8e4b0fd61fcc78e883304ea1abc0448cc1053e36aa044c6c31b65018616d81d900f2025c0308235060e0a5c13a87f91e02365c044809f030e04fc72a8d308113407c649406180f2025c7cf886d027e332c2658e611a2d002616d81d900f601dc03c809700122f945f38c2d018e01840448c3d0f8602a41c78c69048e3c8c61a803b008e09bc4578c6f18da318c30f8f1b11461fac3f98ee7107e20cc0b886ad0d6616b42c1868d0eb6105c1ed8e44825f01ec03c80970ff2225413a829706161b7c3768f8a80c30b6c4158c4104722fc479187a7186a1e641514009812e146404b807900120b6c0ec80611b6605d4054812f0382011c45781db052e09d445187f90ff63cdc7788e4b067e0f241c588010335076e16d806f09b60c2a0e0c2db00f233f419c8da503f60a8a097c2db012e22f40c1812f052e011c45788a30337340430f8cf682eb0b6c6698339018e35ac0158277052e22f413c406183b201d403c80351ebe02a46f08e611b7201847918ccb0546031c01587a71dd61ddc78d83d30c2e187469740619e460182097c183015233f2004c1990705000e001802d03b2000403c8009012e04bc28c8f230f36349a097c1d900f2025c1c6827b0ff21fec79b882f1b7608d444d8958801304bc6294003805a0764000807500f2025c006800302ea00240cd8f9119da35fc06380a91c1239846cf823903b200d40158277010e0a5c3d3806f1dd61ddc2478f1b07a637ec30b8e5107aa38020cdc023018e2c34657809b1afd008e669809b1911002601681d9001a000404b8079000605d40cd800902aa3a3c0e08023018e2c3411c8d9e838306f46768caf0996367a0dec1d902d5002600482031a4d066e0ec8db719da36f43fc8f3904e905d6629882d185900260ec8f7f0381000e0c0800300123fdc427802303061ff2011c23919b50026001823503021fdc0048023009a309a011c235109e013411c8c4080130764011800903b2213c7a0829704ea1fe47808cbb1ee61f92004ccaf0012324a011c1d918a630d4004c38d1ee63d5413d4003830205d400487f70006097c427804d1f3d00260ec816b0045000e0ba81810fee000c738800882eb0764629816b871a0d143ce827a801336e40048f9f00563d04065c29704ed022661681831879018668981831995008e67681831afd00266298c3506a63c2a001c7ab18590006016800d05d600046068c0b0046000c12280cb0012329400e80430f123ca402f80610d2602240fb8e3c81df1b0c3b64089800200340168023000609140048ca5003a010c06587891e52017c14b8041011202fc1fb8dd681130b6c14e40098012338c0cd80888197002467182451a8e06040448ca5003a06140218d730f0e02ec0e48ef502a2104a044c0b10bbd002612283af1a8e0bac063801f00861e1c3c48f5b1e523b4c00482a301da03bc1978089194a017c0308693054e1ffc40f8861072205bc0ba81ab09ee1622044cd47048a007c02187891da600241518d990f0e3bd480f8d1d1e660b6c02880350162213c15c882b1b6635cc24c819f0f3e0b4c18586a90d863772004c245003e010c3c487e10302061c65280b1109e01ac6cc829703aa3d0a001c0230002351c016800d1b960b441228345011236647e98d1d0352302c17580cb19c6000c652801d00861e1c3c48f5b1dd63ca4109800902d6017c0b88e3f00c105ae0c28d73095e3b72001c2d1048a0d140448d990572213c7a381811ae639d40de80030fb23cdc10940cb85a209141a280891fa634740d480511816303401a82eb018e007c02187870f123d6c77588351e523b4c1098219093207740ed86190c36377416e80cb194a061c030817100be03bc34984f7054e200c38940cb807602c404a408983aa3e4c76a821280470004016800d188a032c0b582db188a02dc6a38089194a008c1838205042d104e80f8d1c842f0eac4ad4205830e0614671836b1ae5008e05b825f1b32085c68e8023004e07540288035018e0cc40c382a30f4e1ebc3d687770fce1e5c1e9820500c2184c23c84051ba5085e12f8d99004e0754028803501920d2480f87b30f721dec76583d30426085c16986170c3a37746ea834d8982108a044cc45016e351c1a6819f034e02246b9434d988a0ce46cc82db016e0d346d98413004612640ea82db00a200d4063802b0662021c3d387af1eb620d43f3816f05a608041c58ddd052e0f34361830a882706041c1c2bb1e810d3662283391b32075416d80b7007234741a4901f0f723b2c109821705a618746ee8f971ba9032e0068001188a00b4065816b84720ec2065c0011b96003462280b71a8e00b40b5834d0196366412f8d3481970d1416881d504261fbc73d8f731a3a207405b80cb07050d360008ca51b9600b40068345016e351c04982dd1bba0d346cc825f077635cc0c28ff312b6347444d819c8777097c02683630cf626c21a6c1a905a2014401a81d5004e084c3f587ef1d9639ec3d18f730942)) (q (ReplayFast.packedGroup 6 0x63e0e8818e898f09c434c8dd0895f13d42ac851c882713d4209442990fe232a209c5590ec6147442988c6881b14242cc43f7819e05e21fac5030a490f6e1f3842280df02cc03743d3891a0f8420143bf8a06149a1ddc46700c50ec6281852a871f229c446866a870b1d242ab43838e920d9a1b5c5010a510d2e71d82aa86872294449866c868314042934339862e0cf2184c4670b390c1e26f85f286071d2408e836685f7147417ac85511650ae62338596854f1f4445942a387e61492150c749023a154214ec5a70b1909e63e9818e84ef13dc13ac86510a61472123c2e1079908ee2818596842f0bec181420b8d8a0252102c0eb031d080e40f87c8840321a42c641fb914e0c4c40f839483bf0c4c1ca41dd80aa013c269848283b712d4272809483a70b841ce83d083a321243e741c1800e08520dec0af0129066e1c683be833311cc23b83e1092d06560cc81a7032906660cc8d0b035e35520ccc1ad035206c46884197817a339a0cac1ab035234b20b7c16f188e0b546264193858e0ee20bac5ff0ced05be16482c718b105ae16e86ed096e1b5a09fc5c50a12165a097c0d502f103c602f869d037d01d606d831902f1018e28485b90b2d00b6067819302f1007e04f802908fe018a006c17902fa03742cb40038532075c7964001801a000400f80030681007e016801f00ea0002076c607203901d60a48f6280c3188c3148720805b007c000802d029e357a016c00d000200b400f8061017604ac0cb4061817604ac076807500c20b6c0e481d10d5217a41d583a51cbe0f24376812e81db113c0a18cfc80eb04e40a18cca80c30b2c030814319d9007e0008075003e3e0c61e4075800204ac00680bb032e01d2044c2db061501d603a8088819717042f54089985a051c63540878176072203ac0bb1e9500b6000801f188600b40a48d6e809b0fac1f48720805b0004095801f188600340a18cdf0176065a011c053059a0e3479e401f801a0004001c12b13590006006802d000201e40018023188a028405280991ae6375c6528c071a8e3c3400f82db115e3dc200fc23b03aa338c00f80c71b960cc41a282130fd61fbc769881d01e20e142b98dd88047000c000807500ee01e4016800d009a35cc043809b00463292043cd731a8e302c606803519c6398406381831b32075401582a30f4e3d6c7758777100205c427f823903aa084c10a85fd062a0d141a58fdf0721013673e802d0002000c0268ca5048e351c03b8079001a338c0c3808705b60ec406381d505461e9c7ad8eeb02de0bd410940878006351c0268ca519c6061c0128001013e375c03c802d001a021c68e81551c9d021e6e580c706a63dcc3d987b91da63b2c07682130656074c0ea8d9904be0adc105404d9cfa00340168001000601346a3807919c6022419c8d9900560cc40cc81d51ce23d0468e8297010e407a026c239009a3662044cdcb068a338c0448181019636640ea82a304263bac3d340cb84be37b41dd40899ce2213c7a08d1d1b320a5c7b981d500560cc4043c2010fce1ee2026c199109d000e0008079012e00b400680030142029404c804d1a76357464b8245010e0b6c457843d1ab1021e6a881d9068a392c3f58f1d201609d203dc353018a392c76d810e809b00040018099009a24a2030c245037901360008003014a028404b802d001a0134122806105b6301c6c68f5f008e22bc6c980891b11018602680010006028401681d900f201840b58d7e80c307647a3829704ea1fe47808f371c960cfc76e8fc9197501360008003005a0034026824505b6029405081d900ea01e404b803500c2334c6c680c7003e3d7c02388af1b26362430f8f1b11461fac14b877b07aa14c46c2406185b602940ec807700f2025c5f887a700c2031c00f807b115e021c06581810d521f0c0ca838b0076011c1e4826f025f0d7c3b640cb909e368c21d8da6810f0b6c03c8bf1003e031c3d380410196060404340cb85b601e404b81c9039e05746d984d9019601c203dc3f505463fbc13b406185b633f44578f2319ee332c0238d010862187c6798343114501360008003014a028401681d900ea01dc03c8035001a01346bf8cd31b1a0e34063801f04f61f0c3fc81811e6e1df442783d31ad608ec78d840d0c2e00246c4404d800600b41228001000601e4016800d009a007c0de8079012e0664427806b0196367a026c1d902d633b2004c4b30845000e000807700f200b400680031872002464b809b1a76091c0268e7d199d0136265807b1a7e0d2412f804d1a19002601180091aa201e4667812f00c234ec0548d5d0012354419c8d3f199e00ac16d8079012e09dc14b8f4103b606046d98d0d0692077a097c3391a7e00ac11c8ca8801300240978c97013634ec0ab836b1d1e34fc14f8dc0825f008c004407b8996392c69f87ef04be39ec0268d0d018a043a004cccf1cc234fc1a283310472387a001c001005a00340018247001204fc03d8097184e026c61e809f18d20b6c0ec8f23186a3b740a8833f0392392c3548f370eb204ba03dc247012e05d43cd807a82eb025c0ab819682e71404292413f8012008c12382db012e3c8c61a8db1187a02a46348047115e31bc63180898c3e3efc4514061812e1462011c2bb1891002616d81d900ee01e40048023185a408c61380c7013e1f0c634838b0792) (ReplayFast.packedGroup 6 0xb42f64a8986e62a12048c3731511004e00980909be3142c00d451b8a42146c19885169bdb089431a4091812211da6f4c73f0c7537963a383649bc30a5400c84769bbb1c6c38a854c9bb7231c27b856f04e91d6e3ad851c9baf2fbc23b4dd58ada09dc4634dd39c8e231a6e8c7330d361d7a186c0bf0619231e27b88c69b97146c29d842b0bc1371600d83271b8714343904dc18a1a047c1c24dbd9782169c5d54db989be0662177c2ef02bd36de15886f49b630ff474a4dab884218ea6d4c4c50de936961b989689b4722644484da18e461c9c52e47938d361e4a264c0330991249e48f8411124d367e3408bd29b3326f41be8b24937f0df44df4d9787fa1dea6c9c1b91249364639283429b1b2c946c4c373151936160f582df052935fe0458295002a05e21a1c7510d0617e41a141fb8eaa07ea13cc72701d609e26bdcb2f06e62a426bbcbdf0d122f3a1c7c751071d35ce3a7875114ed03c604d80f0804706a40114d6f813a3bf261ac245186914c605585309ad712d42e945d9893e17620cdc2cd033501ee0d6807a9ac7090c7424cb78d0632da652c43d19492fd60d58bf49ac30b6c3c741dd8d160772139c2cd04e5230e05388c2917f06c445f48bb859e22ea45cc03711711dee341877a86b31d041ac46a985ce1aa2037c0b300dd22a604c88a899830b846604d5d85be39026acc47308e2140c6a8c3e10a55353e028805303bd351e045808d051e00642384d43898634fe1718094855707fc1554d3b863e0d92407c0e9101d34d606680170682101a698c0af200534be38e86369a4f1c7c1b442ef824e0bbc0b04d21816601c268ec1d50472084a5f2c1d917c9345e3a085090b8e1532689c5c7081932de1ff877a96ab32dc5aa868b0d122d225aaccb7179a1a3c5aa4cb78d021a143418b4a8fcf1f9c6a947c9996e1f2469e47398e721cbc39a8bdc9a2302fc05d85f08c8b19343228655179531be743843d18dd104e07584129a1b1d242a383689a17195c32a89ca80bf007402f459381ba164a684cedb022934060ea82d1042502b6056806c99fb03340a9810499ef140c2cc4cf3813e12847774ced8e420f8c673c6030035338e1ef87ec89e307ac2784cdf85a20d14761405f8132017c0214cdb897616542e84cd38c0a119433b4ccf8c6a18c41b0874502511b560f182328da71b4c04986d4992f092c7668c9705e1332e2af85650ad62da2649c1d5192533061cb8e92997f0684053862899773dac7be87aa996f06240c18c98996b1d241b648ab86a622aa3c2c5b110ee1eea26bc78509ad32be1d2817a995310e42228c5a994b11242288e189943003c1d383ab0205327e0ec8ec699370b2c78d47af8e921eba64bc7e1100d324e11b8c3898df113c2288e208c731c6c38a85528c6b18e438a863498db00747794c698e221c1429d4c638e5a1d7a62cc4670ced235639f88d48f3b069c3ce4c5389ea146a623c091007e00ec2e98c470ba1313601f803b189314042a94c478a12154a08bc21b1db6045a622c6831c89310e74f8c419e32232a46ac03f007a1af431c48cf91aa233a107c20f074e0832266c739099a3aaa0c9c1a3032530f676b811498730b147634c3582723f42616c71b0e3e07d2613c29507460a3a60ac1d505a60852609c013003214a671a8528981b39e42114c0b8d9217fc3184c07811a022c3b586dc980b0f842374171818e061c0b84c038e861dba2c9c59302fd2fd62c2817697e7069c064811697e300cc0d787a297df142c5f3c3ef0e412f96165821a827f117c09f48df817a17b242bc4bd0cde0fbc23843598b821ea40f083410faa215c2f58edd06b214042a685251cb2188c39048d9914a224c33448d3904a21a42c548679126219a468c1990925233e46788d301d6234246ac8df11aa03a446c48df81ce039446f4b0d8d7a1cfc3b649b18a0225763a487208aaf14242cb83db0aad145e38685170c292566349805d090f2294424848692531d242a640f7803638d429380f701ea0722463c5a70b1122f604c801d1ddd0436138810d1a1122c639f8eb691371c9c18a83b3082919b6342866c912b0f64771469d89a63c7a2f1c69d0bc521b60ff833290af14042e087410aa1213e1d984c6909b213441bc8550a3520b634a876090272214409427984f21d5a407c4f50abe14723fec3b30ff919b62fc827108aa19b2400c81710ad1ffe00e80428ffb168444e47f791821d8220ac75508291f9e677818719611f962d3858a8fc70bd428d47d58b8217b23e7c6b70de91f260c38c9c8f870b7c0f5822c8f7f1c04386853a8f5f047428085250aa2154c25f8e568f5b1d3c34386a3110223143c944158d0e09c420a41f183e207cc39047ab80a60b0c3d1406f80de0eac03647a7894e0f6430f84168f3b0324314479b9af606146a74799881a11da09dc13b022917662ec85b48f2f0e740bc47938e661d823c7c0bb01291e3626084268f170b5c157878983ca0a323c3c50b0a8a0fac39046af80761aba3bdc5f90c291d6e42988908e273d5c2c546af807e1552355c0bd015e322a354c62d0465017e7ba805e8d3b21fc459466b85c20252314c0331dfd186e0eb829f1ed517f62e083ca8bbf18043a387208b070b0c1788f071ed514c637382f689ff035409444cb897e109a1edc4b907b513260d08f03022907461ce82e10791))) (q (q (ReplayFast.packedGroup 6 0x1d443938d890eb61a1c45088a710a6223473a86690e1a387c28e856f1769222e02d853f0e760e8c32780eb0ea21c9c22986ef0962137c6c48477164e1d6c1f68687114e223473a8e1f163d222634389f28eb7283c6ed8a148e77016c2fd453f8a7e2922310cdb909be34c42f745fb9d6e11ca29fc64f0ea21c9c02d84530a7e0e8c4ec88a710c2298c53888c70e16299a29fc7510e4e114c29f83a3149d14fe1d189d488bf35cc747435181d622243bd41458b521d7a02dc05b08be051452686c506a22c344728b01012a138c32486f7060a26e21a8c14507460d441ccca5714890d461cc8727149a1a541d28e3d161a114c3a883510a7e25d44af897d12d213d439e86870bf6294a29fc399149a1a5471e8b0d01d614fc34386210e760dcc594473b86221d4439385fb0e7619a4448889906e613d45884621952a2a3c54385fb09ea15743ad453f93f60dcc4ef43518732293434a8e3d161a114c3a8872713a6290c5168a3b0d0e17ec39d84f50822156c334889110ba222c44c853f06a218821ccc7411a260e643b84a579c7a35ea529c3111b4619a23adc75b0cd1294646c8d8c949b1dcc3b6871707321662505c3050ded2766341868713b128065248a410c7a290a0a2c14513db2c1c4f2c64f15fd217e43f885f10aa1cd427a85a91b95275e18f897f8e8e0da23f1c7270fc5203e393880f116505164eb8145074627941d2897f0d061d44393896312be07fc45288851c1a1dea4f2c3a5133d27860628cbe93af0514327897f874a25ea0a2c14512e32cbc3278b20901f215440741458ea20e8c02d88030e4e114c0a28b250d06236445086951106214c4b880eb102d25c60ff8d9690930ff428f481787fa14842b686ef09be286240ac163075e0e7a0a2c803028a193c6c441458c9e0c7c22983a300b6200c385875101d61c9c59389f316361a1c45088a506fa0dfc4298893137a24942578e75161e051458f48039482193c524470b89be17aa328c4df0ddd09e618282fd0129051608e82250e920da202dc14500b609e41a1ce3d150a0dcc58342799472016e1d183a500b625fc22983a51d7625ec4f6897080b705141d1805b04f23b44075845315e627dc590805d0e1509e61d1814500b638f422982790685121634a86ee86873aec3a887271166212c1a189ed15ed0d0e57889f300ba194213ccebb0ea203ac39387571166205c42a837313c23b6c6c4405b961a016c536863f14e5016e1c5845300b63aec52a89ed14dd016e75d8a3700b629020a2c3a5028a25cc0a28b03028a0e8c229827906861ca42298ebb0ea22824459884b0eae200c57f81ff11b21a5459e805d090636a415643439d761d444eb8a4d14b6017439288d911661a544258e9d090509e675d819113de1d4439188b310961d5c4018aef00ba120c2628aff03fe2364156869505d61bca0c8c64f14b505161d2814512fe0e8c0a28453074a09e43a88971032225ea13cc3a512bd06461ff86850e4e22cc45083431096220c242829f196d05161d181450322383c22982791da203ac3938453144a2d5c02e870b17a21d3c528470b8e4e07fc1ff8815090a0ccc424870b114924a61f68be684f33b44393827915e60174598874f1166212c24283ff164109e676880eb0e4e280450d8a2707fe1d3c459837310aa2794290851f0aba13cc4948a0a83231c9c2298d7314a505160a283a30322295c3a88ebb01d63b7c02e827902c616641f68ed89dbf1c9c3a88ebb114a224c3ab88171c1e114c5ad8e75169a07fc46c83330d2a0c4437784b108e20fbc5a98a9b0e8e18c252bcebb08a6281450f89ed8e4e295a4f0cebb0e4e27820c8cebb08a627b407587270ea21d5c40b88b310aa3b6c42587d308a62bc402e8279090606440b184c50366166420685ef09e614742ae856f17113b6e0ff83330e221d3428e49e193c6295c4f049ed8e4e3aec4f68a5713e53aee3418eba94af0ffc52b4ed99d6e11c273ac5fb0d4619a24eac6870d0a275252bc7511166236442586951db105160a283a31cea1d442298a571cea1d4439388b311b2212c34a8a5507fe3b6674e848094af1c9c2298a4f949e276402e8a519166212c328c3f90909186e41686ee80b71c9c02d8342828b0e8c0a242a9911e19a20a2c453055239d41c58a4114a2016e1ff87510e4e22cc45088d91096220c1678485196e017402d81d70c3619440a24a519482114c707872714ae294446c86950dde18d437884b1071f02fc7d242a99cea1d443938343071e1d5c4598a4f13b21a54401884b00ba0aa42418da985d636a276bc883196d3b5625e80949da71d1c69d4ed19da21a443478a009da3286c3498b489d771a1c34289fe9d6f12c4755c4bd0ddd3a3e3938a5393b629b4529869307fe3a1e02e88b310961212742cb07151228e2409c813066522264438889102e2154734ce6906653a064c18da59b4a258a73ac6850d06293a734c7110a3d39063428683169929465278a510d46236271fc3771351205640a881710aa1d5c384851e9c7b0f0c3a1877085eb0bd42904e318e8a18c270fc31f0bbd383e1f384b908e138361fe897a91b31d442fc868311b1382624484b10a4a141428184769c031d043904de1811602346f049c78cb2191c4e34dfb896217aa6f9c7350b5a3a926a8c01b020635426c9cd9312f52e062d48b80805b) (ReplayFast.packedGroup 6 0x2a544e1837512593b6658b85a716393b5e06880d30e4138263968e089da70c8c1b24a5186fe2942534c1d90045294e2678a52923f00ec1e6836286df247c1b74a5387f215b470d436f86de292248fca5314d115ae2b5855d0ad615dc48f4ebb8a1e11c22b5caf90ad624724afcebb12bd3b465be89550abe2e5a75dcb110abe24b222ec493033211747394b5f8ae6159c5af4eb78ace2be2759c57315f53aae27b8b30949b1d14319495f96c215a449c435192be0d445264e9d89ba1752747c733172529d651081ff14e939d61ef84249c8f3bb41344e3f8c7e2f6a30dc72d118a186a585c4f709ea2c2a70ec5c11619383651481ff14f12cc659888a69c131cd439b8aa29bf702342ea486789c2136404a458f90ce163a6c4cd891481204e0ff88130ef5016e392805a9bdb19345e14ddb8e3614144ef4dd58e8a1c84673c60119cd374e445801a9b9710042954db99ea614f26d4c7110b150dc61b88a489b470fcc2964d7b885e14ea6b9c2090035335e5258373152d332e1888737113132fe3a48eb29977142c2ef4a258d221a0c5124091812228f265bc6bd161a1bc413786ee996b0b0c65d46e781561b9c1648f2697d707fc5064b898e4a1d445c44be7910a1dea5dcc7a110e616c2389c73509fa16b43898e9e976b16847524bad8e06162a2fdc5fb0d021a1c3418a1c97070fcc30a493b8b4e16a45c144818b4e16a449d445588aa12025c4ced711412e0675d8ed096d71cf429e4b5d811a174a486c37712192cc6430858a96031d3c3a88be095e712ec2384a858a12277a53bcef10efd29ce08e8cb48fcb13dc3f24a6d8aea293a534ce3f145929962bc8b6a94c73b7472d4a578af22bf21b7ca9506de270a529c37d06e626ba528c37d1201293e4a5856d127129361b8890693730df44dc4a1b8976174a50bca1b0ada15e450b4a27943615b42bc893919962d8250dca270ae6286a513cb5d0ace2da2511c4210c69286e2ad8b8c942f15845b04a118afe159c49e4327864a0c9c00d437192be2a541b8892c8b9b024c2e64a0f87c211c24d0c9a10d0e1a045144a018b52158c6208c6293fb1d1c7a749f7963a0dcc54549df8c6e18cc4edc4c10841276634c86690e021d82448c7531121120e269805d090526865ef868d1449265e02e8bea932716a475a447587c211d24b0c6550c9e2f322fdc5fb0d1a1a2450d45fb979a1a445114013802625c2242c6dd0de5089e11383c106c5016e0ff805a88bf169c5c04013890a17ec22f80131491222e3a386030e41004e009848512c21ca422988d90d2a264c282888b08ed264e229872911b21a5429284890ddd263e058806a92eb16b42d38b8c92c32c9422fc4850bf6117c39184531482236434a80131c121bba4afc37306fe2432463c4cf0bc1117e32784850746117a447c44b088a10e470b47738b5a2e2222fc45f1c7a362222fc45f1d1a114c59388370e461d4445288931cea2204462877318c62c6c2d38b148ee71a5458f837d1b1237b44de445f88be17bc6fd895e80b7228440888830666016c30a448580260e8c2428a49111e140c34187290ea227ec0ff88a111061dca447c485164922261bf8924910f1d14390448587460d0c24288370c9e1d44443870b1635221e39188a71c6e191c58f8b0d164e362432c831f0e8e0dfc4de8925044a0d944eb83af023a1d8c58748378d0622223b9c2a30ef5121600983998a0614941f0840486a30de451643438c9e290202dc3f301c214aa009c0131606004c1cc834306a2016c22f83990ee61ca4229848486a3004c1cc805b08a61dcc34185f915f62c245838afd0b4e0d4458088870d2a20da443c669111e318a41bc01300b63a341b9837d150a37b44dc4817863e0e7a3b9c01315fd0e660098a3886a339d444788e480270d4400983988e7720dc443462189ee13d45c240138c42016c1a8873b12ea38f4393845300261a5452843c58d0e287a009c47707c2004c3b983c5012a138c37a80b1092d18861a88b0d14010d4602d862100b6205c1a88453074626841d2874f0e4e264c4c78961132e231c3488e4693430e944d049d5899e3872306c60d1c89274e34889f687ff1a3c1ff87e292eb136c7554485890a236240bc05b102e188622f83a30c41117e258845e92bf34c40cc48e58d461ccc3af489189ee1f8a446c2251da5205e1d187510e4e016c22984730eb6205c4fd88911639205e32787510e4e2c6c44889f28eb72c5c29fc64f162911ce593864f166d117e26f847286a306041a8845300b60e8c22f80eb0a7e3adc23b84730032005c1f08211020e205c26f8b210eb607fc1fe8cd6902f3adc23b83e10e9e03ac74684530c422c843ad87270d2207fc4508cd919ae204442983330e2210b428e475b81d628446ea8a168c433adc40b84728a7f1c9c5d68bd1144e1d4c0ff86911142204442983fd1cd1117e393845314ca35cc53b8a6d13b6117c34888a710c2231c3108a6886a31d6c39d83a30a7e016c446862106a1205e2f78eb71a6236e21a8c0eb0ea21c9c22988e50d062364450869510a60d4440b48e588a61d443938bb9143e2e8c448c6871ba522363ad83a30a7e22345eb46219d6e1882446c9fd06a307fc1fe83509117136c377475b83021cec1d1853f00b6114c327888b0d2a12f423b83ed164e1d6c26f8db90bde02bc035475b81d6)) (q (ReplayFast.packedGroup 6 0x3bf62938ea107ed082e04a820b1dfa03ba836c3050dee2b5605c826a949f293c63084371c35293e215843118e128de3a88ad4926f293c2b9857f0af224da48dc91b146e0dfc57b506b862a1052834ca8d07662af24f8c5410a8a07b2118c9f10461419e5c28b3693e31b5413549ef960e260c0758a488adf27bc4f8856f13f541962a58720a0c73c0c1c14ad58ea61d5456a477f9cf61dfa830c5c301dd3f2e3d98f1d04e52e0e1f084068b131ad47e5446f9b4211bc5c1872084eb13dc13a8588a0bf036c0bc505d9e8e1aec378505b8d1e1c9444050598d1e220282bc40920ab101c1f08492a0a71104710501d8a02221a3e4c7c92039236639288d8a0a308941344895894622520b3c4fd0b1505960b281671dc534be38c8d2e837f06140df48b9844a18dc38e8364907322e441c8bf4a09f0f6c00484929707006400b83288e1b13cc3868b830a554136112830104c5412e00b850f209305e42ce4793930226143c9897ca08f1004231849498bb171c62e50458c761f1433b50438c9e2c8a52fc64f14bd03160628112a08313944a04967931603a44b3503f8d8a1bc27cdcf9b0ddd253636086f09283071c2f94481890225044a64ebd81563af281ec31304e20e5281dc7370e9e0ecc3fb50398bfe19e281bc5ff0d8e19e22c8c3ed0b2211da81ac3c3111940ce281852720630fdc2ce4f9b89863e6a817c4c3097605d2816c73f0d8e18ca618c03101460b0c3d0424d986209347c7502b8a0240a63a4811d0aa536e639a8db91d3d409e27a87350ec616a42ac8db895830e343338ac0a04b1404150439187660c541c85023860a08b47adc5ff1eb53bae26f849096571ad40ba4abf868a23224ecc2e30f992326168821891271c5c77546fb96562afc1d98a8e8df30b8c14a46698ea21a0437c88930cd2276437d88c08df3232445286f90ec140862598426975b169c71b8861175a1d7a46fc8df0bd5407e3938880a03b3234668818519a9274680e89cb0c9a274280ec6570ca62f4a618c021186120d63ed880a881f00dc20788348223032408842878d960a1c33c501983e20a3214dc29b05860bc280bc0431f1f3e3c178414b829630ec0998d0e98630934021414b829604dc6184a0f8962283a808d00b02f1403618a83929d7b0b2475e85308b07075c14c8582a017005c20250098032005c19483e2a00f0b0c17b500583d60b7c115500381aa048a7fec4b907ce3f727fcc0bf1fef09740254ff387c22bca7f8c4ad094217827f7c4ad0d65183e330860e9fdb16f42cc4feb819a04927f3ca8306e628da7f2c11d02bd3f8e7ed8f03197d3f7e11180949fb7180420e863687df1c6c2cc859d07de2bca7e9c4bb08dd3f4638f87190aa13f363a787f69f9717fc3194fc9892e13bc23084949f8f21ec46285e10dc61d7a7e2c68f16ad3efe05e8f048eff0f5c017877e83a71ef40e9862f0ed93ee616f809483e70a4414681f30ced01b6059848b00d93ede35b86f08c1f183c02448eb91ea23741b988e10e8e191c47547f582d21fd27dac31307253ece41083909f5f041c0ae4f2f81d61482680c1d51e5e3402298c2c90a61066e0d4819a95b31d3c56c4ae98e9e2ba22c3c7530b0d3bee0198efa9dc30b14770479d80a21e727d1c5c10bdd3e8631a86330c0210827cfc73f0da21dba7cec04501291f3605e8f4484171b0c105451d89ee039c28e87cd1d613e6e16e878e9f2b16f42f74b6796be16e42b9857916cd3e4e2d3889c9f23022c04686d89f1719e46ae863a9e5b32947968c609f13047c2a98f390aa13e0e3a483509f0304641b44f7f823a0a8438f83829c63107c35f8e309ef70b9c3784f758e8e08944ef4f679d6e3d9c58349f79e7a16721b8c9f7147d0d461a883709ee708740fa4f7184420f3239cc72d0e7118ae31587209ed71d1c31b4ba1808a09a2536c5030a0e05fa4d7c97514da2e82486c0fd038a17b40ce85930a4d240620a8b9487030e044d7837912010e061c0890c9ecf156c5884f63862e177a75bc5731d6d3d7e2dc840c9ebb03f41df4ae98eaa1d445744ad98ea61d5456c4f5b8d6a19e27abc76314c1370e3a28dc29eab35745264f4f9e062572542c7171509293631a8a4d0f893d2e16b829092bb14244ae4a23949a288a7a3c2d705ba19e27a1c2d705193cfe0f282929e7b0f8400d4e8f81260a326d0c3ed08dd2946091836893531ca46d047398e723a3a1bdc37b14a2241c1c089a89437286c2ce4f3b85d21b7279cc4bf08453c5678a8a2a9e5b10bc63349e180aa129c4f04f078dee3c1c3784f2b8e8e3c0c3904f239e161c82606c3df181928462bc8a109e370da478cc0d90e413c5e04583cc85eb1c9c17a4f1597c209c45764f138e92370a786c67d0d760a32785c31b063a006a781c3211e05247e01e808f123d3c26045808d0db93c1e25b84e89e070c8c00d4eff896a13a277ec4b50de52e1656283b3152929b62d48b84949f29b4527857b16d1257e57386a315c915ae2b5895e94cb1d2428683230e4125264a4857314c93be608e82a10aaa142c2114ef3823a0d8a775c71f06c93b7e4978b3706fe292a0fdc72903f5295e52b8b070ada2c7252bc57314ad25265bf856d178d17c60e285f092872cdc2b98b08927b3bb413044818902250c2d6893c928325242d189409db71d2c390437b9492270c1bd892c86eb) (q (ReplayFast.packedGroup 6 0x19c41e4824706463c4c36387b71e3101f663e82d119060b0403e83cd059631fc168807f872e320a03ec2d3192212f464484c1190e0f642618c8f001e3d1464582cb18fe0b1464082d119060214040807f00fa0b0406180150eb21b341478295055e0e2c1ce8c7b18ee07542c28bf50f821f1c3be8877004216cc61285dd1b813d161698c91096e3d9a3d8c7b1059631f23ccc4bd0cde1e6278cc437190d3a0e25082d50f3d342626082dd20ed304e2998c8c9783322c511cc8d0866321a464c2dd1e891fa612e863483a3014c14c8f268277323409d80a981520f7c6428bc1191a074463a85471825074605c8eed0226042c0ad40a9897e00e479c8c8d015231f42258c8b01723f7c72a411585820b2446440a98fd202a464584bf022631e408a81d105820b14464d0771901074679c8617097e1084297854718ea068411e8c83014a283c3ce8c7f03a231da3f4c11318f212fc210854718ea06842978f390c2e021408a83490f6908f61a98d091191045611e824318f6398464040a9822631e425f84210a8e31d40d0852f1e72185c01c80b9015232443f48c8306a6025408a82e30f7231fc7658be48153044c63c8c75034241e483e40a5814a02a45114dc1822631e268dc6ed09dd33b614a84770716346a671c14d19192d9e05380a3144731e40898c24887b10f461247f385921fca41ec139184920a6439883c903b11446464819868e320a3f9c6e505ed176e7898420822f00fc04a866b05820b9416d8c7f18fa32040ec8117042a028c3f988330892113c7418c851916199c64485db1c991ede2608fdc8f630b0c1678c81192202fc25b8fa4816f02dc7fb4531817636ca10cc34718e9044e6f08113046a02d402541138f62044c6e08c8318ea086464784bf191a14c41a387b68a63044c01c80b5012a0b9c6488fa519020b046468dc11906206c40488191dea20a40d68347027a0ef429881150eb2322c29785e90ba508660898dc1190631d40d6821919220b543ae881d10320d1c41483bc903b044c6e08c83068e32343dbc13d0f6d086608980b500720b9c7cb4113991a41c478c8113027710e4643411382263f040aa8c751d3604ac11a8c7d16ce39646718c7f0c2e14bc40e8c9b20f6320409d88ae82273a6c11a8c7d0072324430c8f99191a3f04095815518ea0d2410c844b08721fbc6458c871cf6396467184b307be1d14511852f0e361c7408980c319d93e66642844519193c662258c8a9d3732342258e55191520760ec82c5048604ac0aa8c750692084c3f7881d0f6d37066e08de1912e321a6e0c039016a0b9404a84b3191630e62258c8c8f6b1ed408a4bc18882322a5b3c4c1016a00e469f41178c3a18646438f991921001e1c68176800b001400381168a83014c0ec8c3909ff08d4120804b1849086e64884ab095a129c6438c8f1912323481c8e8d068216e42e389490d4e2d9c5e0856d16f504ee30b852f18fa07646468c750276320c1748745035e323c10d871b0a8218ea10dcc75035e323c04186170a5e0764646813b19060b6c64082e919221d142a984ff1f5904ee160808b035a0d4c10d87ef1cf6045409d812b1dda30926bfc44d184930263168c34980f0d74094835781ae3c620bfc2e5002a036c0bf87211e261d14119417f8186005c00a810b0a5e0b9401e8625045a08cc11a833f02fe31fc1ab81130f721e0c1a68dc11cda302460380970dbe408c8038c8086af31d409e8c8c82ff0d5c17281eb073a0a54338895d1e2605fa61ac43d190d1f0e2508c8a8f2f16742ea41d1873a164c01f84bf0cd6025c0e88c81016e30943cb8c3518f91e5e6ae82ff200a1f0c3a383570c4e1c820e8c39d0b2612fc33581d119121f142ca8de10a8a05fc33a8e9a83a341fc1ce8593097e19ac0e88c8c8ef3196c14a41d180660e7409b877903021e5c6bf81d1002e17fc795507f80660f6c79c8c89002e32343cb813703021de283ec52f20f6186410c507b8fde39ec1a4811484330b4c1a48218a0f308d472a5077807202dc04a50758ce6309a839cc8d1f5b11446124f67858a0b2c6408fad18fd304e3f68ce318263d9a763c3e30035330621a8c8a841f0b1c64141e383c6083a2c8c4bb0b21327e01a87a51d8e2114005845a941f014c64f48238912283a3f4c039017239b227fc69505d613fc14880a718f21bc43f444ff897e1b9430c8243058a13fc63b819f034e31e463a854702aa208a27fc4ff18fe326c3f988330d5a196c3338c890b2a3a3227fc4bf00720b84335839d016a164c63c81a118ea151c09784ff06be0eac80c42918dca186412182c51926014c028800718fe31dc6b18215073a0b8414b87f3052220cc32d86ac99270b147638c9303b231ec6608c7e8bb70f9c25c803f0dca186434a8243058a19ac63f81d91936358c3f787f3053239ec4198c7b0d5a196c7078489190a112461287ed1dda176c73f852f0a1204ac63a8ea70692030c08947e981561fa464548978872323211cce61047231ea2edcc910fda394429785470c2e323c64684ad20e6320c16a875d03621ac444b88730b6a175c2ed8c790682055449b5073992202e4259803b0cd631fc16787ed0a8e323c2568c8d1ca2185c04a82e505b631f45118c8103b217fc12182150fe620cc35686671912383c2449071888a3212837c6e30dca322c64082db115d) (ReplayFast.packedGroup 6 0x31fc3ac876703b20e340cd82730e42008c0bb8355069e17d43438586841f00d432d845b0b020b543908671041d0b563b385490ba90b4600580b701aa31dc0288021035201f463e8035002e035c06c800f012a05fc3d2884502923bc40618015191e0b44644858517ea0e3463f8c270ce2196c390845b07b2321c2a587b685a331dc12b82cf8b3211da12bc0350cb619cc107ca6918fd05fe0bf8c8f095212946438c89041b1edc3cc906482ff0564643849d191605fc2518c8882ff05fc27184e515e6215c35b87210a92174a0acc5470f6d052600580b701aa31dc0d4807d18fa00d402880d901ae008400b87a102b2323c0a4849d0936321c644854700c23ff20a4c01701ae036400580d518ee06a4028802100fa31f401a80b70f42003c24c809502b2323c40587ef002a322c7dd80b91902309412082f70dbe052464384a3191205fc30b8c9b20ea31fa0bfc6d70db619bc3b3872082b312a4643814980c20d3205bc00f012e029404a84b71915002e06a8c7700fa31f40078c910016025c0528095191612cc25a84b1190e323c6448585182602da087c65b184e31fa05bc7a7105222fa005cc9101aa31dc0d4807d18fa00d40288021021e05243d187a10f3e3b2c439883b016e14bc0ac8c870c3e105c0058fa882b314bc06a8c770352005c2a38c8f191a1d742ec8009191502de06a8c7700a200840d4807d18fa00d40a487a310ea3b2c00b8159191e02dc30f8425190d02de3ae807d18fa008400a8fef0cb6309c63f8be5067e02da0acc07d18fa00d406a8c7700a200840d481490f463b2c00b83dd190e187c1a28cdf1a3a090c1228c7b19023984612414981ae035425684ab094e323c6438c891d223ff2087cc9100fa31f401a80d5002e185c08787450e7e1d1c09380b7029212842558c8b0fda321a0a4c65b0c2e324463b81a900a200843d187a110ea1f6c359875d191e40bc09581a9001e02542e985d7038e070c63c40b781aa31dc03e8c7d01ae008400a8c2718fe0d1405b410f8c2e324406a8c7703520ebc03e8c7d006a014406c80d70042030c00b80150e4217fc6138c7f073e07641c6810f04e609ec14b8667191204543d08a0f1de208d40bb820d0b0231ec73981fd191e1dd43ae8ae2822b035c06a8017095a12842558c8f1916321c74887ec821f014401080c30ff63c747788f7702ee12ac2538581190e3a3464440b783520ebc01a805104da0e345f2839f14fe1fbc79b882f0f3e1a9c0cd407d81aa31dc02880d901ae008403e833f06c204641ae8721190606a405b8c87006e043c11282cb0bfe32441078d85095631fc1c681150f4620c473141159b0a31fc0078097014a02547748c8b0962309464482570cce26da087c0b7190e01f41ae8c83023e0d8406a8c7701b2003c0878097014a025464584b1096e12d4644859f1922323c3ba85850eba2ea45c3410f802a08b405b8c87006e035463b807d06ba320c0d480d701b20d84390833f00a200840878c91022a322c24e87a3106206a401080151cc60ee463f838b0ce21be208ac0d518ee01f419f835d190602dc6438015045a043c6488119023e003c3e684b718f2025405c8c250292249a087c235006e06a40288021001e005425587a310621e0c21a8c8b021e025435580bf18f232047f48193052e398c1c5828d18fd043e64581a9004212d47c38c8e816f035463b807d06ba320c0d480d701b20d84390811f067e014401080170c4e1edc7fe8fdd1922322424c84b3097e322c647859f0eea02942c2875d11f23e1203ec0d901ae0054119807d190e0206313862f0e4101f606c80d7002a08cc11580d518ee008403e407f88b60e2c3bc407d859610f464884ab006e102c11a805102261fa463c8c81033e029c3d187830fe500866f0807f00fa008464480b719220b540408c82816f005c00a86a90c5a19bc19184f081030b040078021191212e404a807f00fa005c00a82cf0592045463f8c810cea35840408233045618bc17f828d1b8a0e84603815906a102060108c89097201fc1678c7f0cea005c19185da804301fc03e808100f20b04061801508a60b4419f83230bba320c1ae839d18ea05fc64882cf059231fc640878b18f605d411680b7046a309409c80211e4a043a0bfcc75002e18b43db850d02fe037a2eec32300fe01f400b82d5059a324463f862d0ce213c678987b6873b0e2c168833f00fa0204061835d18ea13c4612811318f204d408787b31dce177426084bf1922323c1678bf518fe0e7463b45dd80fa005c08a8c910c5a108a2d9c00f01723ef2278c2d100fa0d741918017089e322c3d884b318fe0e7406f850d08410b46229807f00fa0b0400a82330d5205d2042cc8f17ea322203fc07d010a32441678c7f1b0a0b5403f420f864603541ae82ae810b02142608c87096e3302042c07d0582003c00a8095010a0a5463f82c3190241dc6128c090dae0c1411640858582003c04a807d002e00541938085059608cc36b822d0dba0c141e1820f19010b2e312862a810b005c0078327071601f416080c3002a036428880dd0a1a31d423b8c771912021430b862d190e0abc41c8bff191d0abe1d184f1073d021611986dd0786309c40b407d98fa0b441658c8318fe0e5c63e82c519020b0403e9077184a0b44641800f1e8a322c1658c7f05a6324400b8015052a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207461281130b6602e463c804b1dda068411a822302561ed463e4005800e31d40028c8f191a35fc08980a9026e31e2002c0a5002e108c30b84210a1a14bc0038c750042030c0d7849f1e6201440028c7718fa036c040407d800e0862011c4bf0972323c2c28c8880170b9c31682331fba0cfc2978bf2800f0084061801701aa035c06c8c7700a2001c005802319220b7417482e305ce32046418c7f18fa2d9c1c68035010601f46438159191e08346448bf5094a3b9203ec0070046324416e8c8105ce31f411f82e919060b8c63f8dbb000e008c64882e718fa00d406a8c7705d2320c1718c7f071a076416e8c8116ce002c04980510042030c00b87eb1e6e3c74773879f04f605dc251865b00f9020e003802319220b9c63e82e318fe076416e8c8116ce0ba4641809301aa31dc06c80d70042185c0308c870486083c7bc82148047001c0118c8105b60b5c16c8c8318fe31f404187eb016e185c1a28be4816f020c3f580070046320416c8c7d05b6320c16b8c7f016e321c1a288ba816f001c0498fe08107035463b80070046320416d8c8305ae31fc1c682d918fa076400580930042030c00b8f1d1dce09ec0bb865b0cce01f62c084771911008e003809301b2035c00b8015004631f403e8c87010602047ee811f045d020e03e8c87004631f40038093002e088c211407d80fa3094128803101aa31dc5b3800b00a2008425587a30f062d9c3f9407d81aa31dc003802318fa0b9464182df18fe0e3406b839f011614645b3858318f6096c4da4023800e022c27f800b000e024c06a8c7700a2008400b8023191e12b444b8c8701f62d9c5078c7f05c2337c6414023802e008c25084ab19160524643402396ce002c0118c830016035463b8051000e024c00b9013190e187c66f402396ce0a42005c0070126022c06a8c77001e020c0d5819f0352323c63c8c831cda044c6b082e5192230946408c7d0482045c61a400781aa31dc00b800b112e321c00381ab2026323a003c00f0016025405b8c790d56008c6488531190212840878097000e320c03e8c7d01aa31dc028816d192502de0118c91022a02da0a4c5470fd902de06a8c77033e05b405b8c8900463244087800f0016025404b807d18fa00d402880210186005c00a87a10f463bc443a8149141e1acc63f865b19d905b644b8c870016005c07d414981aa31dc0cf800b112e321c00b875901f601f463e803501aa31dc0288021001e002c04a80970f4621d43d08ef1112e321c05b8c890046324408780071906030c00b8ec3067e0f441c581770b0211dc32d906f0d5902de6f0800b002e108405b875900463244253800f0016025404b807d18fa00d406a8c7700a2035c010852f1d22323c0d585850f4221cc2db40b780463244253800f0016025404b8007190601f463e803501aa31dc02880d70042030c44b8c87016e047c74883d1191e0e2c0d58ee517e902de44b8c87004632442538453021e003c0058095012e001c641807d18fa035463b80d90042030c00b8fdd0c2e066c3cb8c8e8047043c007800b012a025c0038c8300fa31f401a80d518ee014406c80d70042005c05b82450cb609246448239004605fc3908671079e31fc19f811f03b2392c3f58f371e3a21043cf827b02da0522011c0070046320a11cc0d701b208e2124c66f00461c82122c0b70016001c64180d901ae3cec11cc0611bc1066e01a805103563b0c3d0833f1de20f441c58bf4816f043c007800b012a025c0038c8300fa31f401a80d518ee014406c80d70042030c00b80150eb21da43b58721191e06ac05b8c89094a16143d087a30f4a3bc44398ecb108a2fd42db838b0a5e052414a8c7f1c4a392a0a4c65b0bfe116c3db83d9190d043e005807d033631f205bc66f059d008e3b4835f079d002e03e8c7d004601f463e80b7001631fc24c80071906035463b810f190e12fc25c84c1191e322464881ab0cce1692087ccc1016e002c63f8499011a001c641807d18fa035463b80210966011c25a8c871922323c30f81ab141d02de0528c8b09663782011c2431902091411c8c248017035463b800b035601fa005c00b097212c45e0400b81aa31dc0288021093201f463e80350f423bc43d288450016030c00a8c8900460a541c58bf500ff323c25f8de080473224648849900a2008401a87a5108a1e8c43a865b0046161464784bf096a321c645861f07b21ab426884568047126400b845b08b20f5c23c84051909002e24c80c3002a130426184bd190e323c644858517ea0f6403f400780fa31f401a80d518ee014401080c3002a06a400580b702923bc400384990982130c25e87a5190e323c64488450b0a2fd41ec838d021e116a003c1491de2002c05b80d518ee06a403e8c7d00a2036406b8021002a001c30b8061190e066c1078c7f184e008c32d8673191e32242548585193d083e0d480210186005c0ec838d141e326c0bb84a30fd616046448f1d08ee196c13d419b8486092464090771849008e61386710ce61c842ce82d4800f003c04a81491de2002c05b80d518ee06a403e8c7d01b2035c0618017002a05fc16880231912095c6138e7318fe16040034023802e002c1688159190e02dc06a8c7700a200840d4807d18fa00d406b80d9001e02540bf87a5108a1e8c7be8149105e3bc4061801517d20f641078c270dba) (ReplayFast.packedGroup 6 0x127a0c9c745032500d605f80348d4f054c74446a58bfe40b2143c603050d07a60f482108d3b1d147ed4697807a3ee233ac7590e7119be0598f8c80b71a4402d46458e4e2132318c3231e3518ae25086e68c4f1a3c5c446258a1e2a1230fc72919950aae34882aa8c33235465b45dd8642222a2edc64f138d176633b867d098234fa048c091162d11360d08135038506fe04d81be8223069c088443f8b2a39ca219c7171a4d036e06d8a4f087610cc2168c5e81b7036c2268447087e3192226ce17089a316a06dc0db1c31092612488b08b9303fc1a045b789ce307a2d9c5a91885161e2d4858681df172407745a58d161a722cfc72705f5161e1d98ea48b0705a4598416d8e4e05b22a0c1e11cce1ea228dd025068214041ce852481b7036c71045198e3e0c7c190817913ed062e075818a89ff2cbc4df8a4489e3291c268ca9306e62cca25ac4b517b61a8c5ef44b58d321a6c5ec44ad99ae2cda255cbdd17c61a5c5f044a9809e00c404c8c6c893f12dc68d44998e8a154a22cc68313a5115e58480eb130910f64bd868913010ab602e8e3b05590f76363817487a31d0c52842958bfe180c14a43cf88ce40c42888104877b19f433b82e30db50ee67cd86f6873b17ac53185ec86c30c4c199400586ce0da4172800486bf171c1aec50905710d562b683fd0a350d3e2fa8701105a19e21a5c0790c650d16076867c85ef0ff41fd8b3a826f04cc09b8c2885e73a5c08142e186021bc216fc5610b463c7a16bc73f0b860b56367876c85a73abc168c8c51042218c6d4839282ef12ec0bb42a799de33a46668c2f19aa22ac6704299809a1082148c015020909ee04581c884af02bc038424f97fa1dc2124c2e5079109160538243871a160a11fc05103ae29dc127423989720f6c2a185470e4217fc167422f80aa2252116cdeb0a8e37da069c0d31be108ae07f85270e3e14142838d730679086e18b8f631ba508660408cbe842b0fdc7b24213854e3ac2107c745044a3f8a106c9af178d076632281d90c9e191c5e441d98c8a2f4c3228e3e83a70064146829305c6334a0e8c6070109072e35b876e838314042828f74835f0bf481f41a58d76352a0cdc7030dfe0bea0c9c601083a18c20bfc317197d05de1f0847682db039c17d4159802e040a0a4c1491312039452c414981ce03a44b2413b945228642698a04822f00f41738ed4822b12ec04a41138b462e62087cb9f12762ec207dc1cb0ba5037638b871f06cd036e527844318cd035e8309041012903563c888051152134417940b786261a0c0ff903d04e20aac0c3833281531a4c74340a58d2601741a5408588ce19f2041c01b1c6a372a03fc4911e42125203ec7530e4e3aaa03cc71d0e2a0d9201ac2dd0dda0c2a011c6d30db612f433e4021807e0252001c00320e500160f6822c80073a6c0898c79007208d40018c8104be097463d8c7d000a01e403b80a51916001c6488619182a1fbc4178de1115e0b6c6418345077a1d7401140058006320412e8c7d007200147a282d3191632446848a22800b000c6408039000a32440038d09178100160018c81000a41dc24c825d18fa00d412f8c7b046a044c63c8619182a3cdc010879f034a01fa010cc7d0c321a5402a88ed191212e431a40058006320412e8c7d046a044c63c82c105ba0b6c16b8c91190631fc30c81a3141e12b40114003846a00e45b38c39191602e46f084b3012a0b040028c910006096c7768c7d025600d430c807d01521fcc64788090f0612b479b81c10f45000e0028c910dca00e461c8c8b01723784259809505822d9c175823518f6008463e8fb9044631fc15f807d00a60a6400188db1e4e1a944fa40218dca0b045b3811318f218640ea82151ac63cdc14c880918fe230c1708c82800b044c63c80391872322c05c8de1096602541748c8303460b9c63e82e318fe07641608235000a3bb409583451f9e084c7708c770fde0604417802102f101f60898c79034a008e6478ce3027500861c58192800f02fc46440059bc20014003807d1905001e0038c750066035405b810f18fa035c63b81a70042014406e87a310ea3ddc773862d1922020c111862f0c4e185c002833f0186005c007801520de036c1c583271b8a020428881770d621ab4011865b1d1a1d642ea808481bb020c05b810f18fa088c0078097014a02542598c8a81b70f443ac876d0d6212fc4198095012e1e9206bc0db01ba0202041c005000e31d404180d7184a035405b8005067e001c63a8033002a18b44069005045632446408c7f05ca1b945b38255190606b43d58783200d035e002800718ea20640038c75022631e40d080d5016e001419f80330042035c11a80fb0b66322c052810f18fa18b412d825d192204d463d8c810dc602a40e88ebd18fe01440e98c76821f001c63a8349000903ee30b808b05b6088c1708c8118fa31fc5b3854081af001419f800718ea0054025808b0456020a06ac005000e31d406a8819103a309424c80b7002e003c06b80950cd60ba410d8c910fda1f0a06bc0b90152322c24f8c8e81ab2074612811318f2001c09a8c74816f005c2118005067e001c63a8015012608cc041c34918f9001600284bf191e001c63a8499035e12cc64580a50186008425c8c8900aa3bec095808d1dda20f2002c00718ea008400b8421084614bc30b80051916)) (q (ReplayFast.packedGroup 6 0x4fc1d3837b1462238c45b8373075e29f41e9857d0a4a1e6448983e10a8e3c0c3c581ed06d90f4e391874f074622044628c630d2a238c3968fc7042e2b0a1bdc2a90af20dea1c2c7990a8e418a1bdc2a90e5a1c8c3a78509001e16642e285a1027e0e9c1bd88dd110223147e38c63148e1a5410b437b85521424007859907460eac39e837f06e60df41bd88fd11ae25a44ad8341023a149410780f50a3200121bdc37d06e61cb4391874f0b8a168409f852f052e22dc44088a70bc60edc1da887b118a207c0dd8fc70bc2318c6a784c509421a5437784c909a223c44e0892b11de04743c88ebf1a450aa6284800f1eca0e8c1d5873d027e0e9c4738abb147e0aa41bf892306f60d0429280f507c20dc400d8519023a1774002437b92f21c8c3a78afd114203ac40888530a420d843098b1a85530e9c1d183ab001e295c2848f650a4a0f841b886ff0afe248a007c13f06f60e8c1d583850552168445b83af20be04bc1d3800f14620ecc1b38a2c801f0e8c09f83ab025e0aa41fb905f06f60e142d088b707a61c8c3a78881118a318c34a872d02f2003c2e283bf14ae178c1bf8fc70366056c10b892a87a70ebc55d83b306ce2a2a1c2c3ab07461cf4563837b0e460e8c1d5905f025e058c39e813f074e1d54453881f14963ed41d7837306ce2a5a1bdc3ab07461cf459b83a30756417c0978163027e0e9c14b8e650e9e292439488a7103e227c7da8a95075e0d9a154c50907560e8c36b4265945e29ec51a823da002227a10cc1ad047900461d38e8506a200441b74189a03e21ec39383f9099e15b417a85e70312121a0f5c2a90ec904fe1d183a7075607ac09f83850b7209943a48509023a154c1bd8f6504321c741f3873d0ed23d3a10cc3db0a1208621bdc5c50b721cf43a485090b2a417c4ae804d1e7217fc3d08061054a3c5c7b686f109de12445aa4265874e0dec1d3868512360e142dc83ab074e07ac08483a3027e1cf43b487490a121aac1e985dd04ca13fc2a984071e06006c24a8cdb1d2113fe08f801a84cb04fc1e9822507560e8c1c285b9074e1cf43b485c50f220af42d5826487a70eac1d186ab070a16e41d3813f0b8a07ac3a485090846154c0978f65039a24dc08483d30f92122e27f896287a716ac24583d301b513fe47e837f1305085e10b86f0870b04fc3a4850907560e8c206812f0b2e0e142a783630d0a0e9c2ab82250c5a1dd43d3868309fd1e9e6cc8a408eeb119c81c82b10de21dd23d0c08106d91df626f86f68eeb2bc43448af48a9f04fc1d583a3081a04bc39e8749079a0b9482f8368891b03ac48e40e9891a25b407488fa891b03ac072891487771e84518435f80c616e42a743098b721c2a09fc13f0efa0eec1d183a70a1229045168a310d061dd41848a44827f0eec284813f06120d7c6c686831e990d7e5468683152104fe3be83bb027e0eac1d183a70d0a07ac1af87a7151a23843418a91042e12323d3c2970eea1e861b98e648eeb0eac1d181630d5614241d9889f104e233444e85a10ee91df61d583a3074e1cf425647758a9e165a39ec5090b8e344c3a086d7825e15421ddc3a70d0a1e5a1afc77d0d121a041af8af10a122bfc21e8b21157a2a34520846707760c2410a8b1b02c604bc39e889e86bf1b5c1af8b268daf14243ba8b4e86bf04fc2e38c5d0e820d7c36b477d8f4e1e823bac5c718ba1df43ba46d78ee21dd468b82e90c461b5a3d0cb3515ea0d7c3d047a78a122b0c57a8a930f420ecc18482b902c61e8e2d0889f1ed222723d0cb230d062cb23cfc08106d11bfe28483410f1640ac10a85dd07b5123637b86f109c606920f5c48d0dfd004609f83ab07461aac28483a70f161494008820703d5123609f83ab07461aac28483a70f3e0d441b783410f16081c2928215002207ae2468791057e07ac13e8f9d04c11e7e09f83ab07461aac1d3879f0f160dec1d183a707561aac09f879f0f16142429283bf0f32040c10a83db1a6a0894355878b0e9214241b4871d06461dd4824891f1aa11e7e28485dd08461e661df85090e9240ac74485528f2f3f9c57b400586d20d9c7b880048f230be417f80948f170d040df88eb1899153e284840d025e153a3bec8570b2d1de6290880106c11dd62848d1320be38023b3c1791ebd1cc64bd80eb15fd1a1634283a70d1e1cc408e8b250e7322245204731874e363452046e7a0d22c9a342c68f0d162c8c3428b210e72171428483a70b72171c3b482170ece3d94398846d0eea154c21186b50dce1bd23bac3a70ed2085c34785450e921bc423c8409074e06943ba80b914ae3cb23bacd8d08f210245338a5314b51da64758c468ecf1ce42e385b90e621a3c1d583a70746058c1fb812f20be2af434787670d1e2c9a3b3ca41163625ec57f83130e7a227c1c98a8d075e0e0a39ec8250fa2062c0d981b902b6249239cc50907560e8c2068597025e15542a883e7097239fa398c4790dff0eac1d183bf07320852016cf5f0b7200b2373c6b50dce02fc37846e79eb609fc20f80208dcb1c7438c871f03e2361437c86328dc713f42d6853a8dbb0ecc44e46cd8e621cb455246b39c121cf455b46b1935e2eca0dfc0f5003504860cf81be817b02f409046ad8ab6217a0a2c73502891aae231904a8537027414d405380a630c2312c71b0c49187e3a7861e8c331864458449f817e) (ReplayFast.packedGroup 6 0x14bc01685451cb2185c0308081041e002a040c1110f723c0476587d9024235c455f8c0f1b0601ee16083cc80c307b40408225065100b60b9851b0bd20d64280812b0bae14bc624902b0e320f2c00581110f763c0441f87d90242363c6c18d8b070a0f6420b84ad0c8e2e12005c3cb1a563454256818512d60ecc4b440038bae001429783ab074e0e8c14b814b0eb2000c1a081031942056400a80c3019a0344067800b1a1e0184727802d187634f409980a1115a06847d84061806605cc28085eb0be635942df827b01ee06f41e6878f012e02d464c8d531a9a30ec16381ad003a08dc6af8c0508f23bbc679849d1ad2356c030842280170eac14b83a7000a085400183411942002c13d814b0eb2040c066802d0bd616fc0de83a3079a035400a815901ee02d43c7805101a214042eb83b900f60324057819903b20e8c80e82952071032636d80c9093101ee04b875908a601ec7c889cf0db619c480e407b80f6330c2278c2880f701ec0b7844f1c220b1c6fa40af9bde31ac7148e2304aa00c4315407b81aa02bc24d807a81ab06a40d38d2a80f734dc6388e2b034e129c03d40c980c21b6a057c05100f631c461b8c4b08f600cc37584d680f70144018801d046e37d412a8ebe805b394c0cd400b8682040c06880cd018605cc280852f0be63934727866f00163964030878108f2219c160802d1a2a363c61f8c9d0066069c1c288bc805b01440c2819f192a32f46638c29026e129c050862880170d0408180cd1f063122001c14b0eb2085400283ab074e0e8c14b8109005a16fc0be800b0076151c03d8cd119f2014401b80030be61f2466a806d056a0af415d866f033e33fc6728cdd19d233d425183d90586075c01780a702ca32d2001c03707460eac0be8cd100760a5c13d85e9039239c40de83cd1a06025c05d8c2f0fce000c24e8ce9003a06a416382371dde091467f407b87460eac0be83a701d201ec0b48d5b015e06cc07240af806e0e8c1d383ab01d201ec0b4817d021217cc3e4806d056a0af415d80b3012a0b0469e8d5f1a9a35246a080a70056075c05781b501c608ba057c48d120d01ee0a4893501d62422005c3a3000a0eac0be83a70212052c3ac82150a5e002c1e58f17079a091c16d833f03920b0417485f30f9201b433d807b01d204b40b48183029225146ba8d950cce363a03dccd519a233346748d0719fe01440cf80c9014e129c798400b874600141d5802d02fa16fc1d3810902961d6410a852f052e01ec2f981b30392025c05a80af01761f9c0728cd1199a33a46818c2f0006002c1638ce106a609045f98ef501a9039607482a701ca1232153ca3d120e147451c40e9855203a4482400b99a233346748d03185e000c0d48033058e007411b8cff048a33cc77788a91a0e12743ca8cf91e0227c41f3800a848b11e423f8c0519e908de23d837a80f70e8c00283ab02fa0e9c084852f1ca61f2403682b5057a0aec33780b3054e0254160807b05ce19ec11b8cd119de341c67f8ac119c908de09681831b06363c6ba8d95071a199c1548916825b34f46878d5f1a9a35a409689e080f709141b68d3d1a1e354c6a48d411a9a3514096823700f50db60288183018e34546c18d8f1ada35e46c38d7100660f5c0158353046e3402122ccd519a233bc66e8ce519d2338411b8244854f042401c803d119e0a9a154c0e501ce28ca0a5c3ab00220aa410a800507560e9c1d185c102fa0db42f9838707a624bc0728b1902d233447278103019a052a1e9c38706da0e8c00283ab02fa170410a8d3d02d22c621c3c3a30b822b1a1c2c4a3094e362c6ca80611cb10db600283a30b820eac1548215074e072405a836d158d0dee24d8eee86db17040be8b19125e05a40728c3b19a23a2c09c8d0e85530e9c01685c1149508561d583a7091507e632689a28337140472d8524827f02f43ea402d8756004646f81c90bd9003e007896701ce039452e400f927223fc075890a800b0e8c00283ab1ebe04bc2dc80630a12154401685eb0bda1abc2aa87451f7e0f9c13d8e5102b90016007851507460eac00287490a120d04292821507c20044202400f800a1d243a2872b07460eac39e813f074e0a5c4d484ad0e9e229c40f800f1d4a16842068163033607e4132ca31113e28b20fcc3731f6a29f20cdc8a7103e09947da8e64801f0e9c1d184ad170a1bec31e86e6800b0e8c1d5813f074e066c00289a90e7a292c56387551612252422b88a105ea20441b08613164d00160cd83a307561cf41d38edf07460e9c1d5800f1eca14242cc819b0e7a1da400284ac8337142400785991eca0e8c1d5813f074e0aa40fc819a800b1e642a383bf0a1214941f08f031e9e1cf407a8ce7000907e652487290e9e220446288f50b42142429283e103f23a9444e8733152a2ca43cc8f030a8e1e7a0fcc3af070a2e120cdc5090b3216841d5813f074e0a5c52b8e6513521d3c450885310222204462887b163a260c52488f711e627bc58385e30bc23ad40dd82fb06c2066c29081b709f613e4752875f005e0ecc1da8e831fe23b8c40d81f9070d0aa63a78509001e16642e285a1075604fc1d387230e5a0aa41b68881114221ec462881110a6318c34a837b0bc20f4c7e384c50dde2c14523898101d614841b0861316450dee52b836d8552142400785990b8a16847b283a30756))) (q (q (ReplayFast.packedGroup 6 0x3e3c3ff401d8582353461d80a3049a3502005c3a3075605f46a68c3b01460a5c00583c9057a354c6a082c70499002e0be83c91a9a326461d8d5304a2027400e82c7202d0006001812b000a0eac1d3800b11be17b4357800100620784012811d02aa00bc0158df71bc637bc62581b100da3c141b78091095a32ac160823500c900be001800b004a04740008005074e00ac01c8df68057000c0058025023a046c35788df000e00ac6ee802f1b66137466781d8805f0e9c030402b874e0184457402580620004001800b0d5e237c09585d7000a14bc14b85551cd600bc01282b105760adc02982c105f200cc72a802a80670144705402b82c6065401980b503ae017c0888d39192a30dc04c802a80bf1ecc3dd8f1d10ee09cc02f8e1480a7155425986af012900c6000800300161abc46f812b0bae001429783a3008e3d642aa8e6b054212cc017866b0cfa00947b682db0f5205ac3768e39061900966fb8def0062348a000c00300161abc2f688df02c604ac2eb80050a5e0e8c01280470aaa39ac02984b3005e389c699866b035604446ec87b90f763b2c43b8f59067e025c1e682e505d236fc0008c111c522f9435185b4812f12cc2a04047823a011c3d483ca80a71abc09580050a5e0e9c7e88555096619ac01980971a7206ac2c284a500be21bc4398ee700a630dc0ab8ccd014205c465f8c9505ca06f204bc52f02561abc2aa84b30cd600cc1618297034e04443d987bb1cf61f8443b805f012e1e74029809d18e633140ab804b057a341411a8ecf0169025e25380bd1c5900ce6ef8d1f006306ac05740258006002c2f6812b0bae001429783ab074e0a5c012806d056a0af401981a90062014405a80971bbe02bc68f40b59b5e3464057c585094a1e140884097825614bc0eb82730ff23c040888d390b0a3dfc04840519bb2369c69981d71f960442018c52f023a3b740aa803118d637646d382510146090a018c2c70352025c01880a300a234146ef8daf03ae325a028c0510b0a12945dc40339c2a382c6e781ab0b0a12942d8887110e63c04029811118ae39c469540258006002c35785ed11be058c09585d7000a14bc14b80251c2a06ac0198d2b0aaa39ac088802f0f76382c43b805f8b0a12942d84033996204ac08e8edd02aa1f9c62b825100bd00960f08003001617b446f812b000a14bc1d38297004a02747bf8033015e028476e8155012e0244128858500be061c68240af858e04443dc878306de08d417840a1807234e204bcc730073161404840338006027416381a905d6002c35785ed11be01440958005074e0e8c14b80330236055404b803909623c14050874506de1bec11a82f11012201479987ff081e319a050c6af000a0e9c2a6871f0a16375c13f82bf06de026e103801a8073000c00585ed02aa046c0b1854b0a8600e438e83eb0471025e7138c6b095a024412880658b5e12a201cc3a707461c84194836f03da079c13040338006002c35788df0256001429783a70aaa39ac0178d33095a02443ce85af1c4d00be78283e71d1a09fc33c86cb001100ae0288585094a2ee43ce8031186d009666286af1efe0dbc2568091046a1d742c28cc7197a276408b8ca71f9e328a005c02d000604ac2eb852f074e0e8c14b85c10b7e17a4005802f033e00940158cab014e070c3ec87dd1e021e0c0888c95023a0f2c1b78cb1046a3fd2015c3a707460a5c15880bf194e3db4658838d005628c41be8e6480573f3c04b4025800600b42f4800b005e067c2df85c10b4204ac2eb83ab074e0e8c14b806d056a0af415d866f0166019401c809505820e2411a8025020e056c08e83cb010233a41168de31b8e366c6f380c70056060c01b83d5047d0096160819f025614bc061811b0102348c01980248103029c1788835038500be028812b0a5e0eac1d38297193a01b415a82bd057619bc6c78d751ada35e46c381d7049600bc1eb80650102041c35380c31a2a00cc8078110810301440ad8cd50a8e031c7668d8b0fbe00dc3bb406582be058408d8106804b01446e38d9b1bde379c69181d70efe0442005c5e90b7e17042d0802d0006175c09580050a5e0eac1d383a3004a056c0af80390172041c00b80d1012a00ec00581110f721e0c1d182c1074e26a456c82971d0a0dbc048823505f201946bc809d05e100ee3a48ec920c500961d389a900ae00141d18ad902c604ac1d58297023a046c742836f0122019401281070f91009611a803b07560e9c14b805f187e1a9c05c8cd5012a009416082f91ade35e2032c4f7030a067c04d812101e21f5c01282fb1e5209d423e8064805b000c00283ab074e0e8c14b85010682146c0b980f50cde00b401d811d0a9240240df8ea703e201ee15f8fbb00c30be41b7402d82e619bc726851b0bd20d041fb80f506b21404095852f02be395411a802d1a1e34f46af8c990342026c04085451cb2185c0308d4504320d246a9807b0f69020602a812b0a5e40ac6ad83cb095a128c6a9834709920ed453e402d82e60d0428d83590bd239340af8e55046a02e433785bf01ea1404095852f005a327464a8cbd02221ee43dd8783107e02048158cb90796128c1ec841719623fd430e8cab012f3e946514081846a14bc2a28e590c2e01846518219181e01ec658402d82e6395411a83410072393428d85e901ea0d64280812b0bae) (ReplayFast.packedGroup 6 0x181c00780030e2a31340b983e50682140400e801a804b003c0018715189a05cc1f283a707560d04280860905e607c40f3851b004a31248158e8b0be619bc03d40258a3605cc1f28f38803b03342a88f390c71003e00180010e2a31340b983e5003a0e8c1d5800506b20d0414b8603004a1c5462683410a02003a012cad9004a1d345994025804a2c940df8888804b1ca407086890c9606fc7328983162e24b40a68212803b0e9c000874d1491003e67380cd0aa218e42df8623042d00261ef902a800700241d3800100062c1c2bf891d001e155408e8e84801f00240008b07000617ac1d38a390afe2474259800f1df22a22007c009074e28e45838a890012000c00083a714722c1c2bf891d023a0a8471c89b88013000c1d5801107460e9c1d580050002000c2f681b30d5e237c2f58297001e15542598009054200cc04a4009803a0022007c1b3023a011c004c1e10ae60022005c6cb02e900260158b368007000400283ab074e0e8c14b85a10b82000c00489210aea2bea004c009147224741bf8b0680132b642458009001615d4489400b89ee1c9c0b4858b10ca21ac40888530fa6209c005872d0aee0b4c03e8907076a0c4c075820503be0ccc44c851f00520df4307400b801e24b40a68eb0801324bc2bb8b36800717040008943000200140018eb3162d000e01683a7004a26a408e8749000a0e8c2e08ad90b420eac01d84f30e2213dc2a98b07147225cc0b482d3075e00f42c68453000622040fd88c504da318c34a86671e91000e2298025160e00b41d185c1005e000c2d0800b072a209c4668c630d2a1974581867702ea0fac004400b88a616fc2e0826d0cc62c0c33d800b03b6273a01ec3a714722c1c2e0802d135200141d18ad90b4221ac4348827119622cc0ef8c6304da197c34a8b0320720f6c33d403b805a0e9c4d480050746170456c85a1075600ec5838a3912e61cb418981690b06162c432886b10d2226441388cb0bea077c631826d0cc21a5433c8b02807700b41d389a90002000c2d083ab007600f426f803f02d2162c43288530ae627bc57b83f90a3d00fe2b98982807b15cc599403b800a0e8c2e08ad90b4200041d585731306160c01cc689164900b61d18001052e39942b98ab8804b00141d185c115b216841d583a7052e0094256402782d213dc016402593520dbc0488e85003e08d474084f702d2162c432886b10221f4c413889f04ca077c7da8a95062603ac10282cd0e5a0ccc2c18899004e183a001c5c1074e000c25680030be606cc00283ab074e0a5c012802a805b234c806402b9cca260c5248b17160e2a540b4818b0406227a012c1b30b4200141d583a707460a5c0488e85003e369427b816905a6162c1d9886b145a1f4c0c5400b8cfa19ec38e82e714e5000e1d185c1005e17cc0e385bf012a17cc2e081c7004a04740ae83a713520e8c0178749000a2b642d083ab052e00cc2a9802b07ce0f7c20e878707d61244025830f0bb2088417c8363075e0ba437a8b550eae220441388c50f26000c1c9816916323abc58b40039cca22dc56340018746000c00080cb001600bc01640319cba36842a9402f823a1d2401e803f011e154c1e6871f14e500b600180010bd617cc06585bf038e002c0168025023a1d240ae802f0062154c019c0dd05ca10ca018c11d00561074025822105f20d8c17486f503b100ae08e802a805f071c04a402d823a1d240e38173189a40ac1ef809500573c0c01d402587460eac1d38025079a0b940158cbe804b04741d583a7005d002e00283ab074e0e8c14b80910016007c0b48e80803f0eec53e400b874e000c1b78235074600042f98005075605f409582971aca002c15e82b7056632646a68d49013e0a6c40488071e663ca43ff801f1876355c0ab834120ad002e00183a3003a00141d5817d1aa600046b283a706de17cc0e385eb0b7e0a5c6a0800b1a920ac434b8d4d04c2351405582c702ae075464b8cd08017000c1d18005075605f46a0801d1aa600046b285f302560a5c16681d70016326415d8d4d0156325c1268cd102ae30ea005c0030746007400283ab02fa354c166826d1a820e9c0008d6506de08d404885eb0b4217cc095852f052e015c04f8027057e0c04278803100fa3a141a0815702a230ec6878043068e06b461e4001874600141d5800302fa0e9c14b802d00022fdc5fc800b05620aec15b8d49193235040138025003a0dbc0488e8503c2354c11a830109ee12b416684f100620bec4538331103e0992018c6890d020122012c11d004a1f540ad8f6d005f0e0c015c323020d009608e81971fa239ac65f8a651ff23eba005c001005a0e8c00283ab000605f42eb8d4d0016009416082c7058a0b246a98d451ad20f3401e813e804b0474687833f0a5e0eac1d38297004a30ec129802b00ee02740538c991a7a0af40ab8d411dee3342015c2f1025620244058f010fb603142268cd102ae34f2012c11d00823f940ae8197020e1434150400b80060e8c00085d7003a07841d18005075605f46a68d53058e04ac1d3800b06de024425682351aa604ac1d58297004a34f40cb8e7102ae359c0ca8d0f19a216bc015834719323bdc15e8d408057013c04e82f10f062fc2012c1a3010100762fe8f5880170e9c1d18005075605f41b782351a9a0a5c61d80a300160b0400e82bd1932)) (q (ReplayFast.packedGroup 6 0x162431282a704ea0522153c59700260f32139c2250e8e093413942a1844a1d1c7d0429d844a1d1c35e8b0d053718cc31a86011fa901e6112874700f209e413d42978c9e29c214ac64f161d09ee327873880f30a0c32788b50216010c1d782250e8e093403c85890e462c6c5878aff04a616a43b181bd162a232c43f85dd118e2bc4041827b0602098c04d8e1f0d55020e07e80828507193c593427f8a063e9a13dc74f16362c3c5908763106e230213cc31707420d9478b8f6d1c8d01e608586190c9e01e2021c2250e8e0d9445c804309821b0404a8275835209be022905080f3089403c4243844a1d1c126824280f32c6c5878079164d090e18b824284a713f43a382530b5a1c741374273837a14940d18f75047f0f7c7b5410b8c9e08fa03cc4f50b52158c3a3826f0e3a01e41b483af0216409a137c72d0e8e3dac319840b0d2a14ec7a98c6281a313d406842658b82020212dc6930559095607c801a82db13d40b6419b8e8e0894126819a84a716b427e836506d20ebc0858db884a31d1c16d82dd069509361918f8084971b443678094847716a43918fc704762202122c74f0ea22f42121c1a31ed601347ba42418232006a11fc655164508f63188a5084771ba43708a0081a7034c44342398a16068211bc3b31f26169c0b482d0845f137c30d422d8b4e3a92115c1690479086e07f83be8433401452642178d921b2c04a42158d92302c25c817483e307c41494213a016033a0f1cb0d03c622c2107c16909fa082e2c7866c82431b1c2ff83dd0e7e0482102c5010341080e19c8201841207ee09b8526810302043b641e79ab241220f1c5cd0791078617c82ff0129077e04581ce839302340e441db8b9602520ebc0ed0cfd07563a085cb05a9070e1e38f9e83830e6411d41bf84ce26b413141bd8e3607020dac26320ee099a016c71b0e3e00b2037c90d1d4203f40e2852d0be617b4247859300dd01c60588070819f033c29441b3819e350a04bc0cf012d0206067808080a7033c02941b1819e3a9a04dc0cf013506b606781be8357033c1dc41a9819e09e20d3c0cf06890696067822a822b033c08a40d3819e034a0d1c0cf19cd06860678dd4833f033c107419d819e3c8a0cdc0cf0435035e06780d68333033c0d24197819e3c120cac0cf1d8d001e06780068317033c7334083819e020a0c2c0cf041505c60678f2a82df033c79e416b819e3c2a0b2c0cf10cd056e0678f0282b3033c6b94155819e0c9a0a6c0cf1f55052e06781bc8293033c736413f819e39ba04ac0cf0129006e067801a826f033c71a4133863e0f0c18141318b7a3fb475d859a801b00342cd40d181a2182c3088644825b17e462241218f8a3e2a08dc2250d4904460678743180609bc3b640ed819e03b2084c0cf0b7a02040814107838e3e52081c5bd0ed903de0e782ee81e3211422d40e98ea63922072c4010a49038e1ab812281bf13d42cf40dd8e3e14aa037c06f033903563a988a08143028469640d18c1a1f8a067c8f50c9e23a2065c0a11a55032606486490ca62f2a064c9cb0c7e2732063c6770cfa0b8c80c40c58c9a2baa061c961179e19345ef40c193a2193c6858659139102f62179052816b096c0f140af82d21c4a055c6990cd1029e392872716e5028e39786cc8143028429c85351c09028670385371c29027e5438b1106ee26ea04ec17d01bd026627e8afa812f1444287801a81232a3459283771379023e066812281031dc42f680bd0bd501f602281c7018101ee27286f480ef1d3c3aa8aec80db04e40988c2a80cb33240a18c3280c332bc1cf405f96720ff45a340578ee62eea029c6050c0e06fa018c0311fa604743028bef0cf20e6c2374051802608ea027c55b1735012e25a84aa8093137c37b849301620102023c5330a6a3492021c7190e3a18ca020c06b092500fe01f8b4d0d26287a01fc6910d1e281201eca25143e1a1c5e7403b8506181c7b940398e8616f43b8403388ce05d2016c2990c7500ae2b084fd0b461332000c00f164a000400780258c7e2ca2002c1b90ae21472000c00f074e292400782971cca00940028b1702d2000458e802b166e00cc0168b2f00761ad401c8b32807740e40ba826d08a6077c74c829c80670a5c73287550e5207ec45988a704da21a45d6829d0d2a199c81c8b2e8057003c14b8e65004a001458b816906261d5439487450056229c40f8393075e22c4017cb330c9a2c92015c02b075e3ed4412802d165e1b1c3b681750b42114c100402d8d062c92015c8b10ede2ccc3638681165d0096007801f8756260a007c001000a0eac1d3800f004a00b401988d712f225dc2bc837d12b6007c4bd8373091625a408e8e390bba00ac4b983fd11221de4017843c8067001401680330af2195432386590c9e2c7c58a8169003a2c8c30c8301164e1bdc37885a7098a1a542f08bad10f100ce000864f163500be0fb904c805b0e8c3278abc805714041a0902b037e00a61ef8524801f003c012c3a70685007e323897c801f0eac00785150c9e1cc2007c9e501c20d02004c4b31d71000e136903880030eac1d383a3052e000c1a08173001e00044718009003d000600783a3074e0eac0028003004a1d34000402582e60d041ac850113062c5c59b88f502d200241ce8a95170a1e8a004ca651362040c0048f02803b193c4de400f804a) (q (ReplayFast.packedGroup 6 0x75a264c399054d12f649b8903123224444a98c1720d50bde392864d114a0bdc442861488570c9c25e842b0f3632b225ecd7d026a349225ccd29026a360225bc00f12590c6618c84a582d6074c25244b58df618fc373434d88460d341ed8093055912ce7ad85ff16561ad47aa40a392a2028c48744ab9e1a19da251c01709450c9e19389828863315c2188e048903173c2408e14889b109c747844c841f254c47f893f128e24644a88933041e240a254c6210b3d129e3a9875515ad129638e84a102d5040e355801a80af040c02b864b17223dbc5d24217842e18d202bc1030c96015a011c28d0045128e23690488943119433e449d9436166224dc49b0d1a1a2c34489fe8937126c50e86931695126e3478691140508ae1158bd6800b268c5be8baf15d625540028bc289331a343488bd2841b26bc10686b10b462e6a247ca2917be2bac55a8b7d11362f8a246cac915322d244ff889b169d120e2418a1c89172a9c56d8bb7142a213c5dd448389062aaa1a2c34516e1121e5b283f91685120e5ea8b71179a226c56f447f82e60f7c0a4445d943e1934514422b93322e8c570822b1559009e5f08ab31b7a009a22bc4571565036e20480da888b38bc5ac84cf1785062e37b86f109c6136c0c5441f883e1144222844b18bd110e7968ca5195110de21b845d0862110c70144379bfa313c21b8df888fb17fc6e18239003511ee2ff901c833b1d1434e81a30339107e20f8441089231c2237ce271c5a199c6ef445f8fda276c37742198d6a2cac10c8f5a84b707f412d445d98a210ac62a40f181e21e92226c7c50899115e51b8be1179e267c5738457175511664aa864d12a1115e392822a821f2844087444f84ba34ba0ebc4eb096e065c0eb444d8f1a19fa21ece2f16b22df45298bc28047008c33c42e385c60a3220fce1b089e31821f8c78d07e1105e5bd83f916ad103e5af8b950ab62dea013c99f16f62b9c0138baa820b005c0824299809a39e414c410f821e15ec2b0893e821f252c2b48b8c8207040c087440d959e09c4503413184e22822089c4c30ba5043e5c58bc50b5a043a081c93b0226043a006c743007216f4081800d097a11c4098801702f100e61e1803888071d0c081410785ae070c0b2810701290f9e18f86ab02b50f762ef81a302e10f5e27085f281bb037419e4309860e137c184870b038e01ac22e43d583521bd204ccb0b013104a6293815d0a0e04a216cc63f16ed08ce16c8232850304dc1408c2c87a7364c58d425185b20942132c74104c903262ed80c887771cbc35943b98e6a1b8a1dac4df092d029e39180a6873f14146e5439d8eaa160a16fc75305bd0e6e5368efc86930d2459443958d26120a158c2a708e20fdc158439387fa0fec49843838e7e0e0a1c6c72107c6148c2014389880a14b21c3c71f0a0e14140ac833c870b2c3439f82498d7a092414d438383460a820d0c50903410dfe18b8747044a0da408f8cbb02b10d2e38f8dcb02d5026604c8af885a30b441a54353843e0d4a1bec69902890dee0928feb0a0e149a1b6c4fd0b5a160a1abc37915250d4e14081f482131cfc084434b896e1b6202bc45f00ad08c6118826886932a3c1b98a42868709ac1348f7b0da90ca610f8c2c864f0de44b442bb88b220dc59042839cee1dea007c64f001e0aea02fc3f900bd093e18a827102d20e52122ca9306f224aa0c8cdfb0bdd00767d988c4801f003c1938191034a00720c8c64f032108be2de824e82171a54378400f8c9e1954591861902161d3400740a386f22492007c00f0c9e028c1d383428147010c546400f864e0e84007864f064e028c02186e70e4627cc590906b1579028e122804301462a8455789e3153a2aa427a868705062a9c11783a10dcd08be80f87e3045e0fe454c400f8caa193c5918619001e0ca21a2c3f916950d0e1b98a408323010c546837903210cfe04582231c8d0ca63278b27064e0e84327832913e627943278b210c9e226c55e43298086193c54640d38346034a193c64f061b010c6c442ff834618ca17dc6bf083e18d206bc2e70e86035a17cc2ff05e7011413542eb83522e82088c1110d860baa178ced70209044637781110de10bae173906d01290b2628682c885cf0f1c3628c0285cb04dc29242d59c6e0512169c0970b2d0b46045809309d907260e485ee859b130c2f542c98e923e22163c4e309b602520e7c08d039d0b1632782ba8587139437b406f874a01ba160c4f507fd0aee3238b1e856f03ac2cf42b589c61bda159cb5d0081010e323864f00862c7a02bc05717390ac667b84bb054d0ab60f9867a85530ec48088cf6854f140c81842a1826e1c8214bc94d01290a56281872085071d3c2d48723114e22cc42c885509ea35ec629427b878e025213cc3c1012909d612a852684e704dc2938525080206b2129c6030e361804121c1ad0a4d01e615284908087010c00ec6590039010e0858043033e09ec0cf8225062e01e435e8b0d1a1a18d20d5c4df0e1606ac18341918c9e24920a4c40502e5010e085829d008609ec03cc2250e8e09e2021c1490486297c021855d04e60642021c10b053a01e412182750086052452f8297044a094c51e4275854213743774149852a159c195827b02160a5414e828306560894129853f0c4a010c31a82a10f8a12fc2cb40438d821afc0218747044a) (ReplayFast.packedGroup 6 0x22c10b4035806a022e111809480eb111c2168c50801714543e283cb081210bc25884eb1fae02e40b0840907960b8c1784007874e002c19e831907420e9c005833d0636043c01183cb0812145403a85ff1aba19e436486a9085e13ac0038ad480eb0e841d385ff0e3e1c6406380750f8a18da03ac719075201d47af8e5d0c6d002e08783a1004617fc1d383a90016074c203808b01e6006c143821f027609847a08165092d022e2ff80f70116088c09d826a811703dc122823080170ea41d0810f0a2a0cdc05383cb074e102418580f300e614641778cad0016022c6ff8eb7036a2d344cc805d143d06d6326844b08ba2d644ac89a281171d1410f8287042a06d2005c0730bfe11f400d83c50016357433e867908d63684165400b8cb6185c11a8db5068a0a34045800b03ae1f142174345853e228c6e442ef8a1e0bbc1fd84d08617043c20483a90742145419b83cb05220b8c23e82f18ad637fa171c50f05c60bbe32a834485c70e4c1fd8378821f043c159c3870a4d0a0e2ff800b0f1219f2087c3a1034a0e9c19b833b021e087c0df4231827603dc130410f8bfe04dc08786791aba0a347a1808b1279043e16581be80470e9c01183a1001e0bbc18540578bf61c94061804b95d20a0c18a40238046012c19a8209074e0ea41d0805705de043c1528189880e1c540e9410f896a043c1e5842f1e423f2404580bf017208c205dcd6b0565015e19a820907420f2c1d3847d0bfe0b8c23385cf0402285c28a8e1500ae0832011c04b066a082419d81f707420f2c1d383a909ce01cc24d802315d20a4c05d86d3096a0bbc20481890906122c22084d5091a0fe46fe42ef8096080619d820081770e9c1d08293001e126c1e583a920ce105c09b80cf080a402c0bc8469047213fa011c3a70096139c10483a1079602ec0118515085e043e1a683bd0c0a1132011c405201605bc302802281770cd4104833b07420f2c23e85ff0a2a0fac067900b02de19f40058e928097043c05d833d00960d2c1d08135801e0e9c185410f874e012c05d8319067903de7a08e4f092d02ee0ec804b07420e9c1d482f1021e106450b85150bfe04d405d8f41008a3f240e98406817703dc17780bb04d504d61e581cd1fd60f3c6c18d2b026a1202087c3a107960ea407f81cd021e3fac28a8d831a5604d424082a708ce12da178c3a1066e012c1d383a908da0bc420cc00f06171434326848e85e31d1415285ff05e211f4143821f027609847a08045092e065c24a413b931e0c2c05f849680970e841e583a700960cf438f87190276003c0f890670a4e105a154c4751fe60aa220bc417091d0fae50b83ea848b3d1c130413b87420e9c025833d0e3a1c6438f80c708a6139c1e583a90a2a149c20480a7048a01dc2878dfd1c5e04ec4d180a916b109161d0804b067a1c7c28a85270796121a025c3a107961064007906700961514122404b801e139c369804b088a384a2a2c3a1001e419c27383cb074e11b4204848f0a1e38bc6fe446d866e407407c81a2883311b4122c3a10796091450b851507d71024243850f1bfd09161d083a901fe07340878feb04890ef61ed834d07d610641de446d83b2151419b83a1079611ec243846c8a8b0e8428a454392a624cc4a88627127101b65bd8b7f16f21eb4504406580da01920c8ce4f03210de61bc8a82853f37246ce829f1959150672785f28a6f419c574831506af13bc46c8be0848b0d5c122892c86af0f2c1ab85371a550d5e83386e70c960d5a29dc53b15c914fe50b8dff0a72373a29dca2117b22f7444d8ab08a730ff409844c792be2bb2098cb7b02622b42220cacf16ea2dbc2638a06885f10bc6fc84411c0514365708bd7155a287c2868b728a2f229417a87e3110a145a250ca250629074e0e984a08a6f04d46c14023877a024c01144ab8c0a12aa16ec2dd0615057e02281c702bd14d63a78f0e806b18d401a8268886b191c3278b6c817b223c05e8e1b086a3862299c64d172d08ae56c8bcf17a61a0411545298d121a3c5ac451d942e173c1068e148a2b1b9c327906688db1024273846d0a1f143c28a8b7288db11146fe44158c9e18fc2878cad16a6288402e899c862b003c833831485ef1dec06142d98c9a2cca0c4c2f70c7e17e44cd8bbd05b206245a8423384d608cc133431595c22ab45e7831508290f1600b846d012e4122013c077014e009c1e288a10456220c6cb8b6916fe2a7c5b18ad1046e262a1e2ca25078910366ff840d1b9d146e31f877b17b114663a7875517da25bc566805d13d5105e20484e71c5e37f46e6840d882e143c28a840c890f139c2048a571bfe3844327834509aa121a171c67d05c619da28ac3f907fa2d32287c3fb07fa2cf2286c89b179d142e5698901141910565708415143d135e26b8a0889ff08342e78c191aaa33c46598187131a26946f9899088d30e7c251904908d2356227dc0451e0d091612280a289f32e5c5be816d134513ce5cd8b7f02da2692277ce090fed13b64a9891912aa240c2638956899b073426641b9864e06e458e44cd8e4a0f4c5fd42458c96091225cc0ed0d6a3b6a217c435085e37f222cc4cd08b110ae21584b889af2dec20a8ad0889337fc2248c5689a30ff457744cd8caa193c4a7413d801e0f2c1079067027304f4695813918ad04f609e814f1865075e2758093051a))))) (q (q (q (ReplayFast.packedGroup 6 0x12c04581f71e7e009c35584070a7e019437886f70d820b1a045c3a9014e0e9c1d0833d0e3e0c3c38e831b063a135c6d8850b1c62022c7a08103033a234411182c6811706a4135402387420e9c0038057010e145402583cb0966031c0458335004610bc271800b1cc202ae0cc86f08117129419e4087810e0e841d3800700ae022c05380f700ae0e840438035015601141d383a91e82001c04580f3066e012c1e580c7004610bc24a80ed20ba065a043c3a7075202ac7a083a1000e015c045803501e60cdc02583cb0966003c053850d0942021c20382390d561472043cae9092e125426d8453010e0d5c29f86951e961bc2055c0ab07420e9c003805701160cdc1e580a701a603de007850d00db01b431f853a81a7031c011800a81570e841d483a7000e015c19d808b006a03cc19b804b079612cc133800f043e040c069851c8117419c00784b30969012e02b83a1074e0ea4204851501ee3d0408780ab0116001c01a80f700960cf418e810f008a0e841d380570a2a10241e58104821f00d407b804507420e9c003808b00ae14540538409079612cc783800f062a097c7a5825d067a14fc34e816a81ef0e841d483a7000e022c02b8515081200d41e580f702c2057400581cf03be3ab429880c7090903de20483cb0966003c833850f189e1144224408b8752015c01a800707420f2c1d3833b01e601cc20480a70116011407b84b501460416063842f09d2024c25886b903e6069a07bc409079612cc783800f1e96419c287840d053e15ba045c08b07520e9c0398057000e0e841e58409014e12d400580a3018f0f6c1a68019095502ae1e580a70147105418a408b8676038402b800707420f2c1d384b304ce003c5748b810812029c6ae90671142143c6278dc910a61144290813080e30b1c0204057834a00d2025ce6109f500d60038057006a137c1d3808b00e20c1c6989054806b0e841d3804b011600d425a807107960ea40e68937015633bc6c1814111fa060c6a9905f0045022e01a82b280af01c42048071000e012c02b8fff0466402c19a8195006a0d043a5407180e200d4025800707420f2c1d383a9018e12d404584df1dd60f6c217408b896a031c1e5808b1e82105402f8ceb1bfe051c051408b896a0f2c005807307b6002421180190956003c045829303ee04a202fc50f086a191c02f40c78796073425a893719de37fc6c1814107a60ff448e40718a5a00d61d4807100ea00d4063800700960cec038803503563ffc119403580e20ea403a8071066e012c00383a9074203e429180351c9e3bb4046830507ee406c72b86f51e1212e42aa8fd90ba205bc33981d1099100d6038852307420cec025800707960e9c1d4906d046609ac0df806b00323ffc3de81ed03de413c3958c6f093e122433c82a7001e419c26684a1006a3b6475240718676001c038906d1dd901c619d83a900e20a44025823280e30cec003804b02e641b4776823300321094221404b800e0e841d383a90966012c055807101cf102420383e1009101d6082840680e30e841d483a7000e12cc02580ab001e419c1e580a7094203dc0388f41076a01d412f82c31dd901d600790670796143c67580a7067a0c3c37284d700ea039c1934071874e0e84259807103ee022c26f81250921022e287810f0a8501c61d383a109660ea419e826b063a1b94094807109be022c2484129876a143c03a810f989e050c67540f7874e0e8425983a9067641b4776829105260384574826b131e0ed42878075189e37240a782f5026102ae00790670796073449b84bd0372360a03ac90312a224cc1fd829e80af393c5058eec8097012c02b82b280cb096417d81a880af0e9c00383a109660ea419b833b01f241b40df8eed043e006c0b7820508020a9c7f5813c809703dc19d81bf043e0b9201ac00f166d002e00580750861008e15281890811002e6fc8c4f087637fa003c1d9000e003c1d389a107520e8403281f7021e029c011800b07e6101c355804b08ad002e1d083a9074e001c03281f7021e008c005807e8047029c007850f00ae0c52005c0650046043c05383a1000e0e9c19a81f7001e26841d484530156002c05a81290f8a18d434a8536801701941d083a70046001c1d481f7021e114c05583cb001e419c09284b1066a0cec094800b0f8a138401a41298e8a24a41af40ab814e003c4d08457045602ac29c8d90824b10bc7078e8d0f8a125c2dc882b0bdd043e10080648157003c8338057179e2f4c0558bd681bb0f844118177039211da045c4371d1a1d9c3e2406580ca0e840038134810f1d140d08dd680cb001c01183a90742022c0438065018e0cf438f8526818f03fc73e854080cb0e84007906707960e9c1d480c706820cf4094871f063a412409280650696083a063c3a1001e419c1e5846d018d021e41183e101ba021c73e85f281bb0cf41a582a8810f069412a85f3043e021c130408b800e008c1d483a102e6022c06e80ff054e043c7768e7d0321043e0b983a1001e419c1e580c781fe3fac09c845881170e84003800f20ce0e9c1e583a9034a022c06380f7870e14aa063c173024e3d043e2800f20ce0f2c07b8e7d1c9e3bb47c88d4707ee10ac276408b82e611641bd8138800f008c1d083cb074e17fc08780070676082419a828308fa1f1428a800b03a61184203842f09c2) (ReplayFast.packedGroup 6 0x22006c139000a001c1bf8338800f001c09c800f005e22c40d783c8800b04e400680050022001c18b8747044a0d941e6809305d2009c016819a804f0c5c4bf81232006144424e40118272004414e8011004e0ea40068005006a013419d83170272089406783a70e7e003c0638117054a04ea026c139044a1cfc126804d067100d609c85030335009e0088317027208944bf873f06ca001409190030a2216643b5829a80230e9c09c873f02ba003c0088027134204045928b07014e228442983fd1d2a14ca008c3a9074e00141df80050a0604e439f801103e203e4043816102d61aac1cc4011800a01cc09c4005827200140088007062e1d1c1128de5079a066c04982e900590046002800f094e003409c873f00220e9c18b822512fe0ea46f2824d006a02c4053803d053a022c45088a701c2214c430814701e6285c0a1408b80220ce409c8225000a1cfc1268035001a0136007811704120ea418b83a702721cfc1528299017a066c00d8f2107da125201ac00500220ea418b80ff067208240554027824204e2002c00d0272003c00280070b9e083418b8747044a25fc1b28a511d82005c06680d901c60f3412385ff01260ba41678203144e11bc5974005801e003409c802707522c9430c8004804f04e40088317044a0f4407c82028023003409c81e30752003c0068011094e2cbc5998681164a1c944538861158a260c5888b1d0fea2c5a008c139074e0482006c13901160c5c3a38225011e004401383a9049a00340698209012e0f72006c403020e1b1c00640278022023c09c808b0e8e0c5c112836512fe0ebc00783a7047a400c38d85f50bfe0fbc1d48fed0b3a16640808f6d08a616840c5803d004e00d459781eb00461a6476884f88023023c09c808b0e8e0c5c11283650022093404c80d3079a05640d182e9009a18ea04cc1390116089418b897f0e8e0d940478011049a02c416b80cf07520e9c00789fb13062c945628b17165e02640b480b504162bda05acdb302ca2502058c5ff0d8e3c446f483e90a25004609c808b0e8e0c5c1128365001e0ea405883cd0126175400840b1964a186416c408f81160c5c09c822512fe1d1c1b283a9025e023c281821b1fda3c5c7b68eed20a1023e0d2808b075204e43a38317044a0d944bf83a7047a2944047871b0c0617fc19c852b042603740588f6d016a4142058c22512fe033c16b8db3029e02c47a0905081170ea409c8007074e003c0458109014e0484080838500421d5c41389fb13062a545628b17049e2cba045c1a50272001c39f8127074e0484117817d001e022c4fd8983125a2a545888ac5162e2cbc0b4810c82c304e40d1873f07061c84104832882bb0924586414f82ca124a0a6cd770d06367a0a1c4a90285051e4c5898d095e26520a1cb6116c61fd45b440f395a22b4c2578adc800b193400240b5816a03cc77640098812139c49b8008828312ec0d4413d8e4a3cd209cc00f004a2c9209ac8df012904c631f8b7882531d0c83081a9012a139403e412597262de42ac8bbe822f102450b84e70011043e31f8bbe820b39dc28d41018eaa1d44573408b9c863b143b7400f874e022c162800f0c32001c07bc747044a1622079cf1706c903b61b4815304cd039e0cc867881a70ea418b836506720e847b680c6819f1d0c1e38f50818f0da467e826081571d0c09b80cf032a05f47e140a38bfe4112045c043001e0e84003808b0e7e1b1c2ff86331aba40da045d0430c96190c58f40878a06040481840738a06128c003873f0bfe0a5418d827480db01b43468691164501b64fc868913e501961cc903280bf39047e240578e9e1d4c5d9404b8f02149201acb9b12ae2dfc2af8be30d1200d2024c60306a500d62798956804f2f3c5e9895116e62e3c4cc86810abe05b2011c95312aa1a644ab4021893228a43448a1e8017149c1a087171bb5002621e850f1c35001e1d08007006a008c1d483a700ae00847a080450092102428a83cb004e0024005805f1bf210e46ff404989be125c5c180408043001c011802700120e841d483a700ae14541e5806500171e3481086ee8013009c1d083a9074e001c01a80570046145405383cb009210240048f41008a028c063842f09ba02ac17e814d0dda065c33d40098812002c20f83430012139417e802080930c2426f85f30e16071c2df819907a9009e1d083a9074e001c01a80570046145405383cb0966003c57484a1004e012c7a0804901ce3cfc73083b50de2143c34a8dc909de3c52024c3a107520f2c003803500ae008c1d385150966003c013804b1e8201b419e830f0dca01cc3be80490f8a113a039cae9001e029c1e5850f08120c5426b8dc9053e3c545068e090ab60342036ce7d060e143c20483f7195a37fc3cd898d0ab6262a025c3a10796001c01a805700460ea41d38515004e01b419a80e70016117c025841b035209a2036c3a10796001c01a805700460ea41d38515004e01b4259833d20da099c37280730ca2045c0244073801e0f2c287840900e60a7c4fd406d874e0ea419b833b04ce012c032c0e70015012e317804d08bd009e1d383a10966003c1d483090a1e10246ff84510896313c6fe804509ba06a414b402380ae0e9c1d080a70a2a008c007850d00da0e841d3802315d2015c1d4800f000e021c05384a11142214c1e585150a1a)) (q (ReplayFast.packedGroup 6 0x68c09b8e1f07be177c31d844f0df20afa00cc3bf008614a43a38225033e1c940518695003100b6282809301360a0200cc20d166e14d439a8b10801f00ac016800f0e8600141d683c31a76004e10e8272801f00b4015800500861c9400c87af018601442e78057010e0384007803d114a2214035801300fe10040a7807f080206b410e831f00e21c540764071863e10040d6821d03ea099c142804500e101ae02b8725007a2284408820d020a292419983610e0a2bb42638534801f021c07a80c3005a00643d7805300d6051c35c800f035a04dc0b0400f843a0bac00740878086014400280870e4a015c01e88a5110a2cbc0828da30ef5021e061802d00d6149c38d800f060a0ad2007c0e703320a24007867680d700ac04b4051805a030c01580190f5e00141df8111010e014407e8b5d0802118c0358494810f1ebc043411b86ca0fdc7548cf68223140c0298084820b29240ff89fa81fb00140288b5d01fa35ac21f8040810b0ae462c808516ba06ca061c02d03b20066002819f003204441cf81e91ee9025e00283ac805b00ac021802d000a025c09983ac812f00fc0618725021e001406181d9012e1d0c13f83ad0e8603bc18f83c306ce06a40a9826a8187025c07a81a3016e0a741128743007e00140c4818b006b00d40be40b7824e40ac20e81ac812f00fc0028725012e076405b8017021d02de3a183b11ffe0eb418f83c307c6061414a40978c3240d41df84a7007e001439288a51142229c3f88811103e117432680c50236268c53c80b70185022e59f8b59168a2d0471782de805b010c01f802d0116006404b87af0281025e3d783f501ea3ffc04b8b5d1dfe174c26186ee803303d4002819f03463dd400c82110221022e021803f005604141df8141002f049c280836b002e022a0a0c725021d03fe3a789a514f628ac07f8b5a82231d1c112824d04ce098c022825103460bfc7b584c1012900b601580430282076407a8005033e068c016821100323dd2016c005044a068c0c48747007e044418f888d072e00b20c4c5030132387c1d641738a0a024a0a0c1d900560412088c72500ae229c430820d0b9e139c4fd8a4903fe36b471789a317862e5c57587f5175d04163a38005075a0c7c29683e3080903f6281849c80570eac01540838e860894125863a8057010c082803f00561d0c512802105ce0e9435b815d0eda0504156402b820a044407e8043007e0e7c7518691141a00143928a250042277450c8a2b010616a42128a210bee10440b985cf142633ec197802a82e7140c0f48188822303f40218105007e0e7c7518691141a001439281971eba277450c84251442284c2fb802b08220cb41978cd8820b3a8c0028043020a1d0c0b9819d0c7e044413f8035032a06f43a98b930b46066a088c197022207620c5c725037a043e31f810e82e73d7475187250c7e05cc087c10f174e2d4c5c984cf05bd04160218191031603f47518105041a015c0cd8194833b3a8c041810e833707dc07e839f1d461c9445288850e1a03a4229852d029f07dc00283f303d208447ba81e50cfa146a082c1f7000a1c941d883a504fe053c1f981e900ee1d1c0428104832f3a8c04141959d4618fc0418ba68323062c00280fd027214b20c5c3a51d4201cc09b40938e3e1c6c38b822513fa024c1e64073843a01cc616418998b20ae435c86bb16ba02520c2c1cb0c11060e112897e82ff1d1c11282fe824f0c84093411581ae137c13983070e16071c02084bb022a17541df83ad02a2089a0bec26304ce1a9c022808906c5020e07e839f0e8e08947ba824d0c06020a0bbc5f31d3a17b20b9c0fd044a002a0b8c74702b60d941b38229048101f6112869d037e056c03e809a82df0874103826282db1d1c06c825313be08a4139406981b21d0c04085c300d2056c067409d803604dc191811901ea027203ec11f12fd01a60b2809503c201a403e416981b202d61128747049a094c04d816901260f3418f80b50541024e04982e91b5505ae112815b12fd05a611289fd11260c84121415986020b9c3a1815d02b209340c282c7040e0af400d808d208e23420b0c40119a611941f8415d858e1f3a0acc2e70e860984022818482130f0c69d4015802a0c8410e8a5081930424064414f83ca08420a3ccd30cf20a2c00d414382d21f9209dc4df0d6a36dc7ad41399ffe0842093c21d197d048623f902a822f1d0c36382250145043651d8373150d04262ff8218820f1d3c45040ff83fe265a07cc4fd073903ce176825a81cb0c4c02d40e3817213aa024c2070091037e28184a2816b180c05a4017802e0b2206ec52f0775036628280e4806312ec01840d18e4e0342069c7350475031e3a98b30817f1cd42c34035806a3e9a015c753005502d6192835281631cd42d940ab84da0aaa053cdfb1a2102662818170812f05bc169408fa0660efc1fa83e10561021e28180868117303481440878736127203ac1c7033101ce1238892809b15944c9402f9736263456982371545001e0038619005d00b60168720806b00147fd402f800a0302016c1f5026d009e12b8d210be500461c08374801f118404a400d8ca62c92004c55b01bd001e064800587420ea4003800d000a04e418b8745044a25fc08f817f074e003c1bf820501a61d1411280c7019e075430c809500ea397c05f813b1f46) (ReplayFast.packedGroup 6 0x6c1ef8d2e8033229c71b801900423d5c5354021960e203c588401992961d8c49f401780860b62009c323019a060a007c02700560c7c0078743078640d400980cf06ce04640ec8039063e0f0c0308e3d0b86025410e8743039604a414782af00ce05ea007c02b0746005c015831f004e003c00280430032008408e830302be09e42df84dd0bd5008609880290d220082014c63f144100861fe87250c7e2e4c53a80288033076400bc02b0746009c0cf800f000a010c00b80f7006a2c0428780210032298452a855b05810066580803d0e4a22944508019110a2044429840f0ef60cc401f4021960200f43928a5d14122dec45281ff17cd005e015888d07820ebc013819f001e010c583802d002e00ec0b283fd00421c944508853102200fc00c833101d6013c09e81f90e022ed42f8403b80421c9445088531022143c01f80eb007500fe28f8e6909ea2faa00bc64d002d00ee1d281f8805700ac018c043004900ae0158031060200fa018c027005600ec16b80308077067c0078005008601dc58380c50c9a29e45cb8be30626156c39a80d08057009c007802b00761d0c1739061025206a404a80b3029601147d19051084e1df406d403b8086003c013802b004a067c01a8b07162201dc27a855b07fe2bda01ac6510efa1afc0d4402d800a2922015c1d90086003c0cf864d160e00840028725006a2e5c70680298ab600aa013c0270002009c0cf80290086001431f8725177e288453a83fd0ada1a4401540278076010c013802d0602009401fc747044a4144126804502fe1afc3608094805b003c0138043005200fc14e802c807f0014021803f01ee00b6002863f14421a44016403f942e00f45808725003222cc5358a610d5a29ea014c00f0051009e013803b801e010c1fe8b06806b0ff45be402d8e4a29d4092802b8a2e1c1c384873b0c2900a60218b06804f19340ec80431786003c5be856d000a29e400b80190042053400082250e8e2e5c08b80a31d2a2f8c34a82d510a1006639282f50662145a00bc74f0eaa2f8c81a8aea80271d0c084400f801e001400b806f01ae004c1398307043a049c08a8301040e00b413081570a4d004e007801700de035c090801307460c040328027003208840144019860205bc134801903f5009e26e82cd0de9004e00780170026087409b8043001e005c0098225024200fc0378027000a035c39285270a4a04e407f802b04ba055c2f985ed098a16841f980350cea042c29a4035934a28ac4ac8b5a805709ac18281a909ba04fc2f540298baa04d2009c12101ae001400980190052149409c82668053140c219815102ed006609080d700de001402281570d4e17b42f9836309ba00a42ea4017801e005c00c806904e6049c0b481d88033006400787430102170c00b802b006a087411081ad026e0254292815f07ca0d6c1c64035801e00643a180810b86005c015803503c209a201ac15701c617ca018c1e1038609bc04a402b8e8602042e185270e3e141c28280cf01360be404a4019802e00640ec402980ca07042dd82788033094c112819f009205cc0258f6a802f005c0ec8273024e05b200bc00f002e01bc00280190e860d6404085c30052132c0158031043a088410882f3012900c6002817d04d204e407180bc80570014265802b02fa0e3c12e8c6e8057001409c825f088500a600290350759006600781d9002e03d40d18225033e1d1c0378005003200a482886a71c7200d2014c747014e022416e8893009618ea00cc5030132387c03240178682004c0b681d88027149c2828388801f003c01d8031002e004c0ac4017801e00c400b8019007600a43d780f50056010c028820d16021c945978b290d06229c71b88e5166d014618083e7074600140818207043a046c13087150d4e07d41b1827d079900a63d78053005214140b0403b80321ebc007802b002e0064021803b00be1c94087803b0746023a01dc0290f5e0e8c035403180320762014c0f5035a026c0ad803a8033005c00c80b7005203640384029802e006400780b702d10066007801701ea068c02480b7044a1d1c00c829d02e63dd40148636803300ac021800f002e03d40d18049000a02dc11287250a52006408088a5110a0144018808f00fe0fec17b81f704ce0114353808302d60d8c20d827a80931d1c18f8049054100c602185290e4a139c04785cf041a01fc1fd89d51bd9006607a81a300320e8c05b811702e6149200cc225047e101200bc00f005600643a1803105ce0c0402b83a3002e0e7c0ae815902b6087430482950139005e007803100ae005c015801907460c0402187430e4a3edc02f80730762043a03fcb3f168a261c5658b410b4603e2039c05f0e4a402c087850301de079a018c01900620e7c1a081d900e31d0c112824d0346277a018c1d90062006402185290e861c941129035049a040445283bf110a01441b5808b07f60bdc0fb8267008a092c17f4031803207643a18005044a045c36381751de60efc01890248033010c00c800f00ae0092035c0df02821a3c57b405786021d1c112824d04c6414404d8045073e3c1a016c207043a0a040394019801e00641cf8341016a076200cc1d9001e010c3928747044a067c1268529077e015c452888500320144016852a80a300ac3a38225049a003c1f98fff05ee07dc13380ad080a))) (q (q (ReplayFast.packedGroup 6 0x3f343818848807b0e9401e405386220cac394874f1142022c050881110d9013e387813c807b013c1958001014200f4056804f0656018c3a7808b009e002c01c81ff0166014a01ec03d019a013a01ec00b011600f4027832b00c6013c04880598d1a1ca419581071022000418880a100dd00f6048808b009e0c4403f800100b21a34132803d0ea6032452b82b6807b0cac3468051000201640758729016e02c401e806702c6114c02e804700d225c43a888a1102201be19981ff0071017602e818f0729014e39488a110220ccc1888090809f0e84401404992e2027c02440018a020a8c02780050002029c01c864d00a625c423d806f01b20554259804480df013c00280390c9a011405386b503260522029c0530002022a029c0390bf21a0c3a8804f000a04f40ff8802809f002c02989710072194c037800100f214041a0852501c20fcc027809d00e50336195804480fb01f402340b5800a02d2065c69b0145032627b8058818b11cc30f809081370ff401c405584da015481d402f805e026a04ec5c90021021e03585268043027401080868187114c59580a2818301ac03340bd8b3a1d6a05cc4670eb502de284875a80fb001403e40b5801a01c2059c6910115020e1898311010502c62e3875a815b1864053c0a30c7e00e2030c8c51d3d0096030802480ab018402a402f80c200ba01bc061006d00ae030802a81470184594407780c201da00fc061003d028603089ee813f0184580409d80c225d204dc061171902660308ac4812f018458e409580c22cca049c06115ed02460308a94811f0184504408d80c22862045c06113f502260308a2a810f01845e3408580c227a2041c0611501020603089e680ff01844c1407d80c2271203dc061141901e603089a680e701844d5407180c2270a037c061136501ae281875a80d30d743ad40678b2e1d6a014ccf70eb500961d58011038a0e94014832b00c6002c54a8737007227ec34890670e4a0092014c32b007218fc01486190c9a0112032c74f01d2199429a403d9a261d6a01cc03d000a00e2011c02300690186327830d000a00f202ac6950d36015202fc34716d5001e003804480b3001c01d4055a0722ca2006c05506ee003202ac6590055005600a9014809f0c44409404d80de004200ac827002900e6186806114dd00de70480dd173500ce0e383d68047001403240178b521d3c00b80230ac21692011c01708f21a2c26980330d421a7c2eb852f0e6a16a401187590072173c6b58581009a06ec0db85d3097612fc60e8c1b00aa00dc1ec80f0809b14bc3ac85d70072173c2c0801708f235ac37e868b09a600cc350869f0e6a16a401181810bca300443d887d10f2174c07d87cb108e217471b84bb097e04ac0ee8e9f0dba307460d83b7006e0f6422d8843108a3c043d280590ac238cc29e4039802e11e426985d70b521b7c2db40338ac200e2011c6df0eb2196c34c8535004635ac0898c208047308c1688c1e802f005c019805f0dbe053403888c506fa2f3c5d5872500ad005e00b803300d6017c36f8181071616a439a87590e9e1aac02787250d12019c7528535017e21ec1d78699009a008c0b88ab2809f00cc26a8561009e02c41d9800b1551005e00b805f165100ce035801700be1d6429785d7165217fc03484670066021434a87170e3e140c03c8a17098a00e2034c5a900e221ec034407180be1d3c43180670fea2e8a035c05f0dbe175c222856101620ecc0058a9a80bf1d3c02f406989aa15842f040178ac2005a033c7251ec1016602c81bb0319005e26a801680cb002c04f4063801612b2030c00b1b19017e2b180d280af1d4c1b6405381920302028c00b06e1013e34c8038809317e409e404780161e5a015c00b15290046008802a808b002c27840438e4a1a44074403f8e9e1c94079403d80160242008c005002100ee0058e84804f009c06540398b5231040a240358016043458840318b02173a016c00b06dd004600580108057002c1a8402980160d22013c0470141006e7fe9021003500965da85ec803b00743b040218b462c4a00dce750921006607582770285002e021800b1649005e2d485e108523742005c00b0086194c4e14015919a1d8a009c08d08c21364020400f8d3214d2005c0430016005400780171c3a0092007c043004a010c0078019165e002c0098b07002a005c112869d05f6006c58b80051dbe1d3c1fe86830e4a2244459844b109606ac22a891a8037018c23881a90ef90066021801701ee0092009c00f002a00c41a085010e920894009869d036206fa00ac01900860094002800f0e8e089400a83a3042206fa00cc043004a010c005801905ae070c04a864d16661af40d4807a8033003c112874700320f3416d833e80333b4c09183628017010c0128043163a1c940058019002e03dc00d8b2f16021a0c450888310a6010c00280f7165e1a0c5248355160d006600582250a02006418f89d7023e0f7200cc00b002e003c021800501ee140403e80188037089417d8b0d0d7a0b9c0d481db0de602e48284019965e29242fc8751158a03944fd400b801e00140218725002e03dc597868300361d4481a888d1dbe0ebc00580188037005c00580f700860404002800f165e1a0c39288a11106214c524802112960d5449c400b801e06f43a38015044a002c292801314a2) (ReplayFast.packedGroup 5 0xe41958083004a018c01a809900a21d8c00a88c520b6011c20880a3005a0076392869104e208b400e89708053000c03980b50072102c01380990746022c3488803005207fc031874f0e4a2284408803d00de0cca01ec0390e4a01cc05a80630e9e102c01380990746022c348800b100622843878711018900ee39288a11022149c29280e107e6013c19940298006000403980b5006a018c2d684fd0816009c04c83a30116002c01b803900fe024418881ff0d221d3c39288a51142010c29a80c700ca39143f8881108a61a544b885f5066619fc0c380aa804f000c0008073016a00d4031800b0716145401380af00fd009e005807307160f2c28a8003000202d401a8063006e00e400c803b0b4200a409780268077000c00580730a2a02d40318001006e0184001806b0022149c07a807900e602d4031874f0002002c01b80390e4a00ec82c804680771c9405c89710d06003c0d5804480331d3c0018001006a01443b188c51042416c40180471f6a058c00c402f80e6018a00cc00300d61c9401480bd0b4202e4752868312e100260018001005d001e05c80c08007006404a800b0006001c05889ed0656028401d807308e61d3c045809100120164011403b80761d54033403b8162002c04887290076001c3ab882700e611cc1d1809900aa0e4201dc07312e21d44001800713da11cc03f869900a6200c024803b00061d440508007074600f4004802280a7001432b8070809303ac39388b310aa017401c400380160e940038019013e026403985150e52025404884730e6e000c0658fcc805b0eac04540038e6e1d544538fcd103e1a5434c80030721007605c85ff02ea19f434a826d0039000e0018970803300e405a880300a6026405684730e9e00644d480071102229c462881f001614540168091202a1cdc1368fcd0d2a017c09e834f0091017e01c81ff05c2022a029c0ad08e602d440183a3000e00e41d28053005500ee00585148033026c4f6400d83fa02b432080a901860122003c007001a00e4347807c800f0204401807500f6017c1c580070016145403680390d0625c4028803b14ae0eac1fe807f1e5e00642098851012200d471b87fd00d102061d3807a80eb001c239406d80da00e4341897109be0c1c00880750ddd017e03680390d0625c402f807b0276029a03dc0b30071017e00380390d22019c04780890ade021404683fd007a01ec27a8c530b5221440058e3710b2020402f876280db02740364007810e001a058c0b51005027e1d48802813b021c1d38044810f1a2401c407982f202f2039c0070c9a00e2003c0ad000d01be070808680cf0e8c04c405d8e4a)) (q (ReplayFast.packedGroup 4 0x1cc01c87250006000400780070012008c23988b501161a440164009801601cc1d18015016a200c0018001001e001c01080310ea600a401c8725006e002428a83cb010613f4703801100361f14595812d12e1001e00b800707420062003c00300e6005c1d1800f002a000415d80b90176001a00cc07300c600e4392874f1102216c007880300a21d3c0018017074601ac0078029007200040458023116a16a43df8c6900b5005e058832b001e01cc01c80030002002c0318099006e145400c4011801e01cc19580030002007c031803500a2026400b8094801f00540018001001e0e8c00880b1004e03043e28024804f06ac00a800f074600e406686890025004600a800f0746000c00080111faa00960138098802701cc01c872500060004011807f08e6015c04c401181b2000a007c0b50072022c001801101b20054039800104e6002c0318035006e200c00780130c0e10840138099051619f422980b909fa16b4021400f83fe1d3c34880030e4a00ec4b88003000200d403585ad001e011426f870b00661644020401d809a000a00ac09f074a009400e83ab065601cc0018001001600d404c808b00a2145400a402d81aa21741dc401d865600ba00ac03906261cd400a801d014d00a6014809f000600a41d2807300161454000803700ee) (q (ReplayFast.packedGroup 2 0x2640048097017e00aa004c01d000b022c01c800701261a3c03984730e9e1c9403f8009000a01c401f809507f60032004c08b100600e40ff800300fe001c049868f00e611cc3a78725014a09b401d8039000e024c347807308e61d3c39288a710c2000c00080230e3e01ac6f985ad002620540b340078052) (ReplayFast.packedGroup 1 0x380390006024c347800107460014009802500d6012a002c3ab000300e400380930d1e01cc23980030002008c3928005074a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31599 : (runProg 6 (evenMask 217) (s31599,get4 s31599 0) p31599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h64 h66 h69 h79 h94 h96 h100 h108 h114 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u124 := (R (R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122) u128 128)
  have good : Claims4 f s31599 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,Z5264,Z885,Z885⟩,⟨Z1743,Z6329,Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z7776,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3763,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1054,(R Z5429 u124 124),Z1054,Z1054⟩,⟨(R Z1945 u46 46),Z6890,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u62 Z2774 62)⟩,⟨⟨Z485,(R (R Z4755 u32 32) u96 96),Z485,Z485⟩,⟨Z1221,(R (R Z5612 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u121 Z2112 121),Z7162,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2939 57)⟩,⟨⟨Z652,(R (R Z4988 u32 32) u96 96),Z652,Z652⟩,⟨(R u28 Z1414 28),(R Z5790 u114 114),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2295,Z7456,Z2295,Z2295⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z948,(R Z5305 u124 124),Z948,Z948⟩,⟨(R Z1813 u100 100),Z6685,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2639,(R Z7823 u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u7 Z339 7),Z3833,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1083,(R Z5475 u114 114),Z1083,Z1083⟩,⟨(R u7 Z1987 7),Z6965,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2834⟩,⟨⟨(R Z540 u79 79),(R (R Z4830 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u121 Z1276 121),(R (R (R Z5639 u32 32) u96 96) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2162 u46 46),Z7242,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z710 7),Z5053,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5821 u124 124),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2401,Z7540,Z2401,Z2401⟩,Z3386⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,⟨Z976,(R (R (R Z5346 u32 32) u96 96) u114 114),Z976,Z976⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6800,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R u52 Z2670 52)⟩,⟨⟨Z386,Z3880,Z386,Z386⟩,⟨Z1129,(R (R Z5517 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z7026,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2858⟩,⟨⟨(R u28 Z558 28),Z4875,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1343 28),(R Z5730 u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2226,(R Z7316 u108 108),Z2226,Z2226⟩,(R u121 Z3056 121)⟩,⟨⟨(R Z782 u32 32),(R (R Z5124 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1590,(R Z5848 u124 124),Z1590,Z1590⟩,⟨Z2433,Z7620,Z2433,Z2433⟩,Z3445⟩⟩,⟨⟨⟨Z269,Z3733,Z269,Z269⟩,⟨(R Z1017 u92 92),(R Z5388 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1900,(R Z6859 u108 108),Z1900,Z1900⟩,Z2726⟩,⟨⟨Z440,(R (R Z4318 u32 32) u96 96),Z440,Z440⟩,⟨(R u71 Z1169 71),(R (R Z5575 u114 114) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R Z7103 u108 108),Z2071,Z2071⟩,(R u52 Z2879 52)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4933,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1387,(R Z5759 u124 124),Z1387,Z1387⟩,⟨(R u36 Z2247 36),Z7385,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z830 1),Z5211,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1692 65),(R Z5871 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7699,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,(R Z5275 u124 124),Z892,Z892⟩,⟨(R (R (R Z1764 u66 66) u100 100) u114 114),Z6427,(R (R (R Z1764 u66 66) u100 100) u114 114),(R (R (R Z1764 u66 66) u100 100) u114 114)⟩,⟨(R Z2556 u114 114),Z7782,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 Z319 71),Z3783,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1064,(R (R Z5435 u32 32) u96 96),Z1064,Z1064⟩,⟨Z1951,Z6895,Z1951,Z1951⟩,(R u62 Z2783 62)⟩,⟨⟨(R Z492 u66 66),Z4791,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1231,(R (R Z5616 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u121 Z2121 121),Z7176,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2943 57)⟩,⟨⟨Z663,Z5013,Z663,Z663⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5796 u114 114),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R Z2316 u46 46),Z7468,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3606,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z5310 u124 124),Z958,Z958⟩,⟨Z1817,(R Z6727 u108 108),Z1817,Z1817⟩,⟨Z2656,(R Z7839 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z343 7),Z3841,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1100 u30 30),(R Z5495 u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1995 7),Z6986,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2842⟩,⟨⟨(R Z545 u79 79),(R (R Z4834 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1282,(R (R (R Z5645 u32 32) u96 96) u124 124),Z1282,Z1282⟩,⟨(R (R Z2186 u108 108) u122 122),Z7260,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z719 7),(R (R Z5075 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5831,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2407,Z7554,Z2407,Z2407⟩,Z3413⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3675,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u52 Z980 52),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6833,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u52 (R u36 Z2676 36) 52)⟩,⟨⟨(R u1 Z398 1),Z3884,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R Z5536 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2033,Z7044,Z2033,Z2033⟩,Z2863⟩,⟨⟨(R u28 Z563 28),Z4882,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1349 28),(R Z5739 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2234,(R Z7339 u108 108),Z2234,Z2234⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5180 u114 114),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5854 u114 114),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2441,Z7652,Z2441,Z2441⟩,Z3451⟩⟩,⟨⟨⟨Z289,Z3739,Z289,Z289⟩,⟨(R (R Z1021 u92 92) u116 116),Z5399,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1908,Z6869,Z1908,Z1908⟩,Z2740⟩,⟨⟨Z456,(R (R (R Z4446 u32 32) u96 96) u114 114),Z456,Z456⟩,⟨(R u71 Z1175 71),Z5583,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2078 u100 100),(R Z7124 u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u52 Z2890 52)⟩,⟨⟨Z609,(R (R Z4953 u32 32) u96 96),Z609,Z609⟩,⟨(R Z1391 u92 92),(R Z5772 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u36 Z2251 36),(R Z7394 u108 108),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3255⟩,⟨⟨(R u65 Z847 65),(R Z5233 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z6029,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,Z7712,Z2489,Z2489⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z915 u66 66) u114 114),Z5288,(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨(R u36 Z1773 36),Z6511,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 Z2572 52),(R Z7787 u108 108),(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3805,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1073 u69 69),(R (R Z5439 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6900,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u62 Z2790 62)⟩,⟨⟨Z515,(R Z4811 u124 124),Z515,Z515⟩,⟨(R u57 Z1239 57),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z7185,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5034 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1469 u30 30),(R Z5806 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2332,Z7476,Z2332,Z2332⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3611,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z968,(R (R Z5327 u32 32) u96 96),Z968,Z968⟩,⟨(R u36 Z1822 36),Z6748,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 Z363 71),Z3868,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1104 94),(R Z5501 u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2007 71),(R Z7005 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2850⟩,⟨⟨(R u28 Z549 28),Z4849,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1302 28),(R (R Z5649 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2193,Z7278,Z2193,Z2193⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z725 7),Z5098,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1565,Z5836,Z1565,Z1565⟩,⟨Z2423,Z7572,Z2423,Z2423⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3707,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z987 28),Z5368,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6849,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u52 Z2681 52)⟩,⟨⟨(R u65 Z421 65),Z3986,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R Z5549 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2042 36),(R Z7064 u108 108),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z2869⟩,⟨⟨Z573,(R (R Z4892 u114 114) u124 124),Z573,Z573⟩,⟨Z1355,Z5743,Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z7364,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5190 u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1605 u79 79),(R Z5859 u114 114),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2451 u79 79),Z7659,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3456⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3753,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1032,(R Z5407 u114 114),Z1032,Z1032⟩,⟨(R Z1920 u69 69),(R Z6874 u108 108),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2758⟩,⟨⟨Z464,(R (R Z4458 u32 32) u96 96),Z464,Z464⟩,⟨(R Z1203 u32 32),(R (R (R Z5602 u32 32) u96 96) u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2082 u100 100),Z7142,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z621,(R (R Z4980 u32 32) u96 96),Z621,Z621⟩,⟨(R u28 Z1397 28),(R Z5776 u114 114),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2255,(R Z7419 u108 108),Z2255,Z2255⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z854 65),(R (R Z5240 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z6079,Z1706,Z1706⟩,⟨(R (R Z2505 u108 108) u128 128),Z7720,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3581,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R Z5296 u124 124),Z942,Z942⟩,⟨Z1802,Z6589,Z1802,Z1802⟩,⟨(R u52 Z2620 52),(R Z7799 u108 108),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,(R Z5458 u114 114),Z1077,Z1077⟩,⟨Z1977,(R Z6928 u108 108),Z1977,Z1977⟩,Z2827⟩,⟨⟨Z522,(R Z4824 u124 124),Z522,Z522⟩,⟨(R u121 Z1268 121),(R (R Z5631 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,(R Z7211 u108 108),Z2151,Z2151⟩,(R u121 Z2957 121)⟩,⟨⟨(R u94 Z692 94),(R (R Z5045 u114 114) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u94 Z1476 94),Z5815,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7506,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z972 28),(R (R Z5342 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6773,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 Z367 71),Z3876,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,(R (R Z5511 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R Z7018 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2854⟩,⟨⟨(R u28 Z554 28),(R Z4866 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1322,Z5712,Z1322,Z1322⟩,⟨Z2207,(R Z7287 u108 108),Z2207,Z2207⟩,(R u57 Z3032 57)⟩,⟨⟨Z771,(R (R Z5117 u32 32) u96 96),Z771,Z771⟩,⟨(R Z1574 u32 32),(R (R Z5841 u114 114) u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2428,Z7606,Z2428,Z2428⟩,Z3428⟩⟩,⟨⟨⟨Z262,Z3716,Z262,Z262⟩,⟨Z997,Z5374,Z997,Z997⟩,⟨Z1895,Z6855,Z1895,Z1895⟩,(R u52 (R u36 Z2686 36) 52)⟩,⟨⟨(R u65 Z428 65),Z4082,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5565,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,Z7088,Z2058,Z2058⟩,Z2875⟩,⟨⟨(R Z593 u92 92),Z4906,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1379,(R Z5750 u124 124),Z1379,Z1379⟩,⟨Z2243,Z7377,Z2243,Z2243⟩,Z3211⟩,⟨⟨(R u1 Z823 1),(R Z5202 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5864 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,(R Z7674 u108 108),Z2459,Z2459⟩,Z3471⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3758,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1048,(R Z5415 u124 124),Z1048,Z1048⟩,⟨Z1924,Z6886,Z1924,Z1924⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z476,Z4645,Z476,Z476⟩,⟨Z1209,(R (R Z5608 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u57 Z2091 57),(R Z7154 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2933 57)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4984 u32 32) u96 96),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u28 Z1404 28),(R Z5781 u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u36 Z2259 36),(R Z7440 u108 108),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3318⟩,⟨⟨Z866,(R (R Z5244 u32 32) u96 96),Z866,Z866⟩,⟨(R u36 Z1723 36),(R Z6279 u108 108),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2512 57),Z7769,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,Z5265,Z887,Z887⟩,⟨(R (R Z1760 u66 66) u100 100),Z6377,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u121 Z2548 121),Z7777,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3778,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1056,(R (R Z5432 u32 32) u96 96),Z1056,Z1056⟩,⟨(R Z1948 u46 46),Z6892,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u62 Z2777 62)⟩,⟨⟨(R Z487 u66 66),(R Z4782 u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨Z1224,(R (R Z5613 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u121 Z2115 121),(R Z7163 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2940 57)⟩,⟨⟨Z653,(R (R (R Z4989 u32 32) u96 96) u124 124),Z653,Z653⟩,⟨(R (R u28 Z1415 28) u32 32),Z5793,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2308,(R Z7457 u108 108),Z2308,Z2308⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z950,Z5307,Z950,Z950⟩,⟨(R Z1814 u100 100),Z6705,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2651,(R Z7833 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z340 7),Z3837,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1086,(R Z5479 u124 124),Z1086,Z1086⟩,⟨(R u7 Z1990 7),(R Z6967 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2836⟩,⟨⟨(R Z541 u79 79),(R (R Z4831 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u121 Z1277 121),(R (R (R Z5640 u32 32) u96 96) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z7244 u108 108),Z2171,Z2171⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z713 7),(R Z5054 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5826 u114 114) u124 124),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2402,Z7546,Z2402,Z2402⟩,Z3388⟩⟩,⟨⟨⟨Z162,Z3665,Z162,Z162⟩,⟨(R u52 Z977 52),(R (R Z5347 u32 32) u96 96),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u36 Z1831 36),Z6812,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u52 Z2671 52)⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨(R u7 Z1132 7),(R (R Z5518 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z7027 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2859⟩,⟨⟨(R u28 Z560 28),Z4876,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1344 28),(R Z5732 u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2230,Z7326,Z2230,Z2230⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5125 u32 32) u96 96) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1592,(R Z5850 u124 124),Z1592,Z1592⟩,⟨Z2435,Z7622,Z2435,Z2435⟩,Z3446⟩⟩,⟨⟨⟨Z270,Z3735,Z270,Z270⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5391 u114 114),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1902,Z6863,Z1902,Z1902⟩,Z2729⟩,⟨⟨Z441,(R (R Z4370 u32 32) u96 96),Z441,Z441⟩,⟨(R u71 Z1171 71),(R Z5576 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2072,Z7112,Z2072,Z2072⟩,(R u52 Z2884 52)⟩,⟨⟨Z599,(R (R Z4939 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1388 u92 92),(R Z5766 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2248,Z7387,Z2248,Z2248⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z840 65),(R Z5216 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5872 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7701 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3548,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z911 u66 66),Z5281,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1765,Z6469,Z1765,Z1765⟩,⟨(R u52 Z2561 52),(R Z7783 u108 108),(R u52 Z2561 52),(R u52 Z2561 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3787,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1067,(R (R Z5436 u32 32) u96 96),Z1067,Z1067⟩,⟨Z1954,Z6896,Z1954,Z1954⟩,(R u62 Z2786 62)⟩,⟨⟨Z493,(R Z4797 u124 124),Z493,Z493⟩,⟨(R Z1232 u96 96),(R (R Z5617 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2123 121),Z7179,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2944 57)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5019 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1447,Z5799,Z1447,Z1447⟩,⟨(R Z2318 u46 46),(R Z7470 u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3608,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z964,(R Z5312 u124 124),Z964,Z964⟩,⟨(R u36 Z1819 36),Z6739,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2657,(R Z7845 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z344 7),Z3854,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1101 u30 30),(R Z5496 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),(R Z6988 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2847⟩,⟨⟨Z546,(R (R Z4835 u32 32) u96 96),Z546,Z546⟩,⟨Z1288,(R (R Z5646 u32 32) u96 96),Z1288,Z1288⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7261 u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3018⟩,⟨⟨(R u7 Z720 7),(R Z5086 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5833 u124 124),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2412,Z7556,Z2412,Z2412⟩,Z3415⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3677,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u28 Z981 28),(R (R Z5351 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z6835 u108 108),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R u52 Z2677 52)⟩,⟨⟨(R u1 Z405 1),Z3885,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1141 7),(R Z5540 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2035 36),Z7047,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z2864⟩,⟨⟨Z564,(R Z4887 u124 124),Z564,Z564⟩,⟨(R u28 Z1350 28),(R Z5740 u114 114),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2235,Z7347,Z2235,Z2235⟩,(R Z3069 u124 124)⟩,⟨⟨(R Z806 u79 79),(R (R Z5181 u114 114) u124 124),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5855 u114 114) u124 124),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2444,Z7654,Z2444,Z2444⟩,Z3452⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3741,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5401 u124 124),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1909,(R Z6870 u108 108),Z1909,Z1909⟩,Z2743⟩,⟨⟨Z459,(R (R Z4450 u32 32) u96 96),Z459,Z459⟩,⟨Z1182,(R Z5584 u124 124),Z1182,Z1182⟩,⟨(R Z2079 u100 100),Z7137,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u52 Z2897 52)⟩,⟨⟨Z611,(R (R Z4966 u32 32) u96 96),Z611,Z611⟩,⟨(R Z1392 u92 92),Z5773,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2252,Z7405,Z2252,Z2252⟩,Z3257⟩,⟨⟨(R u65 Z849 65),Z5234,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z6047,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7714 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,(R Z5290 u124 124),Z938,Z938⟩,⟨Z1777,Z6577,Z1777,Z1777⟩,⟨(R u52 Z2576 52),Z7790,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3806,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1074 u69 69),(R (R Z5440 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6911,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u62 Z2792 62)⟩,⟨⟨Z517,(R (R Z4813 u32 32) u96 96),Z517,Z517⟩,⟨(R u57 Z1242 57),(R (R Z5624 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z7196,Z2131,Z2131⟩,(R u57 Z2948 57)⟩,⟨⟨Z679,Z5038,Z679,Z679⟩,⟨(R Z1470 u30 30),(R Z5809 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2334,Z7478,Z2334,Z2334⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3613,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5330,Z969,Z969⟩,⟨(R u36 Z1823 36),Z6755,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z364 71),Z3873,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1107 94),(R Z5504 u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2010 71),Z7006,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2851⟩,⟨⟨Z551,(R Z4857 u124 124),Z551,Z551⟩,⟨(R Z1313 u30 30),(R (R (R Z5650 u32 32) u96 96) u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2194,(R Z7279 u108 108),Z2194,Z2194⟩,(R u57 Z3029 57)⟩,⟨⟨Z758,(R Z5100 u124 124),Z758,Z758⟩,⟨Z1566,(R Z5837 u124 124),Z1566,Z1566⟩,⟨Z2425,Z7582,Z2425,Z2425⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3710,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5369,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1871,Z6850,Z1871,Z1871⟩,(R u52 (R u36 Z2682 36) 52)⟩,⟨⟨(R u65 Z422 65),Z4010,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z5557 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z7076,Z2044,Z2044⟩,Z2872⟩,⟨⟨Z574,(R Z4899 u124 124),Z574,Z574⟩,⟨Z1358,(R Z5745 u124 124),Z1358,Z1358⟩,⟨(R Z2239 u108 108),(R Z7366 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z811,(R (R Z5195 u32 32) u96 96),Z811,Z811⟩,⟨Z1659,(R (R Z5860 u114 114) u124 124),Z1659,Z1659⟩,⟨(R Z2452 u79 79),Z7661,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3754,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1044,Z5408,Z1044,Z1044⟩,⟨(R Z1921 u69 69),(R Z6878 u108 108),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2761⟩,⟨⟨Z469,(R (R (R Z4461 u32 32) u96 96) u124 124),Z469,Z469⟩,⟨Z1205,(R (R Z5604 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2083,Z7146,Z2083,Z2083⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z623,(R (R Z4981 u32 32) u96 96),Z623,Z623⟩,⟨(R u28 Z1398 28),(R (R Z5777 u114 114) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2256 36),Z7428,(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z6269,Z1712,Z1712⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7722,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3583,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z943,(R Z5299 u114 114),Z943,Z943⟩,⟨Z1803,Z6633,Z1803,Z1803⟩,⟨(R u52 Z2622 52),(R Z7808 u108 108),(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨(R u7 Z336 7),Z3824,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,(R Z5462 u124 124),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6940,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2830⟩,⟨⟨Z523,(R (R Z4827 u32 32) u96 96),Z523,Z523⟩,⟨(R u121 Z1270 121),(R (R (R Z5632 u32 32) u96 96) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2157 u46 46),Z7221,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u94 Z695 94),Z5047,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1484,(R Z5816 u124 124),Z1484,Z1484⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7518 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R (R Z5343 u32 32) u96 96),Z973,Z973⟩,⟨(R u36 Z1827 36),(R Z6775 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2665⟩,⟨⟨(R u71 Z368 71),Z3877,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1116 94),(R (R Z5514 u32 32) u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2018 71),Z7022,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2855⟩,⟨⟨Z555,Z4868,Z555,Z555⟩,⟨(R u94 Z1331 94),Z5714,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2210,Z7301,Z2210,Z2210⟩,(R u57 Z3033 57)⟩,⟨⟨Z773,(R (R Z5118 u32 32) u96 96),Z773,Z773⟩,⟨(R Z1577 u32 32),(R Z5842 u114 114),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2429,Z7612,Z2429,Z2429⟩,Z3430⟩⟩,⟨⟨⟨Z265,Z3718,Z265,Z265⟩,⟨Z999,(R Z5376 u114 114),Z999,Z999⟩,⟨Z1897,Z6856,Z1897,Z1897⟩,Z2719⟩,⟨⟨(R u65 Z430 65),(R (R Z4201 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R Z5566 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2059,Z7089,Z2059,Z2059⟩,Z2876⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z4908 u32 32) u96 96),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1381,(R Z5752 u124 124),Z1381,Z1381⟩,⟨(R u36 Z2244 36),(R Z7379 u108 108),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3228⟩,⟨⟨(R u1 Z825 1),Z5204,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1675 1),(R Z5866 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2461,Z7675,Z2461,Z2461⟩,Z3472⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3759,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1049,(R Z5417 u124 124),Z1049,Z1049⟩,⟨Z1928,Z6887,Z1928,Z1928⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z478,Z4737,Z478,Z478⟩,⟨Z1212,(R (R Z5609 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u57 Z2093 57),Z7155,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2935 57)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z4985 u32 32) u96 96) u114 114),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u28 Z1408 28),(R Z5784 u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u36 Z2260 36),Z7453,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3319⟩,⟨⟨Z875,(R (R (R Z5245 u32 32) u96 96) u124 124),Z875,Z875⟩,⟨(R u36 Z1724 36),Z6313,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2518 57),Z7770,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z888,(R Z5266 u124 124),Z888,Z888⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),Z6379,(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R u121 Z2550 121),(R Z7778 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3780,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1060,(R (R Z5433 u32 32) u96 96),Z1060,Z1060⟩,⟨(R Z1949 u46 46),Z6893,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u62 Z2780 62)⟩,⟨⟨(R Z488 u66 66),Z4785,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1227,(R (R Z5614 u32 32) u96 96),Z1227,Z1227⟩,⟨(R u121 Z2117 121),(R Z7167 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2941 57)⟩,⟨⟨Z654,(R (R Z4990 u32 32) u96 96),Z654,Z654⟩,⟨(R u28 Z1418 28),(R Z5794 u124 124),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2310,Z7462,Z2310,Z2310⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,(R Z5308 u124 124),Z952,Z952⟩,⟨(R Z1815 u100 100),Z6713,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2652,Z7836,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z341 7),Z3839,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1092,Z5480,Z1092,Z1092⟩,⟨(R u7 Z1992 7),Z6976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2837⟩,⟨⟨Z543,(R (R (R Z4832 u32 32) u96 96) u114 114),Z543,Z543⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5641 u32 32) u96 96) u114 114) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7258,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z714 7),(R Z5056 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5827 u114 114),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2403,Z7552,Z2403,Z2403⟩,Z3390⟩⟩,⟨⟨⟨Z184,Z3670,Z184,Z184⟩,⟨(R u28 Z978 28),(R (R Z5348 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6823,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R u52 (R u36 Z2672 36) 52)⟩,⟨⟨(R u1 Z389 1),Z3882,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z7031 u108 108),Z2030,Z2030⟩,Z2860⟩,⟨⟨Z561,Z4879,Z561,Z561⟩,⟨(R u28 Z1346 28),(R Z5736 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2232,(R Z7328 u108 108),Z2232,Z2232⟩,(R u121 Z3058 121)⟩,⟨⟨Z797,(R Z5146 u124 124),Z797,Z797⟩,⟨Z1594,Z5851,Z1594,Z1594⟩,⟨Z2438,Z7637,Z2438,Z2438⟩,Z3447⟩⟩,⟨⟨⟨Z271,Z3737,Z271,Z271⟩,⟨(R Z1019 u116 116),Z5393,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1903,Z6864,Z1903,Z1903⟩,Z2731⟩,⟨⟨Z452,(R (R Z4430 u32 32) u96 96),Z452,Z452⟩,⟨(R u71 Z1172 71),(R Z5579 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2076,(R Z7114 u108 108),Z2076,Z2076⟩,(R u52 Z2885 52)⟩,⟨⟨Z602,Z4944,Z602,Z602⟩,⟨(R Z1389 u92 92),(R Z5768 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2249,(R Z7388 u108 108),Z2249,Z2249⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z843 65),Z5218,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z6005,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7706,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z913 u66 66) u114 114),(R Z5283 u124 124),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R u36 Z1768 36),Z6471,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u52 Z2563 52),Z7784,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3801,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1070 u69 69),(R (R (R Z5437 u32 32) u96 96) u114 114),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1957,(R Z6897 u108 108),Z1957,Z1957⟩,(R u62 Z2787 62)⟩,⟨⟨Z503,(R (R Z4800 u32 32) u96 96),Z503,Z503⟩,⟨(R Z1233 u96 96),(R (R Z5618 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2125 121),Z7182,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5027 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1461,(R Z5800 u124 124),Z1461,Z1461⟩,⟨(R Z2319 u46 46),Z7474,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z966,(R (R Z5314 u32 32) u96 96),Z966,Z966⟩,⟨(R u36 Z1820 36),Z6742,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2658,(R Z7850 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z361 71),Z3861,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1102 u30 30),(R (R Z5497 u114 114) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),Z7001,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2848⟩,⟨⟨Z547,(R (R (R Z4836 u32 32) u96 96) u124 124),Z547,Z547⟩,⟨(R u28 Z1290 28),(R (R Z5647 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7262,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z722 7),Z5088,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5834,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2413,Z7558,Z2413,Z2413⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3682,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z982,Z5363,Z982,Z982⟩,⟨(R u36 Z1836 36),Z6838,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u52 (R u36 Z2678 36) 52)⟩,⟨⟨(R u65 Z415 65),Z3886,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5541,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,(R Z7049 u108 108),Z2038,Z2038⟩,Z2865⟩,⟨⟨(R u28 Z565 28),Z4888,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1351 28),(R (R Z5741 u114 114) u124 124),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2236 u108 108),(R Z7349 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5185 u124 124),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5857 u114 114),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2449 u79 79),Z7655,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3454⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3750,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1023,(R Z5404 u114 114),Z1023,Z1023⟩,⟨Z1914,Z6871,Z1914,Z1914⟩,Z2744⟩,⟨⟨Z461,(R (R Z4451 u32 32) u96 96),Z461,Z461⟩,⟨Z1195,(R Z5586 u124 124),Z1195,Z1195⟩,⟨Z2080,Z7139,Z2080,Z2080⟩,Z2914⟩,⟨⟨Z615,Z4969,Z615,Z615⟩,⟨Z1393,(R Z5774 u114 114),Z1393,Z1393⟩,⟨(R u36 Z2253 36),(R Z7407 u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z851 65),(R (R Z5236 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z6067,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7718,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z5292 u114 114),Z940,Z940⟩,⟨Z1782,Z6579,Z1782,Z1782⟩,⟨Z2585,(R Z7791 u108 108),Z2585,Z2585⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3821,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R Z1075 u69 69),(R (R (R Z5441 u32 32) u96 96) u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6913 u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2825⟩,⟨⟨Z518,Z4816,Z518,Z518⟩,⟨(R u57 Z1248 57),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z7198 u108 108),Z2136,Z2136⟩,(R u121 Z2955 121)⟩,⟨⟨Z689,(R Z5040 u124 124),Z689,Z689⟩,⟨(R Z1472 u30 30),(R Z5812 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2336,(R Z7485 u108 108),Z2336,Z2336⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,(R Z5338 u124 124),Z970,Z970⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6758,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z365 71),Z3874,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1110 94),(R Z5506 u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2012 71),Z7010,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2852⟩,⟨⟨(R u28 Z552 28),Z4860,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u94 Z1319 94),(R (R Z5651 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2196,Z7282,Z2196,Z2196⟩,(R u57 Z3030 57)⟩,⟨⟨Z759,(R (R Z5102 u32 32) u96 96),Z759,Z759⟩,⟨Z1568,(R Z5838 u114 114),Z1568,Z1568⟩,⟨Z2426,Z7597,Z2426,Z2426⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3713,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z989 52),(R Z5371 u124 124),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1879,Z6851,Z1879,Z1879⟩,(R u52 (R u36 Z2683 36) 52)⟩,⟨⟨(R u65 Z424 65),Z4058,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z5562,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2047 36),(R Z7078 u108 108),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2873⟩,⟨⟨Z577,(R Z4901 u124 124),Z577,Z577⟩,⟨Z1359,Z5747,Z1359,Z1359⟩,⟨(R Z2240 u108 108),Z7367,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u1 Z814 1),Z5197,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5861 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2453 u79 79),Z7667,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3469⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3756,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1046,(R Z5410 u124 124),Z1046,Z1046⟩,⟨(R Z1922 u69 69),Z6884,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2764⟩,⟨⟨Z470,(R (R (R Z4462 u32 32) u96 96) u124 124),Z470,Z470⟩,⟨(R Z1206 u32 32),(R (R Z5605 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2086 57),(R Z7148 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z624,(R (R Z4982 u32 32) u96 96),Z624,Z624⟩,⟨(R u28 Z1402 28),(R Z5778 u114 114),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u36 Z2257 36),(R Z7430 u108 108),(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R Z3263 u125 125)⟩,⟨⟨Z859,(R (R Z5242 u32 32) u96 96),Z859,Z859⟩,⟨Z1717,Z6271,Z1717,Z1717⟩,⟨Z2507,(R Z7723 u108 108),Z2507,Z2507⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3585,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z945,(R Z5300 u114 114),Z945,Z945⟩,⟨Z1805,Z6653,Z1805,Z1805⟩,⟨(R u52 Z2623 52),Z7809,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3825,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1080,(R Z5467 u114 114),Z1080,Z1080⟩,⟨(R u7 Z1984 7),(R Z6942 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2831⟩,⟨⟨Z529,(R (R Z4828 u32 32) u96 96),Z529,Z529⟩,⟨(R u121 Z1271 121),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2159 u46 46),Z7232,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z700 u110 110),(R Z5049 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1487,(R Z5817 u114 114),Z1487,Z1487⟩,⟨(R (R Z2346 u110 110) u125 125),Z7531,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z974 52),(R (R Z5344 u32 32) u96 96),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6787,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u52 Z2668 52)⟩,⟨⟨(R u71 Z369 71),Z3878,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1119 94),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2019 71),(R Z7023 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2856⟩,⟨⟨(R u28 Z556 28),Z4869,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5715 u124 124),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2212,(R Z7303 u108 108),Z2212,Z2212⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5121 u32 32) u96 96) u114 114),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1578 u32 32),Z5843,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2430,Z7618,Z2430,Z2430⟩,Z3441⟩⟩,⟨⟨⟨Z267,Z3719,Z267,Z267⟩,⟨Z1002,(R Z5380 u124 124),Z1002,Z1002⟩,⟨Z1898,Z6857,Z1898,Z1898⟩,Z2722⟩,⟨⟨(R u65 Z431 65),(R (R Z4262 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R Z5570 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2064,(R Z7091 u108 108),Z2064,Z2064⟩,Z2877⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4917,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1384,Z5754,Z1384,Z1384⟩,⟨Z2245,Z7383,Z2245,Z2245⟩,Z3231⟩,⟨⟨(R u1 Z827 1),(R Z5206 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1680,(R Z5868 u124 124),Z1680,Z1680⟩,⟨Z2463,Z7677,Z2463,Z2463⟩,Z3473⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3760,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1050,(R (R Z5418 u32 32) u96 96),Z1050,Z1050⟩,⟨Z1934,Z6888,Z1934,Z1934⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z479,(R (R Z4738 u32 32) u96 96),Z479,Z479⟩,⟨Z1215,(R (R Z5610 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u57 Z2095 57),Z7158,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2936 57)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z4986 u32 32) u96 96),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u28 Z1409 28),(R Z5786 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2261,Z7454,Z2261,Z2261⟩,Z3321⟩,⟨⟨Z877,(R (R Z5246 u32 32) u96 96),Z877,Z877⟩,⟨(R u36 Z1726 36),Z6325,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2521 57),Z7771,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z891,(R Z5271 u114 114),Z891,Z891⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z6425,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u121 Z2551 121),Z7779,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3782,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1062,(R (R Z5434 u32 32) u96 96),Z1062,Z1062⟩,⟨(R Z1950 u46 46),Z6894,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u62 Z2781 62)⟩,⟨⟨(R Z491 u66 66),(R (R Z4786 u32 32) u96 96),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R Z1229 u96 96),(R (R (R Z5615 u32 32) u96 96) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2119 121),(R Z7169 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2942 57)⟩,⟨⟨Z657,(R Z5010 u124 124),Z657,Z657⟩,⟨(R (R u28 Z1419 28) u32 32),Z5795,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2313,(R Z7464 u108 108),Z2313,Z2313⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z954,Z5309,Z954,Z954⟩,⟨(R Z1816 u100 100),Z6725,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2655,(R Z7837 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z342 7),Z3840,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1098 u30 30),(R Z5488 u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1993 7),(R Z6978 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2839⟩,⟨⟨(R Z544 u79 79),(R (R Z4833 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u121 Z1280 121),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7259,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z716 7),(R Z5071 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5830 u124 124),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2404,(R Z7553 u108 108),Z2404,Z2404⟩,Z3412⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3672,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u52 (R u28 Z979 28) 52),(R (R Z5349 u32 32) u96 96),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u36 Z1833 36),Z6830,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u52 (R u36 Z2674 36) 52)⟩,⟨⟨(R u1 Z392 1),Z3883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),(R (R Z5520 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2032,(R Z7033 u108 108),Z2032,Z2032⟩,Z2862⟩,⟨⟨(R u28 Z562 28),(R Z4881 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1347 28),(R Z5738 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2233,Z7337,Z2233,Z2233⟩,(R u121 Z3059 121)⟩,⟨⟨Z802,(R Z5178 u114 114),Z802,Z802⟩,⟨Z1597,(R Z5852 u124 124),Z1597,Z1597⟩,⟨Z2439,(R Z7639 u108 108),Z2439,Z2439⟩,Z3449⟩⟩,⟨⟨⟨Z287,Z3738,Z287,Z287⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5397 u114 114),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1905,(R Z6865 u108 108),Z1905,Z1905⟩,Z2735⟩,⟨⟨Z453,(R (R Z4442 u32 32) u96 96),Z453,Z453⟩,⟨(R u71 Z1174 71),(R Z5582 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2077 u100 100),Z7122,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2888⟩,⟨⟨Z605,(R Z4950 u124 124),Z605,Z605⟩,⟨(R Z1390 u92 92),Z5770,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2250 36),(R Z7392 u108 108),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3254⟩,⟨⟨(R u65 Z845 65),(R Z5220 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z6007,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7708 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u66 66) u114 114),(R Z5286 u114 114),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,⟨(R u36 Z1771 36),Z6509,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2567,Z7786,Z2567,Z2567⟩⟩,⟨⟨(R u71 Z328 71),Z3803,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1072 u69 69),(R (R Z5438 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1963,Z6898,Z1963,Z1963⟩,(R u62 Z2789 62)⟩,⟨⟨Z514,(R Z4807 u114 114),Z514,Z514⟩,⟨Z1235,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z7184 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5032,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1464,(R (R Z5805 u114 114) u124 124),Z1464,Z1464⟩,⟨(R Z2320 u46 46),(R Z7475 u108 108),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,(R Z5325 u124 124),Z967,Z967⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z6744 u108 108),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,Z2659⟩,⟨⟨(R u71 Z362 71),Z3866,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,(R Z5498 u114 114),Z1103,Z1103⟩,⟨Z1998,Z7003,Z1998,Z1998⟩,Z2849⟩,⟨⟨Z548,(R (R Z4837 u32 32) u96 96),Z548,Z548⟩,⟨(R u28 Z1291 28),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2189,Z7272,Z2189,Z2189⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z723 7),(R (R Z5089 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,(R Z5835 u124 124),Z1553,Z1553⟩,⟨Z2415,(R Z7561 u108 108),Z2415,Z2415⟩,Z3418⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3696,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z5367 u114 114),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6848,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u52 (R u36 Z2680 36) 52)⟩,⟨⟨(R u65 Z418 65),Z3974,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R Z5545 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2041 36),Z7062,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z2868⟩,⟨⟨(R u28 Z566 28),(R Z4891 u114 114),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1352,(R Z5742 u114 114),Z1352,Z1352⟩,⟨(R Z2237 u108 108),Z7362,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5188 u124 124),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5858 u114 114) u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2450 u79 79),(R Z7656 u108 108),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3752,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1025,(R (R Z5406 u114 114) u124 124),Z1025,Z1025⟩,⟨(R Z1919 u69 69),Z6873,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2757⟩,⟨⟨Z462,(R (R Z4457 u32 32) u96 96),Z462,Z462⟩,⟨Z1198,(R (R Z5598 u32 32) u96 96),Z1198,Z1198⟩,⟨(R Z2081 u100 100),(R Z7141 u108 108),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z620,Z4978,Z620,Z620⟩,⟨(R u28 Z1396 28),(R Z5775 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2254,Z7417,Z2254,Z2254⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z853 65),(R (R Z5237 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z6077,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7719 u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z5294,Z941,Z941⟩,⟨Z1791,(R Z6585 u108 108),Z1791,Z1791⟩,⟨Z2613,Z7798,Z2613,Z2613⟩⟩,⟨⟨Z334,Z3822,Z334,Z334⟩,⟨Z1076,(R (R Z5442 u32 32) u96 96),Z1076,Z1076⟩,⟨(R (R Z1976 u110 110) u118 118),Z6926,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2826⟩,⟨⟨Z519,Z4822,Z519,Z519⟩,⟨(R u121 Z1265 121),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2145,Z7209,Z2145,Z2145⟩,(R u121 Z2956 121)⟩,⟨⟨(R u94 Z690 94),(R Z5043 u114 114),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u94 Z1475 94),(R Z5814 u124 124),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7495,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3627,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R (R Z5341 u32 32) u96 96),Z971,Z971⟩,⟨(R u36 Z1825 36),(R Z6760 u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z366 71),Z3875,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1113 94),(R Z5508 u124 124),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2013 71),Z7016,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2853⟩,⟨⟨Z553,Z4861,Z553,Z553⟩,⟨(R u94 Z1320 94),(R (R (R Z5652 u32 32) u96 96) u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2198,(R Z7283 u108 108),Z2198,Z2198⟩,(R u57 Z3031 57)⟩,⟨⟨Z762,Z5111,Z762,Z762⟩,⟨Z1569,(R Z5839 u114 114),Z1569,Z1569⟩,⟨Z2427,Z7599,Z2427,Z2427⟩,Z3427⟩⟩,⟨⟨⟨Z247,Z3715,Z247,Z247⟩,⟨(R u52 (R u28 Z990 28) 52),Z5372,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1894,(R Z6852 u108 108),Z1894,Z1894⟩,(R u52 (R u36 Z2685 36) 52)⟩,⟨⟨(R u65 Z427 65),(R (R Z4070 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z5564 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2054,Z7087,Z2054,Z2054⟩,Z2874⟩,⟨⟨Z583,(R Z4903 u124 124),Z583,Z583⟩,⟨Z1378,(R Z5748 u124 124),Z1378,Z1378⟩,⟨Z2241,(R Z7373 u108 108),Z2241,Z2241⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u1 Z817 1),Z5198,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R (R Z5862 u114 114) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z7673,Z2454,Z2454⟩,Z3470⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3757,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1047,Z5414,Z1047,Z1047⟩,⟨(R Z1923 u69 69),Z6885,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z473,(R (R (R Z4463 u32 32) u96 96) u124 124),Z473,Z473⟩,⟨(R Z1207 u32 32),(R (R (R Z5606 u32 32) u96 96) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2089 57),Z7152,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z625,(R (R Z4983 u32 32) u96 96),Z625,Z625⟩,⟨(R u28 Z1403 28),Z5779,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2258,Z7438,Z2258,Z2258⟩,Z3317⟩,⟨⟨Z864,(R (R Z5243 u32 32) u96 96),Z864,Z864⟩,⟨Z1720,(R Z6277 u108 108),Z1720,Z1720⟩,⟨(R u57 Z2509 57),(R Z7727 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z947,(R (R Z5301 u114 114) u124 124),Z947,Z947⟩,⟨Z1808,Z6677,Z1808,Z1808⟩,⟨Z2632,Z7818,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z3830,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,(R Z5471 u124 124),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6953,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2833⟩,⟨⟨Z535,(R (R Z4829 u32 32) u96 96),Z535,Z535⟩,⟨(R u121 Z1274 121),(R (R (R Z5638 u32 32) u96 96) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2161 u46 46),(R Z7234 u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z707 7),(R Z5052 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),Z5820,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z7533,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z975 28),(R (R Z5345 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1829 36),(R Z6789 u108 108),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u52 (R u36 Z2669 36) 52)⟩,⟨⟨(R u71 Z370 71),Z3879,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1125 u118 118),(R (R Z5516 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),Z7024,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2857⟩,⟨⟨Z557,(R Z4874 u124 124),Z557,Z557⟩,⟨Z1341,(R Z5723 u124 124),Z1341,Z1341⟩,⟨Z2213,Z7314,Z2213,Z2213⟩,(R u121 Z3055 121)⟩,⟨⟨Z780,(R (R Z5123 u32 32) u96 96),Z780,Z780⟩,⟨Z1579,(R Z5845 u124 124),Z1579,Z1579⟩,⟨Z2432,(R Z7619 u108 108),Z2432,Z2432⟩,Z3443⟩⟩,⟨⟨⟨Z268,Z3722,Z268,Z268⟩,⟨Z1008,(R Z5384 u114 114),Z1008,Z1008⟩,⟨Z1899,Z6858,Z1899,Z1899⟩,Z2723⟩,⟨⟨Z436,Z4274,Z436,Z436⟩,⟨(R u71 Z1167 71),(R Z5574 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2070,Z7101,Z2070,Z2070⟩,Z2878⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z4924 u32 32) u96 96),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1386,Z5757,Z1386,Z1386⟩,⟨Z2246,(R Z7384 u108 108),Z2246,Z2246⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z828 1),(R (R Z5209 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1689 65),(R Z5869 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z7682 u108 108),Z2472,Z2472⟩,Z3488⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3762,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1053,Z5427,Z1053,Z1053⟩,⟨Z1937,Z6889,Z1937,Z1937⟩,(R Z2771 u125 125)⟩,⟨⟨Z482,(R Z4749 u124 124),Z482,Z482⟩,⟨Z1220,(R (R (R Z5611 u32 32) u96 96) u114 114),Z1220,Z1220⟩,⟨(R u57 Z2100 57),(R Z7159 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2938 57)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4987 u32 32) u96 96),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u28 Z1410 28),(R Z5788 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u36 Z2262 36),Z7455,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3323⟩,⟨⟨Z882,(R Z5262 u114 114),Z882,Z882⟩,⟨Z1729,Z6327,Z1729,Z1729⟩,⟨(R u121 Z2544 121),(R Z7772 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31599 ok31599)
