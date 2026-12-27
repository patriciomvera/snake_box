import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 1071975465952804952) (lf 90117)) (node (lf 6375596055) (lf 918834384642424872) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 9150611993433217990732) (lf 13758931077) (lf 13758931077)) (node (lf 827437) (lf 8191075019440519381000) (lf 827437) (lf 827437))) (node (node (lf 1155085) (lf 126452897726554) (lf 1155085) (lf 1155085)) (node (lf 2751782949) (lf 1117024657037197352) (lf 2751782949) (lf 2751782949)) (node (lf 14966972619) (lf 8855473106447699329120) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 693635711844433940) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 819738702179123224) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 819754095341912116) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769369) (lf 1130496974890811412) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 909809595080851478) (lf 3195149) (lf 3195149))) (node (node (lf 5972893705) (lf 7527091322972686172188) (lf 5972893705) (lf 5972893705)) (node (lf 1531963) (lf 918834386655871030) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 1130525563401519142) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227973) (lf 792724800862027814) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335431) (lf 1008889888475185176) (lf 1335431) (lf 1335431)) (node (lf 123156108116112) (lf 1144016568389681192) (lf 123156108116112) (lf 123156108116112)) (node (lf 1769668) (lf 9150593983432754987092) (lf 1769668) (lf 1769668)) (node (lf 140203907735783) (lf 6493920523659648335884) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828892453732493) (lf 7822122132363240767512) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7046832169) (lf 9371765739143089799212) (lf 7046832169) (lf 7046832169)) (node (lf 14430134467) (lf 1080990361923174502) (lf 14430134467) (lf 14430134467)) (node (lf 2105589) (lf 909808493555925012) (lf 2105589) (lf 2105589))) (node (node (lf 99516339658901) (lf 8855392002071987912728) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833297) (lf 9150503893848021368884) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564368537) (lf 137998776188950) (lf 14564368537) (lf 14564368537)) (node (lf 3227927) (lf 720660609754202138) (lf 3227927) (lf 3227927))) (node (node (lf 972865490711117960) (lf 954848890023739420) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12685058221) (lf 1035927976967716918) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 138000521101360) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 8191237171017337569328) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 1026919680147488820) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 1144030862041055272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 113263389532354) (lf 8855446079352376918102) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856913489) (lf 693631313797922828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433735) (lf 1035911484024356888) (lf 1433735) (lf 1433735)) (node (lf 102266125508770) (lf 963864884297777196) (lf 102266125508770) (lf 102266125508770)) (node (lf 9003002018649834406036) (lf 1130494775062216712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153061709118554334) (lf 7969687076654419230742) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 47830836387863) (lf 8486529178191163850776) (lf 47830836387863) (lf 47830836387863)) (node (lf 134152566636692) (lf 1008905279020679220) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832804045) (lf 137999044706330) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 792721500716531744) (lf 3195173) (lf 3195173))) (node (node (lf 102265051635858) (lf 9371981903129110954012) (lf 102265051635858) (lf 102265051635858)) (node (lf 139650796044470) (lf 954865382698156090) (lf 139650796044470) (lf 139650796044470)) (node (lf 130857387704486) (lf 138002265882694) (lf 130857387704486) (lf 130857387704486)) (node (lf 3162463) (lf 8781650074967428808752) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1237127) (lf 102261695397895) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 1035951066443415592) (lf 1368103) (lf 1368103)) (node (lf 120960038027460) (lf 1144037459110920282) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007267) (lf 76971183226892) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 7822230218754297856024) (lf 10805715085) (lf 10805715085)) (node (lf 792728653582860428) (lf 8855464070661142249516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976631447) (lf 1130493675819008012) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227907) (lf 7453277321781414592534) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 1116978477548240924) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421721) (lf 9150620987438333214772) (lf 3691421721) (lf 3691421721)) (node (lf 140202833862863) (lf 1130496975964553252) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424565) (lf 8781559994178788212768) (lf 3424565) (lf 3424565))) (node (node (lf 103914654638221) (lf 1116987273641295912) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161633475) (lf 8855473085556978401338) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757368004648) (lf 138003205652568) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162479) (lf 118753162035270) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 53328528777241) (lf 1008906378532012072) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 1080976068272013388) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574827) (lf 6494001586253917896712) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000834017446539126980612) (lf 1035951066443415563) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786663433) (lf 7527082324569524437036) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192781) (lf 9372026976508780085344) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121032793) (lf 7453205263087864905748) (lf 8121032793) (lf 8121032793))) (node (node (lf 46731190542357) (lf 7822257240352062128152) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 7822257255745224917044) (lf 12819226795) (lf 12819226795)) (node (lf 136903762043093) (lf 1130514567077117972) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326221) (lf 8191327228716233981974) (lf 3326221) (lf 3326221))) (node (node (lf 88520954929289) (lf 7822257242551085383708) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814629402) (lf 963870382929657910) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214564941984) (lf 1130507971483648042) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260743) (lf 972868785957175334) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 810733703893778460) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 1035940071326973992) (lf 2885984291) (lf 2885984291)) (node (lf 1769608) (lf 9150611997831264501844) (lf 1769608) (lf 1769608)) (node (lf 140203907735727) (lf 7453151215494289850380) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 647185) (lf 8486204919017992585240) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 8855274919476792344620) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522515988) (lf 9372026979807314968678) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007229) (lf 81370840350740) (lf 2007229) (lf 2007229))) (node (node (lf 117110136316053) (lf 8855401009271242670104) (lf 117110136316053) (lf 117110136316053)) (node (lf 131953275027600) (lf 8265096207105371308084) (lf 131953275027600) (lf 131953275027600)) (node (lf 136904298930329) (lf 1130525562327777302) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162395) (lf 792718202181648410) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 85769021243420) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 1080963973644107830) (lf 4228341815) (lf 4228341815)) (node (lf 134155788370116) (lf 1130511271360757822) (lf 134155788370116) (lf 134155788370116)) (node (lf 3490133) (lf 96764003139632) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221568645) (lf 1116991672695062580) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 1035945568885194792) (lf 125905692565667) (lf 125905692565667)) (node (lf 13826089154) (lf 8855464093750886432854) (lf 13826089154) (lf 13826089154)) (node (lf 62129454063665) (lf 720652911562194956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 1143997876691861528) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 9371909854331165917228) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 137997836664840) (lf 1761367) (lf 1761367)) (node (lf 1148555359906676926) (lf 6493974572352735019030) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 84023517546404981246148614) (lf 8855473066865280729112) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309031) (lf 1144013269855060020) (lf 4228309031) (lf 4228309031)) (node (lf 1826911) (lf 1130534358689366042) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 855771897110446112) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 9150666010240467468316) (lf 18143888236557) (lf 18143888236557)) (node (lf 516145) (lf 1026922976333479994) (lf 516145) (lf 516145)) (node (lf 62129454243941) (lf 16845176902) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342687) (lf 909831585313407038) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79790579942186610048679940) (lf 1008922873824018516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 1035953265466703912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960037978252) (lf 126450951569498) (lf 120960037978252) (lf 120960037978252)) (node (lf 1859795) (lf 972854491232206860) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 8412526029114077249560) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 8855473077860397006892) (lf 1433647) (lf 1433647)) (node (lf 122060287959190) (lf 1130507969470382092) (lf 122060287959190) (lf 122060287959190)) (node (lf 3350935) (lf 792716004769005590) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 9150359765465805717532) (lf 18143619768329) (lf 18143619768329)) (node (lf 991287) (lf 9150666023434607001652) (lf 991287) (lf 991287)) (node (lf 139653010940110) (lf 1130514568150859812) (lf 139653010940110) (lf 139653010940110)) (node (lf 3473723) (lf 1071944679627030560) (lf 3473723) (lf 3473723))) (node (node (lf 8117414157133615939732) (lf 918833285130780712) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042021443) (lf 1144016568390074426) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181262891) (lf 138004682096744) (lf 7181262891) (lf 7181262891)) (node (lf 3482023) (lf 999917870841004102) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 87046200935750735069642768) (lf 1116992771199516712) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172895966150788) (lf 963886875604074580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076833871) (lf 8191327221019652587528) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112710479126669) (lf 126450951569419) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727112241161) (lf 8412526040109193527340) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078771728) (lf 9150621013826612281444) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140754200461528) (lf 765693307493105684) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 83418980840616371454885892) (lf 8412634115505134338072) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040583343) (lf 9371783757939645825076) (lf 16040583343) (lf 16040583343)) (node (lf 123709622509721) (lf 1130534358286712852) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260687) (lf 1071939182069088278) (lf 3260687) (lf 3260687))) (node (node (lf 119307817394325) (lf 7822338307344378200092) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911211163) (lf 100062672404534) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806307) (lf 138000118448170) (lf 6778806307) (lf 6778806307)) (node (lf 3195211) (lf 93465468256298) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 126450682626059) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 1144026463994478632) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1117009263874359380) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144046262788341934) (lf 666609717644263436) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 385031) (lf 774702701744554008) (lf 385031) (lf 385031)) (node (lf 90068884478223274941366282) (lf 8486421102795223040044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237843) (lf 1144050653250650218) (lf 121510599237843) (lf 121510599237843)) (node (lf 69826438225983) (lf 972858889278717972) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136283269) (lf 1116976278525394968) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691405347) (lf 9150539922645040398388) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275530) (lf 1130493676758532122) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326235) (lf 84669375234074) (lf 3326235) (lf 3326235))) (node (node (lf 85232590831888008332066826) (lf 8486529180390187106332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 9372026953419035902006) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 1130522266477199422) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 909823888732012592) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 1008906381149601846) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 1144031961552699432) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1080981565830152278) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753663541424) (lf 765688909446594572) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5435957261) (lf 7895981166252251250712) (lf 5435957261) (lf 5435957261)) (node (lf 3288703013) (lf 1080958476085837868) (lf 3288703013) (lf 3288703013)) (node (lf 52232641470535) (lf 1130525561388253192) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018097) (lf 7969714098252183502870) (lf 17249018097) (lf 17249018097))) (node (node (lf 118207768879251) (lf 9372026936926361485336) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 9371954894725486215220) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701911) (lf 1130507970812559392) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 909815090625691680) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305635340) (lf 918828887084204072) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926021586976) (lf 1116994970223067194) (lf 175926021586976) (lf 175926021586976)) (node (lf 62129454243881) (lf 1130525565817438282) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490145) (lf 972881980096708670) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9731907717) (lf 1144030862645379156) (lf 9731907717) (lf 9731907717)) (node (lf 127005875298467) (lf 1144039658134208552) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 136347495776346) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 8781623033578455236620) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 9150395792063801491480) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 9150666019036560490540) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 1130522263121756172) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 855766399552307222) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346057) (lf 7822230220953321111580) (lf 48929945346057) (lf 48929945346057)) (node (lf 434201) (lf 837769592289312822) (lf 434201) (lf 434201)) (node (lf 53332690018385) (lf 1130496976098770982) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309887) (lf 999887085186564128) (lf 3309887) (lf 3309887))) (node (node (lf 2214846491) (lf 1008905279020367912) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 963882476483821644) (lf 13758931139) (lf 13758931139)) (node (lf 925803) (lf 7969660047360073564168) (lf 925803) (lf 925803)) (node (lf 3539315) (lf 972888576092667978) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1204357) (lf 810731499300257803) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 1035930175722176552) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736550504384708614) (lf 1117009263874228308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110620845065368920025317422) (lf 5903624713299868942348) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552966797) (lf 702645107438092312) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751766537) (lf 9371756731943835041836) (lf 2751766537) (lf 2751766537)) (node (lf 6107619411) (lf 1144039658134257764) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 855765298430066708) (lf 2056379) (lf 2056379))) (node (node (lf 99516339626131) (lf 954846689926742040) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703085) (lf 8412634130898297126964) (lf 7583703085) (lf 7583703085)) (node (lf 15101272277) (lf 1130494776001740822) (lf 15101272277) (lf 15101272277)) (node (lf 3195157) (lf 7453205266386399789082) (lf 3195157) (lf 3195157))) (node (node (lf 7969714099905612644488) (lf 8486421093999130017820) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998013082) (lf 9150593966940080570422) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15369789603) (lf 1130534359763107882) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 855780691592855600) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 1035922479140667403) (lf 2483134469) (lf 2483134469)) (node (lf 1017906985415508131) (lf 1035944469373550632) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 99740291179273090748661770) (lf 117654858448982) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1144045712428351662) (lf 7453160222693544607756) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81605370723245044590002182) (lf 954846689523728408) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 7896161321232462676012) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510599237781) (lf 1130485978969063432) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884026638398) (lf 999880488116797460) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7822230218758660702340) (lf 1008889886529028120) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387137825643986964) (lf 8412679166894570913844) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 1130507970409906202) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490077) (lf 972862188887408666) (lf 3490077) (lf 3490077))) (node (node (lf 102814874558611) (lf 9371972895929856196636) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866551) (lf 918836585679126586) (lf 140200551866551) (lf 140200551866551)) (node (lf 61029808136231) (lf 138001863196740) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 1071953475720052784) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 1144014369970962486) (lf 188423) (lf 188423)) (node (lf 1026915284114751620) (lf 131948912263208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1035951066443415642) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 792710507210866700) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 9150359763266782461976) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 8855446056262632734764) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 1130484879725854732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 765694405394120726) (lf 3162371) (lf 3162371))) (node (node (lf 963853893275631750) (lf 1008892084880736284) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12752183446) (lf 9150611980239078457396) (lf 12752183446) (lf 12752183446)) (node (lf 105785658228184424664121374) (lf 1130525562998865952) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244337) (lf 87967910117408) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397517) (lf 1008900880973791272) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 1026922976736215098) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738601) (lf 138003608223824) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309929) (lf 111056043720774) (lf 3309929) (lf 3309929)))) (node (node (node (lf 106507) (lf 1035945571099918422) (lf 106507) (lf 106507)) (node (lf 1035927981061849222) (lf 1144040757645852712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 8486529217773582450784) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 7969669061156398088212) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 819738701105381400) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 7822239241346715402292) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882073) (lf 1130485979774369812) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 82468741365782) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233365) (lf 810733701947621404) (lf 48930482233365) (lf 48930482233365)) (node (lf 335897) (lf 9371783759039157452854) (lf 335897) (lf 335897)) (node (lf 1585320401457315872) (lf 137999849930790) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522881) (lf 765702103586127908) (lf 3522881) (lf 3522881))) (node (node (lf 2080595991) (lf 1080962874132037672) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 9150593979034708475980) (lf 125907840311491) (lf 125907840311491)) (node (lf 925797) (lf 675614717875765256) (lf 925797) (lf 925797)) (node (lf 3424633) (lf 118754235842640) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 1071978764487688286) (lf 155653)) (node (lf 6375858207) (lf 954863182198259752) (lf 6375858207) (lf 6375858207)) (node (lf 15369674949) (lf 1035940071595622476) (lf 15369674949) (lf 15369674949)) (node (lf 630829) (lf 720650714149552136) (lf 630829) (lf 630829))) (node (node (lf 42334217805837) (lf 126450683035659) (lf 42334217805837) (lf 42334217805837)) (node (lf 22542605918217) (lf 1144046255204073512) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 1080987063388291168) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 7969687075554907602964) (lf 7986798647) (lf 7986798647))) (node (node (lf 945840594210685075) (lf 8855256894083166552088) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12819243183) (lf 8855256909476329340980) (lf 12819243183) (lf 12819243183)) (node (lf 12691900407449987498008) (lf 1130500273425743892) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3244301) (lf 972859988790345750) (lf 3244301) (lf 3244301))) (node (node (lf 88520954929301) (lf 9150404801462079504412) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576115755) (lf 9371864823832450269238) (lf 34638576115755) (lf 34638576115755)) (node (lf 1153045214564942040) (lf 137999850209318) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162439) (lf 8191210143922015158310) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 1035911484024225803) (lf 1597575) (lf 1597575)) (node (lf 123156108083344) (lf 954875276826345512) (lf 123156108083344) (lf 123156108083344)) (node (lf 14497120392) (lf 8486529211176512684116) (lf 14497120392) (lf 14497120392)) (node (lf 132507192058063) (lf 7010429357724455305228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 918828892453707908) (lf 7895909108658213191704) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57727649128457) (lf 7527109346167288709164) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 1117019159479009382) (lf 14430134419) (lf 14430134419)) (node (lf 2105565) (lf 81369229738004) (lf 2105565) (lf 2105565))) (node (node (lf 117108525703317) (lf 9150539907251877609496) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318457409680) (lf 9371864822732938641460) (lf 97318457409680) (lf 97318457409680)) (node (lf 136903762026649) (lf 1130514567211335702) (lf 136903762026649) (lf 136903762026649)) (node (lf 3277079) (lf 8781370839695903424538) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 9150539909450900865052) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 8855473083357955145782) (lf 12685058205) (lf 12685058205)) (node (lf 57731139018789) (lf 1130525564072607792) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375445) (lf 96762392526896) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 1035926877187244043) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 117653784674344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113263389532354) (lf 9150593984532266614870) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856913457) (lf 7969687071156861091852) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695879) (lf 83569997578264) (lf 1695879) (lf 1695879)) (node (lf 102266259726498) (lf 8412679162496524402732) (lf 102266259726498) (lf 102266259726498)) (node (lf 9002984002601856041108) (lf 1130496974085505032) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153061709118554302) (lf 693636812966674454) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 47832447000599) (lf 1026904285038542872) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098981675319459988) (lf 1026919677798596660) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14832803997) (lf 1130522264061280282) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 7969786161343779700768) (lf 3162407) (lf 3162407))) (node (node (lf 12483518610) (lf 1080949679992946716) (lf 12483518610) (lf 12483518610)) (node (lf 139650796044462) (lf 963872580879171642) (lf 139650796044462) (lf 139650796044462)) (node (lf 15503999142) (lf 16844980294) (lf 15503999142) (lf 15503999142)) (node (lf 3211615) (lf 1071953475720249392) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1368199) (lf 1144016568994218042) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 123152416636968) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713499443340) (lf 125351439925338) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007251) (lf 76972793839628) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 7896017195049270280216) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580123788) (lf 9150611975841031946284) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122060287959250) (lf 1130494775330652172) (lf 122060287959250) (lf 122060287959250)) (node (lf 3252619) (lf 792716003158392854) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 8412490002516081475612) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120623157) (lf 1080962874132480052) (lf 8120623157) (lf 8120623157)) (node (lf 140202699579599) (lf 1130500274499485732) (lf 140202699579599) (lf 140202699579599)) (node (lf 3359035) (lf 972865486348484640) (lf 3359035) (lf 3359035))) (node (node (lf 121506572181645) (lf 1144008871808172072) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 9371981919621785370682) (lf 15235375299) (lf 15235375299)) (node (lf 13282196226605860044840) (lf 1130534362850115672) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3244399) (lf 122052099571782) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286731) (lf 3441023) (lf 286731) (lf 286731)) (node (lf 6509830173) (lf 1026920777309929512) (lf 6509830173) (lf 6509830173)) (node (lf 117111747289221) (lf 1117004865827848268) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929871) (lf 747672311913824264) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81000834017453136398098442) (lf 1117015861950873696) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 57727649128487) (lf 7822230229749414133804) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396644407632502292496) (lf 9372063005305799114848) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988264484952) (lf 720657309608706068) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46732801155093) (lf 837753099614896152) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 8412553066105004310580) (lf 16040452267) (lf 16040452267)) (node (lf 119311441764505) (lf 137998642053140) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162383) (lf 972859989864153110) (lf 3162383) (lf 3162383))) (node (node (lf 119307817394327) (lf 837755298638151708) (lf 119307817394327) (lf 119307817394327)) (node (lf 1414164371814563866) (lf 9150548930943806783542) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214564909216) (lf 1130511270018580522) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293511) (lf 792726999885283370) (lf 3293511) (lf 3293511)))) (node (node (node (lf 873787397950718084) (lf 1035913683047514123) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 112157300195368) (lf 2886000675) (lf 2886000675)) (node (lf 14497120392) (lf 9371972926716181774420) (lf 14497120392) (lf 14497120392)) (node (lf 140203773452495) (lf 666609716033650700) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253963) (lf 702645111867277336) (lf 253963) (lf 253963)) (node (lf 58827831894059) (lf 9150422824656682041388) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544182333624451366932) (lf 9372063008604333998182) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1810621) (lf 909808493958610964) (lf 1810621) (lf 1810621))) (node (node (lf 99516339626117) (lf 9150548914451132366872) (lf 99516339626117) (lf 99516339626117)) (node (lf 131953275011216) (lf 8412670159695316156468) (lf 131953275011216) (lf 131953275011216)) (node (lf 16711884953) (lf 137998776467478) (lf 16711884953) (lf 16711884953)) (node (lf 3195163) (lf 7969786158045244817434) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 8412724189696705167388) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 1116992771199942710) (lf 4228341791) (lf 4228341791)) (node (lf 134155788370084) (lf 138001460543550) (lf 134155788370084) (lf 134155788370084)) (node (lf 3539285) (lf 1071953475719970864) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 1144013270459334708) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436579) (lf 117654858416168) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 9150611998930776129622) (lf 1679437) (lf 1679437)) (node (lf 17181843694) (lf 7969714092754625363980) (lf 17181843694) (lf 17181843694))) (node (node (lf 1140957193) (lf 6641602569237720039448) (lf 1140957193) (lf 1140957193)) (node (lf 3288703019) (lf 1026915279752085548) (lf 3288703019) (lf 3288703019)) (node (lf 52232775721031) (lf 1130514566271811592) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249067257) (lf 7010483406417541988374) (lf 17249067257) (lf 17249067257))) (node (node (lf 84023517546408279848181766) (lf 1080947480969691160) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309015) (lf 8412724202890844700724) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034775) (lf 1130494776672829472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 882793492593016864) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 9372026939125384740892) (lf 15944730714125) (lf 15944730714125)) (node (lf 516129) (lf 1035930175722438714) (lf 516129) (lf 516129)) (node (lf 66527500755045) (lf 138004682096710) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375457) (lf 972881979022901310) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9739988966106397196292) (lf 1035944471588290644) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952419553286) (lf 125351439925288) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695823) (lf 1080990361923141722) (lf 1695823) (lf 1695823)) (node (lf 137455329886418) (lf 76972793921548) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 792721505079361672) (lf 8486313005409049673752) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 122060220809366) (lf 137998105100300) (lf 122060220809366) (lf 122060220809366)) (node (lf 3416479) (lf 8781442895090918227990) (lf 3416479) (lf 3416479))) (node (node (lf 2214797335) (lf 9371720694350722990108) (lf 2214797335) (lf 2214797335)) (node (lf 8120623145) (lf 9372062981116543303732) (lf 8120623145) (lf 8120623145)) (node (lf 1144037465621446862) (lf 137999715794980) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3506491) (lf 8191327234213792120864) (lf 3506491) (lf 3506491))) (node (node (lf 8117414157133615939724) (lf 954862082686615592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55531042086981) (lf 9150666026733141884986) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 5460866824533992112136) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 118754235842630) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548899) (lf 83565568262155) (lf 548899) (lf 548899)) (node (lf 88521223381137) (lf 1144014369366392872) (lf 88521223381137) (lf 88521223381137)) (node (lf 56630687883331) (lf 8855401042256591503444) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076833839) (lf 972852293282758664) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112711552868493) (lf 1080990361923141643) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670245) (lf 8486313016404165951532) (lf 3288670245) (lf 3288670245)) (node (lf 1728595) (lf 9371981942711529554020) (lf 1728595) (lf 1728595)) (node (lf 16712106200) (lf 792714903646765076) (lf 16712106200) (lf 16712106200))) (node (node (lf 86321931657363) (lf 8855355973274968883224) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 7822338320538517733428) (lf 1450033) (lf 1450033)) (node (lf 16711885015) (lf 1130488178931875862) (lf 16711885015) (lf 16711885015)) (node (lf 3293455) (lf 6493974574551758274586) (lf 3293455) (lf 3293455))) (node (node (lf 119307280490633) (lf 7896125283639350624284) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126004373065261226) (lf 1080963973643976758) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 7181492323) (lf 1130522265135022122) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 909820590197129258) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 9060565032) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 963886874261880872) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 1144030862041235540) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 8781316788803793485836) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385055) (lf 810731499300388888) (lf 385055) (lf 385055)) (node (lf 90068884532267570048622602) (lf 918828889097732140) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307530437) (lf 9372063014101892137072) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884563640414) (lf 81370840432660) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6641530511650192507012) (lf 1143997876692271128) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840803) (lf 9371900851529957670964) (lf 3959840803) (lf 3959840803)) (node (lf 1558297154224275482) (lf 1130494776270176282) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375389) (lf 972862187813601306) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897477251082) (lf 1026906484061798428) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705583) (lf 9372062982216054931510) (lf 69823216705583) (lf 69823216705583)) (node (lf 61029942616135) (lf 1130525565012131902) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277145) (lf 8781560002974881234992) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 1035927978913873974) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 125351037190184) (lf 125906229436549) (lf 125906229436549)) (node (lf 5167996997) (lf 1117010363385987158) (lf 5167996997) (lf 5167996997)) (node (lf 17181843632) (lf 792710504929165324) (lf 17181843632) (lf 17181843632))) (node (node (lf 2214731785) (lf 774702704831594520) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 1116987273641672748) (lf 97318390292645) (lf 97318390292645)) (node (lf 65427317907527) (lf 137997836943368) (lf 65427317907527) (lf 65427317907527)) (node (lf 17249018081) (lf 8191075027137100775446) (lf 17249018081) (lf 17249018081))) (node (node (lf 118209782161559) (lf 9372062965723380514840) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 8486529193584326639668) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 137999447277600) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 87966299504672) (lf 3244331) (lf 3244331))) (node (node (lf 1279038238836817932) (lf 954857684640038952) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 1144016568389943354) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 138002266128458) (lf 66527500754985) (lf 66527500754985)) (node (lf 3514795) (lf 1071961172301643838) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10268778629) (lf 117656804606038) (lf 10268778629) (lf 10268778629)) (node (lf 127005875364007) (lf 126450951569448) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 139646433312858) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 5903633724897170210836) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 9371756720948718764056) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 9372062976718496792620) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603545) (lf 1130525561656688652) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178761) (lf 7453367393773962166294) (lf 3178761) (lf 3178761))) (node (node (lf 5972893719) (lf 810733700873879580) (lf 5972893719) (lf 5972893719)) (node (lf 991285) (lf 8486340043499488362550) (lf 991285) (lf 991285)) (node (lf 53332689952801) (lf 1130500274633703462) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 8781650066171335786528) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 1026919677798285352) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 9150548943038434689100) (lf 14295802051) (lf 14295802051)) (node (lf 876645) (lf 5903633718300100444168) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 111057654382666) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 819738704125280280) (lf 1335429) (lf 1335429)) (node (lf 88521156264080) (lf 102261695397928) (lf 88521156264080) (lf 88521156264080)) (node (lf 12027736550504854511622) (lf 8486511196778003169364) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 110621361578709332567638062) (lf 6051198665889813790732) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 774704907479523460) (lf 6641530511643681980440) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7046766629) (lf 8412535047308448284716) (lf 7046766629) (lf 7046766629)) (node (lf 14430150867) (lf 9150666049822886068324) (lf 14430150867) (lf 14430150867)) (node (lf 2105595) (lf 7969849205141493235732) (lf 2105595) (lf 2105595))) (node (node (lf 117108525670547) (lf 8265096191712208519192) (lf 117108525670547) (lf 117108525670547)) (node (lf 7583703081) (lf 8486421107193269551156) (lf 7583703081) (lf 7583703081)) (node (lf 136904298930389) (lf 1130496975025029142) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227925) (lf 720660608143589402) (lf 3227925) (lf 3227925))) (node (node (lf 972865490711134356) (lf 8855355975473992138780) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12685107381) (lf 1026920777712959542) (lf 12685107381) (lf 12685107381)) (node (lf 15504007363) (lf 1130507971886301232) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 855780693203468336) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 1144008872412823596) (lf 4630618117) (lf 4630618117)) (node (lf 55528088969251) (lf 116555346772008) (lf 55528088969251) (lf 55528088969251)) (node (lf 99740291233317385788735498) (lf 1080981565830021206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 675616915288408076) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 963853888912687128) (lf 1187975) (lf 1187975)) (node (lf 837765199746654370) (lf 8412670155297269645356) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 119311307415701) (lf 1130488177992351752) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304358887615) (lf 5903651740395191353366) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7822230220957683957892) (lf 8855446045267516456984) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 963869283418030132) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305045) (lf 1130511268944838682) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 7231916398394055458848) (lf 3522845) (lf 3522845))) (node (node (lf 102265051635858) (lf 1035913683316555804) (lf 102265051635858) (lf 102265051635858)) (node (lf 140200551866543) (lf 9150503897146556252218) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 138001863278660) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473755) (lf 8191327243009885143088) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 102263641817146) (lf 319495) (lf 319495)) (node (lf 1026919682161262724) (lf 136347495645224) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713566560397) (lf 123152416637018) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 8781442889593360089100) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 9371720692151699734552) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 9150593961442522431532) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110882003) (lf 1130485979237498892) (lf 122610110882003) (lf 122610110882003)) (node (lf 3187075) (lf 765694407004733462) (lf 3187075) (lf 3187075))) (node (node (lf 963870386017198214) (lf 1026906483658653724) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12282282134) (lf 9371972909123995729972) (lf 12282282134) (lf 12282282134)) (node (lf 105785658223678075989245982) (lf 137999447556128) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309873) (lf 1071944679626948640) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 1026915279751708712) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 8855464078357723643962) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642281) (lf 16845176912) (lf 66528037642281) (lf 66528037642281)) (node (lf 3441003) (lf 972888576092618822) (lf 3441003) (lf 3441003)))) (node (node (node (lf 221195) (lf 1035945568885194763) (lf 221195) (lf 221195)) (node (lf 1035927981531652230) (lf 131948912394280) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 1026943867457142880) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 8191029990041315360788) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 8264961083723387158552) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 819754094268170292) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 1130488178797658132) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 972859988790263830) (lf 3293449) (lf 3293449))) (node (node (lf 1677893641) (lf 9150395794262824747036) (lf 1677893641) (lf 1677893641)) (node (lf 991273) (lf 7896125297933001785398) (lf 991273) (lf 991273)) (node (lf 12986944728738332016672) (lf 1130514568285077542) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3547567) (lf 792723701350400036) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 1116991671687872552) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 8486529206778466173004) (lf 125908377182403) (lf 125908377182403)) (node (lf 925773) (lf 6125039683181291503624) (lf 925773) (lf 925773)) (node (lf 3449251) (lf 122052770775120) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 963870381587218472) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 8855473095452583051340) (lf 14295801989) (lf 14295801989)) (node (lf 1957999) (lf 6125057697579801018376) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 139647037456474) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112241189) (lf 1144050653250650152) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845519) (lf 1117015860944126048) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 693635713455046676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 9150404799263056248856) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 9150404814656219037748) (lf 16040468655) (lf 16040468655)) (node (lf 123709622509781) (lf 1130507970007253012) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260685) (lf 82470352060438) (lf 3260685) (lf 3260685))) (node (node (lf 84122774184073) (lf 9371765730346996776988) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 9150539923744552026166) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976714764448) (lf 1130534359494672422) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211591) (lf 999890383050244134) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 1116976279532273688) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 963882476215304232) (lf 1335331) (lf 1335331)) (node (lf 1605768) (lf 1026937270387376212) (lf 1605768) (lf 1605768)) (node (lf 132507192058031) (lf 7231790286609372577804) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253969) (lf 8264843990133075312664) (lf 253969) (lf 253969)) (node (lf 7046766601) (lf 837764094731173932) (lf 7046766601) (lf 7046766601)) (node (lf 963886882651390098) (lf 1144040757645885542) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2105533) (lf 972858889278636052) (lf 2105533) (lf 2105533))) (node (node (lf 99516071190661) (lf 963853889181499416) (lf 99516071190661) (lf 99516071190661)) (node (lf 131953275027628) (lf 7896161325630509187124) (lf 131953275027628) (lf 131953275027628)) (node (lf 16711950553) (lf 137998776270870) (lf 16711950553) (lf 16711950553)) (node (lf 3293463) (lf 7453250302382673575962) (lf 3293463) (lf 3293463))) (node (node (lf 32437673631771) (lf 963856088204754972) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 9150620988537844842550) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 138000521297968) (lf 6778560549) (lf 6778560549)) (node (lf 3391829) (lf 972874282441424944) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 98965107064884) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 1008923970718318632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13826097355) (lf 8486529212276024311894) (lf 13826097355) (lf 13826097355)) (node (lf 62129856716849) (lf 6493974566855176880140) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695919) (lf 1080947480969150488) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 963864885371519020) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 1130500272620437512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153061709118423230) (lf 8781343815899115896854) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 84022336846697872777953286) (lf 8855464059666025971736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098981675319459988) (lf 98963160776756) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14832738461) (lf 1130525562596212762) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 792721502327144480) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 1116978477548781596) (lf 1286173) (lf 1286173)) (node (lf 139650796011694) (lf 9371909862027747311674) (lf 139650796011694) (lf 139650796011694)) (node (lf 15973802150) (lf 138003205521478) (lf 15973802150) (lf 15973802150)) (node (lf 3277151) (lf 104458973921342) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122313) (lf 1035940071326973963) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 1080987063388209192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120960038027404) (lf 1080989262411497562) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056419) (lf 8191264172823892541452) (lf 2056419) (lf 2056419))) (node (node (lf 10805715081) (lf 810731501850624024) (lf 10805715081) (lf 10805715081)) (node (lf 846771849111306380) (lf 9371972904725949218860) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 999917878962176150) (lf 1130496974353940492) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3285391) (lf 7969786155846221561878) (lf 3285391) (lf 3285391))) (node (node (lf 1677910037) (lf 774704904928591900) (lf 1677910037) (lf 1677910037)) (node (lf 450601) (lf 1116991671688314932) (lf 450601) (lf 450601)) (node (lf 123160269340878) (lf 1130507971080994852) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391803) (lf 999887084515360800) (lf 3391803) (lf 3391803))) (node (node (lf 6936696433977169445004) (lf 819754091852234792) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1017928978064244931) (lf 1080966172667363386) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7449960523) (lf 138003608305758) (lf 7449960523) (lf 7449960523)) (node (lf 3285391) (lf 6979977286) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3473791) (lf 548875) (lf 548875)) (node (lf 53328528744465) (lf 100062672109608) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907840311429) (lf 9150666036628746534988) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574823) (lf 792708308187611144) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95117487743109) (lf 1144037459715145824) (lf 95117487743109) (lf 95117487743109)) (node (lf 2751782921) (lf 810742496966901804) (lf 2751782921) (lf 2751782921)) (node (lf 12396716465226540220432) (lf 1035953265735155812) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140754200461528) (lf 7969714097152671875092) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 46732801187861) (lf 9150422813661565763608) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 837768493851426868) (lf 12819226791) (lf 12819226791)) (node (lf 15101272279) (lf 1130525562193559572) (lf 15101272279) (lf 15101272279)) (node (lf 3211535) (lf 8781623039076013375510) (lf 3211535) (lf 3211535))) (node (node (lf 119307280507017) (lf 8412553052910864777244) (lf 119307280507017) (lf 119307280507017)) (node (lf 1414162721943142426) (lf 9371909859828724056118) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214430691488) (lf 138000118366250) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3342663) (lf 8781442906086034505770) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 100064618266664) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 1080976068271767592) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 8855473099850629562452) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 7969660049559096819724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 385035) (lf 9150287705672744402968) (lf 385035) (lf 385035)) (node (lf 58827831861283) (lf 9371783753541599313964) (lf 58827831861283) (lf 58827831861283)) (node (lf 1531270608053633044) (lf 1117024657037197418) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153058959936684220) (lf 7969903248337021779988) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 117108525670533) (lf 9371909843336049639448) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959857203) (lf 954862084163272756) (lf 3959857203) (lf 3959857203)) (node (lf 9150593986187843240088) (lf 1130534358420930582) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3244315) (lf 7969849208440028119066) (lf 3244315) (lf 3244315))) (node (node (lf 50031738707987) (lf 1008892085552283676) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341883) (lf 1144014369366818870) (lf 8523341883) (lf 8523341883)) (node (lf 1099004218327990436) (lf 1130514569895690302) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359063) (lf 909823887121399856) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074117765) (lf 1144013269854748683) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 1080981565829988392) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 9150621006130030886998) (lf 44535388921925) (lf 44535388921925)) (node (lf 140753663541424) (lf 720652913172807692) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 2214731789) (lf 7527046284777389129752) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 1035922479141044268) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 137997836746760) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249067249) (lf 720658408449245206) (lf 17249067249) (lf 17249067249))) (node (node (lf 84023517546408279781031942) (lf 1116976278525526040) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691307031) (lf 1008905279691817012) (lf 3691307031) (lf 3691307031)) (node (lf 53332690034767) (lf 1130496975696117792) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326247) (lf 882793493264105504) (lf 3326247) (lf 3326247))) (node (node (lf 18143888187405) (lf 810742494416699432) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228259873) (lf 102261695660090) (lf 4228259873) (lf 4228259873)) (node (lf 57731273498665) (lf 138002265931850) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408225) (lf 104460584615998) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061023700435124228) (lf 1035944469373550603) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 1080989262411497512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 1144040757645852762) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 1071933684510752780) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 810731502924365848) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 1080958476085968940) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 1130514566540247052) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 855766397941694486) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 6715425576528734748700) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120623129) (lf 7527109351664846848054) (lf 8120623129) (lf 8120623129)) (node (lf 139652943757518) (lf 1130525563267301412) (lf 139652943757518) (lf 139652943757518)) (node (lf 3522875) (lf 972865487422292000) (lf 3522875) (lf 3522875))) (node (node (lf 8117414155484147122316) (lf 963869282075574312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042021381) (lf 9372026955618059157562) (lf 55531042021381) (lf 55531042021381)) (node (lf 58830516477995) (lf 5534689829625983565832) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424627) (lf 122052770775110) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810731499300257799) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938201) (lf 102260621656104) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027664488512300269574) (lf 9150548947436481200212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 69826438324303) (lf 5534689831825006821388) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112710479093893) (lf 1117019159478976523) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786647049) (lf 810742498040643628) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839167571) (lf 1080989262411546724) (lf 5839167571) (lf 5839167571)) (node (lf 140754200461528) (lf 7969786154746709934100) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 99516071190675) (lf 9150503878454858579992) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703017) (lf 918833286070501428) (lf 3288703017) (lf 3288703017)) (node (lf 14564384921) (lf 1130491477466808342) (lf 14564384921) (lf 14564384921)) (node (lf 3326223) (lf 7231844337501482516506) (lf 3326223) (lf 3326223))) (node (node (lf 119307817394313) (lf 8265060165114212745244) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004373065261210) (lf 1116992771199811638) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15504023779) (lf 1130525563669954602) (lf 15504023779) (lf 15504023779)) (node (lf 3260747) (lf 93465468338218) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630585349) (lf 136348502523944) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 1008922871206674472) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 9150666041026793046100) (lf 58829979607107) (lf 58829979607107)) (node (lf 1144046262788145326) (lf 6493929530858903093260) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 647199) (lf 819738698689347608) (lf 647199) (lf 647199)) (node (lf 90068884532267569981440010) (lf 8855355984270085161004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307530389) (lf 1130480481410842632) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884563640382) (lf 8191327227616722354196) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7822122132367603810436) (lf 8412724187497681911832) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 963869282344288308) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 1130496975293464602) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391773) (lf 84669375315994) (lf 3391773) (lf 3391773))) (node (node (lf 85232590957988797898440714) (lf 8855464061865049227292) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 69823216705567) (lf 918836584605384762) (lf 69823216705567) (lf 69823216705567)) (node (lf 61029942616103) (lf 138001460822078) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359067) (lf 999895880608383024) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 1035927976698888203) (lf 13221798021) (lf 13221798021)) (node (lf 810742502000967812) (lf 126450683035688) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 42336231399437) (lf 9150666042126304673878) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 792710505600253964) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 8412490000317058220056) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 8412724198492798189612) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 1130534357481406472) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952545) (lf 720658410730946582) (lf 17248952545) (lf 17248952545))) (node (node (lf 118209782145171) (lf 810733698323644444) (lf 118209782145171) (lf 118209782145171)) (node (lf 104465886920854) (lf 1026919678201331764) (lf 104465886920854) (lf 104465886920854)) (node (lf 69825364451359) (lf 1130514567882424352) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309867) (lf 972865486348402720) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305586188) (lf 963864884028997672) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 9150593969139103825978) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 1130534361910591562) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457383) (lf 107759119417412) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10268844169) (lf 1008923973335646294) (lf 10268844169) (lf 10268844169)) (node (lf 819750800901554310) (lf 1080990361923141672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 1117024657037197402) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 6493929535256949604372) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570224147) (lf 7822239225953552613400) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 6863008549512073887796) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769431) (lf 137998105378828) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 882787995705966614) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 8264952078723155656732) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120606761) (lf 837769593363054646) (lf 8120606761) (lf 8120606761)) (node (lf 53332287299617) (lf 1130507971215212582) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408193) (lf 1071944679627227168) (lf 3408193) (lf 3408193))) (node (node (lf 4228128799) (lf 1035926877187244072) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 1008918473160212556) (lf 15369543875) (lf 15369543875)) (node (lf 876621) (lf 7969669054559328321544) (lf 876621) (lf 876621)) (node (lf 3375481) (lf 972888577166475338) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 954846692946640920) (lf 1597573) (lf 1597573)) (node (lf 1008894837687255184) (lf 1080966172666970152) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 98531217821735768159698950) (lf 1008922871877861460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361578709332299202606) (lf 6124985642184786214924) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 918820095555379332) (lf 6862891440528599253016) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 57727112224777) (lf 819749697295401004) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916739) (lf 9372026978707803340900) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 855765300040679444) (lf 2056413) (lf 2056413))) (node (node (lf 117110136283283) (lf 8486457120597125791768) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494582086001678942224) (lf 918833287144243252) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622493337) (lf 1130500273559961622) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162391) (lf 7969714100451206758426) (lf 3162391) (lf 3162391))) (node (node (lf 972861642219094152) (lf 954848888949997596) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685107373) (lf 8855464076158700388406) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 138000521019440) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 882802288686039088) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 819754097288069172) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 1080980466318344232) (lf 55528357437477) (lf 55528357437477)) (node (lf 113813212455107) (lf 1117010363385856086) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584211049) (lf 675616916899020812) (lf 7584211049) (lf 7584211049))) (node (node (lf 1433745) (lf 1008889885857480728) (lf 1433745) (lf 1433745)) (node (lf 95669055742114) (lf 8855392013067104190508) (lf 95669055742114) (lf 95669055742114)) (node (lf 121510330671253) (lf 1130491476527284232) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304358756543) (lf 6493947550754970746902) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 7822230220957885309060) (lf 9150593950447406153752) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134153036538020) (lf 9150548929844295155764) (lf 134153036538020) (lf 134153036538020)) (node (lf 15101305037) (lf 137999044624410) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 792721500045443104) (lf 3244321) (lf 3244321))) (node (node (lf 10470252690) (lf 8855473069064303984668) (lf 10470252690) (lf 10470252690)) (node (lf 140200551833775) (lf 9371864826031473524794) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143526567) (lf 1130525565414785092) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 972874283515314224) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 1008908577555300359) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 139646433181736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793849485) (lf 1080987063388209242) (lf 121509793849485) (lf 121509793849485)) (node (lf 1666396739890462770) (lf 7969849200743446724620) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 6715425574329711493144) (lf 5436219409) (lf 5436219409)) (node (lf 103915460010125) (lf 9371954890327439704108) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311441748119) (lf 1130488178260787212) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 7231916392896497319958) (lf 3195139) (lf 3195139))) (node (node (lf 963870385950048390) (lf 1035913683047612444) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 104465886920854) (lf 1035926877456089140) (lf 104465886920854) (lf 104465886920854)) (node (lf 123710025162959) (lf 1130534359092019232) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326257) (lf 909815091028377632) (lf 3326257) (lf 3326257))) (node (node (lf 121506572230805) (lf 94565113888808) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161584323) (lf 9150611983537613340730) (lf 14161584323) (lf 14161584323)) (node (lf 13282196226605860044900) (lf 138004682096720) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457387) (lf 111057654333510) (lf 3457387) (lf 3457387)))) (node (node (node (lf 352267) (lf 1117010364392734806) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 136347495776296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 8855464099248444571744) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 675621314945531924) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 8412535036313332006936) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 8264961099116549947444) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332377) (lf 1130491477332590612) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 82470351978518) (lf 3326217) (lf 3326217))) (node (node (lf 2214797321) (lf 9371756723147742019612) (lf 2214797321) (lf 2214797321)) (node (lf 991257) (lf 918834385582129206) (lf 991257) (lf 991257)) (node (lf 123710025212121) (lf 137999850012710) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178821) (lf 8781442902787499622436) (lf 3178821) (lf 3178821))) (node (node (lf 6375596059) (lf 1144013269854748712) (lf 6375596059) (lf 6375596059)) (node (lf 14295867589) (lf 1026932872340865100) (lf 14295867589) (lf 14295867589)) (node (lf 925741) (lf 7010483398720960593928) (lf 925741) (lf 925741)) (node (lf 3506553) (lf 130849266532432) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 2214830105) (lf 100061598367784) (lf 2214830105) (lf 2214830105)) (node (lf 15369543813) (lf 9371981929517390020684) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929895) (lf 738665112659066888) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000833945388945089052676) (lf 1035951068658057312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670247) (lf 6862999537914772619308) (lf 3288670247) (lf 3288670247)) (node (lf 130856783569098) (lf 9150666047623862812768) (lf 130856783569098) (lf 130856783569098)) (node (lf 2039929) (lf 720657308937617428) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 9371765728147973521432) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 9371765743541136310324) (lf 11745452199) (lf 11745452199)) (node (lf 14564384981) (lf 137998641971220) (lf 14564384981) (lf 14564384981)) (node (lf 3293453) (lf 1071939182068891670) (lf 3293453) (lf 3293453))) (node (node (lf 119307280507029) (lf 7527109337371195686940) (lf 119307280507029) (lf 119307280507029)) (node (lf 1414164371814629418) (lf 963870381855916086) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9445746397716005191840) (lf 1130500274902138922) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227975) (lf 8191327237512327004198) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 1143997877296545816) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 1026932871938015272) (lf 2617548835) (lf 2617548835)) (node (lf 14497120392) (lf 8855464092651374805076) (lf 14497120392) (lf 14497120392)) (node (lf 140203907735759) (lf 666609715362562060) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 385041) (lf 8412417942723020161048) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 8412553061706957799468) (lf 1400875) (lf 1400875)) (node (lf 1531272257522516036) (lf 9150666050922397696102) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007261) (lf 999880487445512212) (lf 2007261) (lf 2007261))) (node (node (lf 117108257235077) (lf 8265105198911463276568) (lf 117108257235077) (lf 117108257235077)) (node (lf 1080961229026328720) (lf 954862083089530932) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272217) (lf 1130522263792844822) (lf 15101272217) (lf 15101272217)) (node (lf 3326231) (lf 765696606027989018) (lf 3326231) (lf 3326231))) (node (node (lf 50029725442067) (lf 1026906483659063324) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 9371981917422762115126) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 1130534360165761072) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424597) (lf 999895880608301104) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 1080962875676033076) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499043) (lf 1026938369496236072) (lf 99517413499043) (lf 99517413499043)) (node (lf 13691871426) (lf 1026938369899003990) (lf 13691871426) (lf 13691871426)) (node (lf 7584161873) (lf 720652910891106316) (lf 7584161873) (lf 7584161873))) (node (node (lf 113261375783046) (lf 1116976278524985368) (lf 113261375783046) (lf 113261375783046)) (node (lf 26941055131685) (lf 9150548925446248644652) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834291348) (lf 1130507969201946632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445881521099197104318) (lf 6125039690877872898070) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 84023517438318590189256710) (lf 9150611964845915668504) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 1116991671688183860) (lf 1499191) (lf 1499191)) (node (lf 1008927826794610844) (lf 137999044902938) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227943) (lf 8781442900588476366880) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 1144000075715657756) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019321196298414) (lf 1008908577555562554) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 130857387704486) (lf 138003608223814) (lf 130857387704486) (lf 130857387704486)) (node (lf 3318163) (lf 104460584534078) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 963886877550231636) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 1117015860944044072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 1117018059967332442) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056403) (lf 909804097522712588) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 8264952076524132401176) (lf 11879456905) (lf 11879456905)) (node (lf 846773498580074636) (lf 1035922479409578028) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 118761685926038) (lf 1130500272888872972) (lf 118761685926038) (lf 118761685926038)) (node (lf 3318163) (lf 8191147084731138834454) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 8855211860285916020764) (lf 48929945346069) (lf 48929945346069)) (node (lf 450585) (lf 1144013269855191092) (lf 450585) (lf 450585)) (node (lf 139653010940118) (lf 137999715713060) (lf 139653010940118) (lf 139653010940118)) (node (lf 3440955) (lf 87967910199328) (lf 3440955) (lf 3440955))) (node (node (lf 8117288054694580748428) (lf 837768490630152232) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1116994970223198266) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 1130534363252768862) (lf 7449960491) (lf 7449960491)) (node (lf 3309935) (lf 130849266335814) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 6509830169) (lf 1080963973643681832) (lf 6509830169) (lf 6509830169)) (node (lf 125908377182341) (lf 8265105231896812109908) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 999873890375745544) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293082253) (lf 1035953265466703883) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046766631) (lf 8264952087519248678956) (lf 7046766631) (lf 7046766631)) (node (lf 101553901350691461298487312) (lf 8855473108646722584676) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17181909236) (lf 720657311219318804) (lf 17181909236) (lf 17181909236))) (node (node (lf 83417800140907063963435012) (lf 9371783742546483036184) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 9150422829054728552500) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930391) (lf 137998642249748) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244303) (lf 999881587628425238) (lf 3244303) (lf 3244303))) (node (node (lf 88520954912905) (lf 837755299711893532) (lf 88520954912905) (lf 88520954912905)) (node (lf 105016045559979) (lf 1035927976699183158) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913040483) (lf 1130514568553513002) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 855777393057972266) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 123154362794024) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 1117004865827602472) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 1080980466318524500) (lf 50032947060803) (lf 50032947060803)) (node (lf 1144046262788341966) (lf 8191020978444014092300) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 253959) (lf 9371648634557661675544) (lf 253959) (lf 253959)) (node (lf 90067113590792198824411146) (lf 8412634126500250615852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531272257522401300) (lf 1144046255204073578) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2089087) (lf 909808495569223700) (lf 2089087) (lf 2089087))) (node (node (lf 117110136348821) (lf 1008889885857890328) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 8855392017465150701620) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 1130491477735243802) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 855768598575562778) (lf 3277083) (lf 3277083))) (node (node (lf 85231410240267290920763402) (lf 9371954881531346681884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8523341879) (lf 9150666024534118629430) (lf 8523341879) (lf 8523341879)) (node (lf 134155788124324) (lf 138001460625470) (lf 134155788124324) (lf 134155788124324)) (node (lf 3424599) (lf 7969903263730184568880) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 963870384875814966) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 1117010363385823272) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436448843) (lf 9371981935014948159574) (lf 5436448843) (lf 5436448843)) (node (lf 16175186096) (lf 738667311682322444) (lf 16175186096) (lf 16175186096))) (node (node (lf 3288473613) (lf 7822194189957278826520) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 94565114265644) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 1130522262853320712) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249067233) (lf 720658409120333846) (lf 17249067233) (lf 17249067233))) (node (node (lf 100615582834835) (lf 9150666008041444212760) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 9150593965840568942644) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 1130500274231050272) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 8191237162221244547104) (lf 3162411) (lf 3162411))) (node (node (lf 1279039888305635348) (lf 819749693805658152) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 401441) (lf 1080966172667232314) (lf 401441) (lf 401441)) (node (lf 66528037642343) (lf 1130522267282505802) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440993) (lf 1071961172301447230) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740061028098951421958) (lf 1117009264881107028) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 100617059360931) (lf 1117018059967332392) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465223) (lf 131948912394330) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 8191327223218675843084) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 8855247886883911794712) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 1116987273641803820) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348821) (lf 137998105182220) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 8191210135125922136086) (lf 3514795) (lf 3514795))) (node (node (lf 1677910025) (lf 7527082315773431414812) (lf 1677910025) (lf 1677910025)) (node (lf 434217) (lf 7896044233139708969014) (lf 434217) (lf 434217)) (node (lf 1843297) (lf 1130534359360454692) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 8781623044573571514400) (lf 3277119) (lf 3277119))) (node (node (lf 8117414157133615890572) (lf 98962086723624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940561512599404548) (lf 9372062984415078187066) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13355938164155175485482) (lf 5903624711100845686792) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473779) (lf 130849266532422) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1106053) (lf 810731504870522904) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 1026922976333217832) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106338197510) (lf 116555346821204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438291535) (lf 5682263784414951669772) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 1144040757645852683) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727649128485) (lf 9150395803058917769260) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107603027) (lf 1117018059967381604) (lf 6107603027) (lf 6107603027)) (node (lf 2089211) (lf 792714905257377812) (lf 2089211) (lf 2089211))) (node (node (lf 117108257235091) (lf 7896161310237346398232) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695672361) (lf 8265060178308352278580) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043033) (lf 1130493676490096662) (lf 136903762043033) (lf 136903762043033)) (node (lf 3178773) (lf 720660607472500762) (lf 3178773) (lf 3178773))) (node (node (lf 720660063086346376) (lf 8412634117704157593628) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126003273486385306) (lf 1144014369366687798) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15369789635) (lf 138000118644778) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 972870984980430890) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 94564040146951) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 1026937269984591912) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 1035945568885227606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762097385646) (lf 7231799293808627335180) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 647215) (lf 918817891967893528) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 9150503889449974857772) (lf 102816082665643) (lf 102816082665643)) (node (lf 117112149942421) (lf 1130484879457419272) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563509310) (lf 972858890352525332) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7822230220957885309074) (lf 8486511163792654336024) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557072917) (lf 8265105214304626065460) (lf 3557072917) (lf 3557072917)) (node (lf 1558295504352788506) (lf 1130500273828397082) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 8191327230915257237530) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897410068490) (lf 9150611967044938924060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 8486421110491804434490) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731273252903) (lf 1130534361105285182) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391835) (lf 96764003221552) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 1116992772206690358) (lf 73735) (lf 73735)) (node (lf 1026919682631049378) (lf 7114276904) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436448837) (lf 9372026971011221946454) (lf 5436448837) (lf 5436448837)) (node (lf 974899) (lf 7969786150348663422988) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 8855211858086892765208) (lf 5435957257) (lf 5435957257)) (node (lf 103915460059301) (lf 1008900881645305900) (lf 103915460059301) (lf 103915460059301)) (node (lf 103367511432038939215151174) (lf 1103463281961631756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1157564758855909600) (lf 8781370837496880168982) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 819738705199775878) (lf 819740897712603164) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12752183462) (lf 8855464075059188760628) (lf 12752183462) (lf 12752183462)) (node (lf 105784551419033653416149022) (lf 137999447359520) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 999887084515278880) (lf 3178801) (lf 3178801))) (node (node (lf 88521223397525) (lf 94564040146984) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 9371954898024021098554) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227497) (lf 138003205521488) (lf 62129454227497) (lf 62129454227497)) (node (lf 3228009) (lf 8781560013969997512772) (lf 3228009) (lf 3228009)))) (node (node (node (lf 684626317392527492) (lf 1008923970718318603) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 1117019159478976552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 1144046255204073562) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 675621313334919188) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 7896026202248525037592) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 7527091336166825705524) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348761) (lf 1130534357749841932) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 882787997316579350) (lf 3227913) (lf 3227913))) (node (node (lf 2214797333) (lf 8412526031313100505116) (lf 2214797333) (lf 2214797333)) (node (lf 8120606745) (lf 9150422830154240180278) (lf 8120606745) (lf 8120606745)) (node (lf 1585320401457315920) (lf 1130511269750145062) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506497) (lf 747687705076613156) (lf 3506497) (lf 3506497))) (node (node (lf 6375612447) (lf 98963160465448) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 1144026463994593356) (lf 117111747289283) (lf 117111747289283)) (node (lf 876589) (lf 8191029983444245594120) (lf 876589) (lf 876589)) (node (lf 3408249) (lf 999917870841004112) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204359) (lf 963853892201398296) (lf 1204359) (lf 1204359)) (node (lf 123156108116120) (lf 1116994970222805032) (lf 123156108116120) (lf 123156108116120)) (node (lf 14564237449) (lf 8855446078252865290324) (lf 14564237449) (lf 14564237449)) (node (lf 110621361574202983892762670) (lf 6272559594774731063308) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 918828891648401540) (lf 7526974227183351070744) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288670217) (lf 9150404810258172526636) (lf 3288670217) (lf 3288670217)) (node (lf 14295916691) (lf 9372063007504822370404) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 7969876226739257507860) (lf 2056381) (lf 2056381))) (node (node (lf 86321931657349) (lf 954846691000483864) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030849709) (lf 8855355988668131672116) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885013) (lf 1130507970141470742) (lf 16711885013) (lf 16711885013)) (node (lf 3211543) (lf 8191075029336124031002) (lf 3211543) (lf 3211543))) (node (node (lf 972865490711134344) (lf 8412670146501176623132) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107357) (lf 9150611981338590085174) (lf 12685107357) (lf 12685107357)) (node (lf 1035953273856082082) (lf 1130514568956166192) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293521) (lf 882802289357127728) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630683653) (lf 963869285364187188) (lf 4630683653) (lf 4630683653)) (node (lf 55528894308389) (lf 1117009263874179112) (lf 55528894308389) (lf 55528894308389)) (node (lf 113263389532354) (lf 1144031961552732246) (lf 113263389532354) (lf 113263389532354)) (node (lf 7584211025) (lf 693631313126834188) (lf 7584211025) (lf 7584211025))) (node (node (lf 1695889) (lf 1026904284635398168) (lf 1695889) (lf 1695889)) (node (lf 102266259734699) (lf 9150539918246993887276) (lf 102266259734699) (lf 102266259734699)) (node (lf 9003002018649834406084) (lf 1130493675550572552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773386943) (lf 693636811356061718) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1237015) (lf 9371954879332323426328) (lf 1237015) (lf 1237015)) (node (lf 134153036538004) (lf 9371909858729212428340) (lf 134153036538004) (lf 134153036538004)) (node (lf 15101304989) (lf 1130514567479771162) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 7453277327278972731424) (lf 3178789) (lf 3178789))) (node (node (lf 12483526811) (lf 9150620974244193681436) (lf 12483526811) (lf 12483526811)) (node (lf 105015844192430) (lf 8412670162993851039802) (lf 105015844192430) (lf 105015844192430)) (node (lf 15973802210) (lf 1130534361507938372) (lf 15973802210) (lf 15973802210)) (node (lf 3539291) (lf 999895881279586352) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122439) (lf 1035930175722176523) (lf 1122439) (lf 1122439)) (node (lf 1026919682631049348) (lf 1026943867054456872) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 121509793800333) (lf 1117015860944044122) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056437) (lf 909804095509413900) (lf 2056437) (lf 2056437))) (node (node (lf 9731940489) (lf 6862999526919656341528) (lf 9731940489) (lf 9731940489)) (node (lf 846773498580123812) (lf 1026915280154820652) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122610110881943) (lf 1130491476795719692) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 792716002487304214) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 1080949679992406044) (lf 1253401) (lf 1253401)) (node (lf 450613) (lf 8855473082258443518004) (lf 450613) (lf 450613)) (node (lf 140202833862871) (lf 1130494776941264932) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375413) (lf 909815092638990368) (lf 3375413) (lf 3375413))) (node (node (lf 88521223348365) (lf 1080958476085461032) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 1035930175990972474) (lf 15235326147) (lf 15235326147)) (node (lf 13282160193960349040680) (lf 1130525566756962392) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506539) (lf 1071967769371164742) (lf 3506539) (lf 3506539)))) (node (node (node (lf 614411) (lf 1144031962157006934) (lf 614411) (lf 614411)) (node (lf 26940786663461) (lf 139646433312808) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 693635711173345300) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 8486322012608304431128) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 8412535051706494795828) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865689) (lf 1130494775867523092) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 909809593470238742) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233353) (lf 6863008536317934354460) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120508441) (lf 8486421108292781178934) (lf 8120508441) (lf 8120508441)) (node (lf 141302345490649) (lf 1130522264866586662) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195205) (lf 972867686445547556) (lf 3195205) (lf 3195205))) (node (node (lf 4228112407) (lf 837769590141796392) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 8855464088253328293964) (lf 15369609413) (lf 15369609413)) (node (lf 827469) (lf 720650711867850760) (lf 827469) (lf 827469)) (node (lf 3187075) (lf 999917871512141912) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p38845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c1e083c3068e0ba4186814d1b0a1c9411590c184ca42f6373874aa177154c2a485a90926199c27585f31589378e0e1802708922a1e06283c28e370f0c36cc30d06b50d0e3a580b90dce1c4a12fc3cf1b4d08ee34c90b882231a6418482be815f42f485d8d5d015e35240fc8d2d00c216a4249823b0222060c0ab83531b0a0a041468d6f19aa014437841118d3e197c088833f04af095c00d825e82231a7c34c865f022108ee0fc8d2d0d3e1a6432f8019004a03dc12c81119ade0d0c11f8a8d03562a1a057d0bb1aba02bc05580a50b52124c34c81bf0386075c0e281d90032009407680fd1a2233dc6968037010a1bfc38186db0dc61b6438d90bd04b235bc11f823b021e044400a816702c60fa46f18cd5083e36fa85ec6990d2e42f41e150bb8d3207c40f990baa17f08ac13250bd816602bc05586990d2e03141868309217a36146cc8de7045615b42b484c907820d1c13287450e921b7c37287510e460abc85f8d49038603b407e80f91a5a34440f981491aba059c2c08de2a17f1a6c32f81f9035634b426f81530d22234c1be8ad2a17b1a6410081fd217734b46a490b981fa070a85bc0b90eae42d63ff870aa16707140e381c91a2233dc4ecc04b0135275e23d8dca93ab1a5c33389e313ae22c42a9854f13aa276428884e4a16302f41e350af80c60c34856c22d04e916a62d4869b0cbe1a3a854c063061a08b413b5015817a0f0a573c6650cbe011c02485ac95cb19d435a8ab1a02a1a2a2d4c69b0cca197c2d490a91562192c5724ab19bd2197c33285a90b9e16fc5584ae595da2b441ff83f515ca2ad2558cae7159a0ffc1fa8ae5156142a6332865f215216a2855c6b91a9142a61ff83f515de2b4c55b8ae5888e10c46ea46ed8d3a199c32f86ec8de3039403b46ed880612fa35cc6990385124e24986b915c61bb46f186891bd11bb64ed837f0a4e235235cc49315961a5c57283a72152379c35c880510161bc437687a30f5e42ac276850f0a52146c2c08ac311aa2aec6ae867d093213640b084a8a1571a6c32f8690a1532b2c34b8ae50d36197c2a98ac3214f143c348449395961a5c5728ad50a9e124c6f350a58d321a5c1e050a38d32428634b909f86220f0a84ec6cd0c421b0a84dc67107fa150425f5099846a19aa84bc66d0a3e1a32377c6ef0ff9124e2499089a1122b8a84ac3890cb614ca848c15306b502460488468a1130dec4ed50878352073a842c6750d6d1bae1d1812109b719cc19f4493892641f45618ad50a92147c55d84db041e421226dc49509da15e43e686eb0f4a12a426d90858a562352249d07d0cda124c84286bd0d2142161e180c50ad541f6289869289b719b408281090216258c83e8a9089270e9c56a8549210e2a6c1dc8ae52112124c37888050d6e1ae432a867515c6424455d909509da145c46a820f09b642142bc5095a10e2a6c1dc8ae5074e152424986f1100a1adc33a8ae30d724234570860915bd4236336908ca12319b42848adf0c122b84846c6d10d19136e33684a9020a0424085896315220e7c19f449395aa421c54d90890a921e8c3e5908d0af20814107909111aa2aec0a9849309b6424a249c1050952124c849c51509cd423656a84ed211a2aec27d8ae30d2719b434950918416083c4b1908311a94236844849b0ce213b48438a9b15aa139c0a988d50a021a4c571508ba08600aa844d08715360ee42b3508795aa15241a3836915c642344b1820b21222b0c84483c50d7a0d7c548908b073619b48438691210204142768abb0f9f15e424a87cf0f4e12a2848cad5211a258c105836915c61524845909106be2a42848c39b0cda0d1c1d38517210e1a4408286cb15ca0f1433f8309100a413c37881a30e66073a846c36915c60d7c1b38a91211a2352847c04d04b119fe33f86b6a11b0e7c0909086a1170d9c46a5089818a0eec2b550878cda0cfa842c7a510061f32841c6710936142c2a18123098142063388129067d41fe24b84a8a0fb0e8c19f47ed8fda197283dc7370f4f1fec3d347b58f6a201c39950798cda1a3a83bc7bd0fa61daa83ac7a320e7201c3da50718f6a201c3fa506f81d20c8a836c53f03d541ae299865d0f721fec3f650698f461eb640387ac872b1a641ca47618ff61d82833c025004e167a832c68509ee050c26c506386120aea830c3070579417e33785a8a0bb1b2c347505b845e413a82cc395209e08bc82bc30905790b5e11782d70575415602f80e700ed414e0c180f702651a563698694a0a30c743a187ff0ead0e5e34c839d072d413e34c8396a09b02fc10e504b8f1241263f28722a08f0e6c19e5045818600aa821c2310cd541062408448a07f03940c4821aa07b192c3298305207712140634eb581f61292753c53d08c939ee75a8e7b099e3a9a81cc46d091d0f7e1ee83df0cd540de0c1903581ee04d2819c53d08d140c605d8220a05f149434a502d8cda1a42815c6970d322fa2814c4150916409e3c190258ffe1e62811c115048e00aa810cccb0a5e334280fc253049600aa26dc4e109b6066a80ec5450d59406e11982baa03314f435650178cc604ac19f50158fea404e4038804a02304040de500f8cd2170c2df830f04e9307e8078c1f09e23102807c4f509f6304a806c49d093e00aa805c24f13f14026119830704f9401e2a584990a6140161b4837b141d) (ReplayFast.packedGroup 6 0x185e878805b0e221d2405c861704d91e5605c87950ea1456e8b6915b19c945f606f8076a2f711f48bcc4731b85432611590c8a2ef0c2434c82c3044a43228bac22b0b7209b28a4c05b217e452413551738fe61d1a8b8cd1b1a02330c8b7c163028945b616782c91ac145ae3f986f6a2af016c1449156a2d317ac6bd516788fa35e28b2c059017243e40a651638d2e132426a856d1b01458606e80b88ec7201c3b1515f869a2e8267ac69b0cca19342e08319194216d467a90d91a8d45760f981f91a5d456e1638ce0a2b31a5c5d68ba90c1a2e828abc03100d145566bd91538b7237028a8c8010e0142de85b831ca29f0d1c85f514d9a6616d46a3514b9af216cc6c151498b7236328a3c60d0c0e31ca8a2c04d0135450e1588745228320043a850f7a1ee1d1a89fc05b223144f63048c6ca27735ec665911901aa414289cc70b0ffe1bfa89bc04f013d44d6021809aa2671a6434b8be30c122f7a4dec69918d62f840d489bca2631a7c34e8043008a07b236dc02f21d201b413386f300261b6c3c18416a25f1824574512d88f211f46e046e7a25a44643a590e90dce332c3c59116a25b1a646998d7b0bd60f645ef8c69082e06ac374c78d01721ba438a50e98e861d2c36d86e70de61e2c87446e38dc644ae38780b8a1c7438c178869921ca34d46c68d91198611f43228c6b17c206ac894c0b90e161c3c36d86e30de61e1c874d0e900d9449e05c9125882e1c3c891c7f30f0d448616c82bea23f365c3448d92a23b016c02e8d78a23701f41788699223611cc3228ca118d62f84154831d0eae1b6c3858743017244640d58d32a2371a5c6be8dc3223211f43a586e70f16105c20d83d909923734240856ca23308ac133511787b2105a88ac3d909aa1072889c5b9082d444601282c2a21f016c34c8265217e08946c3910d86120b0a885d0d91a9d442623e8d9ca20f05bc86b510580ee0114680510380b2035414f816f01721c2c38786db0dc61bcc390910180d2000c0a250ffa1f202e2879d0f3017143f63f98720a1f71a6c32650f98e4243de3f9870ea1eb0f3c69750f38e2243c682481448eb71b9c3ad50ef853e32ea876d0eb1a8a080468950eb83f207f469450e9800e105a873c5eb1a45439603d807d1a69438e06e80d519992a4e3078a92a1c3077c4ec50df8ffe1c7286ec0590066034c0b490d780d242d605c872fa16a1bca12fc7e50e5d02be12f80af0d3e1a6434b90c105be435618483c2a1a3138c0ac50c985da016c34c869701721c3c37183c10e8e0d1c13242ad855a1d0a855c6990d2e25aa12fd0c9015e0b6c6d390d119aa0a7c86b815f2192097c6ae90d91a9242941a390d119aa015c05782db1b4e0b646cc82eb21aa1b6c38e8743217e36141a98d2d2156436e0fc8144a1ab435c85290c9015e0b6c6d390d119aa035412f8d5d0d321a5c37990d50e35435e8528347219202bc16d8da721a2335402b825f1aba0b646cc82eb15ba1a6434b83c3061a361414490bf0e861b6c86b50d983b2236a86bc29f01aa015c379821b03be3444018817b00d1435602b815f030601a40188d10a1a31a6434b83c12192013412f8d5d21a2017c56e835b21a7062403b50d180be1994186822d0b7e09da12fd0c9015e0b6c12f50cf8ffe1d0a866c05f00ed432e400872aa19302bc863d0c1218b1a7c34c82e305ce0c240da4add8d321a5c80a41b5845e0b0a057c1111b3202bc56e90c11b4e0b2467b80e10222366456e90c11b4e02bc1648cf7058e35bc026809b03b235240e281b4950f375441dc46d1bb906d641d80af0222366456e90c11b4e0b2467b82c71ade013404d809f08960bac03e81b5205237542978de71bba2a1c2648dcb08da0f6402e84150f061b6c3cc848d0c9237a2543c6990d2e2a1c2b6502988961a5c22d8dcb1b7e377402e846f07aa1b946f384810ad215b42b784c92051430e3ff87828dcb11bc02e81fd01721c2c38786db0dc61e643c3848b0a9610520dacda7059233dc0ef8d1101e20bac03e81b51baa116c6e58ddd00ba11bc3728de703fa06c405c872b0f2b200438646e58d2e12042b48581084106d66d382c919ee077c68880f1089601f434d8ddd0ca211b486187950dca1cbc0da82a9063231ba861c07d086e0f646e550c18d321a5c85dc303078520ee34c869707860c0c41d8da6a14f43043894add9aba0f3c56083031b4d2b0634c8aad8d2e0f0a4b5c30d0785236e34c81be91a71b6c3798068906f1c8c3f287488dbf051403484938e3a0ab63ff86f2815f1a6434b83c3015e0c341818d85050e369a057c0af0222366403e869b0d321a5c32f8493106e2b3c55282ad05560f041e18347017a031418683031b0a369c13287470dc61c3c36f83cf1aba236c560815311a6088c1be90a715a5236e34b8837099215b46f389d7017220ee06e8ddc8927124c34d86990d2e197c1e083c3017a03141818da70dbe0f3c6ae883b1592054c46d822306fa429c579483b8d2e1a64556823b1a9206a44b5883b099215b46f3854b0a5e2b746ea82150892009c0ac46df8d321a5c1e1830d06b60f022d4c0db1bb9124e85d85a909261a6434b83c107860d1c1a982e9061236146cc805b0456099403e87450dbe1d442f982b0a17702bc34c86971a5a42ec6f383c3018a0c242b68d990992430c855c0ed01e642aa861c0590d32)) (q (ReplayFast.packedGroup 6 0x353291bc52f172d48d605c92338e161ffc379806c86870d0c13347eb90061fac32e4707810a1c1c3a5523184560e1416282ae972f1a5c34c8b9707520ebc5e9522f80ae0a0c0198068a16b42d4037522d899215bc2b3522b8b6218e2914cd9923e635ba8e8d1d11a6d489e02b806a90ef1a7434d866700fa35346c684d509d616246c8857310ed489617a82eb1b35488e1e58d58a44300bc0188ce3234a33fa90fc057006a01aa90ec2fd1b31486e1a58daca4330d2c6c452178796345290ac5b104ed44062b984908dbf015c4eb87c70e96099400780050dbd275e02b86fb0e4a440223fc47f13ad43de87b826a972f1a5c34c8b97075a2dc2909c2c50645484623b80b8a41f366c1a78d1ca41b1a5c34c8d6386060f1a3aac7c70ea906d634c8d63036a361a905c3050c71481e9038d48a3e708bc8f9520980c2137c0ac5207870a36623c0c7f30f0148163b9878ca4071a6416a82bea27344e405c5201845e09528ffc70d017147f605c8491204a1c2a8fdc3050c951c6638c810ea3f3236c8ae51f79b0e0e146cd51f581c60c8a8f9c69905a60b028f8c22d04a947be33285c2a3db015c065808500d645ac38151eb81e605128f4c385055d479e0318baca3cb01f415751e38c46478634d864aa3bf1a7c34e869906020c8c07181bf23bb1ae407c81eea36b0c04191518d85ce0b9487ac2ff058543be34c91ca8ecb200c3b24833a1fa1cf2403c69f0d3206fc34e86b901f207bc040823b100e33e40ba8d14867f0cfc11d8a630d2e1a64378c71b06b10cfe41991dd1a6e43bc3788d2f21ea477469b833f19f61a7c34e869b00be011403b917d017a07ac8c68d411a921944322894b040e270a378d0f5067e33ec8da8cbb00be011437850f5a3ba34dc19f8cfb106643d40c790eea1eb477487a8d36a3bb0cfc67d8a6323ba017c02280e700ee06148608358a3bb46d465d51db8f0e105a8ecc7a123af1dcc38451d58d3242ea8dad1b51a8d1c1e3e38706a3a700bc0198cdd23a334c48e6c0e305b60c8a8dac2a510650cfe419836f067d451607182db22890cfe082869f0cbe0cfc8da8833239a0dec5b251cf8a4e14542b351cd968a1a5c5b3865f0d361a4428b85291676159c2a98d44a36b041434f865f239a0cfc8da51cd86de20ca8e5c233060e0b0a48fc91f020e042c4d0491f923e043445551b59066197c34d88ed06fe46d28e4cd290d6234b28e3c30104e9470e33384eb0316138a8a1c0b90e5f1cbc03550ad8032010c0f781c099eb0f6420a4a63a056298a377c6ef0f512eb618090ac971320243dbc8030f6d298e41986990d2e0f0432f869b06f60d941bc8bab175a2e4448086910a2e14a45c485670aa636ca419c69f0cbe1a6441981c301f2298c506835f067e27da531ca63027e0d6434c8697238e298a419c69714fe1a6450d83ad106634e486083c1078634dc1a382e906120c341888d351a6602bc8a182c919e91fe63fd87f8a14b1c4c05c4a6394c627dc34f865f067e0414419869914361a5c53f83ad19fa43048e583c1078646140c18353068e02f417483091a6e34cc10d8d352286077c1648cdc99fb34e411d8d1e94c70cd4419869914361a5c53f8a631a2643640e18025003203e467c83371a2e09541d690c71a3d298e53183711185298e11d88330d3a197c34d86670316060c3488d43098229f451d836309e228340a98a4a90671a6450d869714fe0eb434c8a1b0d3e1a7432f90a51a5e08ec8c286b9037e345467e801903de20cc531833f101227dc401832d0eca0e22419c833118645f40b18cbca14b470c8e688c323921a6450d869f0cbe298c852880910061d943db91cf020a0cfc8e289f6a39f295c34b8a7f2396054c52584990aa614ca8e6d1c9238620cc0af817702fa472c11d8cfb1976011456e8076a397344c8c28cf88f631ec43e9880e8f4b200c3d251c9a3861a6434b83c1238f04fc38d4a6394ae1a5c53f869d0d36471c53e90850a92153c2a98a63149614442c351c78d2e29fc32f869b0d22145c2948a4b2372298a8e1d1c31aa147161968388a38734e411d869914361a5c53f91c323460d6450651c38d2e29fc68f8a570cbe1a6c3b6877b102205ac1ac88c3141a19fc1b4855314fa292c28b8690a38335441e78d9aa0571a648e191c12055450e02d8d3521ca08ac8a190bea3870ea434b83ad175947061d78b74a37f0dcc5f351bda35634e28ddd0c11a6d46e633e85510d6d46de6d684791b6d46ce34c91b2a36b1a3c5b251b3858246c601286b8a35f03e40e151ad806a01b28d5c3c91a6d46a61a48d32a34b1a648d251a78d3200bc0188ce91a0a469607c81db0381468e19783b10711467e07090e0900f05a40b18cfd21b23362402c807100a421238cc71910021bd24f1c3130d2e428c057919f13c6277430490fb13bd468669a85eb1a7d467e85582870542360a869c0e521a540868108cbaa33b0a1c6c04555835615546a2519b8d2e1a6c242917ea3330a846f251978d320f0a8cac6650d2e464e2e18638a32312142b4518f87b200528c6c0452301462e23d8d78a3130a546af518781be44d28c2c0f90d71460e8c1918519b2071c66e5185839a072467d518399fa34bc0e58cdea303017c34b869b00ee02fc8bfc6530c6945b66aa81f31a4545768ae8d1303e23452878cd4d03e207cc69a823b1a35) (q (ReplayFast.packedGroup 6 0x36cc14481fb24694a9e23780d70d2e18d431c863b0b62123481392baa49716dc6f242cb81aa11d492541ad8142374403d80570d2e376406b846d035a03141748305061e0c441858da31b0236cc6ca8289045607ec1a185b10c5e18ec16590b6835b02846ec86970d3206b495c8d95256207ec95352b18d2e18e42d880a11ba24af46d992b1222e371a95fc2910685445e2368057222d4af634b86390b6211b406b807b00ae0bd405c870d0e1e20043f9872b0ea21e1c9298dc72577015c20b52b98d2e18d434d8699057e0b0c01080c70642194a0d6c0a11ba2376434b8699035a4a9a958cdd108da035c03d80570f0e1fcc38780b905d643046d141ad8142371c1ec80bf08da035c0d6807b00ae1a5c0fd92331b2a0bd405c870b0e1a1c3c3ff88010fe61e643a88787082e16c4318863b091a112c218844d08a20acc6de8cf3226f0b1489b523380ae1a6487782c31b0208bc17c92331ad9476e02b847b0dc6476a950c0d50196339a8edc05723b5463e06a847b0b6e492a050c0a106220ba4062852f231e36ac6d68daf088a112422583d32529463e050830f060a0ba4062852f03fa06b403d80570d2e463c95084450892112c1e983db256216c4317863b257235f46d08dc31b760a2406a847b006a48d295cc1fd00f6015c06b8471256f02e438587ff256b1e6424652b183fa01ec9588d7d1b42370c14480d508f644a2958c1fd00f6015c06b8471252a35e46ce822b25470a241a152a180ae1a5c6e68d9f1af6035c238822b051202e41a1870b0e1a16c43ff88010c5e1d5c3a8863b063a429e2fb82b481431a7434b869b214e18d4050844525421122050c69701424a8a853c0a1256214bc0fe807b0d2e1a6423584831b8236b48538dcd078e49fc06b834701e613548b282eb2182367a958c52f0d2e1a64949929f255b0f0c6c452938d2e4a4a050c69d0d2e1a6c0508483088a112431a92a180460f6c95080c68143463c17a92ad0a5e07f40d6807b00ae1a5c93f8dcd01e6035c23880b90e161c3438787ff10021fcc3cc872b0ea21e1c0d792b11b9a11c406b80c3017e370490a80a1055d463e29781fd00f61b948c7848300461122959c3cd1aa94ab603081ad0d3a1a5c34d918f05ea4ab424184450892031c31a83db25434a8423452ad8a5e07f403d80570d2e373406b847101721c2c38787ff0fe61e643c392ad256318d431c863b0b623704957c47101ae015c248854b08354ab603d852f1b9a035c0fe805708e202e438787f30f0e1c3440087510e561c2c3ff87990de6018405f8dc1242a0abc05081af01da004400192ab882a01ac954c4c902be056290ac057044a004c1158417242a35ea050c1c50d3a0b14954809b0142013c23052a99b9a11c434e86970d3211946768083177a153c2455291838a02fc0e381c91a122764676518f8a5e07f403d86e5253e4a446c646e59b9a11c494741ad835606b437292a90622463c6d952a98d2e1a648c792a7878636ca952c023018d4a8e29792938d32496e1e18dac8dcb496c03d929309061114224844b07a64a8c17483111b5e1b946d552a3a526120c222869d08920f6c234802325454a4e92d852f0d2e1a6484f8daca4b714bc34c83852526008401180c101860b0c92d518f80f61a641c28d9521de0c2c94f82c31b023744112822f05f235b40198dd900ae035c23680b90e1a200436e918f1b8d429e6e68471214d4a8e34b869b0c6a031c950c0e30ca5429e02b86970d3236b46e6831101ae0f1c1a383531af60bcc115828d214e02e2949c52f070a4a4c6c68dc1253f1a6494ec30b25370b0c014929989061122949c38503564a46948847b0a5e01ec34e928f09061114224844b00520f4c1ed84692526038494a80c706163642947c0570d32363c6e690ef0616035c947529188f614bc03d869d0d324a4424184450892112c01483d307b611a494992951b224a5e18582c2a52b01ec372c0d70dc94a4e34c82e905de031c16180e31b0d4a4602b86991aaa363c06990ef06164a3e1618d7b045e0be4946cd69246702e4141803324654a2e6f384d51a594a2633384eb0d2e362468d8d951b3213543588c3ea49b1a5c34c924ca50f0e140db528580ae001c03552838e2a02e2940c38524ab17ac9299254a4ff34a42978d22a4fb49f417a8daaa4fb43bc6c6527b8fe61b82930d21d24c149e66e384711b8549866c482f71b6d472693084488ab7439434b86990ab62f4c0db80f32391156e90383851a36365435884d50ab549ae9358464a4ef112c22252759a9a071c680527382c601aa938c44b091549be0b18146a4db015c0b48146a4d70f6c224526980ae02e438787f30f0e1c34400875107aa105c2d88277044a484e90982aea4cf006c13b5265867e46846a452638bd610ea90ec2f52439498638787f30f0e0f4c0148057242a105a92fc44907b6109292ec79d0f421fcc3b987870e2a105c05c83d307b20bd492dc4491b1d49668728d351a820bd492bc57323f9495615986030871494e17a83850022004c0db8435056949461e58d4ea49f03cc1a58144a49b13543588bc4a4970a8c894c0572251492626a847b0dd2106a923c4d522c92a1e8968a86a48b1c2c05c524380ae01ba920d22505de362291fd0e51a6a08ac1a1523d870a2f1a91dd23b05f60bf46ba523b9b0a0be46db5239879a) (ReplayFast.packedGroup 6 0x1c2c3ff87990e1e1fcc3c3863f22271244246854b089610541e98446937b0f0c6d7476f83fa01ec1c2876f06024b443b7830105ea11fc02b80b917c61c2c38786b10ffe1fcc3cc878722251dbe3b780d71bba1ac44de80d71b86452e2d98dda8edf0bd423f805701721c2c38787ff0fe61e643c3876f17c61ac4889d11307923682889c6970d322fa423f80570d3619445f686070c8a36746bbd2bb08360f4c2a59271088d2f8e1e48da68edf1a5c34d86990ede1ac45f489bd0c0e192c5f649bd8cca1a5c34c928c8edf11fc02b80b90e221f943b7870f0fe61e1c38587ff0f32018c6e58ddd13760edc1a389bd0b6209ea4dec05701721c3c3f987870e161ffc3cc92bb255e0f4c31d844910c702fc194461f8dc62f5c050861f10c626f406a80d71b5e0c0c6d049bd81422f5c371861f10c636dc062844907b60f4c174847f03fa01ec02b80b90e161c3c3ff87f30de61e1c5f18303137a476c2dc8d731aee00d414f806c97c702846db80571b56444c6ba4863818a11241e982e90cca171c23f81fd00f6015c34b8699070a218c05c80d71b8637743588be30b7235f2431c2e90cca171c0fe86970d321c443f2876f10c61ac41db8be31442098c8a548638e221f943b7870f0fe61e1c23f80571b0a372c96185530829187e431861f178b035406b8daf218236824decdab1af24ac46ce461f814211fc03d81fd0dc6218c6db82f700ae02e438787f30e8e1e1c38587ff0f322f5c5e289bd00f607f417b80570172187c96449bd8d2e1a644dd89bc978b2f146e1461f8c3e2702964c6970d324a561e18d748c3f1c4c3e387e705ee16e430f5149868e0f1a5e2c2f700ae1a5c34c8d7d1b5e08ac2dc83c7068e09b24e0c6970d3226f61e18daa90c702845eb86650b8e1b8c0fe807b0d2e1a641c282f5137a1ac45f1886301ae4522431c6b10d2e1a645f486650b8e2f8c3038bed0d36194423f805701721c2c38887ff0fca1e643b783b70d621a5c34c88630d3a27042228449018e271e1ed80e308d1270635886970d3219942e38be308fe02fc4e385b9138235f24e3c3491af1270634b869917d2181c2dc8491220215bc2a58d4b0446470c5e249bd937a035c6ee49bd9b0a0bd423f805701721c2c38787110ffe1fcc3f287990f0e1dbc6e5847f258637744ddc0570aa6153c20a848b07a6112c22346e38d2e1a644e386e321de25ac6c446e38142271c6db847f03fa01ec37189bb05d20c2417f8dab1aea366c2dc80d5051244a24ddc6e30142271c6db8bd70d2e1a6465289bb078648ea4ddc699058600a4223844b045e0afc16286650b8e11fc0fe807b00ae1a6c05c870b0ffe1bfc3cc89cb2592116c90180990ca227042a789bb137a123c8a4cd7d0b72370a4ddc6090c1a44cc0d489ba9b6f02bc6db46e3938e028423f81fd00f6015c6cc8d711b120bec94a8ca50dc6452294ac0a11b3235c417d8d8d17ae0314222844908960f4c94a51498e8e0bec34b8699078e0d1c1469148938f2f5c4e380c505d21114224844b07a64b3487792caa59b2f5c4e380c5089200a41748699259a0bfc16092cf25a3035406b8da0a59f02845eb86650b8e11241ed844508fe07f403d805701721c2c3ff86f3235a1ac44e0c69d0d2e1a6c34c84690ca202644e081a917d22f8c3038bec93831a5c4e051ad80ae36146d38dbf051246b2966cbd7138e031422483d3088a112c17492cb9b1a4a5694a8d90938f028465289c721de4b146c652a78d36192c95352c5a1de11fc03d81fd00ae487405c87130f8e1f9c6cc86b10c3e40a62d98d968c3f4b1430f4ca581aa032c06b8d911b42480c67749c781420e9c91d8bd70cca171c23f81fd00f6015c34b869b0d3202e438587ff0dfe40a43588ca5057e0b0c1628029045e111c22589c703522fa45f1860717da194490192c9139700bc04449c788960b1402b80b90e161ffc37f86650b8e1a5c34d808b2592480c04c86511383272c4e3860713814b266718ceb19c24b1e2dc82832251329635880a108fe01ec0fe83a72476015c05c87130f8e1f9c33285c70d2e36346b885b9194a4b162f8861ca05301ec34c8d99057e0b0c1628029045e111c6b7844b205200cc0448cf6a5870d241db52c18792367a95cc5b31ba54a9e34b869917d219945f68607251b16fc5f14dbd9baa199434b8699254d2f5e050852f08fe07f403d80571b9a035c5eb82e901721c443f2876f251a363c6de8dad061a0c0c6bd8d9f25630a248644dbd8a5e37346ea86970d361a641c286b11b7a0c0495c4dbd8a5e36f46ea52a78b8e45545f1528d88fe01ec0fe8dcd01ae015c17480b90e261f1c3f38dd5061243bc17f8dad1af6367c35886450512186c2fb90b697af14bc6e680d70142375423f81fd00f6015c958928d1b1e0bdc05c870d0e1e20043f987510e8e4a9c0318bd7215636b25ebcdcd1baa1a5c34d8699070a1ac40638bd701d24ae63288d9f0c8a2fb25ebcdcd0d3a1a5c34d86990b1235542b98bd6a54f0bdc34b86991af64ae46d683c7068e4a9a95ccd7b04560bdc03d8385214f429c157528d80ae1a6487782c31af608bc17d928ca563028424352a780ae0a3485f4dbd870a07f417b86b1076e14bc0d6c3491af5028605081ad090611142248dc708960f4c1ed8dbd006a376403d805701ae11bc95382e9060a0c3c1888da31b02)))) (q (q (ReplayFast.packedGroup 6 0x71494883271aaa18ec933904ca5870acc12182f500f607ec02b80b90e1a20043c887510e5649546bd915504560a341a15255870a0bd40fd807b24a90ace05086970d364b0c96682b31baa1214965c30f22fd0ace12182f500f607ec02b80b90e1e1fcc3c3870d10021d4439580a10d2e494c96582b2a59b4b0c12182f500f607ec02b80b90e1e1fcc3a392cd1af6367c14492cf869242fa961c24305ea01ec0fd805701721c2c3ff879901421a5c96783010566375424286350ad218ec6e692678ade1242159c06304860bd403d81fb00ae02e438787f30f0e1c3440087510e561c2c3ff8799070a028434b92532586445c5eb84150b62112c21884510992499c159856d058a02fc242809f19ed4b3e05086650d2e4b346ea84850dc54b3612182f500f607ec02b80b90e1e1fcc3c3870d10021d44395870b0ffe1e641c280a124a64b0c02b869717ae105421884c9056a15b411584851b094b0e02b86972586357e2428ddc97af015c34b8415245a122a121c1fb014201ec1218bd71abe4a7c9669179a2f2372a966c47d08de37726afcd8d08de36425ebc697090215b4264844907b60f4c0118029074e015c34c8bd721de4a7c161923b05fe02e4385870f0ffe1fcc3798787235a44b46af8d78a25b015c20a4bd78d2e12042b4856f08920f4c222844b1b1a40a43c187ff0f32122c6c8424397ae44b45eb82fd03f601ec02b80b90e1e1fcc3c3824321de363c6528d8ca053015c34b92c2994b43bc6c89029222d090e5eb82fd03f6028489081a7194a07ec03d8d7905fa015c05c82430182357e38787f30e8e1c2c3ff87570de60bf402b86991b3a0a246af82c505820094112822f04ca359c1a3834f245e34840af81569abf0bf418e86451b85090e34c82bf05860b14112822f0e161ffc3ab873f05fa36746b382890066090c2fc831c994b0bf403d81fb00ae02e438787f30e8e1e1c38587ff0de61a642178d7b22aa367c144826704d608940098005068e0d3c161841d00d2348c06084c9194910be03d805701721c3c3f987870d2e0f642178d731abe4b2e06292c38ada132420a4d5f8e161ffc37980570d320b0c1178d5f00660a54036442f87b2015c05c870f0fe61e1c34b86990b72445c20e84c90ada03141618da1044a4a8a0d3c07b00ae02e434c82ff23e6155415f82c3058a08940d3842f1b813386074858c885f1c3440086dd0e161ffc37f807b00ae359c6758033085d069e03d805701721c3440086dd0e161ffc37f8ce100664a9c6bd8ce307b2069a953c0570b720a0c1a14ce18e1a200436e870b0ffe1bfc03d80571ad233841ec802f034f069c042512185fa01ec0fd805701721c3c3f987871b1e35c46c685b9222e36425ebc0a117ae37545438d9921de36141d3923b03f601ec02b80b90e161c3c3ff87f30de61e1c8ce8da70512372c6b7c3d900ae1a5c34c841500da132401780330ada33dc6b780c52241467638787f30e8e1c2c3ff86f31b3243bc6c283a72476015c34c922905fe0a0c113922f058609940af8021004a0d1c1a781571a592f5e0fd807b0d2e12142b4856f233a43bc18786351b1a4a0431d8bd70f061ffc3cc84911b2146763b791db25024672946c34f0dbd4a069018dc124e311b46e1520388ea11bc6e651db85de0be46b9519d8ede12140fd807b00ae1a5c05c870f0fe61e1c3a38bd71b1a444c185922aa3271a5c34d830b22fd444e02b86991af236346ce830b05860a24112826697af1a5c242856d0992015c67a928e8edf1a5c24286650dc70c148c9461f81d2031a168c34f22c9028633286990142187c6f382d11b8e1b8c5eb90c91b661dbc0d590c11b4642ac8ce8d810b8e16e450c476f9bce1dbc17b847d00f6015c11590c10b72444c1a150c997ae01ec0fd838521912fb634b869b0d3219143288bed0c1e2f92864cde71b8e11f417b805701721c2c3ff870f0fe61e1c38688010ea21e646ec90c9257616cc6f250c985ee0f4c0098447056a112c9538609091932960af815a8dc7028430f8de71b8e11f403d8d9521de360417d85b9194a1b8c6d981fb2191329630f8d9501aa329417f8da2a19343bc6c08dc7219244a4889c2891b45432617f923285a3187c1688bd781ae376253fcd811bce199434c8dc71437171c4ddc5b917bd155617f920285a3028430f8de71ba211e41688db30dc636542f585550edf42ac6c045558c3e1b8c6ca807b03461a5c34c90c11b460a2453f90c90aaa286a371c6970d324352168c0a10c3e379c23c807b00ae07ec17e80b90e1a200439587510f220b4487792811b290b46050861f1bce11e403d81fb00ae0bf405c870d10021d446c082d11b2a17ac1c2822b05690b4630f8d810142379c23c807b03f6015c17e80b90dc6368c14482d10c863792168c2fd0d3242dc16282c1045e0b446b646e38e1a200436e870b0ffe1bfc30f807b00ae1a6417f9203057e0b0c67982c5044a00bc217c9cb010a10bc0d3c1a70029187e0508bd70dc6187c3b789bb01ae26f68558dae93771b8c0508bd70c3e1dbc6db82f708fe07f403d805701721c2c38787130ffe1fcc3e387990f0e1f9c4de90ab1b3636ac6d7861b937619146bb861a937b028423f86e317ae187c3b789bd1b6d35de02b89c10c0e444a4e0c0571aed26f6180807b03fa0bdc34b8699137a0c044e080570172) (ReplayFast.packedGroup 6 0x46541888dae887f33840508697034e15a42b7856d099202a403d805708de10fc87790e31b6e42ac6c48d9b05ee1914248879d0f421fcc3b987870e2a106c05c81ab17d9438e18792c8887f11bc67080a10d2e069c2b4856f0ada1324054807b00ae4b5c6db8bbd21c606ac05c925b087d438e33285c721c64b3296bc46f00ae4b241748311061636246ba8d9b04560a2496a841507a60f642248daca5ab1a5c3c1878b0ffe1f1c3cc874b0922099c31d85b10c5d45760d186970d3207c48ae8d5125a70d4c1e352d1a1de364294ac50d0b1933860d380a10d2e15b42b492950d3a1a6c92a850d19c14b2623786970c6a18e431d92ad8b624b2294ac0a9252a1b9a814c47d0d2e15b4264805720520f4c1ec844922aa106a814c47d20514a5605481a70dc636dc94a85b9218235d294ac057034e028434b856d099215a42b780a90dc636dc956843f08fa19942e3807b252a4b3623e91332593106c8138490887f11f4385870f0ffe1fcc3cc87870916105420d844b07a610fc8aa52ad8152069c3718db708fa19942e380a10d2e15a42b7856d099201ec02b83d9082a1e0c3c387ff0fe61e643878491091610c48a49295835602e417482fb2591452631d86970d322fa43068be0834f02a405086650d2e1a6c2428db7034e36ac6e191491b3a194485586451af2171c144929394ea29ec3078a82a293069c05490c11b55069e05480a1090a36dc33286970d36069c6d791491b4219448558d7d0b8e16e41448a7314ea182453c5149834e02a4373d0c11b5d069e05480a1090a36dc240846b00f6015c34d8699034e0bdc8a486510dce42ac6d68d9b0bd619145f281ab01721c2c3ff8799089f113c246511b80ae367c6bd91550512446a92dc70f0fe61e1c38587ff0f32015c34b83d9222e10542dc84c91ae6159c3229266a29302a40508481229243046d65149a29202a405084851b6e069c34b869b0d3217ac5f4914b17be18343258be4a29719942df51498142120406280a90d2e1a6492d846b00f602a405084851b6e069c17b8057035602e438787f30f0e1c2c3ff87990d2e0f6420a84c90ace15bc31f84908dcf02a405084851b6e069c17b848108d601ec0d1805700ca19942e39149229635ec8aa828d0dcd452e05084850cca171c0548db7018a1a5c34c85eb17be16e494a5149815202842428db7034e0bdc240846b018a01ec02b86970d3206ac05c870f0fe61e1c3a392c9045616e488b826d229236b20d3c0a9034e43bc8558d88834f0284242869b034e19440548db7090211ac06281a30cca1a642e38bb9057e0b1421781ab17c2438e2dc8bed1ae52f8634c913317c110be5de807b00ae10bc6cf8d7b0512191485b4bbd85e20bec6b94bb980ae01946c38d71051216e487141a7818a02a434b8699034e43bc95641a7815202842428db70902031433285c7034e4a4c5db8bb90aaa43046c44bb9815243046744bb78d3a020422884650d2e1a645dc8bbd0c1e2eda0d3c0a9014211ac062807b035606a48a58243034e15545608d88834f02a405084851b6e12042358ce5034e338a8a5c0a9014212146db848108d6363c6bd81a785f6069a121c02f07b2114404387030e021fcc40087870f362f5a054c24301ae370c050824301a6032c06b8cef01aa368489683850192019434b80a90ad249548a584451aae116c2c08422a4ab018c18080c68153028424080a8a2971b8c159cdcd1bba17ac159512d99de15546c84a1b9b32155467b40a98486035c06580d50152028402b8d5f1b9a368467783d90aaa36443a788010f0a452c20b474f8e561d443c892548567199434c8a1b1af9090e050869704860bd41c282b3090215a489692cd0e9e480c6e191798d2e1a6c23992cb1b951d3e050848108920f6c6dc807b1af245e43718d9d051208ac01a805700da1bcc3ff874f214d4b3e2fb82aea59b44b40508697056612042b482430d3611f42378ddd1b760c3c901917e9b77120422483db0dc60bd402b8d7d1b4236ec144803500da1bcc3ff8743259d480e22483db0046111418080c701c640ca896c2b30142120422486970ad2111422583d30ada132412182f500f607ec02b80b90e161ffc3cc870f0fe61e1c896856f0916370a159c2b324063704159920324e140e634b869b22fd1b8e33286970dc50ace12182f503f601ec02b80b90e1a200439587510f220acc81c92551b8140e6159824305ea01ec0fd805701721c2c3ff8799014248546e592c320723702961c6970ad215bc187919b25730c0434b8dc30c6a18ec248503981421a5c90a85690ade090c17a807b03f6015c05c870d10021d4438587ff0f320e146bc822b056a10c46e592b9257e18bc31d90391b854afe02b85b106860a241488da4a5730c1490a805701721c2c3ff87992572372c02b86970c7216c495f8ddaa5731a5c90a8569252315bc2455215890a372a159c24305ea01ec0fd805701721c3c3f987870e1a20041c280a10d2e0acc90a856d099210543a8807b0026179c15a521584860bd403d81fb00ae02e438688010e561d443c882b324aa4b0c031870f0fe61e1c38587ff0f320e140628dcd242a0ad415782c52522367c32285f509194a4603d81fb00ae02e438787f30f0e1c34400872b0e161ffc3cc86f325224ae495d5291817e031403d8057000e004403581af02be)) (q (ReplayFast.packedGroup 6 0x22046348bcb18da0e1435886091b2a4b6c635473f8e1a20043a880a100f61a648ce838504564b3c5e6424183f60874050807b00ae1a5c34c80c5224248ec05c870b0ffe1bfc379873f1bb235f46ee86b117a60e146c8912d23e60b0c15f802f1ad6006c0128225058a0a0c9178241010a057c19a8107038a04cc6855293870a17a45e6512183f6087403d8057090637346be8dc307b20be405c870f0fe61e1c2ad8416978b062c4e5455b8b6e376a10ecbc50ab635d410e80a10d2e44842b685690dc613242b78db71b56199434b8bd70b72171c3c18c6d18d21ffc3049292a243028403d8485090236ac6db8dad0b720f6488b8d670f0a20043c8455b8ab62f16235846f08e61b8c6e5455b843a2f14371923b0ab52fd617f80c68ab71a5c2b684c90dc601ec0fd805701721c3c3f9878717ae1c3440087910ea21cac38587ff0f321bcc2b4856f1af2372c245844b0ab611146e0455b814201ec2ad845124c633ac2aa8d8c97af015c3c64bc583f60874050807b00ae1214240923b01721c2c386870f0ffe20043f987990f221e1c5e28d791af636141ec92d917ad2f1603d81fb00ae02e438688010f221d44395870b0ffe1bcc24286650b8e120406180a117ea37045e2855b086d2fd603d81fb00ae02e438787f30f0e1c34400872b0e161ffc37980a10d322fd41c281b7179603b4008800301e616e420a806b255234b25fac07b03f6015c05c870f0fe61e1c8ce91210b7247cc8949117050635a210ec21d17ea36aa96fc4711b8d2fd65fa821d01421b8c96ec6650d2e1a646e38dcb0b8e1ac46368bd318e62214303838518ee363496dc2ff24614a3e02b80b90e161ffc379806d000a0d0a918c699057e475e19080c697eb08745fa8daa9acf498c21b8d8908a215546744bf5843a028402b8bf51acd36e6027809c9acf028434b86991b8e35e46e586b117a60e146c691f31ace0a0c52e4bf583f611ac062807b0d32120c6e08d7905f202e4385870d0ffe200437f872b0ea21e445e28437000e494c6c68555057e33ac1628088978b0be405f807b089611342288db919d615540278d8d2462027a2adc1fb00f6015c003925300da363414191f31acd0876050807b00ae199434b846f043a1b8c91d85c70ab636cc6ba8db703fa16e405c8c6d18d21c2c38786090ffe1fcc3cc8787092215443c6455b843a1b8c91d846f014201ec0d1805703f602e4386870f0e2220043f987e50e561e1c3e2878d09922fd407491d70892008c01380c705fe2f142ad51d78e1e1fcc3c3870d10021e4433285c708de028403d91d725764a3c8aa85b9086e4b669318451254f35c42aa8ce2a51f1c3c3f9878708de028433285c723ae4aec91ecd85246716dc6f451d78d2e0f642098dd11baa451e3588c6c97eb015c23786e30e1e1fcc3c3878d0e1a20043c8872b0e161ffc3cc86f303f619942e380a10d2e31645fa84450892112c1e9848d228e4aea5fac69b0d3a162423780a100f62fd495d91550b7210ec6c08d4b0c0e440262cc69b0d3a162405086991bce35748ce857324792fd6050807b00ae001c00883d9082601ac0d88d55041231623c6c41508360f4c1ec844922aa375210ec46f014201ec02b86650d2e08746d98d7503fa1e346db923b0b8e16e405c8c6d18d21c2c38786090ffe1fcc3cc87870922154420d478d88de028403d8057090636b41ec878d222e16dc6da478d8f0a1e1c40087f30f221c3c21b80b908a20bcc21fcce90aaa362210ec46f00f6015c0fd878d2476121c05c870b0e1a1c3c3ff88010fe61bcc3958787043a13245fa843f23ae057c0c1806b000e00c495d8d110b7233fa21fc0c3014210fa5fac07b03f6015c05c87110fca1f1438688010e56031405081a30d32156c945923323e60b0c26a8d17044a4a9c68c421d8e1e1fcc3c3870d10021cac38587ff0f321bcc0fd80bf08de028403d8057082a106c1e980070022111c03581b70362112c0af8385038a122c8ce856f041216e410e8d4a8f1b07ec06280c308de01ec02b869917ea1e34264928f01720bd417c8d811ae2135426582c31a3235fc012818b02b14a3e3c684c917ea120c23780650e1a1c3c40087f30e561e1c05492bb2596475c0c58428a3af030c4e5c35702b51e3624181fb018a11bc03d80570d324b3405c82f505f24a3c6b883d90aaa0afc20a8ce3058a1e3422891d713954b3602b870d0e1e20043f9872b0f0e02a420a4bf5890607ec23780a100f6015c34e869b0b124b3405c82f505f24a3c6c08d711a9615542b9846519c611445fa52cd8906030c23780a100ae1c3438788010fe61cac3c380a9082a4aec264843f25974b2c2db8d8109aa3462965cde509aa34aa93ac0c3087f10fc5e2c35702b910fe0fd80c500f61a6401280ed01ee0b0c0db81b1070a49d2054c1fb014201ec00883d9036e0e1494740a181522f1421f80a11b8526f68518db6887f10fc85589bca5931434273443f814202a421f8db7137a430467052938f321242670c69b0ca2199434b8d791b3a171c1448645252526f605080a91b551c5605c90f9028d10fe05480a1214636aa050c0a9087e26f405041a78d2e1a6c96540a1887e33840d380a9014201ec02b87151b6e11f48148bbd0f0e1fcc38780b9035619942e3869b1afa19442dc8be097db0f4c1ec84491b991c5621f81a70152) (q (ReplayFast.packedGroup 6 0x124424692d9089635d46d68d9b08a2113414490b719d244dc6d4421d890602fc06281a5014201ec02b86971b0e36246b882ef051202e4947870b0e1a4b342d887ff1002132426a86310de61d5c3958d1b0c7601b418e9275005e00c41628ce521c234020d2c21d034a1b9c6e186e708d611d423d878f8d2e37646e692030ad11b9e235869708de11b496f8569240637020d2c1a50f1e07ec373478f8f1e06946e147c18d2e1a641c286b117a51e3e10e83011582069410e830121de01ec02b878f17da498405c8daf0f8201ec10e90ef060206943c78bed01421a5c34c8d67070a2f4c3588ddc97db015c34b86391b2216c46d78bed05ea449a6f2c4851bb11e3e0d2821d21de02843c792611b5e01ec02b80b90e1a20043a8872b01421a646b38385179a06dc00792ce9acf0694968821c8f1f1a642418dcd1b5e4a4c6c841a5843a0c0403181a50f1e07ec30f915c98b315b496485688f1f1e3c0d2821d00f6015c6b3927d01721c2c3ff879918b237946d590ef01421a5c34c8dc70ad2372c9018d8d070a2f3481bc5eb1b8137969618dc698b301ec02b821d1ace49f405c870b0ffe1e646f28c591b5537960d2821d0602018c95c85730c3e354a6b3c1a5043a43bc050807b00ae1a5c6b38de524c202e438688010f221f046c48db71b6632942b492031b591f0638787f30f0e1c3440087910e56087487780a100f6015c34b90370ada15a42649203082a1f040089286a06f028403d8de71b2a43246528dd09bcb087418090ef205237946d9502980ae1a5c2b68569099215bc8714de580ca365495e925f1ba1359e0d2821d060243bc03180a100f6015c6b3926101721c34400879118b236246db8ca5239236b262cc1a5043a0c04031861f0e221f943e28549043a43bc05086970d3231643588bd30ab20e142b98d4c9acf069410e830121de018c050807b00ae1a5c31a863b1ace36fc30f8d509b7f152462d92569acf087418081a50d2e18e42d886350c7643bc031861f00f6015c0328d6721ee02e492f80a89acf497488041a5843a0c0434b869907860692652c3d924c51e3e10e86970602465a37bc6970d322f4c5e3855117850aae0fd8daa834b06946d5821d21de0aac0d280a10d2e1a6c34c8dcb1b1a0e145e68bd30c12192c5e741a58556087418090ef014201ec02b86990f1e07ec8ae86e51b1236dc2408dad07b217ac6b38bcd0f2606943f9824313521bdc67481df1a0a00c40bd806a8f1f087487782ab24c2028403d805701721e3c38688010f2232946d98db7090236b41ec8d66994b087487782ab24c201ec02b80b90e1a20043a8872b0f1e02fc18080a1194a0e140db800f242532968778d9509021f0638787f30f0e43bc8ce8ca51b1d1e3e155821d014201ec02b80b90e1e1fcc3c3878f1b6e1f046df85b31b6936fe02b80b90e1e1fcc3c3870b0ffe1bcc031912925760a641e9800707aa35940358da9045a01540bd802b01ee34123e0c5490d2e199c2758d1f09aa30e420d860f187d1e3e03d805701721c34400872b0e161ffc3798549090e02fc10e830100c6028434b86990f1e0e145e99269036606dc3588dbf038a03b400180f107b601ac688844702be014c1fe81348f1f4b1410e42ab843a43bc0508699090a120c37282ab0e5336ac6c692931b811b960fd81fd1b650aae242821d21de01ec02b8de5017240a403d80571bca02e42418485043a0c04877806301421a5c62d90f70dca0bd46d683d90f8218c431d8db5054a40dc3ff87830e521e3c20a843b0992135426582ab1a3e36c40db818b01da056281bc0570de61e64037806d0922057c0bd802f0ade341467481df20991f061ec82f5014201ec02b85b1222e36d43c18785054a1ffc40086f30e561e44036843b00060aac0db46e5843a43bc03d80571bca02e4050848518b643dc24180bf06021a5c6c486e507b240dc318863b1b2e0a943e0856f0ae2364c89086f30ffe1e0c20a84d51a36062c111512180ae01bc036815f02f600bc8268d0103be33923e0c07b00ae12443ce87a10f321fcc3b987ff0dee1cc43e0806d0ab2000c1d981b698b71a7434d82050ae6162462d5037a1de015c2d891171b2e1e0c15287ff0de601bc036817d02de06040bd802d005e00d487b8d1b1b2634046728d8b03be12ec81b4de58906121410e830121de028403d80570d2e1c2c38680a90ffe20042d886f30f321cac318863b092244846d98d951bca0e1415281b7000601b2890c69709061c3c3f987870142015c8ea92d91b5a36d41ec82a52242105296cc0a10d2e1a6496683850aa22f4a8eac697090602846c48d97259a0a94890c55114b943de6a882f51a9940a66d982f51b29316e34b8699178e318462d82ab07663622054c70f0fe61e1c38688010e56445c95d80a91b59087634b91d504392b3687b80b884830bcc85f421d843a09046d748819b6e35d433286970d3216e42e3888118d22f2c63680c70c120bfc6358d89063e0aa4566478d9b6e0f642dc912684830874120846b0dc61cfe6e1847d1bb90906120821d0e7e07ec03d80570dc648ec05c870f0fe61e1c3c690291b851e3634b856d0992015c3c68dca8e7f028433286970d3212146af8dc31afa171c2dc8bcb075a31b2120c21d1afa07ec03d805704821b8c91d80b92476028433286970d32171c96e873f0b72) (ReplayFast.packedGroup 6 0x32c06a80c901421a646d08daf225a0c141c2885b018e12146f28a1500de035c0698d5701421a7434d869900ce242c8e186f70a4e160a037c73f21461cfc560806f1b5e370c0d281b508d6069c037847508f637346dd8dd88e7f06d4037873e94bb44246d341b5814206d45dc8bbd015e42ac14f86650d2e297452b860f0b8e29525ded0a3177301bc6d78ac1177201bc0d280a1070a1a5c34c8bd3179a1a6c3288bbd1bb92b060da8ac121de0f246c44bb980de2ee403d8057036a069456090ef248202e438688010ea21cac9688daf00de0694050807b070a06dc0d9800f01e2071415782c505920b1c6858cef1ad6069c02880bf01352f3e8b48d84977307ec6d74ac180de02846d7831786ae2e5a0dac06f034a3682037c1a50d3601bc235846f22f2194c0da42ab870a0d3c5b841b588de11cc6e5869708d647bc317406f80de06940da82ab2156338405742ab855601bc18b8dab21de069434d81b50ca201bc05086991b9636343228385179d0c5e15581a50d3606d4328806f01420c5a394c6970c8a1ac463b43178cca372c2e3904c855706940378d9c836b428c03781a501421a640da90ef034e120c39441b580de0aac0378dab00de06d403d805705de02e4385870d0ffe2004379872b0ea20c5c1c28d66862f069403781b505de0c5c8c98bb8862f0694050807b00ae1a5c34c80c5090a1b946bc8dab05f20a2405c870f0fe61d1c18b85b10c6218ec85b82c5172e0afc1a390bf1b190c5e6bc80572232444a0dac1a51b3902a6329862e80df069405086650d2e1a6c054865100de42ac05785c7209a2b046b985b9227a31a2037c1a50d3602a432881b50142015c34b806f21de31ac18b81fb0dca36dc2b685690c8a4134264856f25590c5e054806f21de498405081a50d36194463581b500f6015c05c870b0e1a1ffc40087990f220c5c6db8d890c8a329424692771b590c5e054806f21de498403d805701721c3440087510e561c2c3ff87990de602840d2869b0ca231ac0da8d6f070a0c5a6b7c6971b32191463b84910d6215bc2b48d9480df069434d80a90ca206d4050807b00ae199491d85c700de02e40fd8db7209a366a037c6650b8e48ec34d86510d2e1c2c38787ff0fe61bcc3c3874717ae13242b68d6f209a4a2c030806ea09b1914560406f8992015c6c2928b051201b4037800502be09941a3815a9adf19942e386971b3635cc6d38da3043b1ac42dc8c6c815306d40d286970d3602a4188917e815306940da81a70d2e02a40fd86e50ada15a4264856f25ad02a60da81a500f6015c34b80a9244a02e4385870d0e1e1ffc40087f30de61cac3a887870e8e08746b383851aea0a2494790bf00da01bc2d88347000e057c31c8415018213240a1815b1a3d359e0d2869b0ca60c5a10ec07b00ae069491280b90e1e1fcc3c3870d10021cac38587ff0de60a9c050869923ee216c0db80ed0022000c079841500d64aa468e40a9834a087405491db05da35d2054c21d036a01ec02b869701722ee494f830b245602a25dcc07b00ae02e438787f30e8e1c34400872b0e161ffc37980a11ae23624144806d000600140db83a904c908760d28d9b1b0e4a7c185904c836b0694050869b036a43bc10e90ab0ca231ac5dc81fb0dca36dc6c484810c8a36b42f58c6e977302840d281b521de0874855869b0ca231ac930807b00ae02e4385870d0e1e1ffc40087f30de61cac3a8878717720c5c1c28db70c8a179c6374317814201ec02b8699036e2f3c001800f00da0c5c1574c6b8d2e1a648fb8da7179a2f4c5dec609179d2ee634d86510d2e36246c38d990c8a31dc63786b10c1e365488b84811b1d08760da80c50d2e1a64242821d0dca4b4c875421d818a1a5c34c83c3043910be6d184d51a39087624180c5034a01ec02b86970d3608749128d66843b120c0da90ef018a069403d80570d2e1a6c6c48d8705de359a0dac1a50142068c332869b043a19442e38bb9085e07ec0fe8db7158219146cd8d731b4606d42dc848118d217ac88d4ac18d2e31dc637860f18d506d606280571ae606d456085b9050643a2217c1a5043a2ee434d8651018a028403d80570d2e1a6405c842f0e1e1fcc3a38bbd078e02bc1a391751ae6191414f8a58977b069410e8bb9085e0a9c03d8057017219942e3869b0ca202845de90c91ade36046ba8d8509020e1492d915517c1432633285c70d3235cc8fb8da70b722f2a5dec2a7034a2ee40508bbd1ade35d43e08d849adf01ec02b80b90e1a2004395870b0ffe1bcc05081a305124a3c03685b9000636dc90381b6977b366c3e08da6977348ec5de80ae885f1a7c0d280c50d32068c10e8bb9057e0b0c11782e7058a00a403d805701721c2c38787ff0fe61bcc3cc878721924384243842f1b0a37541448d6ea1c3111c225845b091a19148d64bb98cca171c34d865117723662864cd73036a4b1c6d3421d818a1a5c34c8485043a0f0c372421d8d32031434b83c304392b0634b80c50d320f1c1a38d73036a0a0c887421d890a069403d821d1b02368c6d982f90512492c947421d890603140d2807b00ae1a64560821d058608bc8268d751b3635941768289006648d2826c1a500f6015c34b869b23b6359e05c80a90b622fb632986309583120c05f80c5034a01ec02b8697244a02e438580a90ffe16c43cc86310c76))))) (q (q (q (ReplayFast.packedGroup 6 0x2ef60628067067e48542409037177935be06b846b018a015c34c8c370476070c01280ed01f20b0c6c68d791a42341c03e834f02c643ca67bc46b00ce0cfc02b8ac100fa02e438787f30e4231b42f58d7b1a460b446844c6d80ae34b468882d11b092b0623580c500ae01945608d711a3601fc1a780b921f245c261bc0671a792f3e06b846b018a015c0378ac11787348c6848bb980fa00c40b19142876701ac1d9823b0116030c34c81c3004a199406281b58b7e35aa045c699018a070c01282c301f203b411d8067067e0d740458481036a2e9e0ff8d2d1a461e3e2f58d1a836b487406b846b00ce0cfc02b81b50db601f405c870f0fe61c845e780570b7234b468882d1869e45ba0dac6650b8e035c23580c500ae1a5c0378dd51af62b046918d09045601f4168408b84760d7433285c70d3203140e180250586487407c80ed004e236c0e280d708d6019c19f80570cce1cfc24384eb088e112c30b81b5251201f405c870b0ffe1bfc3cc848d091615bc2b986f70552022c3c786071383357486c8cf68f1f1a5c6368551186d185e033873f0cca171c90e80570d2e379c6ca8d811a52343403e85b904560b461a781630c2e2e9a0dad21d01ae019c19f8057036a1b6c03e80b90e161c3c3ff87f30f321e1c2458d770a9634b41688d848db736642dc8d70836b19942e3921d01ae015c21a807d036910d634b8d991ae2346c358834f174d0ece033833f1a920ecc87785e71a690ece0338d4905fa035c235833f0cca1a5c2e38d330b7210d48d084811a8a0ecc8a3443580ce015c8f985551a62337414186da8767019c6a48d330b7219942e382fd01ae11ac02b86970e7e121c6a286b1112e06d605c870b0e1e1ffc3f987990f0e2702035c0670d3e1a7434c83050ab606d469c88db0386007c07c878f00ce33f469c8699038603e46828163234e015c2358483090a36b46d98dab07b201aa0dac30500ce1a7c34e8699036a43240da83b30dc61a5c182863500ce495469e80e90642477a1d9c697060a18d42ad846f0dc640a4033873f21de18ec2ad805724aa03a419091df1a8a496469741b5886a156c03386970d32199c2358483090a1cfc6b781b51a8237946e6823b038601fc69284eb01da135461f8bc307662ee26b7c067090a1cfc23580c30ab60c1402b8699177a34f403e82f50476070c05c8d2101da03e43878d070fe6058c39081451ade0d3c6bc41b580ce121439f848308d610d42ad83050d2e1a6433381b5158234fc6e8807d05ea08ec0e18d2309d603b426a8c3f17862ee61d89164836b2ee48778067090a1cfc23580c30ab60c1402b8699036a08ec0e1802501da03e46b585b1222e01bc3c482f50fca365468d8d010e46438626a926e9ad70d6413e41b580fe2ee48778067090a1cfc235855b060a0c4c02b8d3505ea06d405c84510e1633743ff86f31a8e474c8e8829d00d92ee603384850e7e120c235855b060a1a646b58d7b158234fc6e882f900fa2ee26b5c067090a1cfc23583050d3235ac11d81c3004a0b0c87082f521c70be46b850e187b201fc2ad805700de02e438787f30f0e4b2c20a4d6b80ce121439f846b0ab634cc17c806f0dcf16dc6a344358ab60c14033869f0d3a1a6421a8d3911b6070c00f80f90f1e019c67e8d390d32070c07c8d0502c6469c19f805708d6120c2428dad1b6635ac6d544358ab60c14033869f0d3a1a6421a86e7219335046ddc8db0386007c07c878f9b76031a373c55b086a019c34f869d0d321b9c3c78d3d11b6070c92a80f91b751e3e2ad84350dc51b9e34b83050ab610d431a863b0c7216c437382f500fa019c02b846f0dc640a439f80b90f1e1c2c38787ff0fe61e643c392af091a49dc6e8455b80ce034c06580d71aae33bc86c8d40886b019c242873f090611ac06186e705ea01f418280570d3202e438787f30e4210d46b7855b1a82379411d81c31a4a03b407c90a389aa49bc6854d6f80ce015c34c8d3d0476070c690802501da03e46838163028a0d1c8e3455b80ce015c34c878f1a7e374411d81c31a4603b407c84d524de342221ac6e700fa0bd403384850e7e11ac02b80b90e1a200436e8483060a10d46358d7d0ab6373221ac07d00ce0cfc02b86991a7a35e46e081c3045610d407680f9002a00c46834c6b80ce121439f848308d61a643c78d3f1ba235ec5dcc23b0386348c076834f248d1b9e18280670d3e1a7434c8c6b177243bc6c88d350dce236c0e180f91ade49546ddc0e301d207ba6b7c0671a6a08ec68d8699038603e4680816300620cfc02b8483090a2b046ca8bbd1ad710d4035c4d500d6359e20a8ce1a1861bca652c0670d3234e442d8d8897731b8c635830500ce120c2428bb9177a2b0439f82f90ab531ae06580d72259156e03f846b060a019c02b80b90e1e1fcc3c3878f1a8237942ad823b222a34925dec0670d3234f442d8d8c9773019c34c8d3310b635c2560c0670d3234fc6c7885ba222070a3c7c067067e10c40da473f83fe080c694823b1a8906d603f80570d2e01bc05c85b10e1618c43ff863b256901be02b807f0dd2445a033c06f01aa035c6d090c100cd02866ba8db70cca171c6d585b918d1019e050806f01aa032c06b80670cca1a5c34c8da11b5e377489683850f822f345e98dd90bd6183c6e68bcb09021e3c2e341a5a1961e12033c06f01ae) (ReplayFast.packedGroup 6 0x3b407c83b5150e015c3a580b90e1e1fcc3908bd7015201ac91d81b504761d2c34c81c301da0d746358a87076610d48d982c508fd1d2e33384eb0cca171c03f8dd51a4637448aa84d510f511fe14486650b8e015c81490b70b7244cc1d48acc886b367c9078d1d085e01fc8b243b3836a08ec63586990386009407680f9076a2a1c02b8bcf076611fc6cf807d0456455495143b58d3203141618cf6836b19942e38a8700ce1a5c34d8d491a6e34fc69985b9036a19446a08be10c8a0ed465441b58b7201fc0338d370512035402b8349159902a603581b5034e06d40358de9047633e403581b51bd208ec6358699038603e481c830b01da476c02b8697086a15b426480a91ae2346467f8d7b00fa058c0a387230fca1c444eb80b8815306d434b806b0d3602a40da8697086a15b4264806b1bd208ec6358699038603e481c830b01da476c02b85b111a60a2481b911900fa08ac3a592bf0f8e1c944eb8d23069e05324ebc35d00ce0cfc2198b9691a701ac9078d1d1a0636940b182910dbd10d603581b51bd208ec6358699038603e481c830b23b6015c21a8d731ae2488468c8cff1b0201f40b1918b0172360c38582a311a510d603581b5086a37a411d8c6b0d32070c07c90390616476c8648289206e439c4eb8d231ad63422873c69721ce18ba683cd211ad6341a873c69b0ca5275e115807d00ae16c495f911908ee1d2c6948d0d0f8e0d3c0b189d6a19301ac6ce50379a0235ac68d4de980ce34fc03391931b7734d42f4833e886b06d403581a7036a10d411d8cf900d631ac34c81c301f2476c8ca830b179e367c6b7cd7b1a4634241448d6b869e058c36f4cf980ce1a5c33381ff03ea1cfc68a856d0ad216042734c6b81a6035488592a0979f0f6423a807f23b61a640e180f901da08ec02b80b90e161c3438787ff10021fcc37986dd0e421d1c3a48bcf17af346467f916324dd2f3e34c81c301f203b411d8057045600540188d0319f20a241a790be8e931a640e180f90476361c6808d1b0e9235c221ac1b500d6019c69f81a707b211d403580671a6e0bbc06a8d33051246541858d35045610d434b85690ade15b4264806700ae105496a8d40886b019c699807f05de1cfc6a2918f1a8d06d6035806700ae1a6406180c508d612142ad873f036a08ec0e1802501da03e41618b79086a36746e08d211a0e01fc0b180b90e161c3c3ff87f30de61c848ab81451af22b061a38274886b01ac34c80c5036a070c01282c316f203e411d8067090a1cfc06184351ad616c45604b79a44a49046c34ac1979e376c6c88dcd1b4201f416549c78ab6015c6808d1b0efb00c493944358d32031403581b50386009416180f901da08ec03384850e7e156c235805723b62b0403e80b90e161ffc37984350ab635f46928d0b1b421d260b19156886b01ac8ed8067090a1cfc2ad8699018a06d40e18025058608ec07680f9158201f41ae8c6b172d06d603391aa80d7019c19f80570d3201ac0da8d3919fa36dc0e191a7004e03e46828163086a01f417b85eb1b5a112423584810ab636cc1009142886b06d465282ff1b1106d6035869d036a10d487783011b762ef42228449138e495221ac1b500ce1a6421a8749089234f401381c28e9310d4035923b036a019c19f80570d2e1a6461b823b038636ec1ae80ed01f20bfc3be856d09922a845bc85eb1af6348c684822b069e058c0a487230fca1d248a9826c96f308ec6c78d1b03fe185a550c0571a5a36646c281ff069e31b439187e50e9242fc1488de88efb0bfc34c81c301f203b411d8067067e015c34b873f08fe185c6c68dc71af6348c684822b0d620d3c0b18b79028a0aa43918aa10fca0c7c3a48bb10c0e09b230bc699038603e4076823b00ce0cfc02b807f08f217ac6b88d011a36058c1a781450e461f9438880b901a6032c6a690d919c911fe033873f0d32070c07c80ed0476015c6cc8de718da01f423f87230fca1c445eb80b8886b01ac0da806700ae1a5c21a856d0992185c22284490896009c1e983db0d7234ec6a4914d006a11f420e87830ffe1df41f780670be60cfa30bc1b50d2e10d42b684c90ad201ac91d86670c2e08ec9644617950e019c02b8d491a6634fc5de85b907b247cc20e8d310f16089c14187c70e96099a21ac06b0cca171c91d81b500ce015c34b873f086a112401383d30d7235246a2914d08fa1ac420b88970f0e1fcc387855b017110d603586650b8e48ec0da8067067e1a5c3338a870c2e35bc11d8dbb06ba13ac17f83b300fa40a42f591551ba2348c3588434a0531a640e180ed0476019c39f8d2d251636141a7916517af034c06589c08c2f01ac54380670e7e48ec0da833f00ae1a6406b90290476070c6dd835d01da03e417f83b30c2e01f405c870f0fe61e1c3908bd718da1354873502981ae2a1c0338d491a6634fc2dc806e9b771a7c34e86991b752ef60339264836b06d45de80c5018601ac6b7823b0d32070c012914b1ad535de03e91649adf019c6a04bbd836a357c5de8dc29abf0314033833f0d32357c2408d411b9a070c2f58025058636425dec06b0cca171c0da80670d2e199c6ee8d411afa37642dc823b0d623494275843589aa313a1d9c6650b8e365436d8434836b0314061806b0cca1a641d98bbd186e08ec0e1802503692ef603383b3177a1cfc035923b1add)) (q (ReplayFast.packedGroup 6 0x2bc8a690e9223102a603586990152070c012910d0d3202a40e18019004a08ec045806b00ce0cfc24780af076606d486c90c513c6456c12a833502c617ac1648cec82c71a640e180ed11b607148c2823b011601940528d010e92346c01881630e3106d60328067067e43c42f5916c815301ac34b869921aa01ac34b8699213e2ef2032c06b0ab642ac03286990152070c0138449018a10ba054c065011601ac03380570cca34cc69e8d3705120bb40da80af0b8e11f42dc923f106245da032c06b0d2e1a644b5806b00ca02a411d8c6b06b64832054c0d500d6019c8dd406580d61a5c34c806505d20f1c054823b06b502a603580671a660bb48dd406580d61a6405481c3004a443423f808b00d6019c19f805700ca1a5c34c848f015e0ecc23e847922ce184430586151b1a0a2451082a92275123e34c90a100d511fe035842f061211fc03e807f1b1d11fe033833f011601ac054842f06120c441d980af00ae02e438587ff0de61d242f592b11af510be34c8aad00d502a6045806b074e019c69b8d3f1a6602a423c89bc81530a240338d3f00fe01ac02b86970d3202e48bb870f177a34d43f983110e8e453c1e3408ba18201ae03380570d3201ac0458d391b3633f411d81c318d6009401380ed01f202a46d68449088e36ac062846b090612042258ca5058649846db8db300fa080438980b88153019c0458cfd1a721a640e180f91a0a058c076801f004a01ac635833f00fe02a46ba90ef1b122de42f58db7061e0b4412182011b6612140d3424380ae090c05c42d188ea36aa121c0570e1e1fcc3908ac1028902a603f8067011633f469c8699038603e4682816311b607140358c6b234e366c8ab86f510021c0405481f31aa236bc86c8ce908a2021a054c06b0116366c0338cfd1a721a640e180f91a0a058c63591570de61ffc38e870b05da01fc07680570d2e02e40a3846b08ee13242b68db2811701ac03380570d2e02a4045806321de2de412182d1014a02d439f84810ada11242228cf909920f4c225823b1a6e34f46a484151a821e0c812861a85a3019c02b86970d361a6433382d11b96367469e8d8d01aa08ec0e1807d004e1124223846b0902112c05c8dc30ca2371c275870b0c8a1ca435887ff18ae1e642a5848e85a3015c34c866708fe0b4446d81c318d6009c07680f90892111c2358481089613ac21786170e2602e403e80791a36365467290d910ed1c4e02b870b0e1e1ffc3f987990e42186c69290a31bb1186e322848c8c2f015c6cc8d2d17723442217c1c500ce0cfc34b8da31a3a10bc6818d871b4e1ac4926803102c601f415491ed1592026467342d180ce015c34b8d371a2643946a480d508fa02e4385870f0e261ffc3f987c70f321e1c3f382d108920f4c20a84c909aa15b46a2447f80ce015c11d8d3721ca352406a847d01721c2c38787130ffe1fcc3e386f30f321e1c3f382d10892009c1e983db1a7600d495542d180ce352423e8d3701aa1a6c2408d410ca2351430d87288487120c0d3408b815201ac03380570d2e022c05280b50e7e12042b6844919f213241e983db047634ec69b8d3d1a6600d41448d6700d9022e03591db00ce1a640458d9d1a7a35e406a823b03860a2407c8d06811701ac05491db036a1a5c34c8667048608ec0e1835d004e112404584811a4a35f46ee8dd909d60d3c35884d51719090e8ed81b500ce015c6a48d371a66453423e80d505124a3c874800b04cd06d6033805709064a7c224802707b61ae469d8d371a7a34cc69a803501aa0a2403686f30ffe1d0c37391188153019c19f80a9048643bc5de823b174e02a412190ef177a1a640e180f900d631ac11d921d036a015c1688d231a12363c018816300fa11fc05c846b22f2373223fc0570e5d0b46054824321de2ef434c81c301f201ac635823b243a015c03f82d1076a02e2168c067067e43bc21a80570e161ffc37982d10bd61df468042d18e161ffc37980570efa3442121c1b5186e08ec12181ff1a41090e03580a9036a48ec61b8699038603e4635823b048635bc6ce4243815248ec03581b5186e08ec1ae824305a20ed623c883a85a346cc162807f0d32070c07c80ed11b60714635823b00ae02e4385870f0ffe1fcc37f86f30e4231b416883b52442346467f808502c6338c03482d923110ed603f805701721c3c3f987470e161ffc3ab86ff058a019c19f8289063a181c5cb834304d610c40028227069e022468b82d919b50b4602b8d1d1a060b446b942438d32070c07c80ed0476185c55041b5815201ac033833f036a43bc5de823b18d60ecc5d38bbd0d32070c07c823b243a2a1c02b83b504862f0c6c742438d32070c076823b243a019c19f80570d2e199c03f843501721c3c3f98721048615b42b484c909ce160440381468487487402b807f01721c2c3ff86f300ce0cfc11d8699038603e446d81c51abe271c12185eb079a27021dacbbd0d32070c07c80ed04762a1c033833f00ae0ed403f80b90e1e1fcc390843508fe17ac945926f1a2111fe02b8d0121c2365221ac78f1a590ed602b8d8f1a4634246e8807d02c6135438a43b39b3e361c2f58da6836b02a40358067247606d411d83b30e7e33e40458d5e876701ac054923b036a1a640e180f901da009411d8c6b0d2e199c1da8c59015248ec03581b5047631ac34c81c3004a) (q (ReplayFast.packedGroup 6 0x119434b834f1a4a336c6908451176e16e41d88c0685671554153869705661844953855b1af90ace1598b8e8c231a5c2dc8dc319d6156e2288b810c1e2e0a159cba108622dfa155c07b1a5a377450d92291b9603cc308421d836a2a1c88e869900ce0bfc161802500420afc162855523e60a9c34f869d043a119415580e7018e0d5c0ab815d030a06340c4855d03da460c1598349254e35fc6be8d4b0aea265422881ac85671a5c34c8985075a25fa10ec1b50d32019c17f82c3056619942e380650d2e330466a8cc92042087466841b58d32019c17f82c30aaa019434e866708ca156c24281b51a8a34f469c8d3f197634cc6a08cdd056611441ae8d1309d60d3c26a8b7a836b019c2ad84850d3a1554232869905fe0b0c15380650cce06d46638dad1b5e10fc6d98dab056611442978d1f09d613545f8455b8d320bfc16180210d2e48c431a41b580f606d403382ff0d320afc16282c30aaa47cc88e876f25020aac159855b1af6348c6e08dcd19da374417c834f01e6185626a80d122c9156e3b7835d223a01ec2aa869905fe0b0c11282bf058a47cc2ad80f3246e37646e38d6d19e618461ec803908a20344044801524f61c0a2adc69d08ca1a5c34c927f1a4a336c2288bb517ee0ec45be42ab80ca0aac66542b3804a0084333835702ae05740c684e2855701946608ccd197e32d417c803908a20344050d1390111019e332869900ce06d493281fb1b5a35d46c48db70bd6171c6d580a10b7206ac5ef41b5836a34e43b7873e836b1dbc372408b8692123a033c1b50116019c1ae86650b8e0aac6d68d751b5636dc68f85b90bd6457a155c08b0cca171c0da926500ce0d7434c8385055635ec6918dd522aa0d3c5b942ab836a022c932806706ba0e1415586650b8e0acc247c34b1a310ace34c834f1a4234b421a89ba855719942e3869916ea2dcc2f58d852466372a0dac08b00ce0d746c48d8f1ae2346c1a78d990cca36342e386db0bca2e82045c08b1b7634fa045c06701160d74333876f09d606d41558dad1aea36ac6d98d1f09aa14bc1a68b868557199c3b784eb0d320e145cb927f055635ec6e08dd1069e13545b742ab8cce13ac34e869924fe14bc6c08dc7069e2dd45b78431099e2db46ef841f08c106d61ae80650d32330465c8cc720420aaa045c35d1b12363c6b88d1b069e346c333876f1b1a13ac6ca84d50a5e2e1a033c1b500ce4994159808a88ff379c34e869b08fd022e045848f031240fc8989054891f022c073869d0d2e1a6c2478dad1b562204297855b1b65123e34e86970d360e142478dd51b7a1ac42ad8dd0891f1a7434b869b091e156e2b4856d09be1632247c3850d2e1a6424785eb17d21ac453f448f8cca171c6e58de70a5e123a23fc5890ab63772159c067036a0acc045847f031202fc243855d0445182e8a48be4856706d4033846b0152439488e82b31b5a35ec6e0820d1baa02e438787f30e8e06b48ba42b380ce43940da808b223a11ac05482b31aea36ac217878c85670e1430582b31b85182e1c286650b8e447423586990c1617ac3a78bdf10021c3405c80db1a9616e46a9460b88d602fc0308d851aba08ac06d80b90e1a20043958751055e0b1485981af01da03c4688818506ae055a2adc699070a1f045e385731ab9123e34c83850f8248f45e5408b80ca199434c8cc1198e332c66a83850bd6171c4dd8cc880cf0184182806701d2031c03380e900ca199c242808b091e32ea045c48500ce03a403286670ab6022c2478cd08ab703a403286671996123e23f84e3015f06242868222811711ac03380e9036a02a4872852f011620043c287c3015e062423f84c90aae15bc111447f831201844e540af8a5e4474242846b00c2019434e86970d361a646638cc9070a0f645e980af178e155c2c184c9178902be2a88414811714bc242846b01d21a7434d8791015e06240458daf1b560f6421b844d1b52107c2c18222811712143a8872b0a5e1a641c2808b0bee2f32057c75100ca3304663822b070a17a415a4067860a0184054806500ce32ec6a08d2f01ce02ba033c0670dc501ae07380c680cf06d405490e508d61214033842f041a01ac6ac80db1bc908366e680db1aa901ae1c2833f223a1a6c34e85890d2e1a64333852f00d62f4c5e386f7100215442718785031a242c1068cf51aa510be6d780db1aa101ae3a8872b070a01ac853433f80ca32f406d8ccc836b06d46cc8d711b12199434d8d8d0b8e364436d83570c96365c1a48641174506d60328cc301ce018418280c71b1e34d46c4848502c7365405ac52f062d02be06d8067018d02a605482f505e635d2054d0e31b11019e88e848508d6439405c8067015202bc8d48d38815f11ac88e80b90e1a20043a8872b0e161ffc3cc8485017e0c1419483230c760b1404583851b5e35448808db2815311ac88e80b90e1e1fcc3a380a91a6634f411586e704d902a6235911d01721c3c3f987470e1a20043a8872b223a121405f830506460b1404583851aea36ac6da822b0b6e09b2045c2af00d7003c11581b71af614bc6c040678e221f943e2870d10021cac2358d891b1e34d46c88d951a9a14bc2b98557099249d2032c6970d3201ac4b5806b0d2e1a640548de300d6019c34b869900ca435469a40658116019c69b8d33051234f403280b5014a02cc0358057091e) (ReplayFast.packedGroup 6 0x10fc2c6856709ce054c05a847f079e357221fc697239d0c5e308843f091e368a159c69d0d32011402191310092460c233898b131e10c44c341ab80c6031a041c021061e00e434d81fb21de2de48728697034e121430880830db60acc386870f10021fcc39587510f0e494c5f690ef010607ec2d881ad082e371c6e18d531b9214bc06e86491b7d00e60d580210072019418b8cc6835706ac0328ccb004200e418b41ab8072008487790e5062e06aa1d9c5a91ab90c5e34d864b055f039c1808328835707ec877926100ca1a6466a8cc308f217ac1c288610e9e2004386833f017100e601c80210602019434b84850c6a18e431d85b10356331c6d68d5105a236bc2178dab00ba0f6420b87830ffe1e64248848d0aea11346d8841f1b5106ae01083010d2e00e424286390b6218d431d90ef21ca07ec0d58d8f1b9a08346e082f500ba11bc05c870b0e1e1ffc3f987990f0e1244916841a835707ec01083010d2e00e424286390b6243bc87281ab01ce0aae2429254843b08746ab80d119bd087606d80cd19dd06b623a927083570194661833f199a332417a846d00ba0f648934039804243bc87286e5007236b46d9852f1b6611dc0328cc701ce354487780631b5e10bc6d58c5b0ae601741ec80b90e1a1c4440087e50f221f1421b8557089a13542658da91a3e36c4024818d00ed00e601c816387963552057c795056900e63728021060243bc872865f0d361a6401c80e7010602bc0b1832306520b1431d868f035a06ac06d8d4d1ab20e142978bd106f628520d6c3cb1aad06ae05c870d10021d44395870b0ffe1e64911852f035644046a641ab870a47a400781b682c70bd487b8d951b2214bc62d40af88ea49e2041c69b0d3a162434c805d1b1a371c6e18d53070a15cc42e403980ca330c1c2821c8043008401c91bc804300e4032869b00f600846638dad1aea366c02d82ed010602bc6db91b71b5e194406e864502c60abc385870f0ffe1fcc3cc8721062e057c0c48d1f069a47aa0b1cdb71aea19942e38dab209a16e40d58be0815f199434b869b015e12140b140af9b3635d46d9852f06ae36cc3728065198e0394176805b00f636bc30b870d0e1e20043f9872b0e4202bc68f80f3069a06c40a281c502be086a057c0e500be1a7434d818902b6088c05785828107008401c91c0804301ec01c806503f6476c01080830556332c6bd8d9f1baa373402d847301ba191405c870b0e1e1ffc3f987990e420c5c0af81891a4606b48f5431781ca499c11142ab804200e45f183570bca40aa0dac697036a0eb45c140f19746183c8ac40b5876640aa041c0390d6200e401083c923b607ec03d8d7314ba369c02d8da11b3a0aac1ec85b92249008601c92c10d3e00e4041830b0d320afc161822f05ce03c40708021018e12141e480b481e300e4358803901061a7c1858699057e0b0c11782e70042019418b8485018e037c07846db8d3a1a5c34d86991a9e368c29785891b4215cc5e383ad18c11ac69598d9e810700e404192c08c2f037423880b88ab71c4405c4317816a156c18b40b5816a368a2adc52f091f0f346ac41b380ca03c62478cc4810700e404183c91ae5020e01c855b010603c424281b2855f11b48b041b38cca1a5c34d81638ca6170c31740f180b6476c0fd81b302c60e1411580b51bb211b4072807b1b46037405c870d10021cac3a882af058a44d48cf81c51a1a03c40d741b38d3e1a7434c82e308ca06cc1c286b10c2e36846ec82c90a5e2a92358c0b519e5185e34c845115462ed4164852f1b4506ce34b869919ca36546c8852f08a22ed45fb83b106ae2df2041c0390ab6476c34e86970d36020c0d9848503d315a494a856c8367037c02d81fb00f618441c2822b05661c34400872b0ea20abc162913503d207140d981af01e649fa159c2ab1b42355c6ec80d924210aae23680b901ba036c6a741e98086037c02f869f0d3a199c89a809f03d2118407b8185083e4342041c69b0d3e00e434e869708ca07ac04184850ad215b42c684df06ba0aaa041c69f05c61a7434d86990b1218441c282b30a5e262c5da8bc7154a020c1058cde8c2348e46c3455ba3b607ec03d8065198233346618cc500b603742368385045602e438688010e561d4415782c505920b1c65a8cbf009a156c8cf80e1196e026c07881c5035d156e032848f879a32f223fc5eb205510fe29787c108fd0aae34f869d0d3211940f5843f070a06d4247834f1afa352c1558ce2891f1a6468a8d250556336a21fcd911a9a35c46728d1b08a207241a7898085671a646798d591bb20aae0e48451130d087634d869d0b12019434c902119a2333465e8573178d06d634c8b7516e210c45b64067850a0d0a01cc1b50cca171c01c8d491a6634fc69c80670aaa1a741ab846506920aca01cc067054e087421f91f31aca00e46ba805b036a46dc6d6807b24761a6417f82c3044a36ac1ec82ab1a3e03cc0fc80150dba200438680b901a236ba155cd75036a36dc6d585b90cca171c0328cc700ce0a9c21f8dad0d320bfc16180250042155434f869d06ae055c2328daf030a062422881ed2306266210ec1fb00f606d403385550d3a19942e3821d06ba11941558d7b1a4637548aa834f174217d45bf42ab8d3a155423282ff0d320afc16282c30cca171c88e8225054e0aac159848f0d3a)))) (q (q (ReplayFast.packedGroup 6 0x8411d8039015243640d1835914c602d4045834b00cd02d61e48d1c815300e48e0803907924942045c69d08c9020e0778161028900e601c8063004208ec1ac91b1238d01de0138410807b00940e1403980421a640e1802500721a6487a4039804200e486c81a304760d7434e80a9007a33f46d68d7519d20d346d7846508a236d41478a00807b1a640e180ed0032007c07490d90346298c11d803d00ee057c045808303d21a74232810f1b1e37546918dcd19da01f40ff814508e6034487f40838d32070c076801f0346298c11d869d060a031c232846b090a1cfc0338d8f1a4637346768dd11b8201f430a4067862e2e5a01ecb9700ca1a746608ccb19720d3c2188465036900e601080391b5a1a640418065198e083402f80e700ee057c03f8d51034633f40f98d75047607a40548daf085e11b405c870f0fe61c841a680b5028900e6010823b06ba00e4106803d2476039c02f81a314c601dc0af80672366155417f82c5065218ec0d6816280cf008411d835d007200f491d81a314c60a1434d864b00cd0836022820c80cf039c02f823b0d3e0cac17291a5008645f40af8066850b00e4073869b0c961a648d782b2841b1a7c34e86992159043e5cb84350862043c0da406783d20a146bd916d1b1e08346ea8d691ba608ac03e917b0b6a019a142c1e900fe10d41da81ff050a17ac68883b301de0aaa142c1ff1ae235346cc8d911ac2365c1a780db0b6a0a1456642b38d3e1a7419582db03de236a155c1e900fe10d41da80b90e1e1fcc3908145021f0d3c6b885eb1b0900f618280210d3200f408741ad80fe06b2087c305004208ec1ae803901ce017c0f481a314c61a7c34e86650cce02a4087807d055608e41918b9705ca4694021917d0336057c20f843f07ca118439f86e3208a11ac07682b30696051439187e50e2202e41068317886206d2159c07d03d234646928d151a2e34ac690822b01b60a142db83428557008411d835d0072039c18280a9021e01f40d18a63008e41540af83290646473431d82c502c606b610e8b9703d210cc218921703fe02e40d6870b00061ffc0508799091a33ba0f4c05900b634620d6c0b90e161c3c3ff87f30f321c842468145069e35f2087c05f0476363c6b88d4d21e2346c6c8807f00b60d3c23680db01721c3c3f98721016a05140af8161220902d607686b88073068c531823b00ca1a646608ccb197a32e417c81f5069e00e466a85eb1986020e17f803da3620b0a01cc07f00b6019434c8305199a0cfc23680b90e1e1fcc3a3803904da089411582c3198500e60328cd30b6e3322010c039237a00e469f802121de499469e83d908ea0c3c69c8d3505ea019465d90e500c61a7c32f869b01ce35046a3803d1a5e07a41558d31008601dc0ca818f1a861a4419e8cfb0d120a6c19b89fa807b017434b81f501b602e4385870f0ffe1fcc3cc8787082e16c431886390c7612148808d44807300f401080390106366c8778d891b5a019466380630d3e0c5c1ac80b51b6e17ac0878d6505be0b1c14989dc821f36dc34d8d9b00ca331c07280630cbe011c03b90fb032a36bc3488645200a32b205acd9b00ca331c07290ef1b12018c34f830f04ea006c11680771aca0b7c8cd815f058e0a4c4ea8db28107019466380e521de018c34f865f0d3607a40d68d6505ca010c03b8195031e36c4348833d1a0a0cdc6da829b0d1227ea01ec083070a00f401c802121de018c087831706b20acc05a4317a07e44c486942b3861e0d645cb919b25821a64297848f1b4646644ff410f807a01941e48cc481070084877803d0792361a01ec1fb0072008487790e500c61a7c074808324c200f408781e9035a0b14172804321a601dc0af8359238e08948f487530fe61c84159847f1a46486c02c91ea856707ec6968059249d06b607491b4821f0e1403286650d361a646658cd50bd6192c2df860a807b00e4074802121de018c032869f0cbe1a6466181e91ac206b402190d300ee346c0af818f00b203cc90c91eb067a0d64680871d007a0cdc3ff8af515f61c5c0d4810e835b008401c806521de330c0f480e906021a7c18b4083807203a401090ef00c6019432f869b0d32020c6e98ccb1b1e0aac1c2804321a601dc69181951b9e1a4490d83590d122dda041c021007203a41808063010606b4155804321a60d6413d82b30651123e1a5927e85571a7423282aa862f0b9419142ab81d20c0487780630d3e07a417283270556006c13b82b3a3c6031a155c6650cbe07a42d580e900c61a7433390d300ee0d640ca818f238e13042108029082107a60318047175a434c1ac41ad870a06b40328cc903d20f640328cc919a601741c282f501d20c0487790e50cbe199434b8699064647341628cbf0b5608a48f487530fe61e1c20b85b10c7212148108a150b9a2f220f4c065199a03a434e8699196a11942288bb505564082041c021007243bc032869d198636440418045008e010c8988ae7009234046b0846519ca362c22881cb1b2e168c4cb408380ca43bc6618d8d01d2018c32f869b0cce434c03b8d1b032a48646c9869109ce0d64267911f171500e604180392381020e01c80830d6106ce1168258816b0f2405a4083804200e40d990ef010618441c282b3062e123c34e86970d3602fc0f4448fa1de1a6c308831700c61a7434b866700ee) (q (ReplayFast.packedGroup 6 0x192a43bc0f9037921962a7853490bf0ffc23448438cbe1e6a096c12d076920e62cc8597005520ae27d84a707ce11a21c6c891071a1b342f88892871b20ac432838d0bf6224a415c38d1126210c3df86dd1056222434b853d0bfa17e441c888f10be19bc356485f80f601f41ce83a110ed0e3641588890c96242c44888650a7a0e3232cc31f23ad0e3642187bb0d821efc36e869700f601fc03e86050bde17dc2f986591072223c1c6866f10be25fe1ce86ac91a718a406348439086220a10bc217018d074e08681d29103224c2f88890908720ac444884300f601fc41d85350a6e21b42a4849910f621762828582908701ec03f853b11a520ae421882b0ed61b1c440807b00fe150c469482b90862174415854510ca242e2fa889091a7220c41d886c90bb2174399907300f601f446983a70716217c1dc885506d241e444a48d380f601fc24785490a6a220a421c9851216217c4bf882b0d2e01ec03e866f0d5a234c41c83a110860cb442e838d13031d8c399490b8d2e2604447866f0d5a0e74485497f92fe261644789818be622424bfc6970cde1ab41d2890b9072234e2fb889091031b0c42e882a90ef217c4218861865a0e3242ec07b00f2074610581d09077125c29b480786120e441e3480380b61e2c89190bd2256002c13346b981c2031a30ac6ab08c116ee2dd86b90c2920061c283b68fff111422483db20651fee1ec87f3882e1fc6670806c8fdf016426a87112096053237fc03700b203343f6808321be1bfa3f6c1cd0109033e0678455007602823f4c53f03dd1f9e67092268fcb010c04e418981fa06223f0c34b0289162e29385858b161a8c2c247dd8aaa088212ec66b208600ac2cb825c8fb3055c0ae84df03411f5e068803b08b202222f1c6890bc51f1636787c48fab0c1406347d38b3e19aa3e8d20508291f261d1833c815f01f417a8385015d1f1e366864a8f8b14343e1c55f0b051f0681e85828f7b189c25f47b3844e48bc15682648f5f0c0c1df47a987860e7c82747a1869209023ccc061018d1e5e2a086ac8f2b0e140fd81ae8f230cf409e478f8a0e126c84d478d81ee05723c3c2670f07004c20b4637890a18da3bfc311207518de35f86368efb0d343084387865a0e1a3bdc57504211de682182588ee70bb42da864320a2099a3b8c4d5029918de18886368edf0d1c1df476d8d7e15b23a9c3bf062212fa3a8c5b70e9f0f5420b474b81ee055a3a4c3ff20bd1aee18886bb07850b7602680e105ba07860f0809a8e8f1afc18883c48e870c440634741a1be184239fc17b00d11cee03484930c211ce6365902c8e6b1b3c80c418f81ca063c02290cc8e5f057c921472ba2d601b2121c0630485028603c80a08687016c1a1472980b62b32165c07f059501be23a806e8e470174874472183e6437238ec12520451c6603e91e88e2f11c4880471380ba45d2388c47722291c3e34c9058810707cc041470d83e649b2385c46f25751c1e336902e80db015c036406980ae01a20d7c07b035d099602d8264811301e404442b180fa0ac20d8c07b036106de03d81b68833017420c441780ba105a042c079010910e603f8438882b017420a441d80ba107220dc05d083509a602d826884db016c136426780b6099a135c05b04d5053602c814c828f01640a3414980b205220a5c0590295051602c8144886f01fc21b408780f2021a15ac07d056910ee03f843a81e319b407847038ff61fb2380c7fb0f5d1bde4018734802b1fcc00a46e78fe61f5a372c7ff24891b8e3ff87e08dc31dec3bc46dd8ef61db236dc77b0e751b263e987d08d8f1f4c3de46c58fa61ea2361c7d30e711b063f487dc8d731fa43ea46b18ee61f2234ac7730f411a463e387e68d1f1f1c3ec468d8fca1eca32fc8010efd197640087408c2f1fc432e46158fde197200ac6e10029090602d82408c2303cc02c90da8c17037c02190cc8bcb018c8e345af80be434a2d6c697213916ae1cd90808b5319b482e45558cda1a52263c66f0b550d06339834084eb018c13a427d80c609f213cc06304f109de031827684f7018c13d44c58d2e1b22261c6970d8d130634b86c2897f1a5c360448f8d2e1b1223fc6710981055e030815682b701840ad415d80c205720acc06102b110fe33785ae886b19bc2d644338ce2131a217c67109850f9633884be876b19c426243458ce60d1219ec67306790ece1d1901687331a641cc43938d320e4a19fc42d01150cde23792de862f19cc82342d180c64022032c06519a10ace0328cce85570194665428580ca332211dc065198908360328cc283d3019465e41e780ca32e20f2c065196906d60328cd2835b0ffc230418980c206240ab416383ce1aac0f2410f87420b7a078c5130d1902e62c0821e816b1f1c3b840a9869a1b7a045d0c10041019e3b987968073011c82a4021807200849608dac804300840d1823b06b2298c01c80650d3201fc05490d911b6070c0e281d7004a007c0338cfd198e366c6748d0500b203940678037011643bc6c485eb059236dc042830f05a21c0c063827d1b561fcc24285b10f0e44546d9408b804202a486c806719d2236c0eb8d05006e068c67e80590072366c34c81c3004a071403f823b06b2199434b869b1aea0d34143808b1b120b0c1858db70c9a17046da864301e22ec2045c2ed019e42fc164870680cf) (ReplayFast.packedGroup 6 0x1a0433c867d195533f62ca85be99f7039c194470fa09e0b4c3874cf9821a21ea67bc57509211f9606f87e499eb19ac1ef8cf38b3a00aa558c67515621aca677c23320c11ca617c83490e5133a602085a307dd333625f83c2937b0e84666463181d2086c1118323065214fc1d289bc8c5f18bc062863090eb37c40b78e7890d313cc27b84f91841219e43a886909ea219a43ac4fb09e221d23c9c5b90f2507660ec809c84ff089c13f42d7871e0b5a5c0d1e50eaa2e02510c3471441339e252866a99ab07340e38e42999f147410d4cc5a0be19a41da45578aae1ac43934bc98cd213aa377c6ef0d152f1611583428f670bcc89f433f85061eca13fc27f19890aae19f82aa910f1fdc3d284ae90f31e248919049225600240a348538b2a131a40ec66909cd1c8e17c928c8cbb07cc70a457b8af63c5c0e58e468af707340e38e3e8957437c0a243518cea1aca0bbc0bb02be088c0bb417599d2144c43c835102de0d4405d887902be088c67484ed0af6017c32e872302ea147c212881d07ce33543428495179212aa391c0d70186018c0308ed31daa3b34763856b052211bc2db87230fe6214c13347f3802600143f9465d8af60d4406b80bb10f2057c11180c300c6018432e8ed31daa3b34763856b052211bc2db872304d6214e17d82f91dae1afc76543518186018402f8351178a37da1a8c0bb10f2057c1118ce909da018c02f8ccf068e050c43a8cd50a3e10944438e031bf637fc1f385b7069e0d444298ce71bf9333e05d887902be088c061805f199e2f147004ccf90f21976665865c978b16a42b548798b52332c06083c519d2030c03180610a2614ac2b5882710360ebc5e2486b840a065a0bbc06100be05da429c85310d621e424a8143199d33b624a84a699d3017c2144ce78e8e1712672c06119c7126c2734bc380c2017c7088df7099e383a443c0bb00be057c10782231c0115ee2bd869282ef20dc443817702d637b2443c061106e017c6f981651bdd20de0be817b02de39ca410c26d106e05322bdc8210a3e16a406185130ad613b46658ce319ca030c2b5806100be214c443886b10f22f0c24a82050af533960318ffb1fc616dc7c248218a562082671c0c30182018c83c85c50da218d2410cccb103620842d4882709da0ebc33f8cdd901e1b242bb46e18dc2204244bc3a5112d197610788508af715ec32e906499ab083c43a4cd38c421712668c2d30645207640e820f10d1333e26c9069094d3336127833c9997018c030835a999316542e1465d8f5a1f2a122c2270f0a1e2c32e90bd0d1e091413483630bc1331e37c8789250a1052662c2ed068502a60b780a899871c8c1334cc185860af465fc39d07291e4e17d82668e57122c395879c8f031e043c947bd8d9a1ef265ec8ad06e6226a65dc30d25a532e605f80bd0d7e18e265bc3db088132d61cf901c836f14bc0db4ca983f203cc0a64ca581c2076404d4c6d83fe03bc0b287e098d71284630c3e30cd5316e0c1815898b307fc0a64c3786f20dc44fd4c07874a07ac8d787e897ef120c1f1844290bb157c367885c97bf085c5ef4bf1865e06a48354bed8c4212fa5f4c6770d152f8e24d866a97c3147c84d4bdf8a7e16225ebc6750d152f4e2ca905e979f045c10d45318a9e14c25e5c3f5080e00aa03bc01900ed013e02780a297931e8c3d684d8976b04245da4bc7978e38ec2268e36978f114422a8ef4978b3bbc1a68f829787050c769817d1bed143e287902c977b15142324bb98c0a1ad25dbc53b0a0a26625dac49509e612a228bc51720591fee23a87fa97633a6c0e58e5c975b1a247974ba78a9e14ca5d1c1cd038e39025d0c1cb1c952e5e183823304ed2e3e2498144971b0c045c4c22d04ed2e1e11b866a9707401c27a854b0f6e1f342bc4b8180fa0bac8524b7f8b0215aa5bec5b908352dee03f84770dc92de617c8203225506ee1c881ba96eb19ec35a4b7385fe0b4c11782ba96e3009c551900d026920164028e0d051a3e025b7c0e5008e4332402c2a1050e0a7c70547f5900a1fd23f3c7e7082905c671681711c292db65c4853295cf038471547f188de1fc420d4acd88a2021a564c05102712b0618480c6955b03bc0798e168e2b016438a4aa580aa00aa551c59b0cd52a8605f80bd0d7e18d2543c09305c508a61758229058e0ac253fc47d0b66105a531c0fd02b929761d184da94430e4418483be86570e448314325865602f419248978a8a02640f745558a52155244ac49509de12a243dc49510f522262a88883a37222062bc86c9101d21ee27791b909521e9c405486d875e19fa42ac5d90d1520c629d86ac827b1b4483c4137827a006409b438d871a20c444a88550da2220242ac831205a2252411c3e50a3719a482f438d910613b44188895071a225c03d807f14422224294850f0a36208c43d886d0cfa12542a9883b0f721b1c380880f09b21adc09f8143074e0d6442a4a21871a225c2768831112a01ec03f854f10ca1edc3e68579041e14ac4114a1b8cda1b443564a15879615e24ffc3fd076914e62a9853893af026423449d5849e0d124e5c403138f126c21749c1880610ca3e0c0e90f8126f636a86ac93771b542c64999893611fa418c37b1061263e28c83e49317054c1ac4987849e0c5a4c2c3ad0715242e2cc905e9127054c28a84e49123100c82f488f8d4a))) (q (ReplayFast.packedGroup 6 0x2d9c5b182b9056e2c0c6a883a715ca33f45ae4ae58c1a173c5724d5186d22c046608c8386b22ebe07e81bc960713c46418b3b0cd212842518d7c922f2da42f88b648e6b245c1b98735122e17c45d78b029a0f401c83a889496072c0c2624baf87720d7c5d74b038906341c22483db17a5245e39a89171aa213141dc83690be22c0a48bc5f116d11cd634c839d0cde1cd448b83730d320e743378735122e270c2628d518cde1a642418d07089216541f0866a93870ee46c049178cde1a642168b4d16ca25e41058dad122e270c26249178772245a4e1c483138531ae0ea84af18d52d5e2f88d8316ad34fe2418634990713b427884e3167531ae6998d831a7d2d5e2f98b56938731ac22447b58892008c56041d5895e369405f848320f207541ff8d608db7068c65f41d58da608843518b39085a36f4234808103aa34cc6a78d4b193a17c42f989b518ca04343da41d59a66352464c89c31b0e37444be87bf0db63544086820b03a9270e4e18c8318de35c43dac20b12fa1ed40ea4dbd8da610b41f38dc71a66353c6a58c9d0be217cc4da8c65021a36f26e3cd331b8e30bc60e8c33182e26842a7820b1ee63d943208f709b8f35bc1f38c991b8e372c6e8c5f918c5372e4be84970f721e9c256810d1aa1371e6378d711b7b25f424b907509593586212843f008e35826d9c05d014136966d290789b63144c2714da58d4611241ed84690126112415b92a49b4319b46d84d71938604346174d6d86de0d7c5074d619b66108269bd0cd084533e6336869918d52ce633686cb097e120c22483e107c636c2257cda1090612bc351864a934f0dbc537497d892e14c24bac54f0c1e35824aac02b10ab128c33544af890610f406187bd095e211e36a864a895f193c16a84690d320e7450d82b7085a35b442a895507fe0f9c2f98d6b1ae212bc65f83a7078a36ec67c8846895f068c07e84af09da13bc27d84e9189512be25789a7092e36f441d49558d320e7450d8da890ab0b542348699073a286c15b83ff07ce351c6df8855078a36ec6d2485587ce351c6df8cbf0346404407e84eb12ea34dc59c897d12e625ec4bb895510aa20ea6dfcb45169a2d945b3849709f614c46ded075094d35b616a8469057235b26cfc0f706b52d3e4f8837b169d25f65a4897d167e367c5b54dbb894605542754db786e631c26d2cb391b49215633a88549b43112401186591b4136ce212852b219936c634c866a9b4336c416c8da09b630e742248023056e0b9c04980c69b5f183c7b94975967225d26d6cb45169a2d945c18b3a9b57037495b4da986de0dcc53e4da786f627ca6d2c97b1b470dec4aa4855a0e221526d0c44907b6368259cc5f316862d2c5ac8d9f1671368623486a30ca5367e1058b829b3b0dec4f84d9b86e6319a6ccc6d50b11365e366848e9b2b17cc5a54be586122f7a5eccbe50bf22f620adc15b033d364e1af885689871b3426147db8fb63642597cb2f165936462c9860f0bdd32762f98c9c9b1f0eb45ee4d8d845e10d2441c55109de0eb410588829b170dcc5ee46c58d8a1ff45eb4d89875a0e1a292c5250b05361e2fc8c7a9b0b08bc2634d8386e6359e2f98d66989317cc2f88c489ab3025c6ac4d8186be2eaa67cc373136e33e46254d7d9afa00aa406c80d0d6935fe1b48afe9afb103412884349af70ffc2124bef86e62fba69ac373186932be69a8b64908f0dcc64f4845908a17c44234c99993217e465747db8e061f6a6bcc37b13f12dd63068b749ae735cc1b98c849aeb0ffc21a4d738be635c61b98c7e9adf31ec2fc8c829adb10040154ab18b6e2ac2597c5f1165d35ae1b98c289ad30dcc6184c9d8be232726b3c5f1193535960cd841f032d12be08684ae9ac3082c7b94d519aa217e44d94d5f96ca245e1b48b008f5713d448b44af895e1eac36d8d5d8416073a6acc40108d135462f885f31369353e2f88d4d8be631f26a5c5f10be6309a6a4cc2f0bf230926a3cb2b0be62cb246ec8f106d223726a0c9b30bf2270a4e2c373138934fe1b98d3b995a17e464b4d39961a26145b34d3789f613bc59e4b0786d22c1a69ac37b13ed34ce6998b550be22d5a699c5f90be62d8a420c8410be62112395c0d70e55301e29f8c06815f07ec0574cc781ae331a054c28d01512de602d8b788fe3035c3f847ef84021fba400c2f510011dce145877280df035c03741b783fa06da61bc37d186d2f8e3388be296fb11f45be4d318606187a3f6c0370fd91f860ff87e08a73126429c4d2f8daa194a38cc2f50e311c5e06d87168e270bdc389471180ba1c424c7c53b131d34b62a289d68107016404147078da61c1a16bc30905ad143e369850e97db1b345f64d1f860e406a68ec3db0769346e06284429a3316e46614d178a5640b2688c50707c934361d384c08fe71454274473f87360e4a392c30104f51be6012801904b5078607081e0855b08b413c42698fe609a2135c0d5198500c61a6816f051a03bc01886f9028a02cc052826b055a01a237cc031051a1c9482490bd0df209ac053873e9a13011c8f8478d87aa10620adc15b0f1a0682683c483061618ca661c7f31985341624286bf0ad1340e1be837311bd335666a8d030bf617e45fe4d0399aa32542ff8c0899ab17c42fa85f317fd2ec65d88f2c974333545d08f1c906f20dc6fa81651be1340629d847e99ff) (q (ReplayFast.packedGroup 6 0x47c1098769038607b40f582050f7208540c8818309d2130c1c382371a950e1e153842d165a2f0460e8c171822401c5c187bf18621b742578387075a30ca261c0990a8a0e943b481c303da07ac3dc8183032213a410a84c30a62149404c8545074a1da40e181ed020a08dc64e85f10be6353c6248bdb075a21ea3dccac902720b9c00d90f48ed3009401382c30da70314224452586e61b4c11b85251a751b4e153929d0da608dc21689d71add1b4e5e68c6f18e60eb41c386dd10222dd42fc8c6919fa318a298c373095e14c411b8d668a730dbc5404531895e08dc69d45258a8a1b4c29244c3846e34ca109c11f0426130c1b98237165e2c3461844c3846e351a11fc37b13d5084e0ea811f047e0dcc11b8212881b0dbc5424213885a0e9404c840d0426130c29885f3165e31fc57c8c9e8a6308dc59789b0847f0e9404c840d0426130c2168531047e14e441585f3046e2d2a29cc5f3046e2d6a11fc237047d14c61d28099081a084c2f98237165e2d62206c5450ffe366406282150586006c01281c3027207b2109c21306e6130c20682a7085a14c45978be7190a0eb44be9077070d14c65978cb0881b2cbc6384213898602641d28545085a2cbc3dd8b650ffe1f6c062885a823f07543b4821306e614c408f8d4b081a1f7c61a411f8a621da415c80230a722194206811f0be20dc44a746c186e2254a29cc5310d320e942a2842d112e1b0424b8c9d0be214e45858d4d0be6153c4be87b90d8e1edc3d3880f0f9a271443684ed09fa13bc5ce89451606312244bcb391acd14e62f98c9a8a6314c41b987688a6314c43b482b9004610344328b3b023f085444b811f022614e40154865874a0ae404c898c881b15141d28699057202640118b0b0819008e011891e8a631da429888651a921a641d28545085a275c6b78b0b1a752cee1b8894c961719b436986ac93af125c64c854f12fa1ee436387b70f4e203c3e689c509fa13bc43689d70bf2250c6238a571735275e4a58c5114ae2ea24dcc4a10055219663185f918dd14c659c85ef10ca3602109c1d50ed20ae404c83a50a8a267c109853113720dcc1d285450d32286c4eb8b0b161b17cc6144b0b8bde1a642f983a50a8a286c2168af9108e31fa57cc4970a9e25f43dc86c70f6e1e9c40787cd10da2e7c4e284fd09de251c6258a5782a61fca4ebc5f3193d26e615c899f06e60e942a28699143626c62f98c668a6307542a283a50132084c34c8a1b0ed226c46b485ef108e0dcc24b83a50a8a1a6450d842d190a32c42a785310f721b1c3db87a7101e1f344368bab137227162bc84a9040a041444b49b989da13f4277894d1606314a4d8c545074a1a6450d8db70ed110362068d2c8fb71f6c0f549a986d22be23dac36915f5084e6cb87bd072211243da81ed03d6009c00e82130271267e2a283a50d3219bc35680990daa263669683f9081a247e06184488ff30f8c22447bb8f762cb23b4c7f90ed121961dc84c4881b15141fc840d089200ac05f81b903da07ac08982228ff30ffc69647698d3202641d28545085a351c11f87f90be61da46998b5b14362d644158b4b1b320854420c37d11d120ae24b854512fa1ee43d3882a8ff31da46998699074a15142168a1b16ca1eec6cc87db842a0df447647bb8a8a36fc1f389d68ed321042f78d330d9a1ef43afc6590ca117be24184490a730f6c696423f968a17cc5a141d583aa0a9c21685ef047e14e43b482370be617c461389b50ebe2f6a3b4c2370d8317cc2f88c648a7307542f7823f0a721b0411b8d408d8308fc153842d046e2f640d488610ed61b1c41d8d488a7307542f7823f18de17e411b8c62847f4a748e582a7085a08dc261823f0be614e43dd8bbf1856267c0d488610ed21b046c885c518451eee11b84c3047e10b415385f30a724a748e584970f7626e44c6832d0fb617144d847db8b2619ec3ed47bb885a0a9c2f9875f165e362a29ccb2f1b3508fe2618237054e10b411f87bb178230cc4d081a910c21dac36186c70a7221946088c1d0a7a1b546cc8583040a144448f81ce8f7708dc261823f054e2cbc4e2842d237e1d7e0d4883b20ee218211fc2a7179a26a460b8c6318e60434196823f0ebe1d8c6c4423f867208fc52b44c3a53a1b342618309199917be0ea85ef046f08dc16180c508921c0e1f183db20bd08de11b8d848bdf472c153842d1a8e34d469985ef0e0617cc5858b4312ee2d6c0d4883b0f7e1b741c591a3074e0d5c57f4703961a2d144bc870303521efc36e8d388e072c345a28c6b12f117be3668bed0e0617cc5858b4312ee2d4c0d4859310761eec3df86c10dba17bc1c586051a191c0e5868b5516ca2d144bc8b5d0352125c2c785cb0cee20ec3dc87bf0ff21c0c36e8be9065e0e2c27884ff16020e9c59d898b11d934d65978d3298d706a441d4b2f8da22cbc17f8652965f1b441618029108b112439ac4830c9512be365848f097e0c2494d41d5895e075442287351a6a0dcc3efc5f118611cd642284af03aa31ac39a83730fbd2c0e0a984e88fbf0adc69f82a70fbe17c46d4480d8cd2138a3efc42d195a32cc63a86db19fa329a36dc67b0c1e364436d86c1074e203236dcd910fbe1b1c36d883a908b12bc59784af03aa31ac48b88450be22c0a6a8c3ff17a52c0e1bd900b15cb0ffc21f48458e6a245c42282b71a7e) (ReplayFast.packedGroup 6 0x26ca39ac1d10d9a25fc0f08da91abd1b6e34c87bd088a075436d42a7892a30f20f0c1e103a21b3442241e183a21b344bf81e103aa2a442f98a9a83ab008c1ce87bd1b2e0eec0ea87de8123151404841e183a21b3439a41d18fb625f40f087db0da219b415381d1142a259430089b2942b20ac39a41d183a21f6a4fdc5991b1927a64fd86b28fb707842f7cda9195d07860f082a70fb617bc4bec703162611222f7c6d10cda17bc41585f316e920ae34c8cb48fb707840e8c6d10cda1f6c2f7854503a117be368873483c317bc41586d512fa14f46cc81e10906211a0f0c02308921ffc00e80e103c2329404d904f17ca0e524cfc37d11e525f64be882a8bdf20ac36a897d03a217bc325497d8daa1cd639a8444905720ac4cf87030892120c67e89e9085a2854546897d0bee2b6a4bec97d0a9e1b1c40789a70bee2baa546c5f715a528562168373151a2a3c4be854f142a1b1c5b0880f134d2a3e2fb8a8e942b13ec4be854f0d8e1edc40787cd142a4212546c5f7151927a64f48373158527a62fb8a98933f267c41549a78c1e19ec359499f8046267c08fc11f03a1267e223802913d1047e1ce899f023e026412482e4905720ac5488373179920ae41583730be6269a50dc36f14b520ae50d891f105617cc5ac482b885a074404c8ac510563672562c37b13dd286e50d840d86e6103250dc5f316b524d61bd89fc854f24d41538703088e11240e287350d462e0a153c2a7126a1a645a78a1b162611241f08687085a1b6c5b28601021a2b3c56b8d071b622b1236dcb130db6111250dc37315de180464b4935838a008c0e884470052009c4e281c503a2111c15383e307c224d46d08da892eb17fc5aa48458e06211236dc53d14363662153c1c50db607445e082a70e06112405f848316261cd467e86d504422b0c2fb8aeb15b625d45694ac38bee2bca153cbc1038a1b6c0e882a70d322b0c29e8d99179a286e29e8b131436112459187fe958704345e785f3085a2d5c2fb8acb15aa341c0788ac2979f1b445e6c5f316ad2f061b982a68db7111422380c50052009c5e082bd0906071436d4bc1888e009c014844509060a9c01183730c961b444e28a86964700740f04a938a7a160a36dc88f09850a9e0e282a703a207142fb8a9115322a343818449017e120c39a8cfd0daa2a4c54782210416153c7b942a7838a10b422284470906009c2fa891f15122c8c58a8cfd073a2c6c36d82a709852c06347878a84c71544359425786e6260a11ecb5d16022a545aa865304ae27dc392823d0b9a098c7bb4bbfa3f6194a5dcd20b0ca52e0e1ff8469230e35ea12ec66f07fe11a482f843f0cd2013412e4b758bee258a54ec60106be2a725b2c13d192d2a6e2fb8a9a96af17dc5714b4f952a18045aa4b4d99de0d5a549ca9315312a462f985f715212cae2f98b2a95370d7c54d4b0d961a2cba5a5c3e118c12d162fa85f7156d2a262fb85f515112d0e368864a96772ee43254b398906031a597cb2f0c0217fc5594b2f95be180c5fe4b1995de180c6054b138da21cd2586c5f50be617dc5574b0b952a180c58e4b03809a02724d4d05f04b5225e4d48897166126a61b989a895f30d7c5cc4865969e0dcc4324ac98dee25ea4bbc977192d2a1e2fa85f3180127fe2fa8b2293f7181432549e9804e27124ebc5f5162527165e5905f087e0f8c128802a93870dbc51749b186f627a24c6cbcb20bd25fe1dc848e92f32c642fa8b548f9f15443e749778bfe302a4a9c699154524d65aa85ff1639247e2fa85f3163122ae21080490851074608f839d03a21a8c1c980230c96120c18887de912f0d7c5c2486586de299a42fc35f1729074608f839d03a2413a3bac9fb06ca2c120e8c1d1037a009c224848310be116c3279145087d11761ce839283a3047c1ce81d108ba1da617286f9098514961ce84c3837a413a0e8c11f03a21b546cc8583072e1da4293821a83a30e7408f904f0d320e7450d811f0346130c0de802708920e4c06287bd074e0f146dd80270892120c08f842d0a4a35cc216811f004e11242418525004a193c189825b05ca02040e883730def0dbc4b045258a4a365429280250c9e0c4c12d82e5010207442f9897683a3082c0e883d10dee1dd242dc3110ca11f7e32c8a87018d1f6e34c897e8f7f1a5c33546d78416081c49a465584163daa11bc2370a82008c04b839d0572026425d81ed1a5912ee80683e508fe0f6c08dc11b005507b61ed84bb005606e40f64237846e0e1e2a0840908d20b6421f4237870e0ae40118097201a08dc3ed8b56870f0ae41c385190046025c806854107ca11fc2c283db089200ac05f8bce870f19543c783870a8219c434c839d0d5a10b43df87db0dae14843ef8cbf06e6270a3efcb4d12f223b41048dac8fb70ae40118097201a2f823dfc2b90046025c806909a8cab0ae40118097201a08da205c02b0266347204bc5410816025c23442d58caa1ada11bc54107fa11a416a8097046e009c22487bb8906193a3dcc20b11550e1e15c80230986403426183868ed306f405f8531804e1122292cb4d12f2082c6d644c3803206f2096c541081604b21c3c541070d12be1fe8d2c870f08dc07c89fe846f15041fe909b076a14840994213821a341a0eac2b70d32008c3de844907c20f8c1ed866b018e1a9c0498468823f07542a283a50132)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3413b4c07862218e25fec37b06fa23225abc37b06d2284a153cb57054e30625f0cbe1203d2fce3cc835a967b2cf41b78a4e97d3129c24a86d2847f0dcc11f4be786b62f9607f866a97c3046426d4bbd86e627325d3c119005525d603180c112e927f60a7819893cf02f405f8638933f0c3c13b46d386e61b4a49ac551187922361b9837b13cd221644688850a9621fa499c87109de21fa206c40d126924be04c8bbc8d831b041b9899e924f0dc44fe4925924a24bc2a98926925b24cc2a5892c867f0bb419f4965974e30dc4b248b3986e0dec4594bd997b20d941b388c697b324141bc8a10916b0df41b4837b11692b5e51f836f1661201640282a505420a3c70449e595ae27941b388b2979f03ec3354935926a2daa55cc54508cd25d603087db87860d5210bc217018e023c60346778cee313a3bac8d10fb61dd2468c37312e913e627c8920887b3a9c3ff843d2081233e46784f109fe2342467cab909f2233a5e6cabf158e13cc46c48dd8d0e0df446e4bc1831e108a5d9c67b18992e9e61b88f0970702f41e246c18d822daa5c0c43117e52cee33a880916752dd6286842696db0c0c1e24b658a4e26ea3e1c6cf0f852d866c988488d6719f426c86b296b702fc2b645298a5240b21ddc3bb0c5213025abc497093230525aac22f211d2d3e32490b6969b19ac5a2c59b19e5247e0ed802a8f6313fc45e44d98f6213623efc7df123d2cfe2838998966b166c2e14a0786d2281a583c373160d2cbe1e28311061a1712596cb6b06be2eca595c4a115452c8e57185f7192d1ed61b987b496371b34585485f90be2d1a577c6010be62bba58cc2eb17012c5606e864505e242da589c5cb0bb22982585c6210c952be627f84f1124d2bb633e84990aa62db435b488191021ada04ac0950be217dc2f98ae08dc31b841e84aeb8a9e154461d49258a9e15444924adf86e224ca56bc37106be0dbc45a4ad38c1e44ba47cc37106be23e2274c56309d12b3e2418b4b08912b1601484a49587194c01c8424956714ac39c4a9d8942407a54dc4a10f7d27a640489e8953317d46064a9589021112548c4a10cd52a363d38a8d09512a3e8398532951b041426d49e98cfa15444f445e18d1e1782545cd5103a12a2636880f0942b120422149ff8c4e192a4fdc5950869275e5448b0a938b125c29949b382a60d724bec66f0b2a19aa4bbc497174d25d61b4837b13c925be62f8497184125961b788c691bb1f7c46e491f91e20d9c582490b92162d242a58b3e921715442a78b34908b176c2e98b5e9083126c3df482b817e15923efc37306be0dc448247db86be0dbc50847cf893634420e8c1d10bea17dc2f88ab4812f025c63785f715a1025e2f88096823f047c2fb85f115e11da65a28b188e6b154427a8cdd06a11c0e29084328db70dcc57c452388062f4a257d04304a90e4e1dc8394870f0ee41c9425d8a561a4a124c4ed0d2508f627787ce846f461c21242138d3233d20eac3db088d07460e885fb0bfa2aca0e8cc090c062bb208fccad0bfa2bba04bc5fd159d025604a85fd0bf22b7a04acc950c022bb2011c1d10046025c58e809512e9025e01184450906074404a8373168625da04ac0950046075204ac023088e07443818b2e8047074408f8541012a084c5aa8601152a0e7404b82370492008c11e4249823e07442578a948427047c0e8825d1b51025608f8541081202541ce80971a5a008c1c386da8047008c12482b920190256204821312160252205c69917c5097601186d10ce215044158b13089200a4013801d07c20f6c205852307c9074608f81d10da2425a0f6c3010c99075622380270052008c4e241d183aa07442238703150d075608f81ed095e07b408f81d103aa17cc12e44c3969a0e4a12ec11f093e047c0e8854100461a6412e8b5683ab07545e641db8b3a19aa0eac39f0a8210240ea83b508d2076c82741ed8be6047c0f6823704920e742a0823d847a1b6a22dc5530a9e310a11ec40904790e1e1c3811e83db047c0e8821316ad07461b981ed03a21b344bf84470be61c0c6bf41d183da111408f86710d3207442f9837303da111c1ed83e307c2047c22d8543076a048c82f884088b70dcc0f68445090602fc11089ff0bea247c58a896f162e33f4105854f1b5e2c6a0f6c11f03da009422d839d057212bc261445b83da047c1b98a91004a1504011869904b907b608f85410046116c04b8735013207b42344735823e116c11b85410046025c806839d0e6a08f436d47358a82008c04b900d073a102436dc52507691b4e1bd89ec8a4b130c07c904e88b7047c1b9845b012a2a4225dd04f20ae0e5204ac39f0a82102438181d508d2112482780950372411222dc11f06e6084c54841d18a761b540e8839f0d59092624f852483ab1c0c36981d483db0e7c0f684ba83a314ec0e8423d873a116c3b442138a82211420487030d4a11a422480c5017e075404d8019098507862cc8249098d074636a80bf1b32333c2c1411f83c2074408f8c31023e07441b98b2c823f047c0f0cb1308920f841f18da083ab27ec15e411f83a207540f0821306e6047c2fb8abe84271c0c22341e18be607446b581d583a207544eb811f0bee2a2a0eacb2b03a30744366884503c20744366897f17da10b439a866d0f7a1b6c224844519f20754415823d153a318c63d8c470426) (ReplayFast.packedGroup 6 0x13c42544ba19742324228dc4030a36263a29fc53f18f5362e20187ce9b131a1c4594d8782b20d626c2c2f510f1360e36a8b0a94eb15ec53a4d819c36168c712421183920842388d123082d069638881a5036d35fe35586a507fe11a421f91450ca5076e34b81da9afb0b94071809c9ae335c44a346a18d42194a6b9c0ef029135c62fc894e9adf07fc0a345638ac61ef26b5c6a1207935a624285be923b306c280891c926f13ec27f89369347268c085897a8f83055c012827c8d4f1a9c35087c0937731c432547c19a5e1f044dd4d61861e031a49fc36f16b124b610c858c924b2494496893e9abf0f842244d4f979e00aa6a6c67106b62f9c5f181589a970ae41cb4d49849e214a6a3c54108120f92638c48518e135060fc81fd1e1d1e060fc81f103fa3b4a35bc46f08e63eaa26cc67d09b21ada21cc4950cfa46e42a884ef09b10f5e35582e2813f0f5c21c878107dd010e021809e986f30dc1ed80208a0b2edc29d850500a60f9269fc48519e9150e2a183b49a7319cc26d869f0cd534d67a283c91e9134761e58fc69a3301f403d8f269a2308b41a9830d04e9343623e8d189a0f07d406d92829a0315042194a7594ea389a648ce2d1d0607247464a759d0e072473f45c994ea1722647c1cd03963c822e4cc9114de2a042e48a7694eb323c53a8a6d0b9e29a253ac5cb0baa29d2647c5d30bb2176c64744af808e12ba648cd01193617446484d018b9a175c6534bcd80662f3267fc2a3248533e6019922699eb0c4431a4ce99d7213547544bcd852a01a25e1c3d908ea105a5b0c5191a012ace19783889353011c4d44ab191ce238c2a888f28ef7036c3bd4aa384660c1c13a4a2b82ee011c05e90cc935f03f40ac493381ca088a122c5b7048a105a467c803082e22be00680130685221644289af040e24fa442c20f041622ba43fc5fd0bee186243ec30f04f521ce0a9819e90e318842df486788da1232427c6a520f12126015811509b520fe1cd83448d8b125427886c5095107960f28c18907b04a4290842e905304bc52e4827919e2f32412c6731545207e355847e902f128c273477180aa30ea32ad0770a6509ae176826a8c3717ec515436d8be217d4516436381ba186a1b0c0572469077e06e831d091a1a543ae41d784aa32bc8314177845a09d20b2c44d19d104e623a83d90829048e1008770819700c4091806300c20dcc1af835b10ad00c60658ab30061048e665883d019600c41b48ab31091032e01880cb0246332c41e41238062032c40b836d0b522122065cccb06c6032c1b085a91049032e2d488568187035403640318062018c030837306d20d6c41e40318062030c43e80cb003e005c28f852b0271032e061887d006205dc295881e818720bc0618849109615440ba40c381860d8406180cb105e05d4665885081972124665836110ad030e06180cb00c601841ad8b60819714ac01840c383ae20ba018c0c30ad620bc030805f01960674018812302ca075e412885902e9059627b81648247018402f819d02ee207a018c06100be0674018881f0a020592018c06100be067403184f502ca209c42c8bc31fd23e1c7848e7b110a00c2065c123019621fc4258105105e018c030805f003e005c4998871027222543d287cd033e08142bc835f06b62142065c0c30ad620bc00f8017024604ec09c86550aa22f0c0ba886700c23c240318f8702be017c0cf828d069a075c0ef8f371cde032c017873a8cab20fc031806106b60d7c427412390e605d467a887302ea030c2b5882f0176018402f8bc30caa20a4412812319f120a627b816f1e1119561b98bc302ea20bc030884909ea3c2432a882902462ac232ac82f038a40c432a4cf98442067a67ac87d06e620fa07ac0f501de12a21b1c36306ee206a679c49509ad2ac60b78816910b16e45584873905e22142a8854f10e521664138551103d2146427855110b120be428882e91171b34260486f8f4a33b2428c36519962142433c4c910ce21bc277888a999f0c2c5c38cc0999b096c663c259196b0e8426d480183f620021ddc6cd07752ae604c8ab88fdb03343f64caf8736136a62dc0f718b5217629d885c96e300a45b842458536091243cc05921e51f9e02c88788e1b05a466390490e1a004400187e6994b011c8454c9d8a2a10a2316c62d098114a6367852899330e843564c958a3a340263dc6cf0d2e1ab2469c62711a531ce24b8109095241ec8434c71860a187a605c20b0af12ee65dc864a97af14540ce4a99953232b42fd8c0a953317c454c47f58fea2f5a33fc54f0cfd31be05e80bf0c6931ae0aa881c98d305541ad4c63829e0d6a46ec6230b7d027e06f809e87f7165c1fd905e8fbf23743ef4c6182aa0d6237ad0cb0de9313e1e18356976719d45d94c498a92161a49ac4950d65116e22d893518bd30f6222802093c7166426349c382a2040a33bccff0ced259617282e7063e0b0a459c96506e622ca32bc9c3164107961169090822308ec08881e48577195c35b403d807a0aea43ac3ad071105ee062817a841b4054181832282f702fc19141118222278c164820c82cb21d40bd81651be92e0661e8b8118a5311e8ee81ea98770f6c015414781de051a61bc449004130ce0ac835a953b19bc335866f10aa2a725d9ccff176530ae090819c97c30e8c5f04c1982a6424460bc3591813)) (q (ReplayFast.packedGroup 6 0x59470c8a6301ce0c041a3806304ee16c403990cd02be35947128e2b1c4e0f5423784170f1241240a5814509aa03b4717802b0b3635a4035429b81b636dc67b86950e4d01ce7188047009227ec02480471b02386c70a81651c3205ac14d8073117d1e661a987e88d1f03a43cc444f88de00cc2f086fd0d2a1bec34780d7089e38cc32085b3091a17fc2ef444f88de00cc2f086fd0d2a035c2418e290c8e113a6fdce151beb0d4c1bb4df380c619ac1ef80ff201a12926f7c6411c61374e0b28dd29bdb0f6420b4de986963852281d07d1409065606e864908990596718816501ca43340ca8e2d1c4e140c71541659c62012471280471c360a6c71381651c55379e2db8e269bcb03747154821879a3862007c1ff00b20d3c005912b22ca45cc007826c8017002400588209b570c343ac8e1c94ff19146d54a6383e607d43e0ce150ebb0d4c711472180fa389c02e8e31019202fc05e87211bd603940358e2b1c323884237864905d60b1c14b90b7063a07dc3ae8e2f0d2a1f0467b8e2c8e4338c40648033053a01b437986fb0e421d6c71082eb058e0c743f8c6491c551c867158a7f01d2386471580c921be430c01985b100fa336466b8e270fe21c2c26480110e4202cc17a82f71c4638cc2de8a631c2a05a426a81451c5e0d1c3a34a6386a62f940ae472180ae1c843728e1503e207d470b8e2306a6298a67cce2b14fe389c0748e1901ce37ac0b481f300fa015c71580c9017e1c3426a8cf9099238bc37986fd22d61b9434a8b0105ee388c71986370d7e18ec933856a9bbf057c0b481571c29178e2d98e3086c3132426a85e2831308040fe81f71c2a385c70c818906c237aa65cccd919ae19ac012830d00c616f413e8dbb19721dfa168d0c321be0b441a383531c2a05bc0a542d185a2389c6eec5b1083535861a3835319523852683c47124ad33862ee826880d7017c0354bc5868e0d4c5e28e148fd30f2c711439f975e1fa41cf90b896f70a9420b8ce124852c0603e82f522552a967158a7f88de389a421c3df15491f060f981f11c2a385c0c684df135d1d5e716818d24111a3620b85dd8b6e38c21b0c05d1c42037414a803300da1bcc86190cf06c2387417682270ee609947198347090a120c7178e2916f604e410081fd099238545318e1686c3388406e8295006601b437d875b0de6430c23585dd0b621a347198485090638bc714807f0272132426a84cb1c2a38b40c587c1135e0d4c70b8e2303f60d82346ce21052a03741788645172e0c741638e1e8bbb445c71484830eae38ca122c233045a0b84715846f00ba38c412285dd1c31178e0ae8e148bbb08cc11682e101ce495471583011c3e01f403182af0c760b94352839d207a27fc71783c30e2e388c34a82f51a0d168e07280e71c320f3c71043778792388a0b2c3d508de177412285a31c42037432483770b6e387418785e3090638a4226884302c9178e072805f018d178606b806c86ef2c0420b42458bba140c716841f1c4a0f540ca80e508de00e470d8d8100820a6c1228e1d219a0d0400d899f0b6227ec20b89f3117e1e2c1bb85e08bbb140c716841f1c4a0f540ca8e330c3a190471080390bc6386a281c5030bb9178e14d8ddc8bbb13b4210450381ca017c02485dd07b238a42f1850309061a342db8d611c391a36237868c8bc701242378e330b66178c346c41b099e16bc70a45e38c3a388432085b30bba004407287890f16412434785e3051e0a6c86685af1c3a386c0af8e1523ce133c1a381488bbb1a3471985b314fe19043c5868f0bc61a24147829b0bba387470d85a10fab08b4666468d81ca11bc2818417082a16dc26784cb1c3a3854717830f090a1e62281c0e500be1e2c85e85030d1a377c710468d81ca017c3ea45038f121a3407284851c5e132c2b886890a06057c8664de381ba19242484ddf818e0ba4185830f1c3e387411585b70516099a6eec5b31b0229fc580cb010bbd37660118d5f8902357a5e2c16b0c2121fe03e8bc48fc70a2c7184759850e191406e82fb0b7211f46ec87590fc621fc18e4dd98b7211f48919173082e004c3c9477381ba0bec1448d0c8b6b11bc715434388e638aa15fc347078909fe32185b5051609fc03e807b0016387c70b877307220c2416282be84ff0bb402d834304fe42dc112822b1c360b1470f82d7065612ec8314dd597ca056250ad2431bd51d5e718861d85421872371c3cd1c45187632282f101ba187418e85b308de1b8c3f1887e8dc7191417880dd0c3a0c742d986e70c02177a30ec5b305e2191406e846f0eb21d5c3ae91230dc61a5453f841b0c3a0d8c24883d307b215442258e29142a38ba6e9c3cf1c3133ee31d8cfa9ba30a3c71841ef871e0e94831408f874a023c0f748a58d9a234c32848a19142229427d88ac9b970cf426d8d9780a204d21b0c2ef06c10216068845108da365c0424dc787aa29fa6dfc66f0ce608b412d4dbd89de2b5a6dbc1f3099e052a67bc46f19ed361603e8d849b6315843de4daf86e627ca6d6c055082136a624184429b4b012c09d486780a604ea226c44d10cd36861b989f49b3b188c0634d9b989a17645244d97a3b212326cac7150fce004420a4d939b263ddc1528e049b270a6414d8e0a92b3364c107820712b1364e45e820b113136467e683cb1ecd3636201843e992319a443844a9892a) (q (ReplayFast.packedGroup 6 0xc2c70f87a1015e07f4719830f1c3a016c07e8e17060a38846f280a5018a01ec053802722e6184c89541fd84561d1405781fd1c420c0470e83031c460bfc70f8e2706921c4a115c0fd1c2e02bc0fe8e210606388c17f8e1f070a0c0470e822b018a029c0139141056a17ac2be41fd815e07f470e827f861a0dda0fec7e30686379405281fd1c46029407e8e1700f6389c2dc872883fb379413f8e30814b02bc06280bd01fa385c053801f014a07f40f881fb1c5e3864711877f02ca34c41868e331bd6388470e82891a1a389a057c0af1c520af429840af815e38cc1c7801f057a031c06482fd1c3a03f470b80a708f2389c2dc843b1c3207c4467443b819206de0b28d0d1bd502be0db82bd015e388c0138c070b62389c2be838f003e0af406380c905fa387407e8e17014e11d446781f11c3205946618dea836f0e3c00f82bd018e03240578e2305fa387402d80fd1c2e01ec05380ed004e009435f8e2f03fa112471484770ab6429412f90bd036e0e041618e1f0ede09021c7c2bd05fa38742ac8e30857b0bf470e8dd11c4e0bf470e82f7057a387c235805b01fa385c03d80a7071e38cc24284831c5e38a40fe852f07b24a0c03385e908750e3e115846b01fa385c05387930b721d3443f920503fa1ab471783d9090238a215ec46b05fa387407e8e17014e0af40fe81f11c5e386424281651c66389c6f585b91c210af623580bf015e388c17e8e1d00b603f470b807b014e156c852912b04be42f489186311c661a342408e270b721ab400987930fc6388401282c3057a0e3c169834500460ca2356c46b082d1a3607e8e1700f6029c23582fd1c3a016c2ad825f0c6238cc89591231c52389c2dc8dec8c6303b40128485090638bc71480b1036d184e23a857d889238a22acc28b052238840358dea815f0bdc07e8e1700f6029c0fd82fd1c3a016c55290a50eaa0e9c0128cc11c3e08ac38c85f7015d09b63c1826c85fb336466b82fd029e0d4c71183c9079638843188e188733009413b42fd804a09d217bc0d71c5502c61c082c2815b048c0a2814d1c5e1324267856b1c5a160470640a7815a0ba401282751c4e009c05680a71c660bdc70f91cb05fa388c1c8835302060e3c1788e2119de0b4c1a282e9016238a42248dd910c502c605680a71c660bdc70f91cb05fa388c1c883530206128c70a83b9068e385c1c780b301da336466b80b11c5e159c17a84cf1c5a15fc2be86ac85eb0e640a640b18a5e13543f786131871029e05682e901da009405384850906389c7178e29016209f41a382f51c2a13540918399a09604e217ac025015a0ba4058827d19b2335c07e80ff06a6388c6678e8c8163029c71384831c520f642428e2f015a02dc0768cd919ae16c420b8785219602c41c081b7044e040470b40b1814e18ac2d884831c5212147178e27015a0ba407680250586387c17a8e23078e32ec1a387ef1c29029e05680b7014e0ba400f802519b2335c06380b10586387c17582f51c42388c03580e91bd6386413b85b10b7a1c847188e271c36479c1a3866b06a62dec0be82a502023854003873b1c2d02c617480ad004a336466b80b104ee089e2de866a8163009c1c080ad05d203b401280ff0202128c70a84491c2e38a405885b11c4e089c0d2876d1c5d089e65f8cef073102c613e8639077233041cc40ad814e0ba40768027003e009470e82fb05f20bb41798e331c46388470f8e2b015a34c4063806b1c3237ac058838107220e3c70b82bd0e1e196470d8aa10c6600cc1418e2f0ae6089c07f8e15089205a4714922f0dea06da113c5b1016e029c66c8cd70cd6389c3fd872b1c52112c5fb40b19c3a0ba417991111c3d02b670e82f91c460ba405683c305f638cc2418e291c4e0f642428e2f05e6387c17c8e23016e03b41c083911c2e06dc39691230d1902b617d8e33090638a471383d9090a38bc71582f31c3e0bb471082f91c4602dc05980b1015a0ba407680250d5e0af416182d307020e4470d8e17044e14bc0db872d0e62005435880330ab237ac2b98e409d8f17ac70f4eb9860a234c1944e8d85ea387a5face19027e07cc3f08145032e388c1a383bf170632bc2d487de802307fc8b5805901ae2c0470f86f3218604fc00480110dca0be41778e1d1c423a346f58bf5172d3a6e1e580e91c313a36119807315451c2e0ff805901ae05a46f78e7f0de645ac86190df028a0044713846f0e162c042d88e87972e387a73fc0d7244d37be0ff8007000600cc0a28e1b0e4e2e349028bf58b621c2c71340c38512030a2f1ce270bc6389c1ea846f082e448c3ce8def0e2d1c467128e2707aa11bc02e80d7090239fc7198e871c32109402f80e700d649545fa83031c3a387c71185b903ea1c445804e879c4e11bc06b816501d237ac92a8e1d0b720bec7084e7f89020c1473dc06b084939ce182806a81a7034c0bf92269cdf01f416390b68fcf1f9c20a4e5d827e066a721c2e905e201ac710477da4861bcc86f877c81af035c06d8e0e9c83059470c4e37852238c2708c28d19851d4620f8e310ea23892707ce1902ca37aa706c16b1c31382e3939205083538267048e30864f0c9c7104e09854a37aa702d04b029537fe26a841a9bfb0d2c7114d8185d638843908cf896f70d4c70a816f16f509a614885b704d135a62408e2e8fd307fc58040739c2a) (ReplayFast.packedGroup 6 0x31c471080ad02ca37ac2ee826a815b003c719806f1c3a002c717801f015a38640b28c711bd60a2471040ad801e38cc11582f700e601bc70e8e2700b6385402c80a701da07cc3868715225637ac0b6912304c9003e0058e2f001e0bdc0398e2700b6385405380ed003202b47108e2b016238640f9870d1bd601ac0738481219a38a40af807f0e2902c6058800f001638bc00f80ad1c4201cc0378e1d014e389c2dc81650c3e03a46f5848102f60ca45be82831c5218ec3c58e1b0d220b4c76386188163389c0378e1d0b720bdc039805b1c2a029c05a81f3036e3862056ce2700de38742dc82f700e6016c70a80a70fc602d40f98e1902ca37ac3b98e2a801f01cc0378e1d1c4e016c70a80a705ee02b471985b9001e388c1818e211b5638aa056c07300de387402d8e15014e03b4188830b1c46387c0ff834f1aed01ce17b8e2700b638542678e2d099201bc70e800b1c5e029c03981f303fe38647118165034637ac719828d1a1901ce02d8e1500de38741a680ad1c46389c02d8e15099e38b4264800b1c5e029c07680731c6608ac0d18e0d10f102b6713805b1c2a01bc70e834f00e638cc11585dd00b638540538059225645cc891806f1c3a09b4713407380de3874713805b1c2a016405385b900e644ac891917304d901ce0058e2f004e01fc8208e2880df01bc1808e21061a388c410806f00b63854062800b1c5e389c03984c9099e38b42c0856480e705946f5806f060238846f2805b1c2a0c3471181ff060e387c03e80bd001638bc05380ed0e2a057c0d7817080df002c71780b11c2e040402d8e15014e03b400f802519b2335c17b806f00e638cc113822b090a09f4063834722ca07fc71186bf19722d6a039c06f1c56389c02d8e1501da00940398deb073216c420d8789209209d41a3816f029102960b7924280df38ac0058e2f1c4e016c70a80a7004a13242678e2d014a05040568e3300e637ac0b48e190b0202e4714806f028716c413b40ad80b6385405281410286002c71782f70162385c0808e2700b2029c076802519b2335c113822b090a09f42ad90490159029671582f70162385c080805b1c2a029c076802519b2335c0528deb02ca38640f980731c66089c115827d068e21e2039ce2700b6009413a8e3100e6187471040a59c4e016c70a84cf1c5a1324715800b1c5e0bdc05380ed004a029412181f303fe38647118581017238a401282771c4e0f6417b80250b6238c45bd82748347121435f8b7e817312042b240a5801638bc013807f000238a4913848108821bf42b2844b0d2a4a42005c02500163874052830d01720d1c13a40b980163874052805b1c2a080471384d50162385c05380ed05ee459403e8e1f0722472a052c2f71c46389c076805b1c2a02940918727240a43f40058e1d0402135402c80a7004a4594580800d1c3e107418385b106b209f2005c1fd1c4e02e471985b900b6385410084d5014e03b417b800b22c902e605c8e2100b638541008e2709aa02c470b80a701da0c1417b822b0e2a45940d1815f068e0d3c70c8e2301d20efc0dc821a8457009c03f92991c51068e17b805b1c2a080471384d5014e03b414340b980b638541008e2709aa029c0768de5017237ac0b28e19045638cc0d1828782d61c52132c7511c59068e012807d1c3e068c94b422b9bca016c70a82011c4e135405385b90fc602d20d1c0b11c2e0e4437140b99bca016c70a80a7040202a205ac803115e1072058ce2700b6385402c80a700f607e415e8e21017237942d880b1249238ba058c2651c6602c471186bf057a3884143801f1bca08ac063805b0346040c2518b5a81630af471080b51c3a016c70a834f01610af61328e33016a387402d8e1503f2029c18282f7045601ac0548dea84570994719805b1c2a07e403d8e2700b2029c2358483090a4a0c7148e2f240a0f6426a84148173016c70a80b51c3a0d3471385b51c4202c47118de504ca38cc02d8e1503f201ec71380a701da459426484d5099e38bc71684850c6e1afc2b5857f0ca502c61438de5004a2a9411580b90162387a143cde504ca38cc05a8e1d00b6385471383110616388c70f834f0b6a08aa132c2f700b6385405a8e1d069a389c23e805b1c2a07e4053807b00b24a0c90290a5217a02d470e85b904d902d617b8aa500b6385405a8307061a0c0470f8e231c420d2c11540b5816a0e62056c0ad0d7e0d6205ac1a31c4e016c00f8025016a0c3417b82651c4209d41a3810309460a1c235847d08f6031c7198e2f056b1afc5ad428780b638540fc807b014e03b443c910302d6383a132c0250bca01ec02d8e1503f2029c05a82f700b2389c715846f0ab6412407683471ac22f1443c8123099e38640af8e2f1c5a03a40d7c581044502e6713805b1c2a01ec0fc80ed014e45942678e2d09aa38bc43c815f00b247fc86583cd035e38640e280b88457389c02d8e1500f607e407680a722ca133c71684d51c5e21e40af805923fe432c3ca81c5079a02e470c40b59c46389c2da805b034608ac17b8e1503f201ec7138059014e03b4852855b016a412405281231c5e121413286af0159099640083b71c3e0e048e5422b8b7e19a408141fd80b60d3470a40c38722387a002c00500d902be14480c3000b001413240a59bd2016e71380af03fa38cc1828e21061e387414383111c46)))) (q (q (ReplayFast.packedGroup 6 0x38540028deb01a6437c0b7814481a700146f586f3053e06da05ace2b002638540ff80051bd60d1c05a91031c4102d602d80051bd6004c70a834701d21c2c70c40b1802609841aa407389ba10a2009c07300263872039ce2700e6430c715815d099211bc2ee841a802701cc861805b0026057426480d30b62389c552841a80e7004c0ae8cd919ae01cc70e80b11c5a137484c85e500b6004c0748e1900e61e6470e40b180b600146f5801300e6387437980e91c32032405d800b19b2335c0bf80b1243e06ba039c6f3000a37ac146805b002603a470c80c9000a37ac0be92428027389c71081771c3a0bb40028deb0512057426480730de6430c86785dd04ce004c20c4073800a37ac71081771c3a0a2402d80c9001601cc397815680e700146f58e2102ee3874144815d0992016c0648347016a38bc26f8072816b0bb40028deb0512016c23d80b503ee386457385e1015e001c3e8874c816b016c06480b482ef388400581771bea055a0bbce2702ba054c0af8e2100b6032405e80051bd6080c3798bcd02ee386a101d0c302ba054c26482031c5e016c05e82230b6209ea111c47b2186106a101c15d0992016c05e80050016336466b84e10fb24264573827d08de37720aec00b02ba080c71082231bea3872111ce270bba080c71082ed000a37ac1448e27154a016c0648cc28407389c005815d02b22a940af834700b603240028deb0406388c1a98e1d051a490c37990cf19c1080e74d805b80b6389a039c0731c5906de01a85e082cb07cc70c40b58bba02d202dce2b00b6059470e82ed000a37ac1448de508de177466141898366060665a825a82cb059413f805a82cb38ac031805b000a37ac71882a3018e0594713861d1c660624242848304fa38bc7148347030237ec26a82f50272000c10141659c62389c2d8846b000a37ac02d86491bca18747198485090638bc7149117224648143ce86fd1bc61c5c67f856f1c32057c111414185d6089202dce2100b638c206bc2ff19a1032e6ef8e1880b7016c2d881650282379c02dc05b00c601841ad805b00c600146f58e1d00c238540b7834d1036065c0ce85270442145437580ca80b700146f582a500b6035c2e292551c4e38ac0028deb0016336466b81b71c3608b44218e2500de00d4101d2050dfa178206bc0d7028338740a08b8d1c3606dc71341b9a13209da0dbc0051bd6113c71540d780b638cc0028deb05f60bdc713847d1985016e0028deb060a38ac06380d708d6120c2428e271c5238bc88b807f0f16448c85e805b02ca1fec0198e1b171a38745bc87b31c46387c5b982d707221c3a0b2c0051bd60a4414e8e1d171a386a02dce2b000a37ac2418e291c4e445c90286fd0f1642f4891807f090a38bc23580d7060a18ac0b28e1d036e016c03641b7800a37ac0058cd919ae00d401981af9c4a386c0c5c22d108505960028deb16f209a415f8e22800b017c0d78e33000a168c6e98e21060a367411540059c4e38c40b28e19045238742db8005017a02fc06480e70ab2388471581b905da11bc0c5865d119d00167138e31045238742db81af1c66059470c805f048600147108305036e38ac0638e2908de12141ec8e2f082e409c38b40059c3a38c402f828b0406031c0028e2a840706bc719816504063862121ce310c7608ac3f88e20845706bc7198305065108a671381af1c6638c40b28e1900be0c3c43e8b97133e2e245318e1f1c3608a40638e2b048a08ac31d8649064d08ae0b28e19035e38cc71584851c5e035c03e8e2700ba341c175817b1c4108a603e8e2700ba38c406480e71c4238ac17582c7052e11bc5a741af9c6206bc2d98e26844b0b1c18e41af9c5606bc7168e271c621874710864101ae059470c841f1c4a01bc2f191231c5e1e743888224835f08a41c68e271c62190406b847d00ba059470c8cf70f3a1a54891841708360f6426484cb099e38a47178e15035e120472192828453389c718861d1c42039c32080d708fa18140b28e190b8a49541148e25083e38b467b879d2246105c20d83d9099635a471442299c4e18142e28e310c3a388407392550c82035c0b28e1900de178c8918e2f0f3a1204112c44d1c51080e18886e283fb48143c641b985da11bc2db8de30f3a448c8b98786814f11bc0f9816d099e029c0068d94814f05b405341b7890639ca0d7ce1903ee07c47178e1709020e7c2b2418b82ca386400585730aea1d5c71740a783e6133c3f3406f88de1d3a002ce271c3a0bb406b846b0eb238cc24184851c5238bc00285dd119d001600581f70402386470a816500de37ac09c878b240a42f437e9243000a057c0534189862638cc2418e29090a38bc1ec807f044a017406b846b0016098411682331c36387c17582c7031239bc852912b163219243aa91230452105420b85ed06c2134c26884d50b7638541c1875c831303140c481818402080c3e04141a4aa034e39280e91c32034c3cc8e1481a72e3470d8cf91d0d02c601980c901a601b470c829501d23882056c00b0992133c70a835302b9029e1a3815680e70604921406f801613242658159031638b2007c30104ea389c13b83d5001d016e1528e30801f16c47188e2b01ae11bc5bd400b9c4e16d4715800f1c6608ac17b807300b6385405380ed001638640f982868017389c0378e1d003e003c719800b1c5e) (ReplayFast.packedGroup 6 0x26ec329426b865a0ce20dcc35906b60c340dc42698352081c1d4908713022aca133c36f13c1099626d833d024a06ca0b4c4ef111105960b4816484c309c41ad417982f21dea12fd085048b20243b287b72129090e5e38ef28037006c0128134848302f410d422b88b211547d64229825604645a242258892118a111c2d3008e2dcc657920084071d4c24741ef861a0efa0ebc0bd077d06ee26385c8836f0ffc0e841b181f626e20d7c825123d068e41c824f086905fe7ae84551c910276025809c82ef1aac1a241718c4a0f0a0b4c28f1b2505966c9828d0502381a0aecdc708fa1ba20abc025003209620a1c3e3088d050636a901882471b5441840eb824a0d02069c33d06b209340aa802a81a3054c288909104e209cc06580b90942139a065c98b062e0f0a05cc0b9016d030e2cd85be81730144023819c816f00ac08a8ccc816b0c5c80a40b387422752058d26b08d102be10c858a815b02b44ce8107164d02b6084810b12e5021e434808709fe140460740ab80c60c3c59c40a9926e2472052c481018d000e0018e591c9e0b1c728408790d2310c43484fd182901b632086451f7d01a62a58c5680cf31745758c7680b7016c49e892309de24aa02dc05b15f2246a02dc4fb0f55015e02b8ed302de380202bc17d02d637da01ac6cf1b6224b4063403380c6062a016c49b1a8d004e285899880230e8408c89d4801f19cc64c400b87fa3402004c0390ca5001623880d108a214bc0d8873104be019c3828437000e021a001c0031f160b347bd4003859e0b247bc4001802638540018dfd00060d1c02b8e1d006a004c70a80051bd6002470c81690002016c06480bd0016003c8f38e1b006636040348e1f0de6437c0368aad17e9003e0028009001d000e0098e15000a37ac0048e1902d2000402d80c90016000c71082eb05de387c7118e3119fe01b437987411c2d000e02b8e1d0002004c70a805b017600146f5800b19b2335c0088e23005a387c6c08002805b004471180571c3a00d40098e15000a37ac0048e1902d2016c064800b046601b470b873b005a00cc70d82d303ad004602d8e2b00ae387401a80131c2a00146f580091c3205a400080b7016603246f780690de6004425540578002002c17c82f31c46387c02b8e1700db0e440e140578026385402d8035000a37ac0048e1902d203243be4035800a3822004c00100b600146f580e91c420bb41778e1d1c4600d414a80091c3500d6000805b01d238841778e2305d6387c1788e3305da387405b80b3002638540028deb1c4e00d437982d1099202b426a8e2d034638ba01ac05b000a37ac0098e1501920292007c0eb00b5000655280008013016c11680bb000a37ac0058cd919ae210c14f8e25001e3882000c05b017600146f5800b19b2335c03680a91c3a000414f82991c42000e70d822d0316003c7124001802638540028deb02de004c70a800302ca000c05c86fb0eb61bcc86180131c2a080471781f91c2e01b40548e1d000202c4710805b00162b9c71380091c3600d470f823303760cac0f782e6806b016c06481410c7619145508e328013016c57380bd0176002c66c8cd7045a062c712814300dd000e03680a91c3a00040588e210026385402d80c9000a37ac02b90d7005a000c01a803310f2389470d834701a500060098e1500b6032405e80051bd601f403d80ab0002002470f8e1700d20e4437990df0ede0512054c0051bd6004c70a816f015238846e8806d0026385402d80bd000a37ac05a80af03f208040f98e171c5e386457380b90de6433c71387731c661d1c35f83470786090406140b980b603240028a14815f3744057805a816b004c70a805b019200146f5807d00f602ac70f8e1714421b7a054c0131c2a016c06480051bd603a470c81f3015102c60098e1500b603a470c81f3015f03240028deb00ae42d2036c0131c2a016c06480051bd6388c0ff80af1c4203a470c816900da387471b872280db02bc710806d1c4600146f591e71c3600cc02d80131c2a03a470c81691c5607fc06480571546387c580916b1cfd02be03680051bd602bc14a82890172386c1168e1c815f016c06480051bd6015c0098e151c4607fc058912b22e61b9437980b51c3a0d3c05740b580da004c70a8e2303fe00146f5805700b6032405886e50de602d471280cb005a00cc70d80d3845a016c05e80bb000a37ac005827d0b6230ec7148e27059638c2065c0131c2a388c0ff80051bd6015c02d80c90162441a05ac0051bd600d405a40b180da388c0098e1500b602ec0028deb001601f403f80010012387c71480b11c3608bc3b88e25017202d437990df02de1f8205cc05b017a00146f5828904ea387205ac05b019200146f5800b036e01a457380ca8163388c0028deb002638540b780051bd600240098e1503fe016c064834b02b901b671180b11c3a02d40698e25001601f470f823300fe38a402d80bb0ee2386c0048001068e004c70a81ff019200146f581571c4203ac0ae817100da1bcc86f8c590992389c0918e2f0b0202e2036c0051bd60a5402d80c900d905760a284931799055e0098e1500b600146f580e91c3205a40cb82991025034e05a800900020d1c0098e1503fe016c06480051bd6034c71080e91c3205a45c7922681a702d400480131c2a07fc02d80d315ce2082069c3470026)) (q (ReplayFast.packedGroup 6 0xe941d0802f0a1e041c085802d06d204145db83a90d4a1aac276835f168e25ec5988307018100b6083810b0d4a1aac1ce802f09da00b420e850f074a0e84141835f16d62d1c4bd81a923461dac36e86c31022095c270886c85070da4083410b820e0e7428783a10831041e1d0802d073a0e94017850f020e1a9420e8283075a042c2a4828b06e6260c5ca81a905aa0dda145cafb12da018c582410b875a1a9435584ed083a0f042c38205051604145db83830216043444b438395f625b458281a9037e2eb2145c3ad07062bec4b68b050352421c33a873320261d8c35a89850bce0a2a1c1c2d3021606a41c19086883b157c10142d58ed61b74363881105aa14ca016c02f09da00b41ce86ab0d4a160c2c687c30d4a25d413642bb86aa09a61e1830310b50906120905e84bf17c42fa8b1e805b0e74016802f09da09a212bcb47210e25ea056c5f1025900b601784ed07421aac352850f005a160c2af86c0805b0e841d2802f04ae143c01683ad057612bc2688549089e02b412f81a901590aee12b83a1074a00bc287802d09da1aac35282bb060f15242c142bb875a0c1c15d850509fe12ac4b842bb968e25ec478820705750c1e1b98371124622b449881a9092e19541bb402d89da1a9424d8307176e041409980f709ca152420e84d306e60dc44a785fb1ae200b448a44d3875a134c47885059136018c47244d389da1414255c20709a60aee1d681a9210e1ccc80987630575107642e86c0875719a40aa810284af00bc276839d07421a94816825704d31aac134430d8d561a9449642699316424418687c30785095e68184aa848320e4128843e81c307844c640c18352125c32a8ab280c706a412f402f873a1aac01785110f860384120806301820f0c4d94241805e1a9435585110b0616342ae80e10482054c05042418432031a09bc30d2121042e12b896c820f2bd41b98b7681c300bc288841c81431b641ac402f874a0e84286802f176e0c1c09980f719c500be13486af0a6214341d283a10d561a9409b84d10aba038403081071d4a163402e839d074a06fc7418061058a090410d903f0d720f0c75880c901d237c45d8800108de3a5401781fb05de0eac05085351d59041e1ce83a5037e0e8409b86af0216090435c810707862ec2085c6ab0d4a1632056c0ad1232043447240e1873a0e9413486af0a1a1aac35280e1202a086c2c640e1873a0e9426881bf0aba0e8409b82690a62143435586a5058a163410d80c901ca03840748bb10a72041e1d681070216237a29cce831cf23a547588df1000207ec02c82ef005e0eac7568535014211bc75245358896116465b8e9e8757114429a4107820e042458442698a1a1aac35285830a1a1aac352858d073a157c1d282690a62143410d80e907560dc4487453588da02821d5c55f04820f0c0df83ab1e5a06a456f43ab95be06a41e48f2a84d314c428684c9074a0e841ce84d10a92157c2ae81bf169223cc588884d1096081c63981a916663c741838bb70482086c099810520a6187c1e18f33019203b413490871d823cac796873305de0eac839916508da14d2268c50d09a114c628683a507421a94282d02d089d13861028c4889a70df45a344d18d561a942c144af895e268c0848107166112be49188ad021a23c2255cb0f06e2243215dc2bb10e9033606680888927400c1508fc089030ea4559447b88f63d043218f6888f719243208f4688ef0dcc6d344718a722da2227ccbd089e0df44bd444f86e232f2220c93f14dd10ee21d88c506e227e221dc36f06f223ba21bc3731361042e21b89890216227221bc10d020e242220ec6a5074240b43ba441986be0da45874415973a17cc5d443e387c625142f9894a87c717e42f8894287b3142c0098ce5022d0f566dc82e085970b2c4d6820712710ede643820b13910e7e352865287334054110438f86de287a1c6c6a501e10e161c289f306e222fa1c2c37906de23a21c1c98106ef0eb48e241278932154c26b4117822e049c015421183e208421b1c47b1bfd029e06d80a686c305b46db434f81b633da131c67d04c50d3623983628533148414c41ef86a607ba1a4c30104ed0d0e16c8b548673011c0d94111a18a0442196c6bf1a7d0cae0c2874a864f141c4e5430b8d5e2eca17cc68705f10c1e24d8504860b017c65242ff88e62c5217ec69f188d0bee339866a85f319d433b42f7916a2f62179c6cd13fd051e2ab814685db03846dc42d38f6a217a0ecc0e103b109e6028908a84230334108408f84f209dc1a382e910f100f61c880bd038600f407c808e85a3188c67e42cf8daa2a4a0adc7dd02b50b2e10787b8857f04a400942a59476176461242498a422702096c5ef20f21b2c5b386d116c609241528b5d0c5e27dc30685d1200214ac1bc88ec823710241fd905f0cd216642a1812d02350a961528b62857b09dc5c689e2854b34cc2fd8d5116390a8e3668652853f1b4468b429d827e0d6214cc127080a10ba14bc83920bd0a3e2ca8cc90b7e0c3c147423984e208e214ac53d18f50a461c983b919050a3e2428634851b126c271428b8e0e17ba091c67102450a26337874915ca0ffc3348665095e10920e7c10d039d0a1e1438ca70c1e32b2143c6090c1a328a141cb0716590a066558cb30c0e32c213fc3530e9509f6424812509b509ee2ce82c284db) (q (ReplayFast.packedGroup 6 0x36fc0f9808f014e0d1c08590ef172e16c410885bd05d2020c39390fd240a1cf41778feb02f207140e68e6305b2461a177c5b108de0e2c1b1841b099e19ac6af8ffe85d33adc754846f06c2074e2678e0a8217107c102813f001a042c0cd80388217074c5c4841f011e029c10885b1068e07cc102813f001a011c6df822d00be042c19c8d0907fe010c0cd9181044e210c08080ed05020ba426d839f065a0bbc39390fd240a1cf41c58feb1d5215ec0bc42ef83e6020c674814c85d3036c0f982ef02c2020c825838e8217107c0e98b89040a04fc006804707123524174810a871f0e2c7c88fc71fba11b46c2438b88de113a174c0df00ea0b8c352902d11650846006838a83a7107c102813f001a011c05e810b83364332053c22d23ce09d485782e90752029c1e68fd0814f029c1e8408f83e6003420f822d1d663fe47f2816101de133c0478aa323ce09d47ca8fb705d20c3c03e80d90e2a11f47fe408f883e00347598205027e0d1c0cd80390c1639ac37f82c519de042a006c41f045a011c0c7838f073a04fc20c816b001a3fe47f28ddb099e023c20e8c091b21023e07c8f351bb603ec1168047219a182c05e8e6b17120724273897d1146046412d400d883203e40768027071e0e740f981d3068e107c116804700be051487e873d001a3fac79885750ef608440e28e63230e037c305809d0e3a0ffc12d400d81da07cc1a381450e4e481406d80fb01f2011c6df822d08de023c2d8841b082e133c0068de1085a089c20e900100720bc47de408f972e34640474419873a074c1a3838f083e08b402f877108321a646f08ddb1b9200840e1816d08de30242d8844f0f1241241b086111e71113e20d8ded099e3fd2216c1f308de029c43c80f31e710ea61d48fa88833011c6df822d00be210a1cec1d3071e10641e580471b7e08b402f839d1a563bc47748c090072210c20ec0fb022a25f412d4419879e0e3a1cec0471b7e017c1a980f71b6a062a195c18503eb03dc0ac41d3871e107c1168aa323ce09d4857832b05d20c3c1ce8f111e0a3bf477881d31dd23b6c23980db0c8a01740fa807d23f90e761ce8fa907a30f347e3439d873a0f341d4cfb7014e3ef21cecfcd014e3f421c7c18f071e479c8578d34871f107c0c78f6d1eb20e3c0c28ed5099e057c7b3846f008e36fc116805f073a0d246048d34873b0d1c6ad85b108361e24824814901da210a1c7c18f1eb23d9c237841f1eda356c0238dbf045a017c01c8a2b219a182c7a28347017a03247268b8900f2210c07680f701f203ec76a8f21044e133c0fc8f7505e245921c5ccfd071308b402381888707133c17a42ef9d3a3adc7598ea91d2e0bbc0534377896e3ad2199c6cf0b050c1e22f8db885ab307c6438c5509de30d2164cfb509aa3e8a158c1f31e350a2e1438ed703e23b12143c1f903e63c8a141c4f109f10a062418cb684d72d442a98b3684af19c43cb4241848225842e5895c848317342ec89be83a73c2c2ba8f04839f017c0228d4e80930124208413b95c617e4578410d88e629fa085cf951cd60b247db41078cd6136c07d884281830a1c1404081848207845e54041808230043018ae2808318042ff8ab6805b2bbc591401f8d561a942938b6504da160a009c38d074a005c00986f70081004e0168017071a01041ce86ab0d3e1a9400f8bd518be06a41b886db127a004c610896f021a03043b3876b0f4e1b0c36384ad03a620ec1f38455010210b42338bf8818306a48e28377074e0f2c645848f210e15245478732803f005c1c680411436007c0d48041002e0e341ce838e803f0104060810d0416005c1c6839d0d561a940e787370e661d843d390730ec6041c1d38a1b138a25dc2a4801f091e2fba00fc26b003e2182083d1c517a2125c41d84ad085a0f9c2298461177503061c683a10d561a7c06088b300261dd2060c017071a0e8456b409f8412027a020c38d0081027e27e8c7280c71aac05840418742005c1d28041025a17cc2fa8b591afe2c82020c3a1002e245a00fc497138a20ec256854d0bd2114c2d28041013d005e1b980168027141c6728012802f0df4060802d07420e94343806309920e7435582c5002e087c46f87df11ca239c0d4820b1aba1cdc39986c30f4e41cc3b1877702162384083801f00a61f3a083c6ab167d007e1a3813301da03dc07c83591d760e9c0a483d107120e2c38f82eb0cb60ccc8a085370bd20ac200bc02d07420e940838017003e017c0309031032e067c285813a820f0e841ce888d018200b41d0868700c61aac1b4810715fa2bec10590870e6e1e9c08588970f1e362c57b85ff15fd042e27d907e820f0dec060802d07420e943438257020e1a7c35486ab07420e94009810b13de27ac24b80c1035200b41d083a500c61aac84387370e661e9c839907f095a20ec29984fb08a610b42a48b1708ce224c2518da484af054c28a82570335042e009851510ce31ac42a401380261f3c1f98be3022e08d484840c187420e946d14063805a0e941d083730182042c0318da282171a1c43284fb047d018e01683a10d0e018c083c20b10c9018e1d0837300c60dec08381a913dd041e083810b07423622085c02d074a04141ce8153037e042c12bc22101ca2f5a085c5151e39041e34383a10ee903063558105167d018e1d0839d111900be2a78062805b) (ReplayFast.packedGroup 6 0x3405580b70b7a09741a385b1008601d40af841f1b7e08b40d9825b199a0e8437580b9031e041c1ac83d307e20f6c1ee88db23f21dfc04e84e701b20cdc07780dd1a26349c6948d151a42336c93f84cb03922692077c72721fa481439e84171aa637146758d3d03921dea06ec6110296350c2668d4481b3370c6eb8d251b9a133c3448b80816f08b467e85bf0366096c2cd83a104f902ae023822d00be09d418780ab168a16fa055c047015606cc116804704b60e8402f8027109102ae1168275061e07fa053c46f08e611b47ef4043845a011c02f8185008609d4156830f03fe1f52021cccd029e2f2a01bc105006e010c04280470b5e3b8c1e48eec8087003420f8047045a017c6888c09014e3c0c7718693199a33f4150868901ca296c5178a7d08623bfa01bc105008608b4023805f01ce00e45c691e7044646d401b85b1199a33f41fa83ff179636a41cb80ed029e3bfc75f8ef91db238ec23a81cb1bda1e1486587951dda3ae485d40a787fe0fc405b825a800328ac03e8359083e010c000804716de00e4305807d010a03bc0b190cd14560d1c6df805f15ba1a4c0c581030cd216fc07280a71e363d8c7a98f5d03f20e0a053c161174622b4047c37b1131021677183cf1d9d01f602390cd017e36fc116805f1a2230dc0c580ff12fa0622000cb6f0c16058c5158347007208b4023805f1d023a2c7498001039201f473b8d11079a3a6203ec1f11d463ac409f80f3099e05b417a88a31d56139c2518c3a8087010c68580471b7e08b402f8ccd0b4e042a021c0471b7e08b402f807d011e096c2d38bcb0202010c5b78d570cd5010e116805f008e023c12d85a7010a010c20f8dbf00ea066c0538c1701170ffc0ec8cfd02160d64055808b2189029e20f86930ee9023e65a8085845a017c19c8bcb020234242d38d3880ff2a0418c89e080fb010c20f820500fa0ce40cd8043008e00e486680bd1712029c67e407d840a010c20f80471b7e017c03e83a70336433405e80bf171230dc03f85bd011d01fe67e808480fb01fc1a382c5040a010c03e8d650072182c77186ff1ca901f603f820500860c4c03e80a7845a267c2de830f008e36fc02f8d652302023e3358101031501f61a382c5040a01f478386ff1cda3594305407d8626107c116805f05e2021467e8bcb172e30240768eed1f9605b403e4085845a011c0c0407f840a010c20f819b145501f67768f991f8a3f3c7c78fcb03e6036423e807d099e1c52021c22d008e017c03f400d811e00340218f0480ff03f45e581888087011c2d78f671a220f2c7e6403785b646d2006c00d0712051c116899f0b7a16c40428139001a023c053846f008e36fc02f83ff00fe43bc5e58855021637cc73e8f011dd23b0c6f680dd0f0a454401b8e3d05b2010a01bc03703962b3203fc147045a267c2de80850272023c05380471b7e017c5e5807f1a2203fc010866a80ff2f2c4cf85bd0b6211bc02e8d2b1e023ba476d8855021601fc6f680dd05d63b0c891912b1a8207ec242856d0d7e3bc20a3c0850272023c006841f008e36fc116805f0c9e051c1088b9704ee302405e80c5186e4334666825d0b4e100c5e58855029e3c2c7808ee91e223b6c2f58645195a31442788c2e828f107c00682ad0d26051c3ba83a1067207fe2d385be828f107c34984db0ee904e600680e507b600341168047042209dc0628ccd07fe110a072c28107fe0e22042c00d045a011c5c68ccd04220fd41ff8da9008e023c072800d045a333407391b5058a2e3410885bd05b60c046df8cfb00be04e42d7808b1cfa38f4780810b006e3b0c0e580848273356c7478e4d1ebe042c01b8c8f010903968f3800d008e08b401c8ccd07fe0fd407391b5058a2e3410885b105b6107c04780a708de036c157863b0c46188422180e5069e124438b8f0b1ffe15bc0a9856a81cb1e743cd912322a237b475787ed1ccd029e0238efd0b5e344468e8f58814b11cc3228490811f003420f822d00be04fc0478aa323ce09d451590af055a403c187815f09ce02947f28ea91fde3ea47c88fc701de11cc06e81ff06963612052c64f0b620164072846f014e04e4267841b2246051c7488e97014a3a720a3cd731ade3f4c7cd86450d2631541b58a4c82733adc6368fd0814f11bc39390fd240a029c267841a81cb3acc7fc8fcd1ffa133c6b7847d1c15023e006841f008e08b41a3808f1d663fe47f28167099e35cc666872707ea0ffc90281391fe60a0467e8d1b04ed023e1a3800d083e08b4023805f011e0d245cb82771812267c05e80c5219a057c66683f507fe2f2c22180ed01ca3fbc7d48f911f8e11cc06e81ff1b0903960728149028a133c0ff8fd081cb11bc02c872721fa481405384cf02723e4c7d880a51f91029e02c8fbd1f2e3f44052c0dd0fd1023e047841f00be16c413980a708de051c393920507160d8c20d84cf1eda3ffc07280a4828f08442de8347011e003420f80471b7e08b402f814705d22dbc0af8ccd05de35cc2678de102163ce2177cd0f02163a12174ce8f1eda03bc0b384cf0291051e3088ca902be133c5b78f6c814f08442de808f001a107c0238dbf045a017c7ac8feb1d5203940538ccc82172f2c080866a814f0ffc1fa81671b9204fc6d48bcb0cd63f741ac810108da1dfc7988d411fda13342978571028d023e006841f008e))))) (q (q (q (ReplayFast.packedGroup 6 0x10e04e8564806f1b3c316400980122e7c1bd8a0a80130da41b28a6e800f13ec51e4005800a011c86680bd171200e40008dbf045a017c00680f7065600ac0458b2a800b28ac02390cd017a2e2406480bf0c1600e45b78001045a001c383807b001a04f41ac86930b5241f483c810506760e9c28f90150d462f4c23481b3058a0b8c63783910b7e07ac2cd87f9006e010c002800912b2221415081391c6a072475e407b808e096c2ca89a880f30f844124043978e090c0218e38800f001c01eca2b008e433405e8b89000208b402f835900ba26a401e833b001901762ca8b4501f21f5201ec047219a2b7451580bd171202fc5b780011b7e08b402f866b001a040480681b1026a077421085bf007a070c15a852d070e366431a4007808e433405e8b890c1600e45b780011b7e08b402f8007230216f421089a9044e4034006833b179e06c409a906d0a59001e0038047219a02f45c4800119fa06cc16280c3006d010e22c8efe806f011c86680c9017e182c01c8b6f1dee3c147748e3d1daa3b0c7888efd006e00ec0f8847305e236ca003c047219a02f45c480c9017e182c01c8b6f000208b402f8cfd0b7e00140d9825b0faa166c5a282c5006e0464003403788962f1c2218ef308b238e2006cbd30fa9001e02390cd017a2e2406480bf0c1600e45b7800119fa16fc2cd8005044a00243278443000e15bc4ac800d1222081c4cb400d8bae17641db40059c7601e400240078c9e0024053848b0f3a448c00386491226081c4cd40079dd63b7c6e38edc800b3b3c7838ee31df23afc77a82f100ba07c40ae4001808e36fc116805f083e003401b8b6f0072433430580bd1712022c0c58007000203dc5e780f90b2a16f40d9825b0c9e0b1408c811d0d2601dc2258085001200147608f0d1df63b9403d81f105e20174086400988f63b247668ed708de0bc415081de800b0f3c7758e351d7a19040e486891391000600380371456011c86680bd171200346df805f045a00e4045818b01da182c5b7841f000201f434987d506b2169c67e814710aa039415a800505ae0362002c41f0b0a100c3058039000a00241cf904f0d7500160b1804312b20a8477381f70009010e76480b91da1001671a8ee71dc23af40028e74800f00dc02390cd017a2e2400680390116107c00380430b2a1f52021c047006e433405e8b89083e003402f8a2b0072022c0038001027e36fc0c580ed068e182c5b785bf0cd62154072849f02020d6415a80b7008602aa05bc13f03e61e041008f1e8157107c02390cd056a1614349860b02c616c401c80ab016e03747d28faf0fde3eea06ec087114102ae5d080ab14e902de20f86490d26182c0b18039016e0e7c06cc4db116502de150895e815702ac05b408ba19a02f433291810b7d001e09f8a2b008e433405e8b890b620d1c305803916de36fc116805f03160f7c0768bcf01f216542de881d0366096c32782c50742046408e869300ee0b8c13d83810726001c04580d908e61adc066c3cf1eb5022e237847d1f720f3c7b440078896022c00384cf08361e2482481730291001e02c80071c963c747b78f431ec601e40fc82a105fd001e0f9816b028a1c7c3939151240a1a5420b8007019a39a4738834d1cad022e05f8449011503667a983cf1f45022e7538b5b01b2037404582d481b30364442895901de116c2b985d90bb631f2077c2a11f4d02de07e84cf02da0bd474440ab82ce03f2021c46d08de3a8472f8fdb1ea207340bc8833010500de1168043006e305c156409d8ada1b3c260408b9f46190c7f34037808601d420f822d008e017c05580b7013a0fd41ff8bcb01de095401b82d90fca044c04581d90335022e02f8047016e09cc045835881b33cf47aa80b98c920b52045c7430c561ea201bc103011602e4116805f001a02745e580ed008e02ac05b83f507fe36a42de825d068e16c40218075083e36fc1ac877f0fe6036408581cf006e1d0c31581611f5a3e8c3f78fb48207022c05c8047045a017c20f800d00ea010c05580b7013a0fd45e580ef04aa03b41ff8da90b7a09742d88dbf06260b8c877810b039e00dc1ac877f252e0e042f780dd0d1217d432b40dd9fe23f8479981a51fed022e05c80ab04ba0274201805f045a107c00680750086011c05b83f5179603bc12a80ed07fe36a42d085bd0b6236fc06e818f01160d64081877f0e86128c235862b05a2058417192970702052c0c0864905422a041b9900a8303060410a886503120b5434484890cad06267728f2b1f4a3ebc0d28fba83032b2434486d31dca3e9426a8fba82970714110856f029619246f1879d0dce0a842ef414b82961a2454c41618e1e42ea0a5cf2b1d2a072c72b40dd808e08b402f800d016e02742de8dbf028e191c06e414782161a7417e88da81bb017c023822d015602dc04e83f507fe36a45e583470b62010c03a815f083e0d640cd877f083a43b419b821d028e052c228848d0f3a448c87e8ded01ba34820a5cd551a46373c14d8dc0828f336c66f8cf1053633aa09cc991132621ec4ca40fd83a6051205cc0ab013a017c116841f00ea010c02380b707ea2f2c07782550b7a36fc352869f0d560e940e780b881e713c427d8a44806f010c01b8e76800b071c00240b981720d62077c6eb04fa04541ac86a50d5602e60cd877f0b06088204ec05f008e) (ReplayFast.packedGroup 6 0x136c5e78dca855b00740b0417584020a846c486d50c4618940d7862102ea0ab46cc86ab055f136c6cf8dca855b1b541e1835d0d1e194a0bac20100ee36241cd81748543211c100429d9baa0d620bac35b02b203dc26d40778a1a10a42108175115607e40248077219a128406180bd01ce46040ca429b8cd2166c121847e852f0d5c2e1859d0b360f0c1cd81c6848704c4121428b8b3a19a42cd811708fd0a1e33485be8503223c0e340e38ca6038c21e427d819e29720fcc6d5059e07140fc427b8cd2170a13cc6230b8909b60a9851514ae20742df8d051315070607c81c0840308042ec85d50be629ea135c155017109160a990930cd2295c2e1855d04e6031c03a8c9c824f154c33c90130f5a0d442d981268487047401541dd8a4e1b3c0ee422b84e60f0a057cb5b015d08a62a88934844706942e142018402086a10ec0f71741086e1bd8a6c84332f9c619421782a61c6c4c542138c8e18f439a4211867a00cc2124207874232d40a3833c8403176c2f88a6a83ff0dcc5a941fd894206520fdc3b10cfe153c0d4824483f31b540fbc53d0b1907ce29e800e83e312d481641df8a9612645f841dd925a031a0e9c129068107361d083b5068a127c24e824d048e00aa0e5c0bd0441029e05f821a806f0ef401b40318062029a05cc0310171021e018808680fb00c403e41c9806209e2083c031020d045e0188116810300c4040401f8062007a070c03101c1071e018827c838b00c4136411b8062046a068c03101a1068e01881a281a700c406941b1806206c20d7c03117bd06960188b44832b00c45a64193806208a20c5c031035d00d60188034831300c4421418180621d0a0bfc031114905f6018883882f300c46b5417580621a9a0b9c031109105be01888d282db00c461d416b80622f820b4c0311539059e018821282c700c45e5416180622dc20aec0311581056e0188d30829b00c432c414b80621ae20a4c0312079051e018871c828b00c480f40c78062031a015c031005504e6018900c821b00c480740a58ce60292085c0310ac6157c28883bb018e08642c24103872626bc1ac40fd892a13c454640ef85864a5c18484c081db0e8419e40e58d4a0cf206ec0310d9a36c43af40d9804a2b12067c03102562e9a066c2710b8103266fc817d1da902ee0b7816b1c0502de19887ea80c30ebc0b4403180620da41bd8ccb105900c6018883506ca332c42b405f8a4e10a2018cccb0b521c1c83e882f02ea2144018836710b100c683e80310176018402f852b1856056a018c70720fa00c2052c39b028102765cb8356811710242a08cc480f7100c28f902d0d46208a037c599045a131a036c45b06e6242c1358b4080bb14ec2524059a0be333201ec6ab09b500ee10084d51c0a0d8a002c5f9000900360d48aec800b17fc6064001813a00340238dbf045a017c0c98039219a02f45c4808b0002193c09e8d2f0b7a089c04384b50a590006023822d000200340c781931456433405e8b8900f600e4002813f17a606cc16285b1019202fc1a3860b00be01642b78707206600f402e86050b7e166c5a28229088603b4036806f007607cc052872702d60512052c473240a1a5424886411f522f0c7d8403b9e7e391401d8f3a80df0bc432280a50f3a1e7c87e875b063a0f3c15083790c223c82036c06d079e3d3406c817f1ece0a84516406d9e823ca47cf8e5502d608ac0e4889e80bb001409f800d045a00040238193219a02f45c48a2b00b21c1c01e8dbf031e00e4045835917a606cc30590330ade02fc1a3805f00ba16f467a81cf0772085c5b8405d8b6204fc2df828b0b362d1422180ed00ba01b40668faa80db11d45e18789224641243ce814502d63da47a38de31ee901767d983cf1ec10166023822d000200340c781931456433405e8b8900f600e4002813f06b22f4c0d9833b0b6202fc1a3860b00be0b8c02c91cb00ba0e041dc839119ea16fc2cd8b45045203b40368225088501b6143806d0992053417a872703fa3f5a036c56b00da3c8c7b081a51ee501b64ac80e5092501768e583b919ea16fc7d58f5b1fde08a407e4059801a064c01c8047045a00040c78a2b219a02f45c4807b000a04fc1ac8bd303660cec30582e3058a16c406480bf068e016402f86050b7e166c5a2805d045209ec112844301da0ee406e84c90ad602dc0368103021a11cc03780ef1e7a3d4472382f1019d03be26480e582d62492037cfed1eae03bc4ac406d89aa01b47fd8f6501fa0b22036c06d00de3d3c1e78fa080df01bc3c2912322a21e743eb844d1cc9037608580e50f12448c824879d1952053406e81f31e423c4c78a81951e31042e081810d02161c2439387d7195238fa086c0591f4639847ec8f5305e211e40f980ce82171a542b480b7029a1c7c8a887d71cc6394c0ca8e5e82073e747a58fd501fb0a844ac40e588fa106a06ecca90562053206cc6430c8a3d9a05cc4e7103a199c043400d845a00341568c09053a0012055c71f0cbe0fba044c31506362bc201dc03b08da114424591d90111029e80683b4810f2a444aa405b810e016a042c08506d20d945274085940a0dec5c5400d8002011c00640058002011c0028085030a00340c2822d008e017c156814f052e3332042c085055a08b460b4085810a02760008420810b000400280470326003203ec117085d)) (q (ReplayFast.packedGroup 6 0xcc13d40e3a0ce2f3a052c699014901260008426805f154424a84d910f62204082813f10d5008e0118201005e012436a810712fe0eec6d880c702861b54071410780460b240ba837b0d12008c1648201009229a400f812f005e07fc19e84db0b5607940828a3702ce12a43d1812714a50126011804902ea008c14e804982b20dec0118107009204bc011802f03fe0c5c2d58caf0dd6079451b810512b6059c105823c820f008c0978b130b96008c2ec802f03fe0c5c2d58caf0dd6079451c8105050e08f4083402f804600bc0ba8023005e0a720a1c1af02860aac2e985f5191900be1bd8023040200bc29381f9035e050c155c5f514d500be01182ab004600bc097815985920dec0ac82010c4e29ac10086cd0ca617dc0a689da8593008c120c5cb0bb217cc5394161829a194a017c37b02c2285c1d68023009207fc375895b005e294a0b0c0230b96176450c85cb004617641d68b130d0e07fc3758241005e29520acc201108e008c15582010f8e0804327888f004604bc0ff82c909b60cf41d38105025207940b08167009221ec0ac42c9804607fc19e84db171a0d5415ac185030e10a20ffc2b503fe174c6d742b58b9617646d042ab82ea0a762e585d906fa23020bac37d02e90a3627d8a38851700a400e8258850f1a1c105824084c317d42f741af8b9617642ff8a2882b3308c2e98a36825f04bc0ac40498092297a0bac8bf0ba625020b3ca470ba631120b0c5cb0bb22c4c097810710f628e20acca710ba6324a0a1cbfb0ba6289a097c5cb0bb229e2083c6870b96366a024c5d318f1008e10080230ce20a1c02481290a4232d41a085ab09b6055c34f86ab16360a2c2198189006605d40664049850e008c10081070092050c098811d034a04bc33886970c4205840668242828704c408e81a502b2050c0b381718a0e10820acc5ad0286141c5f188dd186e1082024c107050e008c100804902e218840ac4049820e008c1008b1b0cd2050c283804909cd05c60a1849b0a0e05c20a1c5670ada188c42341078402008c1438bed020e050c0b38131035e433421241af84022fb40118287028604c408e81a5020e19c480a869908160a046ea826082cf04c408e81a50ce20ff425b81d50cd6059c34d90150ca6433415541718ce219ac34e847e8287041c1008bed050e32bc85d81710c9d041e01181070a820ff4061c0c308d1041e01181af020e141c1008143004619c42228021053906be14380230b3a166c121820106ae16f40acc88f09b5041e011828d02b20a1c1008107026206bc25b8139085609c414dc32b06b906be338909b0cd6050c61e410780460a1c1468159040219c40058143088a00843358107056a04e2083c405020e10ac3558047068905661438023040216740d7829b04f20d7435186ab02b2194a15ac2711a990a8601e83b4852f182c23442818ce2060609c866a820f101421580450865008e100802300ee041c14381810c420a0415a41818302188c2b641818ada0a0413c41078402008c5f68287052e09cc13882810c4616f415081810ce601d480a80b5084a1a641cd81068303008c143829704e60804140862303020a861ac80c700ea109461b82a0852f0804011828717da0ad43128296858b000421242b58b82223c2ce859b038d0a0613885bf0b360a02150c14f0ce610942148033030e0d02143c477048b1a1c0e7c5f30bdd069e43788088287188c0d381430b7d069e311848682f328cc27a8a3480ef054c1228a5721260a1c64891908047080434380770046069c06280bf0c46478c13c8179111e193c2df86690b3606bc58d852d09be36241ac83c3067a136c38780f90391069e01180770402069c2df86210ad1069e0d382010cd21994330859b0b7a223c3278d89067a136c0a681570391069e01180770402069c58d856a834f170c1ad804982aa137c45581a4804701dc1008687004614b4024862304f206bc2df404980ee1a1c011852d04022fb46c48673054206bc0e785bf08521084455860b0002433480a80e7186e069c1ef8eb50092018c1a242b1979e136a0e7c1af04e219cc34c839b0852108400083df039e0d12150c20117da0a843128357056240545f942b1840201dc34380231b120a84296867305621a6410c42b18cca166c21484211156182c02490cd01ce194c3518acf08c90a861008d890046223c327815906b501c603881a482b305640a680f702ae0d120d7c5bd085222ac82a864e8123055c2524071874209341a2804b12c9008e1008dbb0046237431184870c9e166c0d2817b0c961a8c6ac8446804708040118bed035e09cc1388d8900e216f4150809109ba08461e183588187182c21240919b760bec1e180c70d3e30dc0108dcb01221112038c67304e209cc6dd91e1018600ac0638071111e08420d3c1a70d42089a150c4e30cc6199c4558086835f08040118bed0b8a05d63128c4e804705d446e862304f2121c447864f0b3a166c5e4802302f60d4c06941758d3236ec6c4867307362cac0d78271005605d411383b31b9506be6dd85c50b8618940d280c700e2109402a8053107d05d62df8bc906a6223c327814d098501de1008077054205d431186210ad905d61008077054236240ba81af0b7a188c31286730c420f0c14e8c370042109430587fe835f16f436a86230c4a06bc33986990736) (q (ReplayFast.packedGroup 6 0xec008819105a2001e0c8800700460a14129824f002206dc03641918022008c0038d511a9207420c6c1910b05001e1bd8011050e362414080070a4e008c2ca866f038e0384344818c838f2f4c02a859504aa02d613885c28077176c2e982aa800f02d401181c7049e00ec00882130bb6174c5748007008e0a3c155c37f12910a3e011860300da0ffc6024213802200ec15580b5038e008c0038001049e0af410941c7802200ec0e3803b00220a1e1b9808a816b004401d80070d0e008c10e8407050e0a1486680bd037602d4100408b93ea173c4fc4007802200ec011808b09da001c201842a851b00a414740078562001c2e7828d14c1001e0038a648563176c2e98c8109f630b20bcc4db0d5600c2045c2b1004605e4008803b080610fc127824b04a604e441e82cf01160742168c37d0591084e16885cf14f229841098a4885a317dc4ef42cf8a0e0c9c376811d02cd0ac6011817905623622045d05f03ce022a158c4030a4210aa0f3c6650cd219bc0e5c1f5037105e600881e7056205e40e58023049e0c9440242c99182173c46241cb8396004401d82ab0562008c0bc81e70d0e0b241ff836c85930af4296842a857b094c125835b02aa09a20e5c2b1004605e4129824b039632bc08a8268839705e437580230562092c01d82bd02c6053c0e542bd80760ac40bc80230567094c03641799b12004401d81c7002200ec011817907fe0db4155c2ab14f505e601d82b1004605e4128c25100db01b482f4179802200ec0118143027e054c0bc42b183ce004401d80230d0e0a1c0dd83410b320d6c07b8163087d0aae2e78a72843b10fc01141e78076079c1168c09172e008c343842507ea08740b1814f05561cfc0b581cb822a072a155c023084a0ffc080429d8a2a22ca147c027003a09a20f3c0110076008c34381e703761664604821d087d0a1e0f38d88843b058c63080f283cf008c21f80230076101c03684c70045071e2ed85d306e62d7a0bcc687047e10340f385ef0bee2b4a01dc0230a460044011821d080e00ec0bc90cd017a02fc31a8cfc82f3008c00881c70d0e00ec079c52d085100ee0088023038e03cc2ca803b0266131a079cc1f0bb6019607981788077008c01d8cc8809f318c0a2403b8046087420383f504e200440e385670056053c0af85b1068e00ec0278d4900461654337821d080e0fd40158bcf029e00440e38064809f008c10e840707ea09c4140804f04a90a064298022843b2f4c01141c78b2a332413881c702c60a3c6dd41c7858a10d2054c13912f901de2ca840f0501013e0a2824b0dd6071c0a7811507360d641cc81968023008c027851b00ee020400c802701520044103824f01660e843c840a98d0e22cc027802300ee0204143821d0a4e10841f3814f1a5e1b545df82bd0a361a1c344840d047e0d541d380a8850f008c02780770102214c2ca8d49004619bc34386891166149c0c640a7814e162210ec6d50a1a128c0aa84e50aba2ee203bc04f0daa2efc4238d2f0646279c011804f1a5e1b545df832301ce41bc03b866f17a6214c2ca83f5028a05d45ad85890d3a1aac15841758a1a10a203bc023009e211c36a8bbf1a5e0c8c03b89e68237090c0594107822e3252054cb3b0f4a2fa2051c17b1771013e011804f014622442cc8403020e10fc12981748147008c083829d04a6092c134802702d6041c011829d049e094c343811b0146013c143821f055614b4125826901520acc0a189af04390ace1be88990ba622a2155c023020e0a74129824b04d2013c0ac429d8046013c083843f080e278c263817582ea050a143c6eb050a094c125806d20be0fd40b18173029e04541cd81ca850b131c075806c84d3058c114c17d20bd08461b989d683ff05540dc41ed84ee267c0f640a98152174c10881ff0a0222e2108c4fb0f6101f6201852100f908062cc827706ad072e6b2820103961f6a0ffcc1b0ba628d20f3c687081a219411486d2820f008c343811b02031a1c130843680db050c0a7817c809f008c5e9885307ea079c0b586870046046c5e9885303ce0fd40a28d4900da04cc1688523009e041c296805b043e165433782b312fa2f3c07f8101106e2e840474107820e33f46dd8d05186d079e6c4806d804616540f38bd307ea214c0368145022a32bc0a782108227044c4fe41e78c4a09cc2e0406d8d1201b2099c001199101b6011866f0b2a04cc070806d10a606360a7835b00020acc5e7819c8267008c03bc85317a6101c12a806f199101b6011807702be2f4c2ca85b10cde0d1c276841f199209c40b1814f0ace00ec5e780658d0e0d646b283a7040a1034343867510ca01b4440403b83ce0a1401d806482371d242cb83ff15ca063408d824f0266182c6bd413388c608940bd87ba823706343a486650cd20ffc5728d510cde06e408d842103fe14b208dc08b023604ca0ffc7490b2e1994334866f02aa0c146bd418d8e92165c332866907fe2b94337818d085600046318304831b35440a1818d1af504ce07b813300a207fa110cb0305c5080613b80010396065a03ec3fb20be19a42cc807c83ff10fc263840f02f907e6337817d0312417a0bac17d01ee32bc26d86a502ea06be134835682eb267c4474167828a165c0b4415982aa050e1ad835900de3022097c5511815049e05f8220820f1654337897d10aa) (ReplayFast.packedGroup 6 0xd261a48a6686a329bc1b28b9e869f0d3c5c5868117490d3e341868518990d361b485ff14010ce6110833885e70d3411082f316460d943008a9e869b047c12f82210ed10d2e0328a67149e13bc51f434986ca2e62179c22114fa17dc4f0425f8d9a0bcc12f433986ca2eaa19bcb8506ca28fa018c24b04a6100c01842f18abe13aa16dc2db05e10cce42784da8663359c69d432d8312109a190c1f506b50c761878434814f112482080a686370e8c339853e8633363c64f403d807a2cfa0adc52702b504e609c8c9684f3128c13c43138ce62102187c3df19cd0c3680a83568153126c2858129015106360c68d9880db0474098867300560f7c03640fd8bf203f2182c69f00560fdc5a5861485230e6c14842ff8a221f0a17ec5f905b6180427d8abc85e331f42fe8ad4848321dc25d40998132090216dc6010bf22b6216cc52706190aa616c82db05e101b6098806c82732f741548ae2800b04e40028c9a85f7221c34542df9afa0b7a171d03300cd04ee171813a827317ec2fc8c00818704e4061411f8442047a17ad09b00cd0b6e2fe85f911aa2a9c55d8acb15aa027c4b142d985b20b6a178c8d712ce2aa455e8ad9013e2b42177c3df0092170a175cbc903f9019e03385fd0bf617e4557406780ce2b843018bfe80cf17fc3008ab480af019c02b892912a2248443d893a85d3272461a8c7517d6253c04f8c8685c717f43008c9a85b717f4300894485b317f430089b518fa2f6c613809f18c90b5e26e835a85ab1f24123827c85a30fec0a241fd90aa07f401542cf8be617c453642c98b2a079a0e4c053038d032602890430cd607242cb8258817702ec0644069830e0d6a00ec027003a04d2033c06900cd0af6196858480cf3104644855300cd01a6575806900cd0ace06283c685630cf426d8051206908861b4822106f62832110c8d1056226f41b4837b04410ac634385f30011080e2a082be82171b542af810b04050aae8c3842281bf037c59284f516510a9615c8524853b17dc2fa88cc851f2a54010428794d617e453d42858b2a2f8a141c06b02d505b6696816d125d09e683387be81c7038c09a400f8d2e1b34007411b87f6078408d40cd8b3a033213ac3dd06ed01ae2cb806a81a70e84069418b8ce6062a0b5c16b0f9105be20a85f902dd095636b88a7041e26aa120c3f1206508761ef80530821060634b81808187030c4c74181834a0602108c59b1535067e84f85c6818710141f9824302722d82008c0110b9e176c06183690022001c2ea816f8be22e6a061c5f114e635440614011800e004480240fd8506304c27f892881bf13ec2788b36818717c430d40b1834203dc0cf408d842215041fe85210185005e28389c68023095400b801107420cf4123824d043a04e40b983f31079021612184da80e341fc2548c3e802f095400b80bf02c21a8c0388093016101c600b80bf017a09540b086cd0642193c31c8007078a0e7c00889bd02de021459a85c3082216740d2842501be0b8c03884da810b093404682e6802f09540088017137a090200bc017000e031413c82750b3a2372038c0f91981005e12a8017137a004200bc0171636090200bc21d000e095400b88d101020e84142401784aa005c0a68d2e802f005c12a80110742001c143860516ae01c4003868700120214131880b01fa17cc1524287829a193a0b7c3a1154609d412382de80e3001c34380090bb20da4504401784aa005c366814d02dd005e10e801104aa005c0388081050b093c08a834480e309540038017002201c4120410d849a049441f4071821a424c0638b2f02a218942df85c50b3a2a8c22e8070821b0434140c247067909a6125826882df05bc326425f95ca0ffc3a48653228a165c1124241800e1a1c120800884ab001c1b4837b141a08862fb89ce843b001c45a4213867a136c0ab8d9684230ff421041f984420b7a0dbc54108c902a640f84da804706942e0401191a2001e0118007002206dc10881f90d0e008c0038011036e363434b80a91165084620186cd04032b0c21f40a98496094c05441dd89b61aac12441b7802201f40114035832214ec28e803481172b940e8406b87f2417a008c06b036e001c0458023002207740fcc37d06f60b220eec24b0d2e19bc15985a703122f940a14011804606dc0358ae5002106de04580231a9206da0e3cbcf0269022e035808b004601ac1b9812d1aa2097a0dbc02300d62a2a07fc0ff06b1022e1b9808a82b707742b0833280d7001c34b80230cde2c6c36681910f8e189c100815b0496094c0f681f90ca601ac21285a717cd056e003820100461f1c31381910d9a2c6c0db8687050a071c35f865300d6056c0798d990d560cf2100c00700461f1c31386cd04020ffc0b082108403001c3e3862703221b3473d8652838f001c0118b1b098e064410041b786e6001c34b8023038e06dc045821302b305640b3421380460874203821302aa05f42634213838e050c011408b908a022a0dbc1c7000e008c36685630322031c32980e7036e001c0c886cd0ca6158c73d41c7800e1a5c011866f0d0e165442a8cc904e2058c4fd816900020a7421340118022174c2e7836d14f506de20381430cde05540be80730f7d00460088ca10bea30120c8c3bd0c52222a036c13907c900ee263811502f900462f885fb1805001e00380110322)))) (q (q (ReplayFast.packedGroup 6 0x1a5c5f18235006e06cc0988b3e806f00c434b8be30b2e090c01b40538d2e00c45f182350936047c60484c10d4a1a8c1a2850700d9011601880050d2e019c04586cd0ac6011419d835706b605541588be30936014c00784b9029a203435f865080a719cc064404580ce024c34b867301e6038c0228053084903ce0498067000a00c41ad8155026a014c21f40bf86fa0a74461409381161b3403380310d2e19cc24d8131013e024c1d0825705bd024e6c68005011600c42b1869717c61fe40c882a323ea06dc586408b8062001434b867301160e840498247049e0d6c1588be30b3e0f7c0b8409381da022e0338031000a1a5c339808b06760d6c0aa82b109360322045c08b0129019e65a80670682024c26d839f007210a2049c005068200c434b867301660a2c16b811a80cf024c01880bf0166019c15486cf0abe2a4a059c341000a02cc01840bf812600c405f850d055102fe1a08005017e00c2059c69702ce02cc0b440bf8d2e0d6c0aa8166812732d404940b3837e0eaa049c0310d2e2f8c1a08231006e0964042c055002d00de1938031800a00c41dc839b020500c60028037032200c4042801b017e2c6c13b40858062001434b867301260ab404282710485024e01886730d2e001401b8191010a09dc84c84b5016502160028031023a30ca01bc031000a1a5c3398037010a024c19d8051038e0ac42ca835b0002335414a80f281270214002817f017e09cc8e5814b0742024a0a5c0310ce61a5c01b8085029602520bfc0ed03a1052e2ca8121839210d205fc005064200c2042c005006200dc00d80851812029e0fa8358810b00c400286970ce6021407d80f7037102166198004806f19cc34b8031017e0ab401b83a1010a029a05fc031000a1a5c33980bf0166072a05fc031000a1a5c33984b50395029e0768037814e00dc01882f5016712dc21040a78062047434b8673014e0ab40a280310d2e029c4be84b713f5029e018811d0d2e19cc053866b093a051401886730d2e029c33582750869029e00281e7006100de0188131023a19cc25a803703b6060201bc005006212d401b80670d2e04c404d811d0ce60cf461990990609026e3398778806f00143398697006212d40f3866a806332d401886cd1616029a018c095006235440904031812a02cc33481211aea094c01b81990062052c013817f013602f405f882b0c66112425f86a3035905fe6ba825307fe089405f8d36829719a434b8673094a0c3c5a582ab08c500de090803101660014367853d0b06158405380371abe3a9c0a581f6814f04840598199014e001434b86730cd237540bf8d74833300c40058121996a048458d81d0824332d40598669000a1a5c339819900ce06441a08b890431029e1a0809185160242018ccb5016619a401880a70a5a21c40e684b30241073603380a70a5a148c01840a7996a00141a080b30cd207641458157039a1a5c33984db043200cc05341d9806235440e6c0311b060742018c0b303b214b425884b3039a02cc0ec852d096612c41a08031161a048626d81210849076665a83410332055c14580b30a3212920ccc0b30682001434b86730cd237540bfc24b02ef19a43398c170431048635582968167048405986730d2e0d048218cb504b2011c02a842a828f20ac191817e824304840a382c50681029e29e86cf014d051e1a080b3196a00140ab8c32823f19cc08f4121824214b436780b30d2e19cc0a381f308021de41a0414782421a5c33983df016636b41a0412185421a5c3398341208602cc2028cc6823f089c4cf410f93b617e44ef40b38ce61a5c33580b30682169c21040b3816614b420182a081671b3c33986970cd60d042d38ac301660d0433986970cd6169c367859709b61aac0e880a7814e1852086c7e503b20662049c10f05ca024c194410b9802319c2188c96800b0014110817702422f6206ec115024a00aa002c10b073605dc29280050d2e19cc1a9811f054a077c1a182f7022a051c0c48b4b08c50016085839b0ce60bdc08f8177025200140078547130e04342938877072a03740d1cbc10b15037635f80dc821b1a5c10e400585ee05dc08f810b07360884152810d022a00ac00283f50345080e093856483bf0c5c0854177995e042a08fc10b062e0e6c6578525045e090208dd0430fa5042e08586eb05ed042e08f8b1b023e046c17b82210216080c19b81770672097c1974177844229dc5088a5b0d06125c0ef410b823e046c17b810b044205dc2a3800f0ed105de08d82f70a1604a44e382bf0d56126c339817705320fcc1a28279005608c43df417782ee169c189409f8d2e2e1c077401180220ba4179809f0bae258451f8a67118e13f453388c714b60824639409f936e31fc6338c29013e251a08fc2a7023e26f419842a7a00a0dec08f89bd06d217e4505411b82360a9c18185ad0d9a18841df831f0ca10c0e1108331054e352408d42f3943e2fac2eb8bdc854f046c08f85ad077e0c0c310864e82370bcc08d8221069e0a9c0ef8339137a0cbe2f9835083bf088453e8a771422287c4b08a5b0b260cbc0d486170dba1202091c2211531046e179835507421a5c09186cd04ae088408d834903be2a1c19c41df943e077c537435584420bcc08d833086a726f417941df869e28440ef8a5a810b091c04241df94ee293c4b0858f03bd) (q (ReplayFast.packedGroup 6 0x267c5c68650806b1a1c0028129020a00d417c86ef0be602cc05c403580a617cc1bd803481730dec51d405386f6014a00ec3a1067a091c65a801d0562034c05ad0a906b5021608c816c80ff17fc050407180e219d433c837b14a101c603f868b0be61fdc3fe87a50d9201c40598085182102ce83f84a906f6290a038c07106f62902054c1b10172138c13f828e813b004c19e8247049a32d40d880071b9600741588dbb01a6139c2a483a70139028e0cf835680cb01941ba80de813b13b43fa409594b207ec50e40898d8a28da018c031012a02241b98978801f0df4007403181120dec19e83a10061025604e80950bfe02840e98341020a1a1c002800701460dec5188a230d8a2892051c09d012a17fc05083170d0e001410b40a186fa0dec45b409d8bfe10da047c37d011d024e4c58137012502561bd834c8127032c2948004805f19f401740918b2a050a045c4370cad00d652586c5147500c601a8030811301240804085983a04bc4d0407f86f6019203ac6690cca06e2039c9d30c06288a033c127033501264de804880b309c411c90d506ad01261bd80590091014e3438005148213c45284049887e0ffc05f40458d0e00145fe40358bfe18044e8403193b6180c51340118daa028c697400f86f622fa002c0050ce6003c0188211002200d40c980b5019d00c634b8005002220a402986eb0a5a003c33980350232064c1878031009230ca007c00500220e8c00783b9013a0e1a007c03100221a5c339800f006a04640228247019e06245a58ab8808b019c01a80110232003c2a286eb0746070c022860b126607aa022c697000a01140188011006a04ac04d81190dd606cc619807306b5019e0188035002204ac08c8045001e151400286eb0d2e1b3c0f987c500c706cc619400f8062001400886eb00ce1b340c88b89006a0464619856300c6091c00780ef03c605341eb4067808a3352031c0451619014e18d8010808b00c400280110dd600d408c824b049e1a5c3398167019207d40bb403594ba0042018c7c90023001414880311636004400280350062158c60c81e500520d0419e8207008a018c28a8042808b0014008803518320794014820713c62c3201ac031163600c401a8cb507420cf41278011000a06445c4835b030a061c34b8673084609d41ef811a806b011434b867300a6055c1458035094a046a01ac067002200c40228053006a00140c886cd0252051c3de80c700ea0684837865280cf004402280530516055c34b86730236148425240358516055c00286970ce6046c01a84a480a70014008834100ce0ad41ad4045800a00c4022801103222e241298c6304d101160088341022a04a40758052806300140188011008a054c4c590930cd2295c35f85be80db022403f40458d2e00440368045196a04540188085058a19cc0194085996a0454126822280df0b3c1434045802201b401886970ce601bc0428129022a049402281b2810b01b403780010062004434b8673010a089c045809100de19cc34b8031000a00440368001010a022c31584db008a053c0cb82dd00c60742045c4db0d56092401b87d4810b136c35284c1097e07bc0ce81970b02080a037c0050ce600c40088c6300de01b434b8095008b1654022905e80df0014008806d18c60b4404a406d80620cf41d088530129010e8c3919f10e500c60028011006202a40f29091172e054c60c8029040e08d40dd8341067a1aac03782ff008601b419280a109d206ac03a8873233e000c09d82db05fa13ec55d406d864a3dfc7de8f9705260b1c0874043806214540084031800a004434b86730062010c854822d00020d644cf814f098206243528427030e136a021c33d0742010c04a4067867a1a941a081290d2e19cc03381ef0982267c06c909880cf19cc1ac81b901b23022021c03100ce42a41258b89133e031402184c480cf004402cc341007703ac01d4031800a004434b867318c60d6c0188187030a0164033806d048e0cb2036c12502521a5c1458eb50135019e2e4800506b606140c3812906ae0ef40af8347067a059435583a1064a056c1a58f7f1f7a3e2470980d5067d0166002801106b600c40c281870252318c34b867300b201142134059800a004401881250252318c029c6970ce605f418e4031996a02543398697000a00446318341006201141a08253049605f402c40458b4e0c3a01bc0550e0500c60188cb5012900c60ee801180220a440024011806e2c6c0228673000a00c401b80850116093402980010742019c34b806d038e0ac433482f1043e004405d83e280db09c4339806c811703b4042c031006e014c033809480db084412140678d2e19cc2ca8285038e0724129843480a732d403380b300a60aa2033c341008a02cc0d9805500022dd40184053806e00c41a08cb500a5011603383a1000a0abc0188037008a019c12386730422090c65a8067806e334c04a8cc9006d014e34b82850936026c0988084808b03b401b8cd3012a00c401b8697050a16543398121068100de01880050d2e011401b8053045a42a44cf84c10d4a019c109806d003a034a036c04500a608b4854899f09821a9426d406798c2059a029c037008a0d0400d8c09133e03942604037808a2e5c018869717c6126c11a811f04ee302405e830109821a8c3528053006e1e3c0fc40378062) (ReplayFast.packedGroup 6 0x1b8203eca4714be256c5388a6f142e29a42a8820b09ea0eb404240658032016c0028053001617240328cb5020a04a403b837b0661019602d800b00ca0dec09d4077948e29c40448a6e80d30d0418b8005030e1bc2032c9db0bfa29b202dc01900a6016c65a83a1016a0cf202dc06900a7002c029800f801e29bc1bc894680a719cc04e805300b604740478c33067a08d4352869f03e219aa029c341196a0262017c9b717ba319c085813903523c9200cc00b00a60064032855500ee149c03e8215005e214c2ca81330226038203ec0650032149c029800b0aaa01dc0178bd31aa2214c2ca81e1080e04cc070814f01620d640ce82ed218e1072017c01900ca1554017808b003201942aa8260805f00640328555001601dc02983ff005d01de23b844080cb02cc00c4039818e058a017c251087d006601c813d116600bc1368018805f031401c813d11662194029807f00fa02040328077029e02442638019163604cc1ac802f081900660628039027a22cc0298081004e00640f080d080ff1b4c59e403980a603140f0803880ef08fc56b406590ca01946de8b3c807300e412e8076805f0e9c017407780ea17c42f74075815e11c201cc0c5116601fc03a8bd307ce16a483c869301761a6c2768077019241f401c8cfd0c0a011203ac07f087622cc062866f014641f403d8039019216a424a84ef0176154430686b3008a04fc1f3807520bd032e33786690cca165c06540d18056053c60b8c62819707fc01540c782aa305c63440c5801611dc062800b08810316005825d0709030e60085f5192d02fe07f866a817305ec2b640b38e0e22ca051c0b906de031a037c3ff046e40ca029c00b00a601bc23b80b3014501be029800b00de1104059c28901b102be1b98d7881470dec5de40939a0a36ea042c67b110101be1338a9680a7097409e843b0bfa02140654039817e0dbc061401d859210d2005c06f01aa00142d0800b01c6007404980d103c9007603780d50016038c00e80eb196a081c1d0833d0ce600e434c83df0a4e108c19580b28073001410383a1067a166c29380a3000210a200ec0d501c61bac005806f000a03bc00e8cb50742091c01c86d50a4e02bc0298bbf1a5e035c29283c3053610a201cc06f0071007607780d501c61bac005806f000a19cc00e85a1051603cc19d81250252037c07680bd018a276407e853d082215b408040fd8b4203f436a843d031903b62d080df0daa03b431c8485031a14f420881018a4e068a076c5a101be040429e814101da43ea080c5a101fb1044293842081e7168403780d5000a002c07184db003a007c06f40e5845a0392077c0e3001601bc06a8005003a168419e831706821a9435583a101be03bc0798b6503060aea079c26f01c903be35586a501da194431c8485031903b68378b6481bf172406f40eb80de007457740e58daa07b206fc06d064a037a005c06f01aa0014339800b196a0e8419e824d048e03940d880e3040e262c84881e512a625aa072c0d5001632d4082806f000a007407181290be632c46188c5301a63212066c3791229010607289e0806f0c5c19e8357041a0e7a005c06f01aa00142d080eb01de002c4c5909103ca09941cd822a801701bc06a80eb0dd60074077800b000a00dc657810501d900de300896915b62bcc5638abf11062aaa005c6eb000a16842d5812909b61aac00580370199002e2d0860112d22b6c5798ac715560eb4105830b0aa22204276800b008103be03780d501d6001418b821700de0354075801d03a60d04082800501db180456d8af3158e034c55f40eb80de0074075860113c103ae30080e586f22362066c7d5019a0d5a06fc62f01bd038e00e806f0be625341bc8a7c819b09641e183110199037e0608fc281b3180c04540d580de073a065c8b106e2273204ec09d196a0e84140805a8193032c1b780c88197032c4f540b5816a061c34940d390f60f2c11e40b5816a0d62037c25d027a01bc2d0837907c501be09e85a100dd033e83c869b20fa0e8419e8cb50cda064c16a866b04320f7416240cb86e222e2064c37911c1031e1bc88ea817f02fc4f640c386f2238a05fc371117502ee05d836f06f223ca05dc927119102e6460837113e9029e84885170d4a0992034c69320f21a94132806909b502760318071068202660ab808f986642a46c340638f922974095811900c502161bc836f119501fe03f837906de239a03fc8bd06e227c2038c01b00b7029c6048320808b069c1314039803a16841984035970e0b7a00ec01d0be618041bd89dc803b016c122800700e200d403f803907420cf41238cb500a219cc04c8dcb056200741ad8001036a07cc04382eb0afe31aa01cc245006a01fc02d83a1067a091c65a80510ce6001c04280451a5e050401c81b4808b00d4122808f008a19d4038800701fa17cc1bd86ef0172292c5da88c280ff01fc01ac007048a32d41d0833d048e02fc103811500b601443398527006a069417780bb0b8501c602d824507420cf41238cb500a2030a02dc24507420cf41238cb500b60464063805102d9016e1228071008a001c063808d013a087c343805b0a5a17cc1658f6c818f01fc038c245196a04a437583a1067a091c0828687000a001c03880bf822a014433981e5212206c40ca80bb800206d2059c00106b5026604c827c80a7))) (q (ReplayFast.packedGroup 6 0x401388fb11ea00bc48285a920fa241c47b800f11fa17cc480400f8aa21254277800f0aee1f343e587a52026129c1f38bd311fe269c480400f8b4213bc018804507ce115c5e9800f11fd00c6302863f1686240a017c6870031009e3838018804b009483e843f098e101c20f881d02fa03dc1a0801c804b009c1fa8025028a41f400e4027804a011c11440258cde41f401783ff004e107c0238123004a09aa013d07d003200bc0138025008e41f40a887f3003a05cc06e86a5038a3592017c02f0a2a054440e905e805f41f400c400980020022014c42900521b542c186ab0b0a063c26d40298e0e0072011c55119ba098a010c4f309de239a00fc105040a397200ec0010ee9006e50f83ad1509006600082f680230004110400f892a19ec2a884ef04c6011435988091016203c3d287010d92225426b8579007e020c20980aa80170f040104007995e416c12d400381d20ca2000c0190ce60004001800b0cce1a6434b86650d3e34e419e8051001e001c1258d51199233f45e981d50152058c010850d0125003e4c5822b2121002e00180010032002c2ca8169098d002e00080190ce6000c595800b131642441038265014e0e6c002822a8017000400c867300062cac005800f00220074028801b048e00ac0fe851318d5006e00c8003003a0044028809b036609ea008c0190016003c000838d0679000e0008003002230640f289e28023006400080030022199434f833d049600e482f40118032000c4de800102b20cf400886a5027a00144f181ed006d004600c8001000626f41928011067a0c5c3e480490d56007c002804100da362c00d8039086a0b04060862f01963df47c6804b059a396a00fd07d00010046339834109b6092c129869f0196021a001c0010032000c60c81e502a600a418b8207014e001437840038006002c09e800e8007000400c800b000e1bac60c81e5212200a41198341040e0c9405380690b9242240218002800f0004005907d001d000600c8011004604f40028001137a2f4c00386990d36478c61b820d0ca5001e00880010b2a0064339802310a62f4c125813d000a25f40c4827517ce02fc657822a80030064011813d000a007c34c869b035e00640058023027a003c375801f0cce199469c8105000a04a403e869f067a00040038080803f00640058011004604f400780050ce600bc0828125022a04a40d2818b00fa007c293833d05de10a402e818f16c900be00c8023027a00143398caf0682136c65a8157005e00cc162402f8d4a06ba011c019004600b62d48004804700b400c8023137a0c9401786eb00621a6c34f9079067a00ec000823b00da001e00381b480771a641ad8357065640544ec8110806300bc016802300220064339803b01ba0f7c4fd8cc9000200c201dc59504960c5c02c402f805a006401189bd064a00442ca8321098e0004018869b036a08ec83c802e806325f413a8424805f001c036402d8032136c3529079000a006426d869f00460d041258caf00221654339802d17a60fd40b1804f045602fa016c01909b61a7c0118341049632bc00885950ce608641398bd302c60f0c05f4023803200b4026802d0032008c08a8011024a06940948105007601f4017835b06ae061c62d82bd0b8d00be00c802d004600ec01783a1067a00042148129020a149c03e402f803200b40118129020a002c192803b00ee01f4017806f06b500be00c8115002204940d281290dd619cc005827104ca06cc06e869f07360b640e0830f00f2347c4ec9033006200ba011c019005a008c026c25d0009008e00c8cb50682055c01686eb195e004401d805300ae0d5c1e183110046013402a82e280af006401686eb0076014c1a0800100bd014e0058cb5211232bc02985fd0435014e03f8a6e80770974016c019005a0044031800b019e003a016c00b001e16a40058019001e004400e8105064209cc138802d00760e8419e87071b960ac40008255043e03ec07c835903d2047c1d383c30e1e159c02b847b1ece3dd43228f448077003c4278212805b004400c832104e2002c007867304860ab434d9096803b002c00c8333001d004600c80110dd61f2452e8119011d004600c802d137a014c0028011020a0074129803b00ca001c17c8269023a045416480a120be0f9c02d8603104d016e17d805a80df0cac402406580760064016801d04a6004402989bd04d2045402080650c06033202dc37b00e500ee016801100320074129803b022a09a201dc3ff0592417a00ec011003200b401d807103a6100c00e401180b600640168053002101963018a2e802326f4002806f0022074202dc019005a016c1a0825304960a34068405b803200b4029800500ca14b41a08253195e016c2d3842b219a0004186405b8682023c26d869f0ce6016a032c34104a6092c201817880a700b4029807b04ba01c202dc219215202fa029c333003100b600c800b00b600140328053005a32d4082807d00ee0dec040c005136e312c6338081014a030a040cc9f063200345ee407794de001c03b407d801601f41bd8c9f189630a40698c7e80fb291c52f8a7101a628da016c00b00b6422403e837b005901f62fb8a6a80a7019400c805b000a014c2d581d30252136c65a86a500fa03940d7407d8016422403e837b00ff26dc64f8c4b063231fc18a91b90416) (q (ReplayFast.packedGroup 5 0x1c1f9849b0532420c283878f002612f416f801702a200ac03380028057463416180bd060d000e0a8801309360a64841878f05be141c1ca82b7021a0b9c0cd814d000500a600583f309360a642838671208600ac08b8151005e0672003c007005a00a4201849b053219c4005904304b500a6841850707e6126c14c84e702a22ebc0148d4b005500a6003849b0a0e138c35e90830f1e0004338809f03ae1ebc1ea4007a1061e3c000800700520acc01d402987e6001c01483f321061e3c000811705722e0c5b683d48053126c14c90830f1e000400982df100e0c241e382b9138600aa003c40309360a64841878f0002004c01f80290fe62ebc26d825b000e08bc8588d6303f100a65db849b0532420c00080130ad20acc01e825b0df200a201fc5070d2604a400e403ba162358c6dc815d05c1002e3c780010d321a5c34e87cf03aa002a00bc017080a00aa017c41f102d00a60de905a804f00a40138018805317c44614027827a007c01789f8803f0004507803b0002283c0148a81004e29942958739150641f4526801f147a20a42d5809512bd007e1d7806110f6007c21c403b86ce231201cc00105a500be0008d6c804f00bc4628367004d00be2aa8a810053000480240278002283a011c075066a00e45404021802a00bc2d488f0802b010400a8021004e23ba00ac04111e6005483e80408043008447980410052005638380148043010428f803a802b238447386af11c62ac40108495007e0064368804311d2005425387a513d10056368863b092a19f440c881507d20fb41f58b4313d218143d2826300461acc44a880b101e03d438086c919e615e423780db091a1e7487e80150106164405b404391c627a43d28ced07ce0802020c02f11e100fe05688ee807700bc84688f0805300bc54488f0804f01ec2fc88e8800b0014014858b004d0016002803b0daa00fc2b08160800b001401d86d50b5200fa002c03b003a001405c8d2e807f2d6c0a4403b8daa052432980e702e900a60148527004d00a636a81c5005100e61b28032806f41e400e403380022c140198b9f137a2a7c2fb8baa806700042f98baa801f009c000800f00660de450440338032003c0008039003200cc00784f7006e154410785790f96404c1318605168500ce019800102dd00de00c800f0b5200ea019c0010066003c01b806b02d60de44f2403b80020de45094037801e00dc0008379140100e61bc8502806f003c000837106f2180c2fa812d137a273a019c0190066003c1bc85a90002280c4ab8a130212034c281403380f60062007c019001e147c000800f211a240c2fc807b11f900c62848692801f) (ReplayFast.packedGroup 4 0x1001e001c12e802680030074016800b0002006400785ab007600bc00d80130002000c00f800d007d00060188001001e01040088029001217fc0154001800200242f98014800300040128d7a800300542fb80050086008c00b8283000226f40198039004200dc01a803d00c1010e0188010800b00c40028010806317c400a4003806202340018040805304f4014403d841600f2011c13d00390056007801480230044011401b8022006a020c0110ed100fe0088960807b00444b4403b80222a1201cc011157d00de0088ada806b0044579403380222a7a017c011143d00ae0088a2e80430044563401f8022293a00ac01114f9004e003802f003e00ac0108013053e0052017c00111f200ac14f80218056007c017800704ba0082017c35f00022e442f88b92803f00ac09e801f0bf200ba015c033005500be01789bd012e00cc09e802a806700040078a06803f003c00f402f801e294a015c00f14b500a64de801c802f00b43668036801f0d941b7800f06f600ca007c6930a56003a009c02d0b5200e2005c6eb0031001e1b3815f001d000e01880190936000c3e786a3107a03c400e4003a1061e3c001802909360a6400580130ce200d2001c3f30936041c1f983d90052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38845 : (runProg 6 (evenMask 217) (s38845,get4 s38845 0) p38845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h79 h84 h89 h96 h99 h100 h104 h109 h116 h117 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s38845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R Z7851 u116 116),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R Z5091 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1751 100),Z5741,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6790,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z247,(R Z4630 u109 109),Z247,Z247⟩,⟨(R u28 Z972 28),(R Z5190 u84 84),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2018 71),Z5844,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),(R Z7063 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4809 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R Z5323 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2261,Z6124,Z2261,Z2261⟩,⟨Z3373,(R Z7281 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u28 Z566 28),Z4955,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1447,(R Z5460 u117 117),Z1447,Z1447⟩,⟨Z2487,Z6440,Z2487,Z2487⟩,⟨Z3635,(R Z7586 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4022,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z808 u79 79) u96 96),(R Z5114 u84 84),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),Z5772,(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,⟨Z2856,Z6890,Z2856,Z2856⟩⟩,⟨⟨(R Z297 u69 69),Z4741,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u28 Z988 28),Z5221,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u121 Z2123 121),(R Z5863 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3200 126),(R Z7152 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z478,Z4865,Z478,Z478⟩,⟨Z1224,Z5371,Z1224,Z1224⟩,⟨(R u100 Z2283 100),(R Z6208 u99 99),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3425,(R Z7305 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z598 u92 92),(R Z5017 u117 117),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u126 Z1544 126),(R Z5499 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,(R Z6516 u104 104),Z2560,Z2560⟩,⟨Z3696,Z7709,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4290,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z885,(R Z5156 u84 84),Z885,Z885⟩,⟨(R (R Z1919 u69 69) u109 109),Z5799,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2884,(R Z6927 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z328 71),(R Z4763 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5277 u109 109),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2185,Z5980,Z2185,Z2185⟩,⟨(R Z3258 u123 123),Z7184,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z500,Z4889,Z500,Z500⟩,⟨(R (R Z1338 u89 89) u92 92),(R Z5390 u109 109),(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,⟨(R u126 Z2391 126),(R Z6276 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,(R Z7439 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5050,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5547 u117 117),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6632 u99 99),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3750,Z7731,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4405 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z5173 u84 84),Z917,Z917⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5822 u109 109),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2951 121),(R (R Z7017 u99 99) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4789,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1125 u118 118),Z5300,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2228,Z6048,Z2228,Z2228⟩,⟨Z3321,Z7242,Z3321,Z3321⟩⟩,⟨⟨Z547,(R Z4919 u84 84),Z547,Z547⟩,⟨(R u28 Z1397 28),Z5410,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2435,Z6356,Z2435,Z2435⟩,⟨Z3566,Z7478,Z3566,Z3566⟩⟩,⟨⟨Z692,(R Z5071 u84 84),Z692,Z692⟩,⟨(R u65 Z1703 65),Z5578,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2690 u36 36),(R Z6696 u116 116),(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3818,(R (R Z7823 u99 99) u104 104),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z771,(R Z5095 u84 84),Z771,Z771⟩,⟨Z1755,(R Z5747 u117 117),Z1755,Z1755⟩,⟨Z2827,Z6807,Z2827,Z2827⟩⟩,⟨⟨Z270,Z4655,Z270,Z270⟩,⟨Z976,Z5197,Z976,Z976⟩,⟨Z2044,Z5851,Z2044,Z2044⟩,⟨(R u28 Z3091 28),Z7076,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z453,Z4816,Z453,Z453⟩,⟨(R u71 Z1169 71),Z5330,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2271,Z6148,Z2271,Z2271⟩,⟨Z3380,Z7287,Z3380,Z3380⟩⟩,⟨⟨Z577,Z4969,Z577,Z577⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5477 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2504 u104 104),Z6460,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3647,(R Z7628 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4058,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R Z5143 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),Z5777,(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,⟨Z2860,Z6895,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z306 7),Z4746,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1032,Z5232,Z1032,Z1032⟩,⟨(R (R Z2159 u46 46) u58 58),Z5867,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),(R (R Z7156 u99 99) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z482,Z4873,Z482,Z482⟩,⟨(R (R Z1233 u84 84) u96 96),Z5375,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2287,Z6224,Z2287,Z2287⟩,⟨Z3441,(R Z7348 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z609,(R (R Z5032 u109 109) u117 117),Z609,Z609⟩,⟨(R u32 Z1554 32),(R Z5503 u117 117),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6572,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3713,(R (R Z7716 u99 99) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4306,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,(R Z5160 u84 84),Z897,Z897⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5804,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨Z2897,(R Z6941 u104 104),Z2897,Z2897⟩⟩,⟨⟨Z334,(R Z4767 u84 84),Z334,Z334⟩,⟨Z1079,Z5284,Z1079,Z1079⟩,⟨Z2189,(R Z6004 u99 99),Z2189,Z2189⟩,⟨(R Z3263 u123 123),Z7191,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z517,Z4895,Z517,Z517⟩,⟨(R u28 Z1346 28),(R Z5396 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨Z3503,(R Z7459 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z654,Z5054,Z654,Z654⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5560 u109 109),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2667,(R (R Z6648 u99 99) u116 116),Z2667,Z2667⟩,⟨Z3757,(R Z7785 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z162,Z4562,Z162,Z162⟩,⟨Z941,(R Z5178 u84 84),Z941,Z941⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5828 u109 109) u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2961 121),(R Z7027 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4793,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨(R (R Z2240 u99 99) u123 123),Z6068,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3328,(R Z7246 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z551,Z4935,Z551,Z551⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5415,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6380,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3594,(R Z7482 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z701,(R Z5077 u84 84),Z701,Z701⟩,⟨Z1720,(R Z5583 u117 117),Z1720,Z1720⟩,⟨(R u54 Z2729 54),(R Z6712 u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3830,(R Z7827 u99 99),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z780,(R Z5100 u84 84),Z780,Z780⟩,⟨Z1763,(R Z5757 u117 117),Z1763,Z1763⟩,⟨Z2837,Z6878,Z2837,Z2837⟩⟩,⟨⟨Z288,(R Z4695 u117 117),Z288,Z288⟩,⟨Z980,Z5202,Z980,Z980⟩,⟨(R Z2055 u36 36),Z5855,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3120 u92 92) u123 123),(R Z7116 u116 116),(R (R Z3120 u92 92) u123 123),(R (R Z3120 u92 92) u123 123)⟩⟩,⟨⟨Z465,Z4853,Z465,Z465⟩,⟨(R u71 Z1175 71),Z5339,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2275,Z6168,Z2275,Z2275⟩,⟨Z3386,(R Z7292 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z585,Z5002,Z585,Z585⟩,⟨Z1487,(R (R Z5484 u109 109) u117 117),Z1487,Z1487⟩,⟨(R u57 Z2516 57),(R Z6476 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3663,(R (R Z7671 u99 99) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4171 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R Z5147 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5784 u117 117),Z1879,Z1879⟩,⟨(R Z2873 u117 117),(R Z6899 u116 116),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4751 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1046,Z5263,Z1046,Z1046⟩,⟨Z2163,(R Z5871 u117 117),Z2163,Z2163⟩,⟨Z3231,(R Z7163 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z486,(R Z4881 u109 109),Z486,Z486⟩,⟨(R u57 Z1250 57),Z5380,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6240,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3449,(R (R Z7381 u99 99) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z621,Z5042,Z621,Z621⟩,⟨Z1566,Z5507,Z1566,Z1566⟩,⟨Z2613,Z6588,Z2613,Z2613⟩,⟨Z3722,(R Z7721 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4342,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R Z5164 u84 84),Z909,Z909⟩,⟨Z1928,(R Z5811 u117 117),Z1928,Z1928⟩,⟨(R (R Z2928 u104 104) u118 118),(R Z6980 u116 116),(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩⟩,⟨⟨(R u7 Z338 7),Z4775,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u54 Z1089 54),(R Z5289 u109 109),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2200,Z6020,Z2200,Z2200⟩,⟨(R u126 Z3301 126),Z7198,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z523,Z4902,Z523,Z523⟩,⟨Z1361,Z5402,Z1361,Z1361⟩,⟨Z2407,Z6316,Z2407,Z2407⟩,⟨Z3519,(R Z7468 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5062 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5564 u109 109),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2673,Z6664,Z2673,Z2673⟩,⟨Z3762,(R Z7792 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4586,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z958,(R Z5182 u84 84),Z958,Z958⟩,⟨(R u7 Z1986 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7033,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4797,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),Z5310,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z6088,Z2245,Z2245⟩,⟨Z3341,(R Z7263 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z555,Z4942,Z555,Z555⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5423 u109 109),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2459,Z6404,Z2459,Z2459⟩,⟨Z3611,(R Z7486 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z707 7),(R Z5081 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1739 100),(R Z5717 u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6744,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z3841,(R Z7833 u104 104),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3987,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z802,(R Z5110 u84 84),Z802,Z802⟩,⟨(R Z1789 u36 36),(R Z5766 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2848,Z6886,Z2848,Z2848⟩⟩,⟨⟨Z293,(R Z4733 u84 84),Z293,Z293⟩,⟨(R u28 Z984 28),Z5207,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u57 Z2095 57),(R Z5859 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7140 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z472,(R Z4860 u109 109),Z472,Z472⟩,⟨(R u32 Z1197 32),Z5367,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u100 Z2279 100),Z6184,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3413,Z7301,Z3413,Z3413⟩⟩,⟨⟨Z594,Z5007,Z594,Z594⟩,⟨(R Z1499 u89 89),Z5492,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u121 Z2542 121),Z6492,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,(R Z7700 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4235,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z859 u89 89),(R Z5152 u84 84),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1894,(R (R Z5792 u109 109) u117 117),Z1894,Z1894⟩,⟨(R Z2877 u117 117),Z6911,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4758 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,Z5268,Z1054,Z1054⟩,⟨Z2175,Z5964,Z2175,Z2175⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7170 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z490,(R Z4885 u117 117),Z490,Z490⟩,⟨(R (R Z1313 u30 30) u58 58),Z5384,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z6260,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3456,(R Z7393 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z631,Z5046,Z631,Z631⟩,⟨Z1592,(R Z5538 u117 117),Z1592,Z1592⟩,⟨Z2632,(R Z6604 u99 99),Z2632,Z2632⟩,⟨Z3737,(R Z7726 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4366,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z913 u84 84),(R (R Z5169 u84 84) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,(R Z5818 u109 109),Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z6990 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4782,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,Z5295,Z1108,Z1108⟩,⟨Z2212,Z6032,Z2212,Z2212⟩,⟨Z3317,(R Z7233 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z541 u79 79),(R Z4914 u84 84),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z5406,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z2425,Z6340,Z2425,Z2425⟩,⟨Z3547,(R (R Z7472 u99 99) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z680,(R Z5066 u84 84),Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5573 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2681,(R Z6680 u104 104),Z2681,Z2681⟩,⟨Z3799,(R (R Z7818 u99 99) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4602,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z967 u84 84),(R Z5186 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),Z5838,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z7049,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4805 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),Z5317,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2252,Z6104,Z2252,Z2252⟩,⟨Z3355,(R (R Z7273 u99 99) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z559,(R Z4948 u117 117),Z559,Z559⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5430,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6424 u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3619,(R Z7510 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z716 7),(R Z5085 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z5736,Z1744,Z1744⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6762 u116 116),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨Z3860,(R (R Z7844 u104 104) u116 116),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R Z7852 u116 116),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R Z5092 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1752 100),(R Z5743 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6791 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z267,(R Z4631 u109 109),Z267,Z267⟩,⟨Z973,(R Z5191 u84 84),Z973,Z973⟩,⟨(R u71 Z2019 71),(R Z5847 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z7064,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z436 u89 89),Z4810,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u71 Z1163 71),Z5324,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2267 u36 36),Z6128,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3375,(R Z7283 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z573,Z4964,Z573,Z573⟩,⟨Z1458,Z5463,Z1458,Z1458⟩,⟨(R Z2501 u104 104),(R Z6444 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3642,Z7602,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z809 u79 79) u96 96),(R Z5138 u84 84),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),Z5774,(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨Z2857,Z6892,Z2857,Z2857⟩⟩,⟨⟨(R Z298 u69 69),Z4742,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z989,Z5224,Z989,Z989⟩,⟨(R u121 Z2125 121),(R Z5864 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3202 126),(R (R Z7153 u99 99) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z479,Z4866,Z479,Z479⟩,⟨(R (R Z1229 u84 84) u96 96),Z5372,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2284,Z6212,Z2284,Z2284⟩,⟨Z3427,Z7306,Z3427,Z3427⟩⟩,⟨⟨Z599,Z5019,Z599,Z599⟩,⟨(R u126 Z1545 126),Z5500,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2576,Z6524,Z2576,Z2576⟩,⟨Z3707,(R (R Z7713 u99 99) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4295,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,(R (R Z5157 u84 84) u109 109),Z887,Z887⟩,⟨(R (R Z1920 u69 69) u117 117),Z5800,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2885,Z6928,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4764 u84 84) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5279,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2186,Z5984,Z2186,Z2186⟩,⟨(R Z3259 u123 123),(R Z7186 u116 116),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z503,(R Z4890 u117 117),Z503,Z503⟩,⟨(R Z1339 u89 89),(R Z5391 u109 109),(R Z1339 u89 89),(R Z1339 u89 89)⟩,⟨(R u126 Z2393 126),Z6280,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,Z7440,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5051 u117 117),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5551 u109 109),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R Z6636 u99 99) u104 104),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,⟨Z3752,(R Z7732 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4418,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,(R (R Z5174 u84 84) u117 117),Z926,Z926⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5824 u109 109) u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2952 121),(R (R Z7020 u99 99) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4790,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1126 u118 118),Z5301,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2236 u99 99) u123 123),Z6052,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3322,(R Z7243 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z548,Z4931,Z548,Z548⟩,⟨(R u28 Z1398 28),(R Z5412 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2444,Z6360,Z2444,Z2444⟩,⟨Z3589,(R Z7479 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z696,(R Z5072 u84 84),Z696,Z696⟩,⟨(R u65 Z1704 65),Z5580,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2691 u36 36),Z6700,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3821,(R (R Z7824 u99 99) u104 104),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z774 32),(R Z5096 u84 84),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1756,(R Z5748 u117 117),Z1756,Z1756⟩,⟨Z2828,(R Z6816 u116 116),Z2828,Z2828⟩⟩,⟨⟨Z271,Z4666,Z271,Z271⟩,⟨Z977,Z5198,Z977,Z977⟩,⟨(R Z2052 u36 36),Z5852,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7077 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z456,(R Z4818 u109 109),Z456,Z456⟩,⟨(R u71 Z1171 71),Z5334,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2272,(R Z6152 u104 104),Z2272,Z2272⟩,⟨Z3382,(R Z7288 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z579,(R Z4971 u109 109),Z579,Z579⟩,⟨(R (R Z1471 u30 30) u61 61),Z5479,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2505 u104 104),Z6464,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3649,(R Z7641 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4103,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z823 1),(R (R Z5144 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5778,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2868,(R Z6896 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z308 7),(R Z4747 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1038,Z5233,Z1038,Z1038⟩,⟨(R Z2160 u58 58),Z5868,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3209 126),(R Z7158 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z483,Z4874,Z483,Z483⟩,⟨(R (R Z1234 u84 84) u96 96),Z5376,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u100 Z2288 100),(R Z6228 u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3443,Z7349,Z3443,Z3443⟩⟩,⟨⟨Z615,Z5036,Z615,Z615⟩,⟨(R u32 Z1556 32),(R Z5504 u117 117),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6576 u99 99),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3715,(R Z7717 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4310,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z899,(R (R Z5161 u84 84) u117 117),Z899,Z899⟩,⟨Z1924,Z5805,Z1924,Z1924⟩,⟨(R (R (R Z2925 u104 104) u116 116) u118 118),Z6942,(R (R (R Z2925 u104 104) u116 116) u118 118),(R (R (R Z2925 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z335 7),Z4768,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u54 Z1080 54),(R Z5286 u109 109),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2194,Z6008,Z2194,Z2194⟩,⟨(R u126 Z3291 126),Z7193,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z518,(R Z4898 u117 117),Z518,Z518⟩,⟨(R u28 Z1347 28),Z5397,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2402,Z6300,Z2402,Z2402⟩,⟨Z3505,(R Z7461 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z657,Z5055,Z657,Z657⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5561 u109 109),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2668,(R Z6652 u99 99),Z2668,Z2668⟩,⟨Z3758,(R Z7787 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4570,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z942,(R (R Z5179 u84 84) u117 117),Z942,Z942⟩,⟨Z1977,(R Z5829 u109 109),Z1977,Z1977⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R Z7029 u104 104) u116 116),(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R u121 (R Z2964 u89 89) 121) u123 123)⟩⟩,⟨⟨(R Z386 u104 104),Z4794,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z6076 u99 99),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3331,Z7247,Z3331,Z3331⟩⟩,⟨⟨(R u28 Z552 28),Z4936,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1403 28),Z5417,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2452 u79 79),(R Z6384 u104 104),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3595,Z7483,Z3595,Z3595⟩⟩,⟨⟨Z702,(R Z5078 u84 84),Z702,Z702⟩,⟨Z1729,Z5584,Z1729,Z1729⟩,⟨Z2735,Z6713,Z2735,Z2735⟩,⟨Z3835,(R (R Z7828 u99 99) u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3979 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z795,(R Z5101 u84 84),Z795,Z795⟩,⟨Z1779,Z5758,Z1779,Z1779⟩,⟨Z2838,(R Z6879 u116 116),Z2838,Z2838⟩⟩,⟨⟨Z289,Z4699,Z289,Z289⟩,⟨(R u28 Z981 28),Z5203,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨(R (R (R Z3121 u92 92) u116 116) u123 123),(R Z7123 u104 104),(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R (R Z3121 u92 92) u116 116) u123 123)⟩⟩,⟨⟨Z467,Z4856,Z467,Z467⟩,⟨Z1182,Z5363,Z1182,Z1182⟩,⟨(R u100 Z2276 100),Z6172,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3388,Z7296,Z3388,Z3388⟩⟩,⟨⟨Z587,Z5003,Z587,Z587⟩,⟨(R Z1495 u89 89),(R Z5485 u109 109),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u57 Z2518 57),Z6480,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,(R Z7676 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4174 u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z5148 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,(R Z5785 u117 117),Z1885,Z1885⟩,⟨(R Z2874 u117 117),Z6900,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4752 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1047,(R Z5264 u117 117),Z1047,Z1047⟩,⟨Z2164,Z5872,Z2164,Z2164⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7165 u104 104) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z487,(R Z4882 u109 109),Z487,Z487⟩,⟨(R u57 Z1253 57),Z5381,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6244,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3451,(R Z7388 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z623,(R Z5043 u117 117),Z623,Z623⟩,⟨Z1568,Z5508,Z1568,Z1568⟩,⟨Z2619,Z6592,Z2619,Z2619⟩,⟨Z3729,Z7722,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4350,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z910,(R (R Z5166 u84 84) u109 109),Z910,Z910⟩,⟨(R u54 Z1930 54),(R Z5812 u117 117),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u118 118),(R Z6985 u99 99),(R (R (R Z2930 u104 104) u116 116) u118 118),(R (R (R Z2930 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4776 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,(R Z5290 u109 109),Z1103,Z1103⟩,⟨Z2206,(R Z6024 u116 116),Z2206,Z2206⟩,⟨(R u126 Z3302 126),Z7199,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z529,Z4903,Z529,Z529⟩,⟨Z1384,Z5403,Z1384,Z1384⟩,⟨Z2413,(R Z6324 u99 99),Z2413,Z2413⟩,⟨Z3521,(R (R Z7469 u99 99) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5063 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R Z5565 u109 109),Z1659,Z1659⟩,⟨Z2675,(R Z6668 u116 116),Z2675,Z2675⟩,⟨Z3763,(R Z7796 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4590 u109 109),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z961,(R (R Z5183 u84 84) u117 117),Z961,Z961⟩,⟨(R u7 Z1987 7),(R (R Z5834 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7038,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4798,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5312,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2246,Z6092,Z2246,Z2246⟩,⟨Z3351,Z7266,Z3351,Z3351⟩⟩,⟨⟨(R u28 Z556 28),(R Z4944 u109 109),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5426,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2463,Z6408,Z2463,Z2463⟩,⟨Z3613,Z7487,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R Z5082 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1740 100),Z5723,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6749,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3854,(R (R Z7835 u104 104) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z805 u79 79) u96 96),(R (R Z5111 u84 84) u117 117),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z1790 u36 36),Z5769,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2849,Z6887,Z2849,Z2849⟩⟩,⟨⟨(R Z294 u69 69),Z4735,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z985 28),Z5216,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u121 Z2112 121),Z5860,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3195 126),Z7141,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z473,Z4861,Z473,Z473⟩,⟨(R u32 Z1200 32),Z5368,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2280,Z6188,Z2280,Z2280⟩,⟨Z3415,(R Z7302 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R Z595 u92 92),Z5009,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u126 Z1533 126),(R Z5495 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2547 121),Z6500,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R Z7703 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4250,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z868,(R (R Z5153 u84 84) u117 117),Z868,Z868⟩,⟨Z1897,(R Z5793 u109 109),Z1897,Z1897⟩,⟨Z2878,(R Z6912 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),(R Z4759 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1070 u69 69),Z5271,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2177,Z5968,Z2177,Z2177⟩,⟨Z3246,Z7173,Z3246,Z3246⟩⟩,⟨⟨Z491,Z4886,Z491,Z491⟩,⟨Z1331,(R Z5386 u117 117),Z1331,Z1331⟩,⟨(R u126 Z2386 126),Z6264,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z7436,Z3458,Z3458⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5047 u117 117),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1594,Z5540,Z1594,Z1594⟩,⟨Z2635,(R Z6612 u104 104),Z2635,Z2635⟩,⟨Z3738,Z7727,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4390 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z914 u84 84),(R (R Z5170 u84 84) u109 109),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1957,(R (R Z5819 u109 109) u117 117),Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z6991,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4783,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,Z5296,Z1114,Z1114⟩,⟨Z2216,Z6036,Z2216,Z2216⟩,⟨Z3318,(R Z7236 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z544 u79 79),(R Z4915 u84 84),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z5407,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z2427,(R Z6344 u116 116),Z2427,Z2427⟩,⟨Z3550,(R Z7473 u99 99),Z3550,Z3550⟩⟩,⟨⟨Z683,(R Z5067 u84 84),Z683,Z683⟩,⟨(R u65 Z1692 65),Z5574,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2684,(R (R Z6684 u104 104) u116 116),Z2684,Z2684⟩,⟨Z3805,(R Z7819 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4603,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5187 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5839 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z7050,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4806,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z5319 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,Z6108,Z2254,Z2254⟩,⟨Z3357,(R Z7274 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u28 Z560 28),Z4950,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5455,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2479 u64 64),Z6428,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3620,(R Z7520 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z719 7),(R Z5086 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z5738,Z1746,Z1746⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6780,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z3861,(R (R Z7846 u104 104) u116 116),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,(R Z5093 u84 84),Z758,Z758⟩,⟨(R u100 Z1753 100),Z5744,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2825,Z6793,Z2825,Z2825⟩⟩,⟨⟨Z268,(R Z4646 u109 109),Z268,Z268⟩,⟨Z974,(R Z5192 u84 84),Z974,Z974⟩,⟨(R u71 Z2023 71),(R Z5848 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),(R Z7066 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,Z4811,Z440,Z440⟩,⟨(R u71 Z1165 71),Z5325,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2269,Z6136,Z2269,Z2269⟩,⟨Z3376,(R (R Z7285 u104 104) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z574,Z4965,Z574,Z574⟩,⟨Z1461,Z5471,Z1461,Z1461⟩,⟨(R Z2502 u104 104),Z6448,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3644,(R Z7624 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R Z5139 u84 84),Z811,Z811⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R Z5775 u117 117),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,⟨Z2858,Z6893,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z304 7),Z4744,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z990 28),(R Z5227 u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2131 u109 109),(R Z5865 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 Z3203 126),(R Z7154 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z480,(R Z4868 u109 109),Z480,Z480⟩,⟨(R (R Z1230 u84 84) u96 96),Z5373,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u100 Z2285 100),(R Z6216 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3428,Z7337,Z3428,Z3428⟩⟩,⟨⟨Z602,(R Z5021 u109 109),Z602,Z602⟩,⟨(R u126 Z1546 126),Z5501,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u54 Z2579 54),(R Z6528 u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3708,(R Z7714 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4298 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z888,(R Z5158 u84 84),Z888,Z888⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z5802,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨Z2888,Z6935,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z332 71),(R Z4765 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,(R Z5281 u117 117),Z1076,Z1076⟩,⟨Z2187,Z5988,Z2187,Z2187⟩,⟨(R Z3260 u123 123),Z7187,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z514,Z4891,Z514,Z514⟩,⟨(R Z1340 u92 92),(R (R Z5393 u109 109) u117 117),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u126 Z2394 126),Z6284,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,(R Z7442 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z652,(R Z5052 u117 117),Z652,Z652⟩,⟨(R (R Z1604 u79 79) u96 96),Z5558,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z6640 u99 99),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,⟨Z3754,(R (R Z7777 u99 99) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z141,Z4535,Z141,Z141⟩,⟨Z938,(R Z5175 u84 84),Z938,Z938⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5825 u109 109),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2958 121),Z7024,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4791 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1127 u118 118),Z5302,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2238 u123 123),Z6056,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3324,Z7244,Z3324,Z3324⟩⟩,⟨⟨(R u28 Z549 28),(R Z4933 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5413 u117 117),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6368,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3591,(R Z7480 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z699,(R Z5073 u84 84),Z699,Z699⟩,⟨(R Z1706 u99 99),(R Z5581 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u54 Z2722 54),(R Z6704 u116 116),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3823,(R (R (R Z7825 u99 99) u104 104) u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z776,(R (R Z5098 u84 84) u117 117),Z776,Z776⟩,⟨Z1757,Z5750,Z1757,Z1757⟩,⟨Z2830,(R Z6837 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z285,Z4670,Z285,Z285⟩,⟨(R u28 Z978 28),(R Z5200 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2053 u36 36),(R Z5853 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z3118 u116 116) u123 123),Z7078,(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨Z459,Z4824,Z459,Z459⟩,⟨(R u71 Z1172 71),(R Z5336 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2273 100),Z6160,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3384,Z7289,Z3384,Z3384⟩⟩,⟨⟨Z581,Z4973,Z581,Z581⟩,⟨(R (R Z1472 u30 30) u61 61),Z5480,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2506 u104 104),(R Z6468 u99 99),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3651,Z7642,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R Z4130 u84 84),Z35,Z35⟩,⟨(R u65 Z840 65),(R Z5145 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5780,Z1871,Z1871⟩,⟨Z2869,Z6897,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z309 7),Z4749,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1041,Z5234,Z1041,Z1041⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5869 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7159,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z484,Z4875,Z484,Z484⟩,⟨(R u57 Z1242 57),(R Z5378 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2291,Z6232,Z2291,Z2291⟩,⟨Z3445,Z7366,Z3445,Z3445⟩⟩,⟨⟨Z618,(R Z5038 u117 117),Z618,Z618⟩,⟨(R u32 Z1557 32),(R Z5505 u117 117),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2611 u118 118),Z6580,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3716,(R Z7718 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4311,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,(R Z5162 u84 84),Z907,Z907⟩,⟨Z1925,Z5809,Z1925,Z1925⟩,⟨(R (R Z2926 u116 116) u118 118),(R Z6944 u116 116),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z336 7),Z4773,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,(R Z5287 u109 109),Z1082,Z1082⟩,⟨Z2196,(R Z6012 u104 104),Z2196,Z2196⟩,⟨(R u126 Z3292 126),(R Z7195 u99 99),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z519,(R Z4899 u117 117),Z519,Z519⟩,⟨(R u28 Z1349 28),(R Z5399 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2403,Z6304,Z2403,Z2403⟩,⟨Z3506,(R Z7463 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z663,(R Z5057 u84 84),Z663,Z663⟩,⟨(R u32 Z1614 32),(R (R Z5562 u109 109) u117 117),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2670,(R Z6656 u104 104),Z2670,Z2670⟩,⟨Z3759,(R (R Z7789 u104 104) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4571,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z943,(R Z5180 u84 84),Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z5831 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7030 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R Z4795 u117 117),Z387,Z387⟩,⟨(R u7 Z1135 7),(R Z5307 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,Z6080,Z2242,Z2242⟩,⟨Z3333,(R Z7260 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z553,Z4937,Z553,Z553⟩,⟨(R u28 Z1404 28),Z5420,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6392,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3596,(R Z7484 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z703,(R Z5079 u84 84),Z703,Z703⟩,⟨Z1732,Z5585,Z1732,Z1732⟩,⟨Z2738,Z6731,Z2738,Z2738⟩,⟨Z3837,(R (R Z7830 u99 99) u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3985,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z797,(R (R Z5107 u84 84) u109 109),Z797,Z797⟩,⟨(R Z1787 u36 36),Z5759,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2839,Z6884,Z2839,Z2839⟩⟩,⟨⟨Z291,Z4703,Z291,Z291⟩,⟨Z982,(R Z5204 u117 117),Z982,Z982⟩,⟨(R u57 Z2086 57),(R Z5857 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7124,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z469,Z4857,Z469,Z469⟩,⟨(R u32 Z1193 32),(R Z5365 u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u100 Z2277 100),Z6176,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3390,Z7299,Z3390,Z3390⟩⟩,⟨⟨Z590,Z5005,Z590,Z590⟩,⟨(R Z1496 u89 89),(R Z5486 u109 109),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u121 Z2535 121),Z6484,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3666,(R (R Z7680 u104 104) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4182 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R Z5150 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,Z5786,Z1888,Z1888⟩,⟨(R Z2875 u117 117),Z6906,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4753 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1049,Z5265,Z1049,Z1049⟩,⟨Z2166,Z5956,Z2166,Z2166⟩,⟨(R (R Z3233 u61 61) u64 64),Z7167,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z488,Z4883,Z488,Z488⟩,⟨Z1288,(R Z5382 u109 109),Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),Z6248,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3452,(R (R Z7390 u104 104) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z624,Z5044,Z624,Z624⟩,⟨Z1569,(R Z5534 u109 109),Z1569,Z1569⟩,⟨Z2620,(R Z6596 u116 116),Z2620,Z2620⟩,⟨Z3733,(R Z7724 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4351,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z911 u84 84),(R (R Z5167 u84 84) u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1931,Z5814,Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z6987 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4778,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,Z5292,Z1105,Z1105⟩,⟨Z2207,Z6028,Z2207,Z2207⟩,⟨(R u126 Z3304 126),(R Z7200 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z535,(R Z4905 u84 84),Z535,Z535⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5404 u117 117),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2417,Z6328,Z2417,Z2417⟩,⟨Z3524,(R Z7470 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5064 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5570,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z6672,Z2677,Z2677⟩,⟨Z3789,(R (R Z7801 u99 99) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4594,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z964 u84 84),(R Z5184 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5835 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),Z7042,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4803,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1143 7),Z5313,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2248,(R Z6096 u116 116),Z2248,Z2248⟩,⟨Z3352,(R Z7267 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z557,Z4945,Z557,Z557⟩,⟨(R u28 Z1409 28),(R Z5427 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2472,Z6416,Z2472,Z2472⟩,⟨Z3615,(R Z7488 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z713 7),(R Z5083 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),(R Z5725 u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6760,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3858,(R Z7838 u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z806 u79 79),(R Z5112 u84 84),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1791,(R Z5770 u117 117),Z1791,Z1791⟩,⟨Z2850,Z6888,Z2850,Z2850⟩⟩,⟨⟨(R Z295 u69 69),Z4737,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z986,(R Z5218 u117 117),Z986,Z986⟩,⟨(R u121 Z2117 121),Z5861,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),(R Z7143 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z476,Z4863,Z476,Z476⟩,⟨Z1205,(R Z5369 u117 117),Z1205,Z1205⟩,⟨Z2281,Z6192,Z2281,Z2281⟩,⟨Z3422,Z7303,Z3422,Z3422⟩⟩,⟨⟨(R Z596 u92 92),(R Z5013 u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u126 Z1535 126),Z5496,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),(R Z6508 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R Z7705 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4254,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z877,(R Z5154 u84 84),Z877,Z877⟩,⟨Z1898,(R Z5794 u109 109),Z1898,Z1898⟩,⟨(R u54 Z2879 54),(R Z6915 u116 116),(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4761 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5274,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2180,Z5972,Z2180,Z2180⟩,⟨Z3247,Z7177,Z3247,Z3247⟩⟩,⟨⟨Z492,Z4887,Z492,Z492⟩,⟨(R (R Z1336 u89 89) u92 92),Z5388,(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,⟨(R u126 Z2388 126),(R Z6268 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,(R Z7437 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5048,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1597,Z5541,Z1597,Z1597⟩,⟨Z2652,Z6620,Z2652,Z2652⟩,⟨Z3739,(R Z7728 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4393,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,(R (R Z5171 u84 84) u109 109),Z915,Z915⟩,⟨Z1959,(R Z5820 u109 109),Z1959,Z1959⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7005,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4784,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1119,Z5297,Z1119,Z1119⟩,⟨Z2219,Z6040,Z2219,Z2219⟩,⟨Z3319,Z7240,Z3319,Z3319⟩⟩,⟨⟨(R Z545 u79 79),(R Z4916 u84 84),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z5408 u117 117),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2432,Z6348,Z2432,Z2432⟩,⟨Z3551,(R Z7474 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z685,(R (R Z5069 u84 84) u117 117),Z685,Z685⟩,⟨(R u65 Z1694 65),Z5575,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2687 u36 36),(R Z6688 u104 104),(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3806,(R (R Z7821 u99 99) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4614,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,(R (R Z5188 u84 84) u117 117),Z969,Z969⟩,⟨(R u7 Z1996 7),Z5840,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),(R Z7051 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4807,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z5320,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2255,Z6112,Z2255,Z2255⟩,⟨Z3359,(R (R Z7276 u99 99) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u28 Z563 28),Z4951,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5456 u109 109),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2481,(R Z6432 u104 104),Z2481,Z2481⟩,⟨Z3632,Z7521,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z720 7),(R Z5087 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1749 100),(R Z5739 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6784,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨Z3863,(R (R Z7848 u104 104) u116 116),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z770 32),(R (R Z5094 u84 84) u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1754 100),Z5746,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2826,(R Z6804 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z269,Z4654,Z269,Z269⟩,⟨(R u28 Z975 28),Z5194,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5850,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3071,(R Z7075 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z452,Z4812,Z452,Z452⟩,⟨(R u71 Z1167 71),Z5326,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2270 100),(R Z6144 u99 99),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3378,(R Z7286 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z576,Z4968,Z576,Z576⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5473 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2503,Z6452,Z2503,Z2503⟩,⟨Z3645,Z7627,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R Z5142 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),Z5776,(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨Z2859,(R Z6894 u99 99),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z305 7),Z4745,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,Z5229,Z1023,Z1023⟩,⟨(R (R Z2157 u46 46) u58 58),Z5866,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z7155 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z481,Z4869,Z481,Z481⟩,⟨(R Z1231 u84 84),(R Z5374 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2286 100),Z6220,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3430,(R Z7341 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z606,(R Z5030 u109 109),Z606,Z606⟩,⟨Z1553,Z5502,Z1553,Z1553⟩,⟨Z2596,Z6532,Z2596,Z2596⟩,⟨Z3710,(R Z7715 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4302,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z895,(R Z5159 u84 84),Z895,Z895⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5803 u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u54 Z2890 54),(R Z6939 u99 99),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4766 u84 84),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1077,Z5283,Z1077,Z1077⟩,⟨Z2188,Z5996,Z2188,Z2188⟩,⟨Z3261,Z7189,Z3261,Z3261⟩⟩,⟨⟨Z515,Z4892,Z515,Z515⟩,⟨Z1341,(R Z5395 u109 109),Z1341,Z1341⟩,⟨(R Z2396 u109 109),(R Z6288 u116 116),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3501,Z7443,Z3501,Z3501⟩⟩,⟨⟨Z653,(R Z5053 u117 117),Z653,Z653⟩,⟨(R Z1605 u79 79),(R Z5559 u109 109),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z6644 u99 99),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3756,(R (R Z7780 u99 99) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z158,Z4554,Z158,Z158⟩,⟨Z940,(R Z5176 u84 84),Z940,Z940⟩,⟨(R Z1975 u118 118),(R Z5826 u109 109),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2959 121),(R Z7025 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4792,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1128 u118 118),(R Z5303 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2239 u99 99) u123 123),Z6060,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3326,Z7245,Z3326,Z3326⟩⟩,⟨⟨Z550,Z4934,Z550,Z550⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5414 u117 117),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6376 u99 99),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3593,(R (R Z7481 u104 104) u116 116),Z3593,Z3593⟩⟩,⟨⟨Z700,(R Z5074 u84 84),Z700,Z700⟩,⟨Z1712,(R Z5582 u117 117),Z1712,Z1712⟩,⟨(R u54 Z2723 54),Z6708,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3824,(R (R Z7826 u99 99) u104 104),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z777 32),(R Z5099 u84 84),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1758,Z5754,Z1758,Z1758⟩,⟨Z2836,(R Z6866 u99 99),Z2836,Z2836⟩⟩,⟨⟨Z287,Z4675,Z287,Z287⟩,⟨(R u28 Z979 28),Z5201,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2054,Z5854,Z2054,Z2054⟩,⟨(R (R (R Z3119 u92 92) u116 116) u123 123),(R Z7080 u116 116),(R (R (R Z3119 u92 92) u116 116) u123 123),(R (R (R Z3119 u92 92) u116 116) u123 123)⟩⟩,⟨⟨Z461,Z4825,Z461,Z461⟩,⟨(R u71 Z1174 71),Z5338,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2274,(R Z6164 u116 116),Z2274,Z2274⟩,⟨Z3385,(R Z7290 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z583,(R Z4975 u117 117),Z583,Z583⟩,⟨Z1475,(R Z5483 u109 109),Z1475,Z1475⟩,⟨(R u57 Z2509 57),Z6472,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R Z7655 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R Z5146 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,(R Z5783 u117 117),Z1876,Z1876⟩,⟨(R Z2872 u117 117),Z6898,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u7 Z311 7),Z4750,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1044,Z5262,Z1044,Z1044⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5870 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3211,(R Z7161 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z485,(R Z4876 u109 109),Z485,Z485⟩,⟨(R u57 Z1248 57),Z5379,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6236,Z2310,Z2310⟩,⟨Z3446,(R Z7368 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z620,Z5041,Z620,Z620⟩,⟨(R u32 Z1560 32),Z5506,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6584 u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3719,Z7719,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4334,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R Z5163 u84 84),Z908,Z908⟩,⟨(R u54 Z1927 54),Z5810,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),(R Z6957 u116 116),(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z337 7),Z4774,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,(R (R Z5288 u109 109) u117 117),Z1088,Z1088⟩,⟨Z2198,Z6016,Z2198,Z2198⟩,⟨(R u126 Z3293 126),(R Z7197 u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z522,Z4901,Z522,Z522⟩,⟨Z1358,Z5401,Z1358,Z1358⟩,⟨Z2404,Z6308,Z2404,Z2404⟩,⟨Z3517,Z7465,Z3517,Z3517⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5058 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5563 u109 109),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2671,Z6660,Z2671,Z2671⟩,⟨Z3760,(R Z7790 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4582,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z954,(R Z5181 u84 84),Z954,Z954⟩,⟨(R u7 Z1984 7),(R (R Z5832 u109 109) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7031,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4796,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R Z5308 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2243,(R Z6084 u104 104),Z2243,Z2243⟩,⟨Z3337,Z7262,Z3337,Z3337⟩⟩,⟨⟨(R u28 Z554 28),Z4941,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5422,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2454,Z6400,Z2454,Z2454⟩,⟨Z3610,Z7485,Z3610,Z3610⟩⟩,⟨⟨Z704,(R (R Z5080 u84 84) u109 109),Z704,Z704⟩,⟨(R Z1735 u36 36),Z5586,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2745 u61 61),Z6733,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3839,(R (R Z7832 u99 99) u116 116),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3986,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,(R Z5109 u84 84),Z799,Z799⟩,⟨(R Z1788 u36 36),(R (R Z5764 u109 109) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2842,Z6885,Z2842,Z2842⟩⟩,⟨⟨Z292,Z4707,Z292,Z292⟩,⟨Z983,Z5206,Z983,Z983⟩,⟨(R u57 Z2089 57),(R Z5858 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7126 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z470,Z4859,Z470,Z470⟩,⟨Z1195,Z5366,Z1195,Z1195⟩,⟨Z2278,Z6180,Z2278,Z2278⟩,⟨Z3412,(R Z7300 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R Z593 u92 92),Z5006,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1498 u89 89),(R Z5487 u109 109),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u121 Z2541 121),(R Z6488 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R Z7683 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4221 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R Z5151 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5791 u109 109),Z1893,Z1893⟩,⟨Z2876,Z6909,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z316 7),(R Z4757 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,Z5266,Z1051,Z1051⟩,⟨Z2171,Z5960,Z2171,Z2171⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7168 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z489,Z4884,Z489,Z489⟩,⟨(R u28 Z1302 28),Z5383,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6252,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,Z7392,Z3454,Z3454⟩⟩,⟨⟨Z625,Z5045,Z625,Z625⟩,⟨Z1579,Z5537,Z1579,Z1579⟩,⟨Z2623,Z6600,Z2623,Z2623⟩,⟨Z3735,(R (R Z7725 u104 104) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4362,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z912 u84 84),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u54 Z1936 54),Z5815,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z2941 57),Z6988,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4781,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1107,(R Z5294 u117 117),Z1107,Z1107⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨(R Z3315 u96 96),Z7201,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4906 u84 84),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z5405,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨Z2423,(R Z6332 u104 104),Z2423,Z2423⟩,⟨Z3545,(R Z7471 u99 99),Z3545,Z3545⟩⟩,⟨⟨Z679,(R (R Z5065 u84 84) u109 109),Z679,Z679⟩,⟨(R u1 Z1666 1),Z5571,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2679,(R Z6676 u104 104),Z2679,Z2679⟩,⟨Z3795,Z7807,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4595,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z966 u84 84),(R Z5185 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5836 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z7048 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4804,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),Z5316,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2249,Z6100,Z2249,Z2249⟩,⟨Z3353,(R Z7270 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u28 Z558 28),Z4946,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1410 28),Z5429,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6420,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3618,(R Z7499 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5084 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,(R Z5731 u109 109),Z1743,Z1743⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6761,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3859,(R Z7843 u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z807 u79 79) u96 96),(R Z5113 u84 84),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u100 Z1859 100),Z5771,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2851,Z6889,Z2851,Z2851⟩⟩,⟨⟨(R Z296 u69 69),Z4740,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z987 28),Z5220,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2119 121),Z5862,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),Z7148,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z477,(R Z4864 u117 117),Z477,Z477⟩,⟨Z1212,Z5370,Z1212,Z1212⟩,⟨(R u100 Z2282 100),Z6200,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3424,Z7304,Z3424,Z3424⟩⟩,⟨⟨(R Z597 u92 92),Z5015,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u126 Z1536 126),Z5497,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2556 u117 117),Z6512,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3694,(R Z7707 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4278,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z879,(R Z5155 u84 84),Z879,Z879⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5795 u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u54 Z2881 54),(R Z6925 u99 99),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4762 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5275,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2183,Z5976,Z2183,Z2183⟩,⟨Z3257,(R Z7183 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z493,Z4888,Z493,Z493⟩,⟨(R (R Z1337 u89 89) u92 92),Z5389,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R u126 Z2390 126),Z6272,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3488,Z7438,Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5049,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5545,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z6628,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,⟨Z3741,(R Z7730 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4403,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z916 u84 84),(R Z5172 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1968,(R Z5821 u109 109),Z1968,Z1968⟩,⟨(R u121 Z2950 121),(R Z7016 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4785,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1124 u118 118),(R Z5299 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2222,Z6044,Z2222,Z2222⟩,⟨Z3320,(R Z7241 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z546,(R Z4918 u84 84),Z546,Z546⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5409,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2433,Z6352,Z2433,Z2433⟩,⟨Z3563,(R Z7477 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z689,(R Z5070 u84 84),Z689,Z689⟩,⟨(R u65 Z1695 65),(R Z5577 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2689 u36 36),Z6692,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3808,(R Z7822 u99 99),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4618,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z971,(R (R Z5189 u84 84) u117 117),Z971,Z971⟩,⟨(R u7 Z1997 7),Z5841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),(R Z7061 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4808,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),Z5321,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2258,Z6120,Z2258,Z2258⟩,⟨Z3372,(R Z7278 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z564,Z4952,Z564,Z564⟩,⟨(R u28 Z1414 28),Z5459,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2486,Z6436,Z2486,Z2486⟩,⟨Z3633,(R Z7562 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z722 7),(R Z5088 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1750 100),Z5740,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6786 u99 99),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3866,(R Z7849 u116 116),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38845 ok38845)
