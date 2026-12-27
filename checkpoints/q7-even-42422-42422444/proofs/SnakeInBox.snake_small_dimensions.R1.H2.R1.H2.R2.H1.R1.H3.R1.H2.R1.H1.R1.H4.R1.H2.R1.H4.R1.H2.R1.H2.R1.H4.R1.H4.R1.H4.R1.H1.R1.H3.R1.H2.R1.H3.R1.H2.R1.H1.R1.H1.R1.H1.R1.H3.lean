import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32007 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7527082315773431414812) (lf 90117) (lf 90117)) (node (lf 95668988559498) (lf 105560230330426) (lf 95668988559498) (lf 95668988559498)) (node (lf 13893198023) (lf 1130534359494672422) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 7969930296323065118788) (lf 7986667575) (lf 7986667575))) (node (node (lf 7526974222789667537028) (lf 100067638165556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387139475112869924) (lf 119855223881800) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14967038151) (lf 1103512763877933126) (lf 14967038151) (lf 14967038151)) (lf 3211559)) (node (node (lf 954862087519248530) (lf 119860995244116) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35738356228145) (lf 1117019159881777254) (lf 35738356228145) (lf 35738356228145)) (node (lf 1008928926708908190) (lf 891820483057057800) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408215)) (node (node (lf 1826975) (lf 819754096684089396) (lf 1826975) (lf 1826975)) (node (lf 40136939708425) (lf 1130512368053829652) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098538) (lf 7674728321559367811092) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 15301959780))) (node (node (node (lf 1597579) (lf 864776897476165660) (lf 1597579) (lf 1597579)) (node (lf 1062946280693907596) (lf 1035947767908483130) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448525) (lf 1130514568956166192) (lf 14027448525) (lf 14027448525)) (lf 2007277)) (node (node (lf 1433739) (lf 112162400469046) (lf 1433739) (lf 1433739)) (node (lf 12819308727) (lf 1008918475173527628) (lf 12819308727) (lf 12819308727)) (node (lf 66526426865737) (lf 1130534363252768862) (lf 66526426865737) (lf 66526426865737)) (lf 3326257)) (node (node (lf 5972860937) (lf 14630600794) (lf 5972860937) (lf 5972860937)) (node (lf 13356277955) (lf 138001057775624) (lf 13356277955) (lf 13356277955)) (node (lf 6778806339) (lf 6124985642184786214924) (lf 6778806339) (lf 6778806339)) (lf 3457381)) (node (node (lf 15235063971) (lf 8265096207105371308084) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1130512368456482842) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 891813885987192864) (lf 131407076245678) (lf 131407076245678)) (lf 116553870163979))) (node (node (node (lf 13221601413) (lf 7896161312436369653788) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 9150539929242110165056) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 1130525564609478712) (lf 14430134467) (lf 14430134467)) (lf 3219847)) (node (node (lf 5436219409) (lf 15435874362) (lf 5436219409) (lf 5436219409)) (node (lf 8120705081) (lf 116556689129556) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 828746997589819400) (lf 1794139) (lf 1794139)) (lf 3211583)) (node (node (lf 87421711769747) (lf 9150395803058917769260) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747289283) (lf 1130484879725854732) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676933) (lf 855760899175350284) (lf 15906676933) (lf 15906676933)) (lf 3359091)) (node (node (lf 125905692565637) (lf 981884780365168694) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 138002265882656) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 7969885242734605287460) (lf 811059) (lf 811059)) (lf 117656200593419))) (node (node (node (lf 1400971) (lf 1035913684658733084) (lf 1400971) (lf 1400971)) (node (lf 12953460911) (lf 105561572851776) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070630109332) (lf 1103496271069052996) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293455)) (node (node (lf 12013756563) (lf 14227767368) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 1008926171754922074) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451415) (lf 765703198936973320) (lf 69825364451415) (lf 69825364451415)) (lf 3244363)) (node (node (lf 86321998758028) (lf 8412634126500250615852) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687899719) (lf 1130517865075179532) (lf 56630687899719) (lf 56630687899719)) (node (lf 15503777959) (lf 855765297221861396) (lf 15503777959) (lf 15503777959)) (lf 3408255)) (node (node (lf 126455515504802) (lf 8486457137089800208438) (lf 126455515504802) (lf 126455515504802)) (node (lf 1062963875027648652) (lf 1130517866685792292) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859763) (lf 7453376419664914595896) (lf 1859763) (lf 1859763)) (lf 10469457948)))) (node (node (node (node (lf 286731) (lf 810733703289798684) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 7114129466) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1130511270018580522) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 8191291226307494019142) (lf 16577781975) (lf 16577781975))) (node (node (lf 253969) (lf 116560312827956) (lf 253969) (lf 253969)) (node (lf 101716973740197) (lf 136347495776328) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 1130522267282505802) (lf 53332287348821) (lf 53332287348821)) (lf 3195179)) (node (node (lf 12282224787) (lf 136353669906516) (lf 12282224787) (lf 12282224787)) (node (lf 4362592289) (lf 134700106678280) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 909835981346619400) (lf 53332690018385) (lf 53332690018385)) (lf 3391835)) (node (node (lf 53328528777233) (lf 8486367063997741006900) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852101) (lf 1103500665894404116) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941733) (lf 7674755343157132083220) (lf 1941733) (lf 1941733)) (lf 1138814))) (node (node (node (lf 873787397950750852) (lf 954848888547246108) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3288719403) (lf 123153758814266) (lf 3288719403) (lf 3288719403)) (node (lf 14027432081) (lf 1130522265537675312) (lf 14027432081) (lf 14027432081)) (lf 8523604031)) (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (node (lf 12819292327) (lf 1117004865827848268) (lf 12819292327) (lf 12819292327)) (node (lf 6510288969) (lf 693635708220506120) (lf 6510288969) (lf 6510288969)) (lf 3473717)) (node (node (lf 1261056277933719572) (lf 126458870415456) (lf 1261056277933719572) (lf 1261056277933719572)) (node (lf 13624729795) (lf 134703462531080) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 7010429357724455305228) (lf 15504007363) (lf 15504007363)) (lf 3408231)) (node (node (lf 12013887651) (lf 954862085505450036) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 1130525562596212762) (lf 113813212455107) (lf 113813212455107)) (node (lf 1958097) (lf 936853181466918944) (lf 1958097) (lf 1958097)) (lf 9329000506))) (node (node (node (lf 73735) (lf 9150539909450900865052) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 8265123235300205346880) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 1130511271360757822) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 114361021636748) (lf 12885491776) (lf 114361021636748) (lf 114361021636748)) (node (lf 136902151184565) (lf 8412724221582542372950) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224209946) (lf 936833390257324040) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3350935)) (node (node (lf 8043492070650799079562) (lf 1035922479140782124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747289221) (lf 1130493675819008012) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 7305739392490930634764) (lf 1892455) (lf 1892455)) (lf 3506547)) (node (node (lf 1026915284114751620) (lf 864791188845625398) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495237412451287052) (lf 138004682096672) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056437) (lf 7969930279830390702118) (lf 2056437) (lf 2056437)) (lf 119853881704459))) (node (node (node (lf 80999653353768227677749252) (lf 100067101294636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460881) (lf 112158642372680) (lf 12953460881) (lf 12953460881)) (node (lf 1761367) (lf 1103503967650562116) (lf 1761367) (lf 1761367)) (lf 3277083)) (node (node (lf 5704491029) (lf 15301640264) (lf 5704491029) (lf 5704491029)) (node (lf 96111964126363120197550110) (lf 1035947768177016922) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424395685918) (lf 855785088431357960) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490125)) (node (node (lf 10537304204) (lf 9150539918246993887276) (lf 10537304204) (lf 10537304204)) (node (lf 98531217821732469624815622) (lf 1130488178797658132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941383) (lf 7969732111551181389844) (lf 135805726941383) (lf 135805726941383)) (lf 85771235967004)) (node (node (lf 1400875) (lf 981884782781349942) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1130496976098770982) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 8781541992974418231352) (lf 2007269) (lf 2007269)) (lf 116558702215196)))) (node (node (node (node (lf 548899) (lf 819740902544556060) (lf 548899) (lf 548899)) (node (lf 97318390292645) (lf 1035940071326974010) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 1130522265135022122) (lf 44535523156041) (lf 44535523156041)) (lf 2039929)) (node (node (lf 647199) (lf 125356405981236) (lf 647199) (lf 647199)) (node (lf 1098979476296319124) (lf 9150539935839179931724) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348809) (lf 1130522267685158992) (lf 53332287348809) (lf 53332287348809)) (lf 3375405)) (node (node (lf 14362591378) (lf 125358687682646) (lf 14362591378) (lf 14362591378)) (node (lf 12953567416) (lf 16844587016) (lf 12953567416) (lf 12953567416)) (node (lf 123710025179345) (lf 936859778536783880) (lf 123710025179345) (lf 123710025179345)) (lf 3539291)) (node (node (lf 87046201075363972919820304) (lf 954862082686779444) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12101460473106039095364) (lf 137999044313114) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906676909) (lf 882790193923620890) (lf 15906676909) (lf 15906676909)) (lf 98960878764043))) (node (node (node (lf 2483101701) (lf 1035913683047874588) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 136347495776314) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1130507972423172152) (lf 5839167571) (lf 5839167571)) (lf 1040481)) (node (node (lf 2214731789) (lf 136351656640566) (lf 2214731789) (lf 2214731789)) (node (lf 1515577) (lf 8265105231896812109908) (lf 1515577) (lf 1515577)) (node (lf 136903762043093) (lf 828743699054886920) (lf 136903762043093) (lf 136903762043093)) (lf 3408183)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 138002668584968) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 7674512144379207122956) (lf 195719848542276) (lf 195719848542276)) (lf 3391851)) (node (node (lf 55528894341157) (lf 9150593965840568942644) (lf 55528894341157) (lf 55528894341157)) (node (lf 8043708269824413548682) (lf 138000118136864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941681) (lf 972885277557686304) (lf 1941681) (lf 1941681)) (lf 7114129419))) (node (node (node (lf 9740205138888510980100) (lf 9150548916650155622428) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959783715651750) (lf 9150566950839874437184) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544182333624451366932) (lf 1130517868430622782) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3178765)) (node (node (lf 5570256915) (lf 119859653066816) (lf 5570256915) (lf 5570256915)) (node (lf 136352328261814) (lf 1035945570495938646) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126021967331803290) (lf 108856349032456) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162439)) (node (node (lf 1286173) (lf 864785693569187884) (lf 1286173) (lf 1286173)) (node (lf 954875284410613892) (lf 1103483073171226636) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400238163494748198) (lf 7305793435686459179020) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3449251)) (node (node (lf 1368103) (lf 8486367065097252634678) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1130500274499485732) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 7305766438277950718008) (lf 2056439) (lf 2056439)) (lf 123154631475296))) (node (node (node (lf 95118293082253) (lf 116559775957036) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 1117009263874179144) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 1103492972668338246) (lf 122610110882003) (lf 122610110882003)) (lf 3178785)) (node (node (lf 117108525670547) (lf 1032264) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691372719) (lf 1117012562812010586) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195679) (lf 936849882931986440) (lf 123710025195679) (lf 123710025195679)) (lf 3342673)) (node (node (lf 6375612447) (lf 9150593961442522431532) (lf 6375612447) (lf 6375612447)) (node (lf 127008023109831) (lf 1130494775867523092) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 7231952420594004721684) (lf 1892581) (lf 1892581)) (lf 12080021515)) (node (node (lf 58827831894059) (lf 1116992771602710582) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 1103489671985922086) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 8191327247407931654200) (lf 8121147495) (lf 8121147495)) (lf 10469851164)))) (node (node (node (node (lf 1335429) (lf 1116978477548388380) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 116556688949306) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502292496) (lf 1103489672657010736) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16711884985)) (node (node (lf 1302673) (lf 12080627764) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 8412697194487219961932) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 1103503968992739416) (lf 8120901719) (lf 8120901719)) (lf 3211569)) (node (node (lf 2214764553) (lf 14362329174) (lf 2214764553) (lf 2214764553)) (node (lf 1597507) (lf 138000118136840) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 999917870841004040) (lf 123709958062288) (lf 123709958062288)) (lf 3514795)) (node (node (lf 2886000675) (lf 7822338320538517733428) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 1130500273828397082) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324303) (lf 7969849208440028119066) (lf 69826438324303) (lf 69826438324303)) (lf 1026919677798285323))) (node (node (node (lf 4630618117) (lf 7896125283639350624284) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 105561572573248) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1103496270263746616) (lf 14698586323) (lf 14698586323)) (lf 794689)) (node (node (lf 3288473609) (lf 14227767354) (lf 3288473609) (lf 3288473609)) (node (lf 8120639543) (lf 9150593983432754987092) (lf 8120639543) (lf 8120639543)) (node (lf 123159866687700) (lf 972858889278226440) (lf 123159866687700) (lf 123159866687700)) (lf 3440955)) (node (node (lf 85231410240267290920763402) (lf 15436071014) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 138003608223752) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848296484) (lf 7010456379322219577356) (lf 195719848296484) (lf 195719848296484)) (lf 3539307)) (node (node (lf 125905692565667) (lf 1116991672091082804) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 134703328296992) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 972891874627551264) (lf 974947) (lf 974947)) (lf 981901273039798283))) (node (node (node (lf 352267) (lf 9150566931048665137180) (lf 352267) (lf 352267)) (node (lf 11215908654132681342992) (lf 1008911878103760960) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530389) (lf 1130534361105285182) (lf 119311307530389) (lf 119311307530389)) (lf 3162383)) (node (node (lf 14161191059) (lf 12885770304) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629402) (lf 8412724223781565628506) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 882795691481792520) (lf 53332690034775) (lf 53332690034775)) (lf 3342663)) (node (node (lf 18143888187405) (lf 1116987273641525292) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276964839556) (lf 1103490769752735756) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577847527) (lf 7010456383720266088468) (lf 16577847527) (lf 16577847527)) (lf 3187075)) (node (node (lf 88859811120685952352403462) (lf 7822338321638029361206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062963875027697860) (lf 1103490771363348516) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056419) (lf 7453367412465659838520) (lf 2056419) (lf 2056419)) (lf 136347495776267))) (node (node (node (lf 112710479093893) (lf 126455380754476) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 1117010363385823304) (lf 12282388643) (lf 12282388643)) (node (lf 14967054551) (lf 1103500669249847366) (lf 14967054551) (lf 14967054551)) (lf 3293473)) (node (node (lf 117110136348821) (lf 125358016593996) (lf 117110136348821) (lf 117110136348821)) (node (lf 105565935485086) (lf 1117015860944126048) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610245099679) (lf 891817184522125320) (lf 122610245099679) (lf 122610245099679)) (lf 3473749)) (node (node (lf 1302683) (lf 94566456573996) (lf 1302683) (lf 1302683)) (node (lf 126458200178887) (lf 1130507970007253012) (lf 126458200178887) (lf 126458200178887)) (node (lf 16644882660) (lf 8191183112428646236180) (lf 16644882660) (lf 16644882660)) (lf 1138760)) (node (node (lf 90068884532267569981440010) (lf 963875879145439290) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 1103496269055787046) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 7969885257028256448574) (lf 8523800663) (lf 8523800663)) (lf 774704902646890524))))) (node (node (node (node (node (lf 155653) (lf 8412526031313100505116) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 105561572507706) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1130500274902138922) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 8191327254005001420868) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046280383705464964) (lf 105565196386356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387139475112869908) (lf 1117015860944044104) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16577716439) (lf 1130534361642156102) (lf 16577716439) (lf 16577716439)) (lf 3227943)) (node (node (lf 954862087049461892) (lf 123159530176596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356228129) (lf 136347898544234) (lf 35738356228129) (lf 35738356228129)) (node (lf 1008928926440472734) (lf 909834881834975240) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424599)) (node (node (lf 14966841503) (lf 1116991671687921716) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 1130514567077117972) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545428901930) (lf 7969876226739257507860) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 15435874315))) (node (node (node (lf 1335443) (lf 9150449837458353291292) (lf 1335443) (lf 1335443)) (node (lf 1062944631225090188) (lf 119853881704506) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206735) (lf 1103496269726875696) (lf 15101206735) (lf 15101206735)) (lf 16779215084)) (node (node (lf 1695883) (lf 116560447045686) (lf 1695883) (lf 1695883)) (node (lf 12416639143) (lf 9150611993433217990732) (lf 12416639143) (lf 12416639143)) (node (lf 5973385289) (lf 666609712007053320) (lf 5973385289) (lf 5973385289)) (lf 3375413)) (node (node (lf 3825475593) (lf 136354072559706) (lf 3825475593) (lf 3825475593)) (node (lf 13624713411) (lf 138001460477960) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 6272559594774731063308) (lf 7181492323) (lf 7181492323)) (lf 3506533)) (node (node (lf 11476983971) (lf 8412670159695316156468) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1130514567479771162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958125) (lf 909828284765110304) (lf 1958125) (lf 1958125)) (lf 117653516009483))) (node (node (node (lf 11074183301) (lf 8412670146501176623132) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 954868682575216704) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1103512762938409016) (lf 14430134419) (lf 14430134419)) (lf 3227907)) (node (node (lf 11879456909) (lf 868410) (lf 11879456909) (lf 11879456909)) (node (lf 106115288719541) (lf 1117009264277127252) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 855768595756695560) (lf 52232909840411) (lf 52232909840411)) (lf 3244351)) (node (node (lf 120407194837147) (lf 810742499382820908) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907840311491) (lf 1130488178260787212) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676901) (lf 882782497342226444) (lf 15906676901) (lf 15906676901)) (lf 3391859)) (node (node (lf 125906229436549) (lf 1035927976698921014) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388872717) (lf 138002668584992) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 7969930278730879074340) (lf 679987) (lf 679987)) (lf 1008926169741606923))) (node (node (node (lf 1663115) (lf 1116978477548781596) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 1116998269160849472) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 1130517868833275972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326223)) (node (node (lf 1220629) (lf 14362001480) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 8486529214475047567450) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451359) (lf 972868784883023880) (lf 69825364451359) (lf 69825364451359)) (lf 3260747)) (node (node (lf 10537353364) (lf 918828889097732140) (lf 10537353364) (lf 10537353364)) (node (lf 56630687883331) (lf 1103500665357533196) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526599) (lf 882786895388737556) (lf 131407143526599) (lf 131407143526599)) (lf 10470121500)) (node (node (lf 126456052375714) (lf 954863185017077814) (lf 126456052375714) (lf 126456052375714)) (node (lf 1695823) (lf 1103500666968145956) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7674737348549831868472) (lf 1728691) (lf 1728691)) (lf 105563585773596)))) (node (node (node (node (lf 548875) (lf 819740897981153308) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 136347495497786) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1130512369530224682) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 8191327255104513048646) (lf 16577781943) (lf 16577781943))) (node (node (lf 385041) (lf 117659824472116) (lf 385041) (lf 385041)) (node (lf 101716973740181) (lf 8456585288) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603593) (lf 1130525565817438282) (lf 48934106603593) (lf 48934106603593)) (lf 3244331)) (node (node (lf 14429905043) (lf 14228111444) (lf 14429905043) (lf 14429905043)) (node (lf 35737953509409) (lf 137998641561608) (lf 35737953509409) (lf 35737953509409)) (node (lf 6510338129) (lf 936857579513495560) (lf 6510338129) (lf 6510338129)) (lf 3440987)) (node (node (lf 53330676293661) (lf 864790091615698996) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 1130522263658627092) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941709) (lf 7969930269934786052116) (lf 1941709) (lf 1941709)) (lf 94567328596012))) (node (node (node (lf 1089541) (lf 963856087936204828) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 126450951569466) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 1130525564072607792) (lf 15101206673) (lf 15101206673)) (lf 69826438225983)) (node (node (lf 927837191354318986) (lf 125356540198966) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16577454263) (lf 112158642618444) (lf 16577454263) (lf 16577454263)) (node (lf 8120967257) (lf 81366008102920) (lf 8120967257) (lf 8120967257)) (lf 3506485)) (node (node (lf 1269787) (lf 15033253984) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 138001997414408) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7231790286609372577804) (lf 15504007331) (lf 15504007331)) (lf 3424615)) (node (node (lf 15235113123) (lf 963869284760207412) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 1130534358689366042) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958065) (lf 972881979022753824) (lf 1958065) (lf 1958065)) (lf 136347495383051))) (node (node (node (lf 319495) (lf 954848891365916700) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 8412697187890150195264) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369477) (lf 1103490773108179006) (lf 48933972369477) (lf 48933972369477)) (lf 3178761)) (node (node (lf 1204243) (lf 112163071557696) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 9150593984532266614870) (lf 105565532897460) (lf 105565532897460)) (node (lf 1558295504352788506) (lf 999883785980035080) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3547567)) (node (node (lf 981871590655615114) (lf 94565114003500) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125907840311429) (lf 1130494775330652172) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 7453313345080875483148) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 1026919682161262724) (lf 7822284278442500816950) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724082885) (lf 1130494776941264932) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 7305739408983605051434) (lf 2007267) (lf 2007267)) (lf 119856096428122))) (node (node (node (lf 81000833945388945089052676) (lf 11543199788) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 963886874261880904) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151174) (lf 1130525565414785092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293467)) (node (node (lf 5704687637) (lf 15435874376) (lf 5704687637) (lf 5704687637)) (node (lf 96114251527134608856825886) (lf 1035947769519194202) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658223678075989245982) (lf 882806686598234120) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3178833)) (node (node (lf 1302559) (lf 954857687458938924) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 137998641659924) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941351) (lf 7453250299084138692628) (lf 135805726941351) (lf 135805726941351)) (lf 1116978477548142599)) (node (node (lf 25841543503907) (lf 1008906380545622070) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449747535) (lf 1130500274633703462) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 7674755362948341383224) (lf 2007253) (lf 2007253)) (lf 117658213859356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657544220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 112157300195386) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 1130525563669954602) (lf 53331750395977) (lf 53331750395977)) (lf 1693419988264353848)) (node (node (lf 647215) (lf 126455917625396) (lf 647215) (lf 647215)) (node (lf 9002839869819446395028) (lf 954875279644983372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 1130525566220091472) (lf 6510288983) (lf 6510288983)) (lf 3457325)) (node (node (lf 14362787986) (lf 126458199326806) (lf 14362787986) (lf 14362787986)) (node (lf 12953567408) (lf 134701180551176) (lf 12953567408) (lf 12953567408)) (node (lf 123709958062288) (lf 999910174259494920) (lf 123709958062288) (lf 123709958062288)) (lf 3277151)) (node (node (lf 1335331) (lf 1008905279020531764) (lf 1335331) (lf 1335331)) (node (lf 12101460469257547055112) (lf 1130493676758532122) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906480301) (lf 891797393312579610) (lf 15906480301) (lf 15906480301)) (lf 954862082686615563))) (node (node (node (lf 4630585349) (lf 85769021095964) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 8456585274) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 1103489673193881656) (lf 6107603027) (lf 6107603027)) (lf 1040449)) (node (node (lf 3288473613) (lf 12214845494) (lf 3288473613) (lf 3288473613)) (node (lf 3825655861) (lf 9150548947436481200212) (lf 3825655861) (lf 3825655861)) (node (lf 136904298930391) (lf 882786895388639240) (lf 136904298930391) (lf 136904298930391)) (lf 3424567)) (node (node (lf 50029859659795) (lf 136354743648356) (lf 50029859659795) (lf 50029859659795)) (node (lf 8338874188302428700867) (lf 134704670638088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542244) (lf 7969660049559096819724) (lf 195719848542244) (lf 195719848542244)) (lf 3441003)) (node (node (lf 10773132750418740527108) (lf 1008905281033994292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 927853687049044106) (lf 138000520839200) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906513073) (lf 999906875724562464) (lf 15906513073) (lf 15906513073)) (lf 981896874993221643))) (node (node (node (lf 1138699) (lf 963856090620674076) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 981890280339488832) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 1103500668712976446) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195149)) (node (node (lf 1220755) (lf 123158187999296) (lf 1220755) (lf 1220755)) (node (lf 136352328261812) (lf 1117010363385987158) (lf 136352328261812) (lf 136352328261812)) (node (lf 1126020317460381850) (lf 114354578259976) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211591)) (node (node (lf 18143888236565) (lf 864785694911365164) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026932878448541828) (lf 1130507969470382092) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911075) (lf 7969885229540465754124) (lf 16040911075) (lf 16040911075)) (lf 3473785)) (node (node (lf 10846928735012479320070) (lf 954863182198407222) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323589) (lf 1103483074781839396) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 7674701319752812838968) (lf 2023651) (lf 2023651)) (lf 125351439925259))) (node (node (node (lf 112710479126669) (lf 117659287601196) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282405043) (lf 116556688949320) (lf 12282405043) (lf 12282405043)) (node (lf 14564384979) (lf 1130514570432561222) (lf 14564384979) (lf 14564384979)) (lf 3211553)) (node (node (lf 117110136283283) (lf 116561923440716) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115691372703) (lf 9150612004428334268512) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025162959) (lf 972878680487821320) (lf 123710025162959) (lf 123710025162959)) (lf 3375445)) (node (node (lf 4228112411) (lf 1008900882987483180) (lf 4228112411) (lf 4228112411)) (node (lf 117661570228418) (lf 1130496974890811412) (lf 117661570228418) (lf 117661570228418)) (node (lf 16711999717) (lf 7305739396888977145876) (lf 16711999717) (lf 16711999717)) (lf 12080734260)) (node (node (lf 90067113590792198824411146) (lf 105557948629050) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 1130511269750145062) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 8781650079365475319864) (lf 8121147479) (lf 8121147479)) (lf 136349911810076)))) (node (node (node (node (lf 1597573) (lf 85770363158556) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 981902372551442490) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502259728) (lf 1130511270421233712) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1121531563521802424)) (node (node (lf 1433745) (lf 12214288438) (lf 1433745) (lf 1433745)) (node (lf 11437512784544570728498) (lf 981896877409255500) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 53332287332425) (lf 1130525566756962392) (lf 53332287332425) (lf 53332287332425)) (lf 3244337)) (node (node (lf 3825475605) (lf 123159932829786) (lf 3825475605) (lf 3825475605)) (node (lf 4765294659) (lf 134701985955848) (lf 4765294659) (lf 4765294659)) (node (lf 15101264080) (lf 5682263784414951669772) (lf 15101264080) (lf 15101264080)) (lf 3375461)) (node (node (lf 11208532131) (lf 7896125296833490157620) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1130504671874973722) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538181550126) (lf 882795691481792544) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1116991671687872523))) (node (node (node (lf 4630683653) (lf 918820093004709916) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 8412634137495366893632) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1130517868027969592) (lf 14295916739) (lf 14295916739)) (lf 3162371)) (node (node (lf 5435957257) (lf 14362001466) (lf 5435957257) (lf 5435957257)) (node (lf 4362543157) (lf 1008922873220038740) (lf 4362543157) (lf 4362543157)) (node (lf 136354006221012) (lf 84664543035400) (lf 136354006221012) (lf 136354006221012)) (lf 3473723)) (node (node (lf 85232590831888008332066826) (lf 16643981418) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 134706147213320) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789637) (lf 7231817308207136849932) (lf 15369789637) (lf 15369789637)) (lf 3285391)) (node (node (lf 125906229436579) (lf 100060390441014) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 138001863180320) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 7231952429390097743908) (lf 974931) (lf 974931)) (lf 116556688949259))) (node (node (node (lf 614411) (lf 981870489130188828) (lf 614411) (lf 614411)) (node (lf 1369129474381430800) (lf 1026926276613275712) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 117112149942421) (lf 1103490773510832196) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 1269907) (lf 136352327729216) (lf 1269907) (lf 1269907)) (node (lf 1414162721943142426) (lf 8486511200076538052698) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 891802890870751240) (lf 69825498701915) (lf 69825498701915)) (lf 3490121)) (node (node (lf 1279039888305635348) (lf 94566456295468) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630279) (lf 1130512367516958732) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7231817312605183361044) (lf 16040911047) (lf 16040911047)) (lf 3219847)) (node (node (lf 127005875298467) (lf 918834387998048310) (lf 127005875298467) (lf 127005875298467)) (node (lf 936861435992506508) (lf 1130512369127571492) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056403) (lf 7674728341350577111096) (lf 2056403) (lf 2056403)) (lf 136347898544139))) (node (node (node (lf 112711552835717) (lf 11543593004) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 117656200593480) (lf 12282388627) (lf 12282388627)) (node (lf 14564384967) (lf 1130522267014070342) (lf 14564384967) (lf 14564384967)) (lf 3178789)) (node (node (lf 117110136283269) (lf 136353133035596) (lf 117110136283269) (lf 117110136283269)) (node (lf 864796144030826654) (lf 123153758896224) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973774) (lf 909831583300042760) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490133)) (node (node (lf 12819095707) (lf 1116987274044571692) (lf 12819095707) (lf 12819095707)) (node (lf 1035945575865442498) (lf 1103489670777962516) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 61030076604459) (lf 7969849205141493235732) (lf 61030076604459) (lf 61030076604459)) (lf 14630871130)) (node (node (lf 783720904639398026) (lf 981890277923356730) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448519) (lf 1130517866820010022) (lf 14027448519) (lf 14027448519)) (node (lf 8523800631) (lf 7969930293024530235454) (lf 8523800631) (lf 8523800631)) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 286725) (lf 8486313007608072929308) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 119852807815226) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1130504672948715562) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 8781623064364780814404) (lf 16712130775) (lf 16712130775))) (node (node (lf 7527046286980976582794) (lf 12080185396) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387137825643986964) (lf 123153758814280) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 1130517869235929162) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309863)) (node (node (lf 7822230220957683957892) (lf 125358553464916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738356162593) (lf 134699569741832) (lf 35738356162593) (lf 35738356162593)) (node (lf 1004422578034032798) (lf 936856480001851400) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490135)) (node (node (lf 4362346525) (lf 98964502691892) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453641) (lf 1103496267847827476) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630361895557480490) (lf 7674737328758622568468) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 16644137080))) (node (node (node (lf 1597587) (lf 864776898818342940) (lf 1597587) (lf 1597587)) (node (lf 1062946280693858444) (lf 1117012562409111610) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206733) (lf 1130517867491098672) (lf 15101206733) (lf 15101206733)) (lf 8523735135)) (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (node (lf 16577405111) (lf 1026932873683042380) (lf 16577405111) (lf 16577405111)) (node (lf 8120901717) (lf 693631310173929480) (lf 8120901717) (lf 8120901717)) (lf 3391797)) (node (node (lf 5972959241) (lf 14630764634) (lf 5972959241) (lf 5972959241)) (node (lf 14161584323) (lf 134703328296968) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 6493920523659648335884) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 12013854883) (lf 8486457135990288580660) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 1130517866014703642) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040960209) (lf 936849882931986464) (lf 16040960209) (lf 16040960209)) (lf 119852807700491))) (node (node (node (lf 13221666949) (lf 8486457122796149047324) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 9150548936441364922432) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1130534360702631992) (lf 14698569923) (lf 14698569923)) (lf 3252619)) (node (node (lf 14026940557) (lf 16643981370) (lf 14026940557) (lf 14026940557)) (node (lf 136901614297269) (lf 8412697199984778100822) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224275530) (lf 891797393312530440) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277119)) (node (node (lf 120407060603027) (lf 819749698637578284) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 137998104789004) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369543845) (lf 891789696731185164) (lf 15369543845) (lf 15369543845)) (lf 3424627)) (node (node (lf 810742502000967812) (lf 1116992771199549494) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495239061920104516) (lf 134704670638112) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1666396739890462770) (lf 8191327236412815376420) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026940568519524363))) (node (node (node (lf 1155085) (lf 85770363551772) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 963882476215304264) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 1103500669115629636) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3408153)) (node (node (lf 3556941843) (lf 14630469704) (lf 3556941843) (lf 3556941843)) (node (lf 69823216705591) (lf 1026940568922259546) (lf 69823216705591) (lf 69823216705591)) (node (lf 105784551419033653416149022) (lf 909820588183601160) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342667)) (node (node (lf 10537353356) (lf 9150503889449974857772) (lf 10537353356) (lf 10537353356)) (node (lf 98530627489893313900199942) (lf 1130525561656688652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526567) (lf 891794094777696276) (lf 131407143526567) (lf 131407143526567)) (lf 918820090991050759)) (node (node (lf 126456052433063) (lf 8043744286519220420662) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436465227) (lf 1130525563267301412) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 7969885253729721565240) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 10469572636)))) (node (node (node (node (lf 286739) (lf 7084369465202851627036) (lf 286739) (lf 286739)) (node (lf 1351106279510458404) (lf 8456306746) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8781650092566125297862) (lf 1130514568553513002) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577650871) (lf 8191327260602071187536) (lf 16577650871) (lf 16577650871))) (node (node (lf 647185) (lf 119858847760436) (lf 647185) (lf 647185)) (node (lf 101716973625493) (lf 136347898544200) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 1130534361910591562) (lf 66526426882133) (lf 66526426882133)) (lf 3309867)) (node (node (lf 14429905055) (lf 119861129461846) (lf 14429905055) (lf 14429905055)) (node (lf 106115691389105) (lf 137999044263944) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 972886377069330440) (lf 53332689952801) (lf 53332689952801)) (lf 3473755)) (node (node (lf 4362346513) (lf 9150449850652492824628) (lf 4362346513) (lf 4362346513)) (node (lf 48933166948361) (lf 1130525562193559572) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941677) (lf 828746997589868570) (lf 1941677) (lf 1941677)) (lf 918828887084204043))) (node (node (node (lf 872488965) (lf 981870486714122268) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 1117019159478976570) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 1130534360165761072) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 14093884494345342271550)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (node (lf 16577388711) (lf 1117004866230616140) (lf 16577388711) (lf 16577388711)) (node (lf 8120901705) (lf 738671705165299720) (lf 8120901705) (lf 8120901705)) (lf 3522869)) (node (node (lf 50029859676187) (lf 136354475212896) (lf 50029859676187) (lf 50029859676187)) (node (lf 15235342531) (lf 138002265882632) (lf 15235342531) (lf 15235342531)) (node (lf 1035953273856082082) (lf 7305577262904345001996) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 9150566944242804670516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416439491) (lf 137999715434528) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040730801) (lf 891820483057057824) (lf 16040730801) (lf 16040730801)) (lf 105561572507659))) (node (node (node (lf 581639) (lf 8043744272225569259548) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 8486484164185122619456) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522516036) (lf 1130512370872401982) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211529)) (node (node (lf 1812111379) (lf 116561118134336) (lf 1812111379) (lf 1812111379)) (node (lf 1116998273120780468) (lf 1008923972731666518) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1126021967331868874) (lf 101158828113928) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178821)) (node (node (lf 981870491076804746) (lf 1116987273641410604) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377182341) (lf 1130496974353940492) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219142) (lf 7674674273965792755724) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375481)) (node (node (lf 8412526040113556504708) (lf 7896071254737473241142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082829) (lf 1130496975964553252) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 7969876242132420296752) (lf 2007251) (lf 2007251)) (lf 119856096591962))) (node (node (node (lf 81000834017446539126980612) (lf 105564659515436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1008922871206674504) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315822162) (lf 1103512763743715396) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3440925)) (node (node (lf 46732801187861) (lf 868424) (lf 46732801187861) (lf 46732801187861)) (node (lf 96114251527134608588390430) (lf 1117012562409242714) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195735) (lf 891813885987192840) (lf 123710025195735) (lf 123710025195735)) (lf 3211601)) (node (node (lf 2214846491) (lf 963864886713696300) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 1103472078591655956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 7674611227969055965204) (lf 131407143297191) (lf 131407143297191)) (lf 11543085067)) (node (node (lf 32438747504683) (lf 1035927978309894198) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 1130504672680280102) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 7969930289725995352120) (lf 2007221) (lf 2007221)) (lf 119857237147676)))) (node (node (node (node (lf 1138821) (lf 85766739279900) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 1117004865827602490) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 1130534359763107882) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16712130777)) (node (node (lf 81605370723245044590002182) (lf 12080463924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1098977826827436180) (lf 9150548943038434689100) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882121) (lf 1103512764549021776) (lf 66526426882121) (lf 66526426882121)) (lf 3506477)) (node (node (lf 14362787998) (lf 14362165334) (lf 14362787998) (lf 14362787998)) (node (lf 106115624272048) (lf 137999715434504) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101313240) (lf 972891874627551240) (lf 15101313240) (lf 15101313240)) (lf 3318163)) (node (node (lf 2617548835) (lf 1116991671688036404) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1130494776270176282) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7305739400187512029210) (lf 1957999) (lf 1957999)) (lf 963869282075574283))) (node (node (node (lf 1409392645) (lf 1116978477548503068) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 136347898544186) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1103490772705525816) (lf 6107619411) (lf 6107619411)) (lf 991329)) (node (node (lf 5435957261) (lf 12885426234) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136309) (lf 8412697198885266473044) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930389) (lf 891794094777597960) (lf 136904298930389) (lf 136904298930389)) (lf 3359035)) (node (node (lf 50031738740763) (lf 15301853284) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 138003205521416) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 8191020978444014092300) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457387)) (node (node (lf 10773348923200854310916) (lf 1035926878798266420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981897982156300426) (lf 134702522892320) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1712305) (lf 936857579513495584) (lf 1712305) (lf 1712305)) (lf 1026932871938015243))) (node (node (node (lf 106507) (lf 8265123215508996046876) (lf 106507) (lf 106507)) (node (lf 11215908654132681342992) (lf 8412724209487914467392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531272257522401300) (lf 1130522266477199422) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3244301)) (node (node (lf 10403094675) (lf 125357211287616) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 117656200757334) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 118753161641992) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227975)) (node (node (lf 18143888236557) (lf 954857684640268332) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276495052932) (lf 1103489670241091596) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007367) (lf 8781559983183671934988) (lf 15504007367) (lf 15504007367)) (lf 3506553)) (node (node (lf 10847144907794593103878) (lf 1116992771199664182) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 1130507971080994852) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 7969849224932702535736) (lf 2023635) (lf 2023635)) (lf 1117018059967332363))) (node (node (node (lf 112711552868493) (lf 119858310889516) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170915) (lf 981902372551442504) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1103496271203270726) (lf 122610110881991) (lf 122610110881991)) (lf 3244321)) (node (node (lf 99516339626117) (lf 117661435084876) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565935550638) (lf 1026943868799320160) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025162911) (lf 999900278654697480) (lf 123710025162911) (lf 123710025162911)) (lf 3391829)) (node (node (lf 6375596059) (lf 1026915281496997932) (lf 6375596059) (lf 6375596059)) (node (lf 126457663250626) (lf 1130500273425743892) (lf 126457663250626) (lf 126457663250626)) (node (lf 2040039) (lf 7453313349478921994260) (lf 2040039) (lf 2040039)) (lf 12885426187)) (node (node (lf 90068884478223274941366282) (lf 918839882200645690) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1130512369261789222) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7305793463174249873470) (lf 8121147447) (lf 8121147447)) (lf 10470015004)))) (node (node (node (node (lf 1204363) (lf 864776895194464284) (lf 1204363) (lf 1204363)) (node (lf 792728653582860428) (lf 117656200593466) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632368042000) (lf 1103490772168654896) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2056411)) (node (node (lf 1695889) (lf 105565330604086) (lf 1695889) (lf 1695889)) (node (lf 12416639155) (lf 8412724216084984234060) (lf 12416639155) (lf 12416639155)) (node (lf 66526963769429) (lf 1103512765085892696) (lf 66526963769429) (lf 66526963769429)) (lf 3260721)) (node (node (lf 5972959253) (lf 125358956118106) (lf 5972959253) (lf 5972959253)) (node (lf 5033730115) (lf 138000520839176) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 666609712812425228) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 11476967587) (lf 9150503893848021368884) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1130507970409906202) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 855785088431357984) (lf 16040911055) (lf 16040911055)) (lf 98964502642699))) (node (node (node (lf 10000375941) (lf 9150503880653881835548) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 9150503900445091135552) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 1103500668310323256) (lf 14295916691) (lf 14295916691)) (lf 3187075)) (node (node (lf 3288604689) (lf 14630469690) (lf 3288604689) (lf 3288604689)) (node (lf 66524816023605) (lf 9150611997831264501844) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354476007638) (lf 747682203089190920) (lf 136354476007638) (lf 136354476007638)) (lf 3506491)) (node (node (lf 85232590957989897477251082) (lf 1032298) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042086981) (lf 138004682096648) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789605) (lf 7305604284502109274124) (lf 15369789605) (lf 15369789605)) (lf 3309935)) (node (node (lf 99517413499013) (lf 954863182198292534) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 134703462531104) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 7969876235535350530084) (lf 974899) (lf 974899)) (lf 981902372551442443))) (node (node (node (lf 1155211) (lf 9150593952646429409308) (lf 1155211) (lf 1155211)) (node (lf 1369129474381414416) (lf 1035933475868033088) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 119311307415701) (lf 1130512371275055172) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 1466515) (lf 12885934144) (lf 1466515) (lf 1466515)) (node (lf 1564735) (lf 1008926170412744794) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 936838887815544840) (lf 69825498701911) (lf 69825498701911)) (lf 3162443)) (node (node (lf 1279038238836817932) (lf 7822338316140471222316) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 47834058006599) (lf 1130514566540247052) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 7305604288900155785236) (lf 16040911015) (lf 16040911015)) (lf 3416479)) (node (node (lf 127005875364007) (lf 7896161326730020814902) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062963875027697804) (lf 1130514568150859812) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056371) (lf 7969876246530466807864) (lf 2056371) (lf 2056371)) (lf 98966515908636))) (node (node (node (lf 112711552966797) (lf 136350985551916) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 1008926169741606984) (lf 1482805) (lf 1482805)) (node (lf 16577667287) (lf 1103503967784779846) (lf 16577667287) (lf 16577667287)) (lf 3195173)) (node (node (lf 810733704834072708) (lf 13691240524) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015575691422) (lf 1117015861346893920) (lf 105015575691422) (lf 105015575691422)) (node (lf 8265145767599913156766) (lf 936853181466918920) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3539285)) (node (node (lf 14966579355) (lf 7822239241346715402292) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 1130511268542185492) (lf 44535120453701) (lf 44535120453701)) (node (lf 58830516477995) (lf 7305793440084505690132) (lf 58830516477995) (lf 58830516477995)) (lf 15033524320)) (node (node (lf 95669055742090) (lf 1008911876090232890) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966989007) (lf 1130522264866586662) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 7674737355146901635140) (lf 7986798679) (lf 7986798679)) (lf 774704906270769180))))) (node (node (node (node (node (lf 548869) (lf 9150395794262824747036) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 123151745351738) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1130507971483648042) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 7969930297422576746566) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046286980775231620) (lf 112162266251316) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387139475112755220) (lf 1117018059967332424) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1777753) (lf 1103500669518282826) (lf 1777753) (lf 1777753)) (lf 3326247)) (node (node (lf 954862087519248516) (lf 126458065109076) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362592305) (lf 137998104625160) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 972885277557686280) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 6509830173) (lf 8265006135112823734324) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964745) (lf 1130517865612050452) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355938164155175485482) (lf 7969885233938512265236) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1032203))) (node (node (node (lf 1597603) (lf 918820090991411228) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 119855223881786) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 1103500667773452336) (lf 123709085556881) (lf 123709085556881)) (lf 8523735103)) (node (node (lf 1695903) (lf 119858981978166) (lf 1695903) (lf 1695903)) (node (lf 12819292339) (lf 1035940072937799756) (lf 12819292339) (lf 12819292339)) (node (lf 66526963769417) (lf 76967961526280) (lf 66526963769417) (lf 66526963769417)) (lf 3424565)) (node (node (lf 5973155873) (lf 125359358771296) (lf 5973155873) (lf 5973155873)) (node (lf 15235326147) (lf 138001863180296) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 6789068428839538032652) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 15235080355) (lf 9150539922645040398388) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1130522264061280282) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960177) (lf 999900278654697504) (lf 16040960177) (lf 16040960177)) (lf 119856096297018))) (node (node (node (lf 13221798021) (lf 954848890023739420) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 963875881829974080) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1103489673596534846) (lf 14698569875) (lf 14698569875)) (lf 3318163)) (node (node (lf 14027202705) (lf 1032250) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184567) (lf 9150566962934502342742) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275482) (lf 909811792090447880) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309887)) (node (node (lf 711654513434574986) (lf 864785690750566444) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377247941) (lf 1103472078054785036) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 7231952416195958210572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473779)) (node (node (lf 1026919682631049378) (lf 100064014319670) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12248998395249496195084) (lf 138003608223776) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023669) (lf 7969876236634862157862) (lf 2023669) (lf 2023669)) (lf 1035947767908483083))) (node (node (node (lf 42334217805837) (lf 1116978477951549468) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 1117004865827602504) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070629994644) (lf 1130522266879852612) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195163)) (node (node (lf 3557007381) (lf 15033172040) (lf 3557007381) (lf 3557007381)) (node (lf 69823216705583) (lf 1026940570264436826) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424664121374) (lf 999892582073188360) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3457357)) (node (node (lf 86321998758028) (lf 918828890439909420) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217785703672605851654) (lf 1130534357749841932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 972858889278324756) (lf 127008828350631) (lf 127008828350631)) (lf 85769020735495)) (node (node (lf 1035927981531652258) (lf 963870384271835190) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436465223) (lf 1130534359360454692) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 8191246182614638837816) (lf 2040053) (lf 2040053)) (lf 112160655638556)))) (node (node (node (node (lf 548883) (lf 7822239228152575868956) (lf 548883) (lf 548883)) (node (lf 1351104630041640972) (lf 954875276826345530) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712209) (lf 1130517867088445482) (lf 1712209) (lf 1712209)) (lf 1117028512710705334)) (node (node (lf 385055) (lf 123157382692916) (lf 385055) (lf 385055)) (node (lf 1098979476296319140) (lf 8265096220299510841420) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973401685) (lf 1103500669920936016) (lf 5973401685) (lf 5973401685)) (lf 3326251)) (node (node (lf 12215107730) (lf 123159664394326) (lf 12215107730) (lf 12215107730)) (node (lf 106115624272048) (lf 16441933832) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332287299617) (lf 999907975236206600) (lf 53332287299617) (lf 53332287299617)) (lf 3490139)) (node (node (lf 6510092321) (lf 864790092957876276) (lf 6510092321) (lf 6510092321)) (node (lf 48933703852041) (lf 1130534358286712852) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 855768595756744730) (lf 15906676941) (lf 15906676941)) (lf 94565113888779))) (node (node (node (lf 1409359877) (lf 1026906483658915868) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 126452293746746) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1103486374658949176) (lf 1728595) (lf 1728595)) (lf 1040505)) (node (node (lf 1140957193) (lf 12214681654) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 8043744303011894837332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 765693303332175880) (lf 123709622509781) (lf 123709622509781)) (lf 3359031)) (node (node (lf 50029725442067) (lf 15033417824) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161633475) (lf 134704133701640) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 7453151215494289850380) (lf 1876069) (lf 1876069)) (lf 3359083)) (node (node (lf 1351717) (lf 981883683269722164) (lf 1351717) (lf 1351717)) (node (lf 981897982156300482) (lf 137999849668640) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1941713) (lf 936856480001851424) (lf 1941713) (lf 1941713)) (lf 119852807815179))) (node (node (node (lf 4899020805) (lf 963856089278496796) (lf 4899020805) (lf 4899020805)) (node (lf 16040583343) (lf 981890278997311552) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522515988) (lf 1130514569895690302) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227913)) (node (node (lf 3422773267) (lf 117660629778496) (lf 3422773267) (lf 3422773267)) (node (lf 136351858475188) (lf 1026938371241181270) (lf 136351858475188) (lf 136351858475188)) (node (lf 1126021967331868826) (lf 107756703186952) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3195205)) (node (node (lf 981871590588432522) (lf 94566456180780) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276964839618) (lf 1130500272888872972) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400242012121219110) (lf 7969849200743446724620) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408249)) (node (node (lf 1026919682631049348) (lf 8043645207327418089526) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 130305886871749) (lf 1103478676735262756) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007219) (lf 7231979461982978293816) (lf 2007219) (lf 2007219)) (lf 1117015860944044043))) (node (node (node (lf 81000834017453136398098442) (lf 11543314476) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959857203) (lf 116555346772040) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788998) (lf 1130534361507938372) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3490077)) (node (node (lf 99516339626131) (lf 16643981384) (lf 99516339626131) (lf 99516339626131)) (node (lf 96114251522628260181950494) (lf 119855224012890) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195727) (lf 909828284765110280) (lf 123710025195727) (lf 123710025195727)) (lf 3244369)) (node (node (lf 4228128799) (lf 9150566939844758159404) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 1130493676355878932) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 7010591491709087449108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 11543863340)) (node (node (lf 58827831877675) (lf 100064014712886) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1130507971215212582) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 8191291218610912624696) (lf 8523817079) (lf 8523817079)) (lf 123155772080156)))) (node (node (node (node (lf 1204357) (lf 85769020981276) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 112158642372666) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 1130507971886301232) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16712130745)) (node (node (lf 1187979) (lf 136351522422836) (lf 1187979) (lf 1187979)) (node (lf 1098979476296204436) (lf 963882478899740748) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973401673) (lf 1130534362313244752) (lf 5973401673) (lf 5973401673)) (lf 3178801)) (node (node (lf 117659959279762) (lf 136353804124246) (lf 117659959279762) (lf 117659959279762)) (node (lf 12953518256) (lf 137999849668616) (lf 12953518256) (lf 12953518256)) (node (lf 15101313232) (lf 999913472794427400) (lf 15101313232) (lf 15101313232)) (lf 3342687)) (node (node (lf 2885984291) (lf 98964502806580) (lf 2885984291) (lf 2885984291)) (node (lf 50033081294923) (lf 1130496975293464602) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438324327) (lf 7674674281662374150170) (lf 69826438324327) (lf 69826438324327)) (lf 981883680853491723))) (node (node (node (lf 2483134469) (lf 85770363273244) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 1116998268757803072) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 1130512370469748792) (lf 14430150867) (lf 14430150867)) (lf 991297)) (node (node (lf 2214731785) (lf 589882) (lf 2214731785) (lf 2214731785)) (node (lf 4362543159) (lf 8412724220483030745172) (lf 4362543159) (lf 4362543159)) (node (lf 1117015867454570708) (lf 936830091722391560) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391803)) (node (node (lf 50031738707987) (lf 136354877866086) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412161093) (lf 134705073340424) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 8781316788803793485836) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506539)) (node (node (lf 99517413499043) (lf 1116991671688314932) (lf 99517413499043) (lf 99517413499043)) (node (lf 981896882577490058) (lf 138001460477984) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 130857723101360) (lf 972886377069330464) (lf 130857723101360) (lf 130857723101360)) (lf 112157300195339))) (node (node (node (lf 221195) (lf 981870487788011548) (lf 221195) (lf 221195)) (node (lf 1369121227842879504) (lf 9150593972437638709312) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307530437) (lf 1130525565012131902) (lf 119311307530437) (lf 119311307530437)) (lf 3326221)) (node (node (lf 12013707411) (lf 126456722931776) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629418) (lf 1117010363788755030) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 828752495148040200) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 15944730714125) (lf 963864884029227052) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 1130511268005314572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007335) (lf 6789095454835348815892) (lf 15504007335) (lf 15504007335)) (lf 3539321)) (node (node (lf 10847144912193109417990) (lf 100064014434358) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130306155323533) (lf 1103489671851704356) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 7305793459875714990136) (lf 2023603) (lf 2023603)) (lf 126452293746699))) (node (node (node (lf 95118293049477) (lf 123156845821996) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 1008923970718318664) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 1130517868967493702) (lf 135804653084887) (lf 135804653084887)) (lf 3277089)) (node (node (lf 117108525670533) (lf 119860458373196) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935550622) (lf 1035951068054077536) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245099727) (lf 882809985133166600) (lf 122610245099727) (lf 122610245099727)) (lf 3424597)) (node (node (lf 6375858207) (lf 1116987273641803820) (lf 6375858207) (lf 6375858207)) (node (lf 126458200121538) (lf 1103483073708097556) (lf 126458200121538) (lf 126458200121538)) (node (lf 2040037) (lf 7674674278363839266836) (lf 2040037) (lf 2040037)) (lf 12886040640)) (node (node (lf 90068884532267570048622602) (lf 954868679756480570) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 1130514568285077542) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 7969876249829001691198) (lf 8523800679) (lf 8523800679)) (lf 774704901707366428)))) (node (node (node (node (lf 1335435) (lf 8043645193033766928412) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907620) (lf 1008926169741606970) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573325) (lf 1130512369932877872) (lf 123709085573325) (lf 123709085573325)) (lf 2056429)) (node (node (lf 1302667) (lf 12214403126) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 9150593979034708475980) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 1130534362850115672) (lf 6510288981) (lf 6510288981)) (lf 3309873)) (node (node (lf 3825377289) (lf 126458467762266) (lf 3825377289) (lf 3825377289)) (node (lf 5033746499) (lf 134702522892296) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 6051198665889813790732) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 12013838499) (lf 918833288486420532) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 1130511268944838682) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911023) (lf 882806686598234144) (lf 16040911023) (lf 16040911023)) (lf 100059450884107))) (node (node (node (lf 11074117765) (lf 918820094346887196) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 918839885556187200) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1103503966845255736) (lf 14698602707) (lf 14698602707)) (lf 3195139)) (node (node (lf 5436088337) (lf 15033172026) (lf 5436088337) (lf 5436088337)) (node (lf 8120639541) (lf 1035944470984310868) (lf 8120639541) (lf 8120639541)) (node (lf 136354476007636) (lf 765696601867108360) (lf 136354476007636) (lf 136354476007636)) (lf 3522875)) (node (node (lf 85232590957989897410068490) (lf 16644030584) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 1103463281961631756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 8781343810401557757964) (lf 125909316706469) (lf 125909316706469)) (lf 3482023)) (node (node (lf 125906229502117) (lf 963870381587251254) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 138001997414432) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 7674737337554715590692) (lf 811091) (lf 811091)) (lf 1008923970718318603))) (node (node (node (lf 1269899) (lf 1008892086894460956) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 1116998268758081600) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070630109380) (lf 1130514570298343492) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260687)) (node (node (lf 1728659) (lf 13690830920) (lf 1728659) (lf 1728659)) (node (lf 35738356244535) (lf 9150593986731289870426) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909938767) (lf 972867685371379720) (lf 52232909938767) (lf 52232909938767)) (lf 3195211)) (node (node (lf 86322065875085) (lf 7896125292435443646508) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630151028807) (lf 1103496267310956556) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781959) (lf 7674539170375017906196) (lf 16577781959) (lf 16577781959)) (lf 3383707)) (node (node (lf 100067236438178) (lf 8412670160794827784246) (lf 100067236438178) (lf 100067236438178)) (node (lf 1062962225558880396) (lf 1103496268921569316) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 8191237175415384080440) (lf 1859795) (lf 1859795)) (lf 100066027552796))) (node (node (node (lf 6346382602072256233604) (lf 11543756844) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339638579237) (lf 1117012562409111624) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134471) (lf 1130525565549002822) (lf 14430134471) (lf 14430134471)) (lf 3162407)) (node (node (lf 954848892909928580) (lf 117661971955796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 1035953267077333092) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973726) (lf 972881979022753800) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359063)) (node (node (lf 1564831) (lf 8412535051706494795828) (lf 1564831) (lf 1564831)) (node (lf 48933166964805) (lf 1103490770289606676) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098570) (lf 7453367392674450538516) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 15301640203)) (node (node (lf 94569476931722) (lf 1035933474257109050) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040730831) (lf 1130525563401519142) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 7969885260326791331908) (lf 7986798647) (lf 7986798647)) (lf 810733698726395932))))))
set_option maxRecDepth 524288 in
private def p32007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18741da8f43077600b40354f598332152c0ec4f5780963a4c0eb854b18153d5604a8f539dce3a4a7a8c74b0d053b4e2ba8ed29e97082c1038bcc8fe305fc15082fd014202a412387f11762043c0698b7302322c6277fc74b0c9d1fc674887f117223a4408780d316d2046458647f19d2218740878115004a034c1dc81631e963bfc3f88b829e9718745e087f18af6230c49081310fe13bfe30e8153023204745968b350af611e471088568ecf18745968e411655014e750822f1dba3d44029817f05420bd417e82ff014202a41238be9021e3a445ca8baf02da3d2c30e802501a60ee45b8816317ee054c2bd876710ae0254261865917fe18f428086710a0e0642029c05300ae01645ca8be902f63bfa7a8c0b9162d3d3e2bd8bf69e9b0a6417a82ff04b53d2e30e83f107ea3d265fb8e4117e91ad63af86b49e8f0c8c1f04edf817202cc76f8e9d160d3d1605382fc9e8718740318e41076a2d6c1e68c769e8302f405c8b1094c3297c3178a609e7f08145a44f3d97ee152c6394ee99dd201b279dc75b0ca53a3674682569e732fec74e8b4a9e6f0a647494f358c3a2e545d1854b1c822e82799cc771e56324a312c62515dd3cc601f807e8c83016c798804b02fe3cac60981750c820254747865d05fe191417a86830532075a320c17f1e56304c261817500b6012c32080951e6302e458c46418406016c025865b0cba190432286670dbe1a0c0eb81d5053200340088e7f05fa04ec1d080a102a20eec033808516993cbe3408f2d8eb61a22773cee70d053cae2038f029e532fdc5968f09017238ea793c16d02aa3c9604a806b1e4719643ac86509e4301040414f1f805a3b8c02881d50c96004431e86d106cd3a761fc8e9c9e0f0fc41fa8c728c8f3c7c78486851dc6191c59686d71e0d3c7e30e8b9517ee15ec18f8a2b15d20d9c09a8f1d8db2192604a86490cc53b8e33f86850c7a191c32586d71dc53c6e3228f198cba025278bc0950cb2197431e86450c961b54771cee300a13c5604a83670cba3c4e3a586d49e2308540fe4f0f8d0a1c5436b4f0d809601345fa4f0b83260802784c19903a93c1e18f83669e0b152c18f836c9d3b017430e8e9c9e07187477c4f018a960d9a77fce6f048e3bf601182009df7012c0e98e930326300c12382009df312042824ef78c3a0fc41fa8ef59842390460f4ef38af60c7c26183a69d23017c7484ef19c8231fa777cba11c822e8a772cee507d62cc2776c3e31d1d3bae03482551dd3194c3ad86989dcf1d2c32e4ee5845e3b7c747469f8c8e1a7a771c00706cd3b8602b8059172d3b7e06080b916613b76125817f05f20bf414f83169db7092c14f81de8cd31cec3344ed985520bf2768c2a91da13b5e04c8e729dab07bc463859711813b4e43d887f0b2e21e2768c24b1d9f05fc17e4ecd861a3b2e14f82f49d930a6417f8ec29d8f38e412a4ec58456012c04a8e8f0cba0bfc32282f50d060a640e94ec384aa38e40e94ec18eb219fa75fc75b0ccd3af630f8ebb8442089403082471d7306741004eb78c7a1bac20b4e278776187472083d1079a320c6378c97009a0f9c18d837d1d66328420185010a0a141c2348e269d6b1d643684eb387ce01340ba80950cb2197431e86450dd61b5420a84d906c93ac604a86671d5f1d6c32d4ea19d422f24622812316793a2e04a8e8b0ce13ab630e814b80be052a744ce8902aa01745b34eab85ea0bf412083169d5302641354ea19d423a9e0bf8ea585420bf2751c17b1cdd3a8605282a117922cf408c8b8f1d3f034c08741cf80c2073a74ec3cd076938be0318e2e9d37191c34247318eba1cc274cc2a1021d3a5e34280950c8e1982748c61d1d21073e12381fc838f071c00c81ce9d2b017c7484e938332074a748c0db029d3a3e12a8e8d812a1a5c745c7590cb13a260a8815302aa2e3c5b38e87807a01fa742c61d07e60fbc741cc831c823232740c87d0c5e21fa73fc09901360bf273ec24b1cf7066c0ef4e7988ba040a73bc24b1ceb066c0f04e73862e0be2738c01b004e0712737c61d05ef017c0a742f585ee029417a4e6d849e1684735c0a705f1397e72f86b4834f17ac258861a834b06940d385e49cd304c40ad4e678e9e1a963ae86a49ccb17b4732446b8bfa0d842354e6584e60a42731c6070bce0b1c30d4e61833e00a2357c75f0d5d397e3af86a29cbb10cc22747458e8a171272dc4290b6d1bde3a886f69cb3131c16c870f8e1e1c6435e47078de61d7c3834e578b8e188a72ac6f30dff1d7c37f4e5381ce0a0a336c66d0d4f1d443534e518626393e13482610155393621a84c69c97168c311452d80460094296446d8c02124c2364e498bb2172c3114e47848a07ea722c4310899390e00b802506a13906031840106520ee271fc0d301f938f607e8023039538ee12b8e398cfe1d6434b4e3786ea157e2aa855f0bc938d60518028833f067c0d085e49c6710041b94e3180c62ce4717c403077138b620580aa9c570f9420c4e2981a603fa713c365082a38963688e238eb21baa710cb2d09862ce270dc0630646386a70fc3fb09ff0c841ba44fb89fe029c27d4e1d87fa140270dc3cb07f20ec270cc1c3037600a270bc5db0b9a188a70ac24903f9160e1cd85829c271d3c38ec75d0e3938462c986229c1f10ec21e80288923136421a84c48723124420983610721) (ReplayFast.packedGroup 6 0x2e744e04fef80ae0fdc30e8a53200e2e762618c208f5b05fc18983f71d2205ac5ca8b9d17222e6431583050f5a401a0c5c17f1fa60fdc748816b00b2062c5ca8b9d17222e6418290069fa70fdc8098e9102d6029c04f80490c3a3f4c16c8b951fde3b845cb8f6f012a15ec72083b90cba3cd45d0831906461d2c5cf86d51fbd3fbe748816b014e029404f804904023ebc01381931686015474b85490a960dd45d04fd387ee404c0bf816b014a027c0248057012a197432f874b0e761b5434187130316405c7f78baf176e2f045d8862b0986080427580231fa611a414c81129fdf0fdc809816b0092015c04a865d0e961b540c590170cbe1cec38986590eb219440bf80a5013e40843159019098630340fe8faf04063fbc5ae502180ae029404f8c0703fa3ebc1018fef16a540660b584e70a1a406480ec5b5181d406674880a50c3a3ebc0b2818710b5405e05380a5013e012430e83950772009c18c8323040230245f48f010c89062e1fb901302d6012402b80950cbe1cec362865d0e961a0c36a86590eb219440bf80a7013e18742ec85d1202e39041da83b90ade0eec18c818b0646103c74e9019203e40745ad81551eb5407e02b8bf3169600cc0aa806aa03b012480dc54b1e1140660248baf177e2eec780c54b1fbd062e04f80a70c3a05fc1fb816b0092015c04a865f0e761b1480b83b90632390432e874b0daa062c5d78bc3177e0e14780418b8302145c04f861d014e05fc1fb816b0092015c04a865f0e761b1480b83b50776390432c87590dd6194480c862b05aa0bac5178a29031614347ad854b17f540666288c4d0a1a0e1420a501782d618748088309201e313a184c62b05aa0c2417550118c3a40445db50158af6288a809c17f03023a44052861d016e02e405780bb17222edc5e38bc917662d145e18faf1d3a2ec4808cbc105aa15ec2618a229d2f3a5c0ea500f898618962bd8624a01b18741f883f51f99402e71c81d6a01315ec60350078472012405c8fc8a00b08ac05380a50b4215240ea8e399c72096a801c265039d40061008bb09fff1d743a1c7430b89226e170889a9ffb066416a8ffb840607ca7fcc5070835270630e89c105be0b8c51349cf8c3a273c52982e513f53fde1018b6a9feb09941894951814a027c0c9819912a13fce234850709f53fbe0168fee9fe315242d04fef82aa01a27f6cc1516ea2f9a7f5c2330452305a7f4c0a7014a0fb41f88c7f194215b62b685a09fcf15ec6454f498c3a3d227f2c3f71fb23a127f1c23b18293f86182825a9cf7029473d4fdf87020d9a7eec54903c13f6e286841a9fb3029c0528fd78aba16827eac0b71e822eca7e9c0a5013e3a4c0e98f0b17613f461fb8e849f9f3b9c0eb49c18c3a27a417089c09f9b2f047208bbe9f972ec45ba8bac9f9302547e3c6590eb21a5c12d4fc585fe080c135468d8e2a1a325e8cbd118063ae60308eb89f872dcc6088c1301a63efa7decfbd17552dd60ce8b749c4714347114fc18eb21bac20d4fbf830211e40884fbd85aa30527ddc19d04413ee611e8be89f6f16ac5f54fb581a63a627d9c6c90db13ec60b68bae9f5f017410981fc9f5b18bc41b4e679cce3dd27d5cf2301293ea601f8215033a07127d3c65b0129388e1f480950836388c32c4fa598060b5460b4edb80c23e325bac061042207fa5b7c19b1db500be016802f16de2d047988b749f473bfc32a4fa185aa07ca7cfc43509b2131a7cec4d915e93e6e02c81f29f333e1c04a4f979cde03540b44f8980be187400b8043007e3e227cac23d04013e4e2d58bc88d6f1d7435b4f91861a1bc65cd81231721195e37886c90cad3e3e0bf82f89e63017406182171e61192632486f09f1b068c1228200908f039c07588469f1708fc0ef4afb95f62c0a7c4c16902993a2e74581909f0f1cec32f4f858c320b3a7c1c23f1cf51c263ae87089f0318cc58148d98cc2025216cc8c3127a0b6416e82e105ca23644578311058e3e0216cc2d90d633a445c842d985b2048c7488b0c85b33df47c182a1118624f445782710bf60a6c358875d0d6e0b627c1ce9117351bd63ae86f49f0318bc49d4f7f84de0a0a7bece9117393dee13782d892a30804603494b929625e417089509ef3187c7bbc4250b6d3dd613782809ee7313c1f88c589ee3017c0ff81fd004602947374afb8c6a2bea7b6c63716053a460bc8e909da709c417282d880a7014c750887f1da63db27b7cb970af62e8a739ce211619138e09a84e31751014e127817f00a6094c7394f6d8c5e21f27b5c3ff01553da6114822b17d13a9618f801280a7094c75280531ecf093c7534f4987e60fbc7a44f6581aa3a8a5b5c099013e3a1a5b4cb6b16d22d040a98b4296d305640aa8b6896d72dac5c8815716893d8e3fe862f0ff53a967528e9982fe3a62776ceed0b413d86127822b0096066476283e30b42152471d8f089d4b05fc7524f29851a0712752c025003a1fc41278f411d4a08ac0e8804b039e187417c82ff10ea21ec3b68e8f07c60e742d083b90a923ca46064ea58fe2093c0b58ea49ebf05ac5d8816d1d222e5a7a6c56f1c823ca2757c1f5012a3abc3444f4b8c6e254a79fcf4b1e7e2d323f8c7f11d41191630e8c0d1c82302a31ec04b045e025432e86450d06196431e86971e993d76030824703fa080410181931d893d367a68e929eb7)) (q (ReplayFast.packedGroup 6 0x1d2c36a865b0eb61a241858253026204241048bad000a00c40178bcd16923fdc0f94bada04e2eb478bc1810a2d2eee1dd8414975b06045dd4197832e3fea104c15517622eb40cb820903e52eee1858e7b1f863a440c58edb1dc205ac0248fe3012a19743a586d5204e04c4084812f02a2196c3ad86890c7e029c04f85c90c3a187c2ed8bbb02a6055481580d316ae3c5c8148e2908be0d041dc802907ba064c5b5801304060c7c0f98c0ca0572e1c5c78b8d0a1a18ac5144f17a04e062c05380a5013e172430e85dd0c3e034c5ab80fd01fe0a3c22e902905463c5c1ec5029814e026404f861d076a02045ae84c316c92d5e0c58edb1cf63f8c7e1830b1d223b840b58099014a011401e8b4d1f8a2d5a5ddc18b1db639ec7f182dd1f860c2c7488ee102d6029c04c80a5013e18745e48bb1178e3f148088bbb06460ee2084c15103163a44052809f0092066c79881e103be2da42a480430aea060408681090a2e12f4014831906ce0e1c1c28c90a04f16d418550259d22062c76d8ee11f8605ac0248e7b1fc6025432f873b0d8a19743a586d506160264052836720471524810c1e504d60a6417f82e89f8b012404a865f0e761b1432e874b0daa196c3ad868907020c6c1b3854903c207940c9829903e63f14174501785fe09aa809c01903c140360c58edb1d22401616c8f6f175540065ae8b6709863fbe2bd83a69fcb187431584c310b53f8e1198fe29fb319743a586d50632009c02483811fba0d9a7e1ce7b07ea0fcc0c08ca08617062c1858fc31dba305a7e1c18b06163f0c77b8fd9185920560aa88149fbf15ec3138a32873f08cc16a800f002204fc1cf81f89f873a440c58edb1dc20c2c601823302d6012404a865f0e761b14748830b1732062c0b580a7014a027c7ec8c2d1f8606046154fc39db6300c11982d50c3a18ac51382ef09860a646108f178772009c0ef430b83163f641854f0780923c5a185c30b03163b745db8fc303163b6c76e895106163a44770816b00922f2480680950cba2e445d883130e960b545018a010daa15ec7834fc383160c2c76e8307176d3c1e80680a7013e012430e8597178239041dc8bbf06320c8c1b383811775252e7208c8a86173a440c58edb1dc205ac05280490c3e0c2c73d8edd0b6e0c4c4a8894b0406087c110819b1d3a07842b08c451d1e0c147e64c459e0e320c1f68c8c92973a440c58edb1dc205ac0248119024a3f347e1894b040a31127e6c18118ad252e182894712963a3c4a9859917553d2632c8094988b062c091818117ca31146204c319d3a313a4a3c30505aa251a185c18b1fca3a440c58edb1dc205ac05280491dba254404a86590eb21a5c76d86491fc2096c0cd830b03be0a8c6184e7b9fb2062a622c2a31cf525467f5822d180d192604a8e8d0cb21d6434b8fe1180e08145ea418b9d2205ac052809f009206040bf818b188a19245ca8baf17de2ffc7a48057016e25441898beb060a3a3c10181fd0b522fa428b8bfb13fb0b5428689fc92a316ac0c54649814a062c0c0809f009225443248bc7016e16ac6158305200a064c0cc8fcc9fa716ac6154fcd8402304a324cc45014e02940c585a10a923a440b5809f009218743248b91016e3bbc7e38201004e064c1dc8e9700b62e8a7e3cee1172e3ede0cc8e969ddf18741f783f31ddd192662280a7014a062c2d0854902d6012430e80570c923edc7e38e9707de0fcc7e64fc7817202ec5d985ad17853ede052809f032606648004649816e015c4a88c45031605ac02485ab1f6e192404a83051f8d3ede05380a50b42027c1f783f31f260c148028193033208043224f938ab6307a324ce9103163f4c02b85951f2631140b580490c923eda7e9c5ab17313e4e7c98bb29f6f029c052818b0b4216ac2ad85a9183e30942868f85870a106a742c2d5143d254662280a7014a062c2d0854902fe06040b580491efa2edc4a88c5700ae02dc74b861d07de0fcc6278e41189931160c5817f188a08dc11585ab182d31160c5817f17de08b47db4b9d82aa14343f7418b82fe062c3d6c7ad047208ec5f747ad980208dc62c418ba02605fc0c08e9102d6029404f8049031630045d58bc918b232847428057012a196432e87590e9619ec34187ad182a08040fe8193033a080c5f3803103a606cc0918125053209f46228f85193d1eb67488bab00ae05ac0248e85012a196c3ad86890cce029c04c809f0c3a0b540cc81f304063a2409c813d001e000c2618c8d1c820ed41dc8c8307760c8c7938c6f16ce0e0474e8eb3192d062e809817f03023a4430e818b17fe315c5d487ad18260b545ce83f107ea3bc67788c8a973b1eb460981991d222ea402b816b014e027c024861d012a196c32e875b0e961a2436a81f90af6322c72083b918fe0c64191854b1fbe31aa3d6ce911752015c0b580a7014a027c024861d0402009c0c983b919160fc474b85490a960dd463f418ba02605fc0b580490c3a0fdc7e9831303161eb402b80950cba1d2c36a9017173a2ebc5f78bf717d618ac7f75019860a294a5cecb9d02fe0c4c052809f0c3a064c0ca895104022f443158bb1181a3fbe18284c314a52e761fb816b0092015c04a865d0e961a0c32c87590d2e05fc18981d3053240643158b9d1fde2f0426189c0a033029404f8c07182e07f4803c20304ad2e763158fef060a) (ReplayFast.packedGroup 6 0x12464980bb0fce40b464547e79926015c1f287e7205e304a3f3cc9307ca0e5402b812b0c3e3d746158faf16ca0f740b283bf0fcd3a9602b802f0c3e0b5460980611f1a09240fe902504022ffc6458193033a08dc5f280311d4a324c1ff90289d4b012405d83e51d2e02542a4865b0b421d6c204863f1d4a31fa0f8c5a903e120ce05c822b201507c680681f1175a093c01782f91d4e130c09a805710663b14816c063080a02ac1348ed69d8b32141f49030906707c480684c3026a3b145ab83e9204a32120f8c5a9026a130c80683f3205a015c30e861f2062018c20283b507720eec18c832307c201940f88227049e3acc61841f18c3e015c09a84c307e640c4031861d080a0ed41dc832307c20c641dd802f0156030c03981f118a23a9c76b41f182620e1475981f1106540c60178049189e321412780bb05fa0a641548bf7205f08c47aa502d8b523b12815c42901553b16017861d0c3e3b140318405076a40941dc8c070646093c75383e10156030c76b4ec580ae00bc6068c4f190a01841238f8d03fa0be405d820117ee080c0c98ec504ca3082806c4c3026a015c017861f05aa40345ab80611f1a09240fe8201032606748128c73202e0fec814c0ab0b5a409e0628224a04b01841248201004e187420283b8a02f01246398c8517ee102405d83e9046e1684808c5491d2d403616a81351ff716a41f984c300ae00bc30e861f1fee018c20283b507720eec013831906460f840328ffb1d66065c12482009d67015c05d83851d653fee113822d015608040618c029fef01245e08c0d190a02dc0308f8d049208041c28bf7033a08dc5ee8fe9812a00c40c5c65d1dfe0142017ce91005e02e405780bb03162e645a18ba51d3a16b48064fe78ac20de27efc56d183e16b463b4fc58b6a3082744cb651d3a324a73dcb671d3a325a618cc5718a22d4c2618c30832f304c5a68c0f09863a74606418b82fe00bc05b80af168a02ec5e18e9d03163b6c5d88e7b179240440c08bc6805f062c74880a7014a18740178197174239042b6900c9923315c5c6c625189d2de616a813e832f06040cb430b99062efc62283eb02aa3d0a0cbc02f0316029c052819702fe2e020cbce7b03160c2c0178c91171a3a4476d8ee102d6012404a817f0cbe1cec389865b0eb61b7c34486671dc205ac05380990c3a065c09e813b001e2de416a8c4d18b239047f78c4e96f3197c39d87130cb61d6c36f8c070c8a2ec46098c15074218ac1dd84e70a0e14342168c0e832f05ac04c809f0c3a05447e28e89032e31345db8e4102a605546278b7916a615ec01e83a5077602020cbc61d05aa065c5138a231c823f363158fe69d132f2462c8e8905aa080c09f800d03e53f166038bb118263054315818709cd198e33180949f8718ac177829903ca15242cd4ef385aa3f7a5c6c18117193a0e76d8c0b0ada2df25c0cb81046608d4626856d18b12e0676d8c07181615b47f14b7d8c8a0fc460a4b6b9fc62df20cbc151177e054c0aa8b8116b63cc45b5819717b52e360c5830b005e324476d8b571d223b840b580490c3a05fc5d682d5046602545c6865b0eb6199c3448e7b027200340f981f904063a0c63f8ca11c823f9a741ce9103163b6c770816b0092025432f873b0d8a00bc1858099014a130c5e6862b202e0baa648c0a7014a18746488fd118fe3fa44a54c918ada16b463f83e918ed2e360a8818b1db600bc5ab817f175a08cc16a8e911dc205ac024861d012a196c32f875b0e761a243628e7b192231fc6508bc71c82054c0aa8c8b171a2d942bd8b6b040607da648cbad04660b5430e84c3179a18ac1758185177e39048084bcd8c3a3a0a5d6c61d189a315c72084c3189d2d5e32284c3182500be748818b1db63b840b580491cf63f0c0178bab172e2d5c11a809496fb301c11a8c58805f00bc7e18e7b1d22062c76d8ee102d601240bf8fcd180e316411a80950cb61d6c36f8b7d1de6313a5bece9103163b6c7708fc302d601240178e7b18b2301c11a8095014e029404f861d16e70ee47ec8323189100be7e18e7b1d22062c76d8ee102d601247f18095005e2d5e7e18e7b03163a4405380a5013e187480683b91fb20c8c5cf402fa04e3a440c58edb1dc23f0c0b580491cf63f8c04a865f0e761c4c0178c15181e2ec45ab8181182618ac28684e6805f00bc8138e9103163b6c7708fc302d6012473d8fe3012a197c39d86c50cb61d6c34486670616026405282d51f8a04e4007800d03e6080c8128387070a32446319021030215d428b8b69019a2e1a5b4c45d097d2d5e8138e9103163b6c7708fc302d6012473d8fe3012a19643ac86eb014e027c30e8c0f17620e140c08c1309861434606841502130eec1da402f9d22062c76d8ee11f8605ac0248e7b1fc6025432d875b0d12199c1858099014a027c0a8802f02122da410482d51f8a04fc00680cd03e62df4101804100fd08265d8815316e504260178151204e3a440c58edb1dc23f0c0b580491cf63f8c04a865d0e961b5432d875b0d12199c1858099013e2eb416a8109027e0824007800d16ae07cc101807f204a0e145b04bad82a2409c748818b1db63b847e1816b009239ec7f180950cb21d643758099013e303c5d8838502aa2d3401e80810776061c20a402f82a2409c748818b1db63b847e1816b009239ec7f180950cba))) (q (q (ReplayFast.packedGroup 6 0x452184c1331fa2015c0ba8649044e0124261823d184202e404a86590eb2192c0508f8d191a091c627862b01520c247e285491e7a387c62f803306f201441c6847b19113f1604a86610e2a1cf42cd4b5d816e2f02324c133098632343248c0d046a0c247e8817500ae01245ae809501723f125aec133098632343248c0d046a0c24017865d0e961a0c5ae9033189d2d7632f873b0d8a323411a817505aa18ac17585b518420c145e0468b991a17642e8903a8c9304cc2618c8d1fa205d402b868b0c9240da345c0b9015e30847d78b5c861304cc2618c8d1fa205d402b8049190a02ec1848227012a197c39d86c5206a30343458c4f0496090481fcbf70c7a308281dc56f1e7a28ba81acfd100ae05d464280bb0092089c04a86590eb21a5c123823d189e1e2e3c58c208613130c64280bb026632347e8817500ae00bc0249035206e303411a80950cba197c3a5873b0d061b14184903b207b3b64627503b991a0b543158c850a2e2f0481cc50d14510c2611a802f17ee0c2462782fd05323892184c23502ea0c2281bc04900c23e341008bf7004e064c11c8e970a920dd479e50358986321405d8133191a3f440ba8057005e0124206835b0c92303411a80950cba197c3a5873b0d061b143458bad20670bf414c8e2505522fda712c0491d251a2e2618c8d02ea08d4261830986122f02324c0a30266130c6468fd102ea015c01780491f1a08045fb8023032608e404a865d0e961a0c0c5c1d3026f0a64087413380ae00bc024861d026e192409980631c8210141da9025077231fc1dd8c1306320c8c63580330702062c6498e9d16ca02bc3f08227048609346158bff040e06640f980511dfe1a2a3f0c4051ff5062e02b804901760f9c31d8227049e315c0b9818a8c770f9c05d85a10a92105c7129030826716a43248c8b00ae012464980bb07ca04cc1138243049e30ac62b8173106504ce3248c8b19260f9409987e118263f4c2d085490c92322c017903518ae0bf431d90330fcf0f94024831f0fcd40d62d0854907ca02ec02b80490466025432d865d0eb61d2c33386890daa0e7c81890338ab631fa818c0490fcf0e141b347e18c92324c05d813700ae00bc024861f00c23e340fe820117fe080c0ce80ab04ce30ac112822b1d1a01c409687e0826719246458c93014602742048c7f063e0e148198c570266304c3f38fd382da2f1a5f2ce391d251f9e1c28649191602ec09b805700921f9c1148fd28fcf0f94818463b99160f9405d805700921b543a5865d012a08c41548bfe826700bc17e8299192602ec02b80491f1a08045ff8193033a2f9401880510c961d6431d8013026604bc3f350338c92102463f8385013a028c1f280bb026e015c0248173205e304c1199031812a196432d87590eb61bac344841707760e6c1de83bf03ee31ac5b28f2184063c82817c0491f1a08045ff819d046e3fa45f246498b521922815c04907e63c6c8134b4f817202bc5a7502780921b54341836707023c245f94a07898605d402b8049032e191460480af005a0fcc81546498c92093c11380a90142130c30e8a07175a313c62883b507720eec18c8eb2940f1924121822701520284261817500ae012430e8a071c820ed41dc83bb06320c8c8138c2518ee318c05c83f3006640ae1c0818b83160252813c17500ae012405d83e91d66025462e865907163ada762c3811e0d281e0248c85184202ec1f48833812a19643ac86970f170c1c12d46498b52192409b802f0c3a187c3c590270b423b140318e41076a0ee4013801b064602ac1f080750186145c2b881c91066281c1c2838118c5281e50684db140d3b1609b86490f16130c0ba80571d89409e09b86490f16130c0ba8057080a3b123c5c4c302ea015c017861d0f1616848138063076a40941dc83bb181e301c322831905f2393c7598c030aba3da2813c02f189e321460682f901760fa40308f8d03fa2fdc1328f5d18411e2e02b812b01460f8c2028c4f190a303405d8f8d17ee3d746108faf16ba2f040b281550fc119262618137005e187c32483ff0b5a3a947fd8c0d1842409c055805d16ba0884103878aa04f308460682dd0c3e03145e0831316ba08844a3c207128d3fee30e806320560ed2752c61f00c207f410080ab033a409a324c2dd02ea04dc02b802f0092187430f8ea503d208cc7fd80631c8210141da83b9015616841dd802700360c6419180ad07c201d40618571039240bc63b8bbf183e0fa4324502f82ea015c02483f31d662f0c3248c249ff7130c0ba80570092321405d83e9012a196432e87590e961bac36a8ffb0b421524816855b18e540b61f480bb00920e1420d84d906d53fee02b84c3190a02ec0ba804907d2025432e874b0daa196c3ad86890cce19643ac86eb005e028c04e840918e60e147ee81f31ff604e4814c0cb001e405e1b2900d88d204427eec049032600440cc83671fba2fda7fdc1510c3e080c7fd807f010a01041ec4ffb990a0fa430f83dd16ba019c50b84db08293a1e0a8809d0146054c0aa8b831d0e2d72752c4c302ea015c75290251ff61912752cc85181a0fa40308f8d04023fdc0c9901690672eb45ed8c1f03e308140294137826e04c409a802f009207c47528c57049e3a9c17e82f905320aa417f8bff201a0ffc2d085ad0a9220cc615500d805e093c17e829905f2) (ReplayFast.packedGroup 6 0x5d40cb82eb0612192436682350092025432e874b0daa19643ac86eb005e08fc5ab8ec51e7200bc5ab861d1c82415481c8eb380c601247594bbb870a018c024861d17753b16017823f16ae015c0ba823502623b1479ccc511d9a2e74780c12318753b1611f8049012a19643ac86710c3a390401790470092025432c87590dd619743a586d500c63ace30e83850836105c26c83bb06ca0c641db464982ea015c16a8649047e4114031861d0c9202a41dc8027047e08cc7e88049012a3acc32f86610c561cec38a86c50e7a0bbc2cd82990a92078a324c649015e02ec7628e7a8c9308cc0178649208641025ddd03106d60c6426c8bbb076d3ace7e882330092025432c87590ca2187c616904f00c6187473d8c97169f081c1fc810982122d72324cfd10092025433087150e7a197c39d86c51f8600bc5ab8fd10092025432f873b0d8a19743a586d50cb21d64375861d1c82320c64b864905de0a645a7854903c92d3e02480950cba1d2c36a86590eb21bac8164309832e0bac09983091e723acc05c80af017630c41208b4e9d6704cc175819706123ce436680630c3a02a41dc83230632089c7208fd102ea015c02480950cb219743ac874b0c961b5478082411d6640ac2a58fd917e53c0609986cd00922eb45f78f0118913ce6031861d01520ee41918319044e174472085d90ade3f440ba805700920b5480f8095015e02ec7a18e7b0c5628bc2a58f38a03f3b1432e874b0daa3f440248c8318de231c1c084e106c90c26175802f061202dc05c80bb169e2e765ab8bc28613065c0998b9d0d9a08d430e82eb1c82018c7e8817500ae012404a86590cba1d643a586510d060c24759905720923a7470d83f9076a0ee41dd8319204e152c80f8baea0af187c827c40f0b6d3ace3668c4d17ea18f460f430982663f4402b8175032e2e7436682350092025432e874b0d061b5432c87590dd6174430e82eb1c8217642b7802f16ae413c82a8309145e3acc81ccbbf0a2e40e2184c05702ea08d4024809502620c2482650558c3a3904017864920a7313417c830d177e41460918c36a09f412463b43098cb21d64338802f0612411e823850d177d41360178bef05f20c345f6cbaf02462fb2184c6610e2a1cf411a8308a0970a6417e4b5780c62d5a824c235005e01245fd8c510332152c17e829903b1411e62682f905fe06445df4b9d82660bac0cb817500ae0b547628b9ca0870fe47fd4f3f86463c6e06183e09d8b18ac4634eb38a960e1462ccfdb175d2e765ce80af017639ea5cecc01033208cc30e8e4100c63f4402480950cb2196c32e87590eb61d2c32586eb0d121b540f98b9d185a40fc103832316ce0f441db4b9d8c3a390464180631fa200bc4638649192e2d5e1fc8a07818e02aa324c049070a018c30e84e109b60d9420a831907760eda0cbc02f032e192476d8c070d87092c76c46498266065c36682eb00c63f440ba80570c3a192436180a9044e091c11e83b9175a2fbc60b83230a9602e47628c488d87192409981970d9a0bac031812b0c3a2e0c100802707720fe4361822f04722fac5fd8faf1696145c0b28b9d175d1b0e30e80630402009c1db83bb07720fe40fe82031c823f440ba80570092187c04a86590eb2194436146cd9d423162324c1970c3a0bac72081331fa205d402b8049182a2fa460382390c922e0c78d83068c9304cc60a8be904722d5c17580630c3a02a41da83b907760c641918eb3140d0c1e3418239005e0bf414c8f56832f0bac03181331fa205d402b80490c3a187c18380a9044e0ed41dc83bb004e006c18c83230c923b6c11f8b571812300c7598033070202e40cb809500ca196411087590ca21b34036833f1e7e14bc0e4464985d6018c30e830701520ee401382270c9208f40ff9043208b02e405d8b4f969e3a746125043840604cc30e82eb1c82018c1dc8323004a3f440ba8057005e012404a86590cbe1d6439d864b0d8a40fc3159041081e3a74821813705dd410e02b8049012a19643ac865100c618741da83bb026201bc7ad8b4b0a963f12820c61f0b6d40fe0248c8318de3f66019838100a1192617580630c3a0c1c05483b906320ed41dd822702662d5c60a8eb30c9202bc0cb430785d6018c0998fd102ea015c024861d17060c1c76d8b571fc6025481d8e1b07f230247ec83b8a0773b6c60783851fa2015c0ba80491fc6025433087150e7a19643ac86eb182a18ac2cd854900c618740f08027206b0edc819c3bb082d2e0e031802f015a02e405780bb032e02ac1fc8c251f5e2d82183c13305ba1eb430e82eb1c82018c7e8817500ae012430f80950cb21d6432883070c9207f41008203004e0ee41db83f907761b0e2db8faf0d862d76016806c8d872d845a58b5b070a1a2e2a58f068c9318ac0998fd100ae05d416e87ad0092025433087150e7a2d5c5f483098a96166a183c06300ae00bc30e8c1503fa08041018027033a0edc5f383bb1c4e00c40368b6685d7130c0998fd102ea015c6468649061230341758c4f049609045ae903e85d7130c1848c0d0c92089c0998c8d1fa205d402b804905aa18ac345823f184202e404a865f0e761b1418382ea8d1704cc2618c8d0c560c2460682d50c92089c0ba802f17ee1a2c0cc86c305320454087847b01a632240908b828d87012417786c30e961a0c0e94c5f88d2)) (q (ReplayFast.packedGroup 6 0x16ac6464ee9831608cc02b81730092025432e874b0daa196c3ad86890cce19643ac86eb05aa04cc017861d073e39e440e8bf30a0a14041218469192e0d942888ecd870e327a73cc02f009218741c287e106ca0e6c23481f90a0a06642058c0097e700bc024861d103a1414280846906ca0db41c385490b422f7664b8511193d20761fe840b192d1f86024861d070a0d947f98414831705cc09980570c3a2f741ca80631c82100c1da83b90776009c191818b0732409410081ff047a080c3f08bcd183e31741f580331e863ba473c47e18c3a39041fa83e718de39ec81f80331f4601b21ccc0630c3a100c1dc8323005e0e5416e812b0c8a30241fa83e7070230546078e9d0fc22d340b2824317620c4c0aa8c03060a20720c5c61d005e100c282846900c60ee41918319004e390416e804907323e3481282010f5a08f404a86590cba1d643a5864b0daa40fc5f9818b17e92fce024836506da0e042a58bf28733187401784030a02141c03183b906460c641da83bb072a01243228c0907320e0436886d50eb21d2c375865d082a025460782270fc23f8a5eec133005e18f47aa8ecd047605cc0998057005e012404a86590cba1d643a586eb0daa2f7476d8c0d1fb2401e76d80490c3a0c7c8038399805e012430e85050a0211a41b28387070a0e62803c3fd181e0e147fcc36508d23fe427d4bdd9d9a08ec0b981331fda0bac5ee813302e6015c803901f805e3cac5fa50078476012404a802f1e56062a7fbd00703fd062e030865d0e961a0c32c87590d2e08ec0178049183e39e410181ff0046064c0c54e798476095a5fec4750a352f7611d805702e6012404a865d0e961a0c36a802f06b62f745fb8f3d03aa075c008829918be0db25eec0570092025432e874b0daa00bc30e831f06122dc405485050a0211a41b28387070a2f6e5fe851117f52dc6030865b0eb618fc32c87590cf6192c02b804903fa080410180190046064c0ce8bcb0062004c0d98051019a09f41c3838116e22ff473c8bf286130c7c0308049012a19743a586d5005e18742a5836d08d21414054820103263a5a175c06100ae012404a8133005e08f45ba84e303fa0804101819305d62d241848c729693187420385050a0202ac23a80c70a350c2632d875b0c7e19643ac865100ae01245ed8b5b00620c22175c0570092025432d875b0c7e19643ac8651169200c45e38bf716960c7c1754bc780922f1a5a4c65b0eb618fc32c87590ca2015c0248bdd16920c7c01682eb85d601a27f6c23b00ae05cc02480950cba1d2c36a802f181a2fa47e18fd99e56302a7e1c02f0092187418f854b06da1f9c2348c0f1f5f0ff42824ecd826618f40178c8d1d9a3d567958c449d9b30540308f8d05ba1eb40b98057005e012404a86590cba1d643a5864b0daa3b3479ccf2b19053b36017861d063e3b341c38385193e325c788c3fd0a221402766c061005e012430e836500a211a401680310a0a2d9c5f380a91e213b1632e874b0d0630540308f8d18020b743d6802f00923fb411e81950402074c01181368c7b102c31e8e89849a3f5a31ec02f0b56304431e8f2b18d7310463983e50b5231da620c3ed07ce30c62d48c84982308b411b8bea8c7b00bc205817300ae012404a865d0e961b54341863d1e56302c5c182491fe12eb6124855b0b412e0e0248bf51816018412482010326075231ec61d005e102c28284690a0201240cb831f06da0d942a48387070a16841248399981e144460841978b523fda099c61d0266065c1cc8e4118fe2e0c5d682ef18ae3f4c650863d046a0fd402b804903322f1e2a58e9685df2eb402b817305aa0bba5d6c0af01763a22177cca1046a18747208c7f07ea018c02480950cb21d6432882ef1856415c6498e9d07f204245b242ef8c3a39045d68ca118fe0fd411a8049012a19643ac865d0e961b543418bc70cbe1cec362865b0eb61a24375802f047e2d5c6498c31206215240f081e503260a640fc859705dd30c6031861d063240d25e3cca1046a31fc1fa802f00922ffc0cc854b03b20dac14c8c5e970704cc0cb8ca10c3a0e647208c7f07ea018c02b8c131f1a2ffc11c854b1706192462b8173178d2e0e0cb8c13073202e45c1823d18552f1e5d6861d1c823c1c63f4bad8c3a390463f8381070a31ac70d8c928733065c1cc80b9185602ec2da8c929457152c51544e3847a3eba1ccc133032e328464583f10732315c3248c130af6138c31ecbff1dba3b346208123178d138e099819719421924609823500ae04ac5a78c2b127a18f427188c2969f015c017804904820bf45e3829902da3d52324c057005e01240308f8d048e2ffc10082fd0472064c14c81d30d0a1c543308fd301290e66099819719420e6476d8ef318250e66099819719420fc402b8173009208ec04a865b0eb61a245ff8399182615ec16a819903f10e660cb813319420fc402b8173009208ec04a8399185608ec419439980c2196c3ad863f0cb21d64328819700ae012411e8faf03fa08045b28203032600b4184cb5d00d20e64175c12f0025065e099802f05d6065c1848649169e02dc05780bb1862092c5ce8edc969f065c09982eb06121924366823500c63f440ba80570092187404a86590cba1d643a586510dd61b547628edd182e2eb47598c51169e30c2084c20702113b160998fd100ae) (ReplayFast.packedGroup 6 0x4d40b686d10eb219440958395102a1074032802d00d60e6c0b2881694270fd41ad861d005e141423485010092284c18c831f1e723cf45ee836a9e7318745edc0630771281e113823504722fa45fd8061140d284e1fa861d005e1414234850100920d941b683870a962f6a1d7c12f031616ac36683f50c3a04cc01785010a0e1414234805700920e1450983af1e72152c7aa82351f62025279cc049031604cc30e802f0a0a11a42808507025e16ac36683851e713d561ad861d1e7a152c03183b917d2009c7ca4f3987ea3c06323836a875f0fd41ad861d0cb219743ac874b0dd61b5420a836506d60eec18c83af1e79284e1c2812f031616ac36683f50c3a04cc01785010a0e1414234804914230c7c1b286479f821b420c5c1330c3e0ff420585b7005e02a40978133080e414c099840b07fa187c2db802f015204bc09983fd0316314417c830d1e022f0a0c5c13308160ff430f85b7025e04cc20180a9005e191c81e8a11025e04cc20586cd03160e145094a118c8e04cc20180a9025e00bc81e83e300ae04bc099840b0d9a062c11a8049026a025432e874b0daa19643ac86eb070a187418f8ff88c8f04bc099840b0d9a062c11a83850806101c1f18057025601242ec85d10ade284479c8f3d0c8d3ce6099840b025e1b34509c57b14112846097813308161b340c5823508060f8c0548057005e012409a80950cba1d2c36a8683209a06642a587e703b2412c627418b8266102c1fe861f031616da329c22f04722faa0c5c0a9025e00bc0c582eb9db63b64603418b825e04cc20586cd0806101c1fe83e30152028c02b802f009217642e8856f0316284432982eb09c62fa411c8fc31ebe3c72175c2eb02da2d12329c61f00ca0efc1ee86529423303462781fd04ca0be2329ca13142e165c508418b825e04cc1f180a900ae00bc09a81310ca6062c17584e3180e0be41868bb102463012175c12f0266102c366840307c62d341758b4a8ca704bc099840b0d9a100c1f18c0d17ee0bae11c82ea831700b418f83bf00d61954329874b0eb61b5437687e0825f04cc017812f016e062c7958bbe9cf70ff42038c76831704bc05b80af01762d1402e80b91766107416a80ad005e062c71388151d3a2f0a713c23f0155062e0998403031520561ad85d90ba216ac2b78bc117922ebc2bd8a2a883b2ec42718b4483ef2d842718c0e831704bc05d80af017204cc1fe881d190a30945b084e31de6303a097c18b05aa07dc097881508391fde1f58e8917991076031861d0266100c1dc83231c82317401785010a0e0ed41dd81e90256187c71385ab183e10747a18065040e08845df816502aa1fda20ec03300920e2c028864f0e961bbc20e4e2780c6187420183b51c820e545e683eb084a31da40ac12f026607dc201818b05aa08cc1fa83e7102a3a2433fc0630c3a100c1dc8323004a00bc28083b5084a19fa633c3870702319a33fc233005e01245fd8c6300660e04028864b0eb219fc618c1371d252056031861d0266100c1dc8323005e0ed402b812b18de389c73d83811792059440a412f8c3a04cc01781f708061404283850508d2018c1dc832306320ed41dd8e41031608cc0b980570092025432c865d0eb21d2c32886eb0daa30c462e8033025e407c78d8c1f1e723d0c103806c9e730e2c20a4f1b80c618741dc8323076a187c11f8b571e3602aa097c1f700c61874099840307720c8c720802f0a020ed41dd83190a0a11a40c5823300ae05cc02480950cb21d64375865d0e961b546188c5d0066196c3ad863f0ca2141c0cc8013025e11e47ad8c7b071e1052618c0490fc20d941c3838118ce144463141f7826600bc0fb8c311e723ba22b6c24d0ad93ce6099818b03ee30c416a83f1073a00bc7aa85ab1e713d560178f2b05ba307c5df83131cf30c145004c3186b60fb41f38c31188907de0c58133005e07dc73c8ef31dd139e60fb8133005e1e2c7438e891cf23ba67958c729d0f00bc79c4e798c3a04cc017878b0a02141c0c5823300ae05cc02480950cb61d6c34486590eb21bac16a84d7203e06640fc839b1e7238ac2d48f3299130124808478b880e102c64141f783160b54099802f0c3a07dc779878b0a022f743138a0c97bb0e1c1c28c890a2232123c5c18b0466015c0b98049012a196c3ad868903ee3bcc3c585950cba1d2c36a82d50266187c05483fd190a0e147ee81f3040616dc04e80a900ae05cc02480950cbe1cec362865d0e961b5432d875b0cce2f74811903097bb015c00781391d0e2f023c5c1f706b6062c119805702e601247798bf71e7a3eda0fbc1330f1607dc64687a988163a220fbc18b0466015c0b98049012a19743a586d50cb61d6c3448667026600bc30e839f03ee02a412685050a0211a41b28387070a2f723c5c7a9031608cc02b81730092025432c87590d2e1e2c0c5823300ae05cc02480950cba1d2c36a865b0eb61a2433386590eb21bac34b82d503d20b74099839f1cf22fcc12885a9184a3f845e147a9831608cc02b81730092025432c87590dd604cc017861d1dd208fc0fb8c8d081616a42808c850a0e3e120fbc18b0466015c0b98049012a19743a586d50cb61d6c34486670cb21d6437582d5026600bc30e839f17e60e143f387e106ca15241dd839b077e11a480987a903ee1414101809d0816020c5b34ee99dd2)))) (q (q (q (ReplayFast.packedGroup 6 0x16ac3d680950cbe1cec3898fb71f261874720805702e6012404a865b0eb61b7c0968c9b071e3f0454d82d5144e3e8c0b98057025a196c3ad866705aa04fc065802f193e11ec0884a9b8cbe1cec389865b0eb61b7c0b9812d00ae2a6c7624fc180ae05cc0248f3d86320044808837499371874720865b0eb61b7c09680571e7a326c16a8a2715b63e8e7f78fa299371874720865b0eb61b7c09680571d8a326c3158a809f6f187463f8c830c56289c16a8c0b1eab08f47aa4fb18092025432c87590c9601440028e969eab01840fe862584ce02aa104c363025a015c024861d014602a41f1820918ae31340ba8e410812313c3d686cd012a196432d87590eb6194436f8e85000e3d543128c069eab138c0fe8b5304060efc0364e859fde0e8460383bf09c62d4a104c3e306c604b402b80490c3a05cc74287ad012a196c32f875b0e761b7c3898f011c823d547ad820915360b547f78a271f4718ac6454a9b881e187430f8c9b0c56139c20983a11536191427183dc9937322c60983a109c60efc5b2420986c601240968e8507c6015c0b987ad012a3d6c780802f0cb61d6c333865f0e761c4c7d18f55071e198438a873d0cba1d2c3418319001e004409f82d5041211a41bb854903b20b942cd420982e60f8c05480a309d6304c64d820108f608227adc65b0eb61a24333817300ae2f34762839f1eb53e8e0b983e31f272ffc7c28c009eab1874720865f0e761c4c32d875b0dbe05cc1f1812d1e7a3d6c7aa8f858c563d7e28584e69eab05cc1f180a9014604b402b8f549eb7196c3ad86df0cce05cc1f1809d014604b402b8bcd1d8a0e8416a83bb077a0efc09e8c6f16ce054402080809eab40bc6458fef182513ae31584ea9e7b19643ac864b102d3c06096861d18fe320c31589249d0b05cc1f180a90146015c202840918e62fd411b80950cb2196c3ac875b0ca2199c34486df18c60e84003839f191b302c27181fd16b6080c0364c63846e0274051805707760ef41df8c5d16b6138c0208c0b1ffa020a40bc049102d0d8e0968057009218742ec85d106b60f9c1c28c630b561eb42b7836318ae2fbc36681750a96025457586590cba1d643a586eb0daa106c26e836a86c7318c2d587ad07ce015c024817306c602525a5cfef077e2fa42718b4a98b318ac575436380920f9c1c2835b0b5619743a586d506d6196c3ad86670cb21d6437581730ba217642b7861d15b60d8c031903307690d8e2078517070a0f9c1b190310a9631645ff4adb881e145c096861d19422f24762850d1d090d8e09680570c3a003c18f836302762f040c38ada86d70d6c1b2836b06320c7c79c8f3d1919318e1c283e706b604b402b80490c3a17642e88c6318ae2fbc0ba85ab0d9a1eb42b7854b012a2bac32c865d0eb21d2c37586d5083613741b54c6387ce0d6c2078057009205cc2d587ad081a025432d875b0cce318c234812d005e04ca631c65d0e961b5432d875b0cce19643ac86eb02e6028c1c283e7025a015c024861d06ca0dac18c800f076e04fc09d83bb05aa105476281870a962eba104c0230221065e024865b0cba1d6c3a586670daa04bc1b24133822205cc05480a300ae008c06580d3040204fc09d82d5041104be0b9812d00ae003c18f813f05aa065a096c02f026604bc09680ad016e02e405780bb176e2ecc5a2824100ba2f0c5cec3fd0155062e28084d7031614447958b9c831700bc799412d825a1874099802f0316140428287f90a2212045cecbbf024a31ea40ac5a90d991fe630e86d98a021414350c4790a350ebe0178049049e0be417e85a105fe0a642a4855b1f26402c5fa41359e563132096c1330c3a00bc0c58501025e04b41d781351dba2e740928bb6826b0ebc096835b031604bc0998057009217642e886a10d9a15bc1fa8a130ca61b543a5865d012a05b409a8baf0a962302350c3af025a1874099802f0316140409788150db20fb4350838707022f745ce80630772093c1918ffb18c51a860c5812d075e205436c83ed02661874017850508d204bc095861f0d42093c1248c51182e313c6038e9d16a608840b28bb702aa081c3fc46a1902a00bc02485a10a9216a46288c251e020be41b482ff0d4120562d48bfb0456309236cc3af025a04cc30e802f031614142348501025e012440a8387173a093c17c85a105fe15242d48f01184a0db4350c6d904b61b243504f0186320c7c79c8c84973b31442888c54902b04cc30e802f03161414234805700922054508c0950cb219743ac874b0c961b541b28817800e014240ac135116d0ebe096861d026600bc0c585010a0e1414234812f20ae0bae1c283e700920ebc127864706ca0c6418f8f39189d04b61ad861d026600bc0c585010a0a04bc02b8049025a3c6c11f88150b561b3462282eb046a281c04a903d0af6205a503c16d1db22eda40bc31f047e11a401780490cb619743ad874b0dbe1b541d1836506da0eec1c0854903c2006400f80271c4e031c28d8c63095e0d4240ac12d047e00bc0c58f1b025e40f4024818b02661874017850508d21404283838507ce28421d7c3e70b421524780412d831604bc0998057005e01242d586cd07ea0ebc5038a130daa1d2c32e809502da04b45e08bb7083b09045ce412d825e062c2d586cd07ea015c01783af140e01240998a130daa1d2c32e8095025a) (ReplayFast.packedGroup 6 0x304c1778a1b19152b863628135047e3b6c0968057009218742d58b6b012a196c3ad86df15b6301c3668a1b189e018c5b94adb8cbe1cec38984d7026a3b6c096861d15b618ac51384e705aa14345d846c5826a08fc0178ed90d89286e18f8fee940f18745138a1f09ba286a362c6c5140e05cc33d84071899281e36281351db616ac096861d140e301c62686cd1c82101c6484a07826a3b6c2d58b6b00ae012404a865f0e761c4c362812d0c3a3d6c7c28a0705aa288c513857b0b2e28842b08c7f080631ca503cc13080e302a362c135047e00bc36287f982e6281a362c1351db616ac5b5812d00ae012404a87f90cb61d6c36f86c518ae1b342018c4f063e3a12362c1351db616ac5b580570092025432f873b0d8a19743a586d50cb61d6c34486670ff2027411f812d12960b5409f800f001a40c40f98549040640824a5cedb1826100c40bc65d0e961b5432c87590dd63b6c8038c0c8ff30e142d58135047e015c02480950cb21d6432587f9102e15240f0819b17aa00c40284817870a3c1a3fcc40f06b6135c2068385025a18743fc82d514091fe62078135047e40ea3bdcc4d1816082463f467b82e605d462b436b825a18740cb82d509ba289a097c65d0e961b5432d875b0cce1f9c818812f189d04d6017813506d619ec2d582411d423f441fa83f11e662d5c6228f2b191519ee1f1840f07ce1fe464d436b826a04b41b58241005e0be430e877b1c9d0dae40b867b02da0dac1fe8bc28cf7205c09a85ab1d42090401782f9061a015c33d894b15c22fec1fd8bf495c3012411c80950cba1d2c34181231499252e61b83fb1875205e0518135048200bc40b894b02da0dac5a48bbe9297205c09a85ab1d42028c120802f05f20c345f68241005e0be41868057009208e404a865d0e961a0c526894b169241424a5c23900ae012404a865d0e961a0c526840f005e090417e82990a2e252c5a786498c92304a526c02f04820bf414c804903a63a4c0ca8fca9297015c0248239025a18742868ae115ba165c20a4817826a16ac750802f04820bf414c8049070a19ec047816d175e152c77181d68cf716ac09a8ea1048200bc17c830d17da00bc09a824105fa0a6402b80490472152c20acfcf01290dae0ba8fd286c708c4749418b8c3a018480487ca826b04d40c585b518a1062e09a812d005e062c1b185ab06d60e7e795830b8c3a0f8c0178501025a04ac6228c771d3a386c288816518ba0c2c63d838d10590dae30e83e3005e1404096812b06b60fd46228c9716ae386c288823d18ce3ef4502436387c618742d58fd119420fd41f8894b1f6d062e1b18135073e05cc02b8049005e16ac3d680950cba1d2c36a836b142618740c5436b8c3a00bc28284690a02012464b8e870a223b341b5439f825a18742ec85d1014602a41fe84070816100c40e8e7b17f632142b7854b15d22884575857b05c23fb4526826503f90d8e09a812d005e187420a85ab06c62ffc5fd8c010c56031c51387cd01560b547dc436382e6015c0248135082a16ac3d68095025a18741b1835b1c820e7c33d82d514463f34513467b8c3a39041ad817300ae00bc40b867b0c8a08f481b48179926304c3f0c0c7102d19ee096802f0c3a18ac3e6867b015608f480e467b8256031c06181f717860594323c1551fc90e7e0b980570092025432d875b0dbe1a24333812d0c3a325c7628bcd018e0b540cc839f07421e9c09e81f30776019c0a88203010a2d9a1b1c12d005e18742ec85d10ade3edc1b1854b14422bac16a862b1eaa304a20ac173026a04b402b80490c3a028c05485ab0f5a025432c87590ca219ec20a8f0107f6324c64b862b144e0b5460781f716ea08040fe802d17c200640118193040606cc034827d01ce054407e8b86882b05cc02b8049012a197c39d8713025a18742ec85d106b615bc20a8bff180218a631584eb15d60d84540441582e6015c02480950cba1d2c34180a9014604b430e84150a96288457582d505ca18ac6098f0b03b110560b98057009202541b1c12d0c3a3284762820985aa18a45134135882a0d8c5f78209005e18745ad85050a0216ac2348507026a0e1432387e096b704b402b84070816100c62686cd189e152c18f87e71d0a1b4c5a5c75b0dbd0d8e1b1841587ce0fac1f285ab17990d8e104840f005e18741b185050a0216ac3d68bfd0829205e030823d0155105630e802f0a0a11a42d5805702e6012404a865d0e961b543f0865b0eb61b7c32c87590dd6192c2808507190611e463d838f082a0eec40b8c731537018c1da4817825a015c40b83bf1fde2d6c2718c0a8fc301241c2836a86c705cc104812d00ae0124203840b08061eb404a86590cb619743ac875b0e961bac36f86d506c62fd45fb8c01063e2d2c3f0436380ae05cc02480950cb61d6c36f86890cb21d643288403080e02a4051812d06c60e143c58c7318c60e941d0857b000e32321b1c05702e6012404a865b0eb61b7c34486590eb2192c2058407080604b41b18c7318c6205c1d0436380ae05cc02480950cba1d2c36a865b0eb6199c096802f06c60b54345d029027d0d8e02b8173009202543458ec4841304b402b80490c3a0d8c1048c9b1536315c5f78c4d02ea390462785ab0f5a1b3404a865b0eb61b7c79e8e84993718741f483e51de12a6e0b9820906c604b402b802f0092)) (q (ReplayFast.packedGroup 6 0x28404d8e8d0406081c1028b5317aa00fc041807f077605441d281ef0279033e097850b0b2a04b402b80490c3a08b404a865b0eb6199c1b582d51446289c09f800d01a2033c3458a210a4617dc2a68fff0e511a2e2ad8c8917e90dae02b8049025e142c11680950cba1d2c341857d0d16302c1b5855b07160dd41908c088d1709245d685a10a922e0a2bec12d00ae012405180a90816102433d8bf5189a08dc04a86590cba1d643a586970d063a3412d8203138207f414c8e931815142e2ca8135025a015c024861d182e307c0b98e4108122eb4610856d18063e945f58c110332288c5138c89012a15f4510865b0bee1d6c2a686670e5204fc3ae80d1019e1d0a097c40f026a187c09785b685d70d6c2e885d90ade187460b8beb185a30ac099c62b0a962baa097c133070a04b430e812f049e16842ba8a810c5e29fa097c1331d1200bc30e812f02e619ec282850108d2141c175412f870a04d402b802f009204bc7f580950cb219743ac874b0c961b54341850b05aa2fbc74980510532001c62f83648a1704b430e8a04832f015c02481351fd6025432e874b0daa196c3ad866703d204b40178fa50d1504be09a8197025e30441158bee825f065c099838500ae012404a836b204a09247f8812e86d7015c02480950cba1d2c341865b0eb6199c32c87590d2e192c0968be9180e01440018005027e074c16f825a832f04d460b8c03204a18f42858c2a8267103c09a861f0b6e04cc054802f0816065c76c867a832f04cc054802f1db210142058133013a02a40518385026a04b402b8049032e3fac04a86590cb604bc3ac875b0a921bac33390130836105c1dd836b1916315c1df82d516ca04f40a8808086d719743a586d5070a04b4024861d06d6313c18f869b06c9065e202840b02663b6c1c28135025a015c024861d180e304c601822d012a19640cb87590dd6106c34dc4dd150104ce20781350c3e04cc2db4653982e2dac61643a78f5a194c7504133815204d40178049081604cc04781750cf62ffc61582f905fa0bfc14c825d17ca304a12ec0a9014608040fe819304063b0a099c40b015204d402b802f009204cc17e829904ba2ffc615822b012a3d4c3e6425d826a09740f483a71ed2193e1188bea874f097401780a902660bf414c82f905fe101409a80570092025432e874b0d061f2c1d38e2517ed0e9e02b8049012a19743a586d50cb61d6c36f86590eb21bac1c2812d063e1f9c1d383650a9211a477681ef0836141c503425d815200bc09982f905fe10140518385026a015c02486c5040207f4011819d04061f34368822b179600c4028864f0e961a6c12e46d1815204d4017804918422f4418f803100a2192c3ac86d1202d1f3605480a3005e0be417f86c503fa080c02480950cba1d2c3418e8f0f9700bc05482fd0532028c77d8bea8d8b01246018be904563f22099c40b0152028c1c2812d00ae18740998c57205e304c104c2d5117904ce05480a3070a04d402b8049041204cc100819d0a162fbc60b8bd504563fa2285c385026a015c0248c11012a19643ac86eb0a16106a104c405013a028c1c2813500ae01247f580950cb21d64375841b082e0dac1dd8c4f182e0efc1de8e8d16a63c846244133880a04d40968057005e01246018c07045a025432d81970eb611a43338132826b04b4017861d04a604d476d823f04120f8c362894b1d063f7c57086cd07e21fe406380ab0f9a16643e54ae19fa204b4017861d16b60b5418587a71691252e36283e3047e0d6c1f687f916ae16b462247f99e363212362c3e307ce0fac1f28bcd0ada3c6c6394209826a08fc01787f9026a08fc0178ed904121b1409a823f1db6094c096802f15b63f7c5a78b7312962b825a7cc510d9a031c5ab8b790155252e30e894a95c3187460a8c07181e18ac06387cd01552b6e73d8adb15c22d3c5c08b6b16b52e0662883fb18992dae30e82d50c56289a5a7cadb192e0fec6414ae1981e0fec6054adb87fe102463b4209826a08fc0178ed90411205e04a8b4b0cb508263628135047e3b6c0968057005e012430e82090b562dac04a865b0cba1d6c3a586df0daa2e0456d8b4f05de140478d881717ba0c7c50d8bf295b704d411f86c5041216ac096802f0c3a2b844a5c2d5144e1e9c31580ab018e325a104c6c5026a3b6c02b804904122b6c5b58095129631441fe8c569297196c3ad86df0d8a2b6c09a8edb025a015c4a582ef07fa100c40e8a1b19092b6e20583ff192508263628135047e3b6c0968057005e012456d8b6b012a196c3ad86df04122e066038c510d9a2d5c50d8c4e841304b430e820915c31b1409a8edb20392b6e30e83ff18a2082460746c5826a08fc01787f90d8a04d4017823f1db11b163628135047e04b4017861d15c22b6c7448b730d9a315c6268e4116922de60c58c4e96e708fc76d812d005e18745ad85051d0e3c6c5b982d514461e9c2bd8b4918e52dce2408c0a96b7187463f8c131942390416a901519152b6e02b80490d8a04d411f8ae11702025476d812d0c3a16ac56d8c070d9a31347208b8c95c31b1409a8edb025a015c0178049070a2b842d58b6b012a196c3ad86df169e301c3668a1b1e36313a5a7c65d0e961b5432d875b0dbe199c09a8edb025a015c01780490c3a0bbc28284691e360d9440b800f16f10bbe09680571942) (ReplayFast.packedGroup 6 0x174400680d106d62fa449289210b2e247c2b7835b0c821912068c0070056000c0068135001e3b741d38ea100ae01241fe80d1012a05d432440d1805e000c05482fd05320be417f8007005600341fd8135001e3b741d38ea10cba1d2c0688109075e2fd2084c04904b903461838be8801b303c123800c801f000c003802f049e0bf400785a905522fea007c02b001e08a40178003019f093c17e829905f20bfc0248be4801f000c127802b000e16a4006c02f05fa0a6417c82ff0092303c0308f8d039e08045fd8203032608ac76140038056001c09a812d00ae00bc024861d025e000c76d8951012a196c3ad86670d121b7c06780d10212003462886cd189a3904627818b0af63fbc1d2800f00220eec09d81f502a2080c1038b53018a0212006cadb12a204bc02b861d05aa288c3d3813f027a410400680cd02a207cc1018207040a3d0c12a8b6b0af63ba45ad410981a2033c003812f00ae0124015813500063b6c4a880950cb61d6c36f86590eb21944096861d032e31443668a1b189e018c74e83f902122d4a0cbc0d1019e04bc02b8049005604d40018edb12a2025432e874b0daa196c3ad86df0d12199c096802f0c3a0b545118a270f4e04fc09e800f001a03340a881f30406081c1029041032e09545b5859705de0db4234850484ab2e3c5b38be70086142a0cbc61d025a0b543d38a2700ae02741fe83f905de4004315807f171e010c5f340d1825e015c024802b026a000c76d8951012a19643ac869701a2301c4a88c050602096a068c0031db6301c09a812d0546270418989ce819f001c0978057009200ac09a80031db6254404a865b0eb61a24333824d01a2065c0678c50832f001c09680570c3a0b543d3813f027a0034066815103e6080c10382050b522e1c5b08be11d12010c04e807e81a3093476d8c0f019f0ffc7eb4003800e04bc015812d00ae012430e80d10f5a025432d865d0eb61d2c33386890dbe1a0c0cb8003019e31446268bef0d9a39046278f091fde152418e8e1f1891033e096800703d22b6c3d6812f00ae187416a8a23027e00340f982071e86033c7a78c00819f04bc02b812d05aa04fc065802f009230c2001c197000e04bc02b804901a21eb404a865f0e761c4c32d875b0dbe19643ac864b005604d4096802f0c3a000c6288c4d17022fbc6038e411d4a313c04d80cf1c3e3124019831d00a20e841c683bb06f23154216846908ea141c2728c56819f01842a484ea8007065c003812f00ae012406887ad012a198438a873d0cbe1cec389812d000630045fa901f17f60fec1758bfe8007065c0978057009203443d680950cb21d6434b802b026a04b430e90410ada018406782550152152400189250c3a165c51182e104b5000e01580570092025432c87590c962f3464180031c3e0144637838d06f211ec64f456d832e03440158135025a187460a8645072a3fb45ad862b062640645d8425580c2025432c87590d2e105474b8299032627040ff820304a9033e03080cf0055065e0978057009203443d680950cba1d2c341865b0eb61a2433386590eb2192c015813506b641040cb856d05aa2fbc80d86cc8adb17442ec856f025a015c30e8a23144e1e9c09f813d1442003406681510b2e07cc5c7903f0406081c0228b670a17031403f419781a21eb4097802b00ae01240cb8bef180e1b34030854b09d73a5c0c981ff04063a320cbc12d026a001c06890410ba217641ad856f025e015c02487ad012a197c39d87130cba1d2c36a861d032e30045f483af142618a45ff43af81520fe45b8831f17ed065e09680d10ba217641ad856f025e015c02487ad012a19743a586830cb21d6434b802b032e0184746825b040627040ff82990326074a0cbc35b0c3a30547ab854b14420b9457540cf8402033c0fe412f82e605b45db40d181a216a4003812d0c3a082462840d18b5200ac0038bfb181e314411b8061049208040fe8173019f064c101812e8057001c09a812d005e187461280d1019e30b40cb8c1f00560fec1b58c030af624821b5c2471d49065e76e8beb185a18742ec85d106b6152c2b7891e81a3001c09a8c2500ae012460b8173019e30b411d80950cbe198439d87150e261cf40cb8c1f07f6305c616823b02e604b40688c2b05d713ac31584690b3615241bc4197826a305c0b980570092033c616823b012a19743a586d50cb61d6c36f8007184a04b4017861d05d63b6c60181970ca60e1c1778f1118510bae6168c2505d60ff450940cf826a001c2d48c24800f04d4017800707c6024c1f383eb07ca326c5e687f7075e3cac1f583e707ca2f3464d812d0c3a3134639902504120e62015c61d1de9001e20781350c3e033c2db400380ae012404a865b0eb61b7c333812d0056001c0018005005a0e8409d812f16ce0eec0a88203010d04be02b8049012a19743a58683025a3a3c0e98299138103460178f02819f04bc01780cf049e0bf4154813501a20dac1d78f6904562eb45fa436b805e093c17e829900ae0124205840917ea31fc11581751eba02547a98c0a81a3307c2048bad0ada0ebc3278c02819f04bc096861d019e3b6c744840b08121dea067c12f0a1600bc30e857d019e05cc33d8ef91899033e097850b0afa04b402b80490c3a033c6268bef1c822eb41158c4f180e02540cc865b19121d6c2d086670dbe))) (q (q (ReplayFast.packedGroup 6 0x2e820fbc00701263a446088257072a000c0248bab17322e5479a83f501723f1c0fb8f3906462e7c1c08fb11dc600240ea41f780062eac1fa83951e6a2e5430e8e410ba217642b783f9080609545d281f70f8d095e30e8e41000600bc0248405204a3ce401283231cde2e7c5cc8ba11dc200cc1c080b900a2192c3ac8659012a0f9c2d48ba48127024c12d82570126001c3d68e91000600bc5d5820917322e8c5d08b9500b60fc412e8f2b0115097605c8049012a196432e865f0eb21d2c39d864b0d2e1a0c38980b900c2000c0178f2b175218ac12e80231fed0976001802f1e562ea4024810f02220a64234847b03a613a45d380050952014212bc09304ae096e76d8e910411095e00380930f5a3a441ad85d10bb215bc6228003175608245d18b9504ae05bc5c842578a96016c0018b9901720c245d4862b127109560308003009202a410081931d2e07540458ee3070a0952049c0931d12095c04980071d223044001802f0c3a2e8c5d08ef90006016c5cc80b90092022c5d48eef1065095e748809300062e8c744800700062e64017861d04ae141412d8479174d096e00181251721095e0018b9504ba09245cb819907da016c11680b905b2012430e808b012a196432e87590e961a5c37586830b52095c12d81d3174a07bc1718385082e0e6c513425d863e000c16c861d0b522e941c2863b07362392049c0071d22024a0c5c55d03c104d67f589511805024e001840b01160ffc0c5840907c601245cc8ba3174a2ea45d0822d00b60e1404a86590eb21bac7ed8b90800f000c7be85ab005e187430f8093000e3b6c11f813504ba08242078063076a0ee479f8e26800f024c001802f0c3a001c17780631c820ee45d08025029d0bbe2d580931d2200bc7aa8208800f16ac3d68093000600bc024861d000e141423482ef072a018c1dc8027004a0c647378bab172a3cd41fa836d0dae1c543428f95000601247848b9685df024c30e802f000e141423485ab0f5a3a441ad8c45000601245d58b95174608242a5831f16ea0db45c986d7032a1c5434281d4800f17442d585d906b615bc3d68093000600bc024861d0116001c1ca80630772009418c83231cde2e7c5d58ba91e6a0e041fa862b06ce1f5c36a874b0cba0254057818b1d3a2d0a003c5ab0126001c7488003005e2e943f08208800f16ac001808b0f5a3a4405d835b188a000c5d58b951746152c00341358c3a04d2104c0032009024e0498209015216ac76d8e9104bb000c16c802f174a2eac5ab8f6e8413000c049825504123a445d283fb1741095605480a300060b64017861d07fa20742018ba5190a053c2bd80230402303a104c0930152000c017820916ae3a445d242098006022c2d587ad1d220f8c05480a300060b645d58b9517463dbc02d84e304022d0c0c980af178d024e2d580030412024c045825d1db63f8c12a425d80060824049808b0b561eb412a40938152028c00182d9005e1e2c5a48403012615ec63942559d2202ec1f180a90146000c16c80490c3a2e845d58e411ede2e8c5ba84e303fa016c5c98b430406025401883bf1e4601b2104c5ab1d2202ec1f1800305b201245d5823b04123b6c7708f6f0806022c5d480950c56196432e865f0eb21d2c39d86eb0daa1c4c7598f5e8413000c5d5823b070a0d6c05d83e305b218742ec85d10ade2e542a582091ede100c5d481f718b10826001804909c63c7c5a141f780062eac5ca854b06b617442ec856f047602ec20783e30092022c2068ba90c561f5c04a86590cba1d643a586eb0daa2eea0f9c23717d104d602f8ead029e035409a80aa831702dc05d8bc2826b030c0b4412d86ca034675a864a8127000c017861d1742302c77e814e811705dc7488ba8801f025475b8658800f012402d8f1d0fcd000e00180b701722ecc0038003017602bc05b808d011602b40968057005e090420e82fd17862f045a2805d09c602ac5d883fb07fe2efc7508a1b0dc21d2c3418a4d05522eba006c54b15d1001e00180b9016e2ecc017812d000602e405780bb000e16d430e85d90ba230946288c9703ee0b545b58a23144e324c2bd8597190a288472084030ff215ba003c00707fe16b400180b9005e187409680bb001e082460b4007800602ec05780b9025a18746128c51041207da001c12d005e04d400183e3012603440038ea11dba065c0f983f506d6062c5be40078b5204d4003800301a200341f18091025a015c30e8c251d122fec7b088bd03de2482006c59505ba0f8c017800f102a0032068c003026a04b430e80d104aa065c12e82d51446289c2cc831317920bae18289fa84bb000c12a8fd1000e18747b986cd18ae39041fa830a84ab16a40688003000e00bc30e8c5104aa31dc7208c8507de3cca12ac00307c63a2400383ed07e6321433f8c9281a3000c0038135025a00bc0688fd1032e09541fa83f1073e187477842558c3a1b341898bc9060a23420f9c0031fa2001c30e8c9719260fd41f8830b1c8232120cbcef718590346001802b180e0344322839507de18f460940d187e631041cc8c1280570f8c8128bad18d5003e6128c0304923a92001c135025a00ac001800f1d423b741d380d10317012430e85d90ba222f449289210b2e07bc2bd8f4d123d04f6720856e81a304d4001800f1dba0e9c750802b000e04b4017861d0bb2) (ReplayFast.packedGroup 6 0x1c9a31ec6c90e2d18ee39d87128afb1d6c2be46298eb61b3a30dc75b0cf917163a485c48b5b1d1c2e2459b8e821712009c643002515f631f801285d30b540b9823305d10d8e0258362860f05b4183456d87f63f9a0d3c605034d151e0308e468763018c1d8408780ba021a041c05d01050a4e2f68292852b17b414a43b380c60eca1dbc063076d0806030820083f701840fd41fd80c207f20ffc06103fd11862f58460899f187426744d18c3a1342269c61d09a5133630e84cc81030174040407f80ba01fa042c05d0109142e2f4854688cf17ac23344638bd6118a22fc5eb08bd11962f58464852317b414842978bda0a5a147c5ed051d13ae2f3861a8293017c0a4414780be051a0a6c05f0299135630e84d4801b0e5400644e580061d9a271c3291c6510760018b38882f000c59a440d80062cc21dcc00316550ed60018b26875f000c59043a580062c5a1cfc00316290e660018b0a86d7000c583430b849e3daa183c057019a054c09c42ef8e7e1a4a104c58f0c4507de2c9821e829f1bac20c40958e2a1b1a006ce91011609040068ece81271b24372400d811609040bf82f92006000c58b804b161a022c588816d048205fc14c805b163208c40fb820900ba030c2d580ab1d420f8c00681f31692022459580951dce3d62006c08b1d42000c58b82410c3a17642e88e730126053c595856f0019024e0018b3916221874598851701250826045800316222c34120861f02ca2c1c10481551ce61da40f98b3107ba0efc41d420980062c4416c861d02ca2c1c0aa885683ef000c0fb408b9d22022a0fbcb190b5615ec59e408b826a000c5918003165a022c0fb831304110bae0cd81c884133b6c0018b1d04121ea417741f78266096c2d5808b1db6000c59e8ef31631065e0308e14811704d40458132831b09242d0408b84b60bac0c0808b062607dc1838beb1766065c6168c2b00960632175c003165a022c0fb82eb04ba0c1c185835b80062c42185cc1100062c5c184817300ae02f402583f1012a19743a586d5060a000c30e830b0a0a11a47958f0516550c2e030800301520ff40fe82031dc90c260018b3c860f022c18981f70006187459e8b111ce62ce4182862b14a50636608817300ae1874261862b14a6063c0c684e7012a3e1c38942eb81160c4c0fb82eb05df000c59e8b19162215ec16a8e7885d7300c7798c2c83ef022c0fb8061049207f4101802b182205cc02b825d00062c5c5888f41009609561828e8e83ef07dc0c0825483ef07dc12dc003165907de0018b1701160c4c0fb83ff1822187412a85010a0e096c01782d505d61444001861d16222cd41828a0113f60e6c4fa83d5164e27cc795837f16550bae045825c84b7012c30f822102ca096c12e80031622251c583425d80062c7212dc17300ae18746018b4d1762055405983050322208440f8677073a3e6212bc65f0129095604583130413000c30e8b19163a2c4473982d505d507de0018b1905aa18740fb840b0db1022e09a80031646000c59685ab011606040018b3d1ce62ce45888b6b1632138c0b28647160d07de28b80030c3a39cc59c8b311622143450f408b811604d60018b0c8117022c099c0031645022e02b85ab0116018411e81fd0406138c5ba81730266053c00181351659053e06383fb015504d60018b3d07e22c5c02581348267015c0b985ab188a3c340458061047a07f410184e316ea04cc0a781f3818e2e72099c5ab0ba217642b780030c3a2c5c59e8b2b1ce604cc59c414f80062cb409ac003162e2cc458a8b07046e00dc1df80b502133eac03640cf90160b8c409408b805e16ac04590048127143456e408f8b6a146a045c0030c3a17642e88b1716462cb459e82d50af6288c7398f2b0ade28ac595408980062c4405f8b30805f000c58c4007800e08cc1188bee800f07cc6034003805e001c3618e91026a018c04580930112023c0038003005e18745ca8b99019e2e5c12382f905fa080417f8299004e04241dc40cf8116000c5cc8b950c3a04d47208ba1072a024c0488089011e001c16c80490bb217440678ea10ade3cd476a88791e123af47718e9d070a2e92067c0930112023c003802f019d04d6748808b012602240478007000600bc0248b95173204d403081cf048e080410182f905fa064c76441358006024c044808f000e00bc10480cf172d024e0178093000e053c3618134829f001c01780b7017610747ea41359d22024c045861d1c82001c00180490bb217445ca8ba1173208ac12b8ea10ade0fd42a58fc70f063d72049c007012600bc361409381263a4405b80031721024e0498e91000e00bc11382f900062e541158f911731024e748808b000e0b740018b9917462e5404983f107ca20545d2409380062e8c02d8007005e012404a8f5d0cba08245cb874b049e1a0c79b82fc8117001c001802f04820be41868e910de1001e0018f7d000e000c049808b1db604d4096814f02de1ac20a7c61d1c82018c001802f0c3e09545d0814f004a07dc1dc4255800600bc0248e9117323b845d580b907ea025432e874b0daa095479c802506320c8c5cf8381202d095630f81f787f216da096c4051d11022e30e80931c82000c017804903ee0224048808b0806141479c846906320c8c7488479173e2e846338033025a01420fbc61d0126390400181f71d22)) (q (ReplayFast.packedGroup 6 0x14e20f8c1f1005d30b6006825a985736b41c28dae841317a41044b798bd62de2614c545195930862f587128d9f015c3674c178702376a60acc151b26055c6a24c1582b2054c69e4c138bd22de2608c5410c45303e18f83a0981b30346558ca302aa32a2606cc0d194e055c65d4c0d82b2054c6524c0b980a33b2068c011000a0342604c51d0a61301e1328316980b0e141c58dd698070e141c58d7c980332d41be8cb286cf0d9c0354bff8b22188a5fec0eb08a92fee1418b9d0a612fde30384ea97eb03ac7bf86ab0cb62d9a5f9c6fd1efd19762fe865d08d5281e2188a071caa11b2503c0eb140d1b2e36581d497df06545f6c23903a92fa6204837497cf027404d85a087630c8c1d84be5834a077a5f0c4c3027d2f7619885e483b308c40ec4bd58576225a5e8c16502d2035417b49a38c921c32320c6410d45210e32f87570c25200e40180e701d6210a401c80301d2268a5e6c111003a02aa5e5c437179318342f24bc786762f0e28f853096cb16ec2de8b6497830ce42984bbf82ca058c01e8082977709dc0798294976f164c03e82209763010404349f58a3e14cc4fa8724975f03a45b34bad8bd61cd25d4c06300be13425d3c4b316851f4631787d08b8b17145d2c65b08992e062c58b80973f14cc5cec6430d512d4e02e806104ca2d4a5c9c26d1ca52e461368282971f12bc4a84b8d894a184a5c3c6a51ee92e0e3b981b10f012e06031805d084a0f725bec0a1013e018c17e808a8eab196c3aa861296f316243114b73896225425b8c1871acd2dae300829a96cf10c4247844e96cb113c5b0c2830dfb197c37e4b5d80ba2d6e02f81648e97027c3a54b578aa617925a9c58d04412d3e0f782db0b02192435d4b3d8a3e14ca59ccb3916792d366bd81571a9d2ce659c8d6102ae350259ecb3d1b1d2d262f68622968b018c02f843f09a51b7e36f829a968718142754b3d9ab2056469c4b3982a605546944b359662066c2b881c8966308fc73a48f38082020a0d5c90511e60ce447041a9835206ac2f24b2d80b208a446c4b2b87e20c7c2a5836c820f041c5ed4b2780b60fbc33741b3832a06ca591c50909d1143e59185090a1e36ca591ce030a1a36c2590c4cf1c352c766ee838b1bd92c662048378962f12bc3f0c4370fc114de28f8536962b011c3964b11877e0ef46954b0d8dee1cca585c4c307412c1e021810295d715ec1d14ae980c2091c05543d787ae163404140e181c20bda570c04700512b76294860b0bc92b6e285858f0b22021a526c17901b6045a515c40706f128162008a04944f181c16284ea9447030c0414a2180fa05a250fc24105f9286e18b873b0a35284e28e8532940f10c4244844e820f10fc2674101820e005c0804a0586520dd21acc61d0c450d3e1a7801b06b12806062808293f701041e8832306a127d632f8280939f1bd438e85310b7e11324e0c43908c9118e21b846292a310dc230494b84e60a4a348c6410d21251e1a3850a9243397c7bf4879881e121c289485789b61322419c05700b61b5c219870b0dee113a410c24705f1207607b8464902b149c29280288c4b097c312481381f20a52405c2650b6d1fe613782da8fef016c02c87e78a3e16123f0c0f908c11b5e21984ca8013012c36b8f131d363c6400481d48faf005c0e247cd86420dca3e5c04101011f1e54d8f4717b51b4e146804303950d9e79d86d281a30d9c06880508f5317b42f481ca89ef13dc21f84cc8f4f164c1ef478b82f2043a394c1c7039209d414845698642120439445638ac615a42f2477b898214122d3c5a70c451da62f586228ecf01740b3475f8b1a188a3aec32d065617923adc3fb06e91d66341870b09891d46139828e8e970074087474982fe02aa3a3c5b10c451d160c0810e8e87090c1354741815210b239fc5b30c451cf62c682228e7709040c181f28e57060c39547358b16188a397c0d3022d0c2e0bf830a8e5b0c941aa472b849e38b2394c40706e51c9e29e85e48e4309bc16b471f804e072a38cc3fb06e51c5e14481ca8e2b0fec21647138b5e188a382c577038d1c0e01383528df7067c0e446f18bce188a0e6c02303991ba677f8050829f19bc0a7465d8cba1712373c545038d1b9606283d501051b861908354864b0c9c19285e48dbf1abc35146d5816600dc10586d48dbb150c31146d98db2044236dc47b06f11b6630682ae8dab0154775410980aa0422368c04b1d2d105602584148d9f02c479346cb809a3b8a364c0591f411b1e1f48fda8d8b094c82b46c3845a3f8235fc05b14351ace0268f588d63010c71e46ad87ce40c234dc05516b91a5e0018e728d27010c794468b81363b5a344c61d1c611a160018e2080a30124028413980ae04e20e9c04b03a501b602a806c83eb01640fa413b80ae04ea09fc057027d0da6026836886cf01341b3406980aa01a21d1c05b07450d96026836486db01341b641d9809607620eac04b03a9075e02581d68743016c1d0406b80aa01aa037c05500dd07e602c81f88d071d443a2467f8ea21caa33ec7510e0519ee3a886b28cef1d4438f40138e96004a337c7591e91199e3ac86dc8cc31b2c35f465f8d961ab232ec7190e09196e38c86fa8cb31c6437446538e321b6a327c7190cdd192639f87348c8f1cfc39646458e7e1b9a321c73f0e41166e3af859a8c831d7c397463f8ebe) (q (ReplayFast.packedGroup 6 0x38b67168f34965b06641148b2c9e9b1bf42294f49836221fa5b3c26d05662d9a7a3cb9d0a6d3d0e03180aa9e7f16c418b4f3d8256058a79bc6530e45389615d8e249e6b147c2c04f33836227d2332c6a50cc93cae00c802302050cbe202832f17b53ca64d1857e9b27114c6c98bc2878b0e6c1e24f2783623ab2791c16302ca3c8601e81029e3f03ac5b04f1d8952124c5354f1b8946123c53b4f11895229c2785c0a7085938662208e189e13037c0894ef79dee1242783c40315353c1622085e498ff0fe454d4c7b872a0cd41ec4b9781ea070c14a446d886a13642364b6781d62d9a55dc39b1d0d26c620183b293431bdc227470787361c1a4c9c2b9110126467208484894f127c2518a82891b12ac55d448b891626544d8849b134d122e2458b97094e2642245c99309422682244c48b091212ac63f8ab2891731ec246848a940f13745034c7b98f62ac2246c48d094229da245ca8309162b2a781c4bd08bd30462f48c109e0312642568a768ecf017c3b34e25856622726d6ce251535170e19183b2885f10bc2e18dad08c93bf6217845e9df710dc258845e9df30c8c1db4ef78cfa1c2a77ac03d00fd2be63088af89a7334e452f4e3189b638c243bc1b110ed3bce56f863115e13bc6012801b01f93bbe305852b0bc93bb627084db15953b9e2ef85d51dcd3bae03c834907c13ba615a88aa90eb06c443a4ee783b615ba564c4e11591384e70986129dcb01141a94953947e019c4a94aa78bde17c45534ee388723b86023804308c90cc62c483309db3162c378480b8b122a6c1db83f9080a202c1984ed78b1a202a76ac431174b0cec5e38ba50e451c1e19b87069d9f06c4436444f81d6113a5eecbdd10113b363188a829cbf2eac72f4ec987f23b2257dc04706a9273e19e89ce95f32bec3178af89d93109454d4ec5813a02a41354b6196c21152761c0eb1ce739cc3914eb7867a2f0a759c33d0a61153629185970a993ab613682809d4b147c5cf4b6796c22d9a74bc4250a2526264c4898e9d2716542db4e8d807e021a5eec62f100d0cbe1978bdc9d1325ec318897094d30cec5344331804e006c1984e878a46165c2bf4c6f818e09aa5d5c63517552f2e31a8bca953f2a7c3188aac86630cc41918c6e9d0b0d442854e83807e02026a0c6371a8139ee1fc85169313165c4c44e79818a0202739c65b08a92f565ea86310c6a2b0a57cc63115f128f651e86331559397e4dc86311361296e1fc8a5a9cab0fe41d94e53865210041d94e47849e16da71ec6090add38ce15a88ae9c631374562481d86922072716c7330cee2f0a529c0fd08c91c3e38786330c5e2942387ca530c6e2bc216dc70f05b5389e47386391191290671386331481389e521863715853896053810e94c329843198f6c94b3389431a86370c5e2962712ce250c6618e457e4e2594c618c452b498d931a388631b8b94931b26e4319898c9c2b008c012820101522f6a6b0c0a5014e3582701c0250036040a571c59715c536ce00d81ca9b5b038c1414d9985a62f4a6c9c65b0e45363e20282491ac135f64d184ca9ac308040138bda9ab31d3c35286f50506170c2274d4f8c3233320a7c50d029d351622185e48e0f10cc36b87070899350631788249a7b03040074d39857a24ea58ecb1d19e52f862108a5b880a16da52aca550c6618e457a4a5594b618c452a49b38ff2397c7ba454d86c215322c3c5230b2e161a4c3cbe1136618cc4c3434b869607042854cbb884a145a655c49b093a2a1a520c62f14812f8631c8631131d122624d849d091229e25eacab90c5e2aea5e5c62f10bd2eae31789b29747170c1414ba18bde17d44c04b97893612744ca4b958c5e263a591c58919551f4e1f48b228afb012c2be47b182ea2f823c7c2c117a91e362f58bca87af03141eb41b3806206ca364c2330d911b1e05f86c68d8b165436246c3817a1b0a35fc3ed0d7d1ace11a86b28f17036c3c5469b815e1a6a345c0c30d151a2600186888eff015c30e805b174639045d08059172e3b6c5ca9025175617642e88cba8ee318740a680250296029c5ed817b01151db62a580d08d2b015c02c87f88d231dc43c6805b00aa0164348878f0b121f4c0d8820f0d2a19641e483390f611a463b8858d0b12015402c877f0eda1a443bf81b10ed932ee2a5856f0f0515ce2b987828f6f101c23a87cc8f1f16343c747b58362083a3c6c5890f1a162c3da478d8b16163402a80590f1a06c43db8691841e1a443fb4b6781d62d9a659c4b509d532b60118017039532ae2c58951069d329e3ae875a994b19bc00583648d97031404240d181a21b2a0ecc19903b132860218104969b2d346cc4b018bfa17cc2fc8b00993f1834305837699370cf419d88de992f10e42674c93816a0fac0844c918a5600a2646c3210e31322e2ad8be88a8f068c2a34c8981b63a62642c0d3053a043a641c04100fd31fe247849318f7126455c4bed8a962fb263bc5eb0bce12fa639c433089913f626084fc98df07142854b2d9f361a345964c6b875e188a2bec059033215f2633c5df08c9318e25f84bd086e119262ecccf19a60df46684c599c2e119262bc545052931560ca81d298a3130c6ab4c4f989e33b41c68dd6989f0e1c1bf8cea989b0e146c54c49870a37b2622c38f1bc5310663a838b18b530ee0cc86d0986f06c41438c31973a) (ReplayFast.packedGroup 6 0x89412f82009efb0ea42894f658c5e18dc2568a38841b07bc1064127824e3d767ae8f23127d3d76317863311b5190632085809e5f0974029836a9e4718dc46e4f0b887611926a2c6091a8906362c4818c8d17018c34541f184ba022c0f8839e84d7025c050826a828b05147be43b38c463e5c0b2433186620eca754c0991e151d0e0bc81108d270294754420797ce1d0a093c1270b1217a4311816502d21a4c7b28ff480a7073c0298207005d1a4e2f486230bb227ec349850a9d4f06740ff469382ca05a470c8f650d260c42742c62f04b12b1e0bd82f68faf008c3eb4a95958e2a5456949fb82ca05a402f8e1901aa3d94022808b0d170c8c0144259857e2262114c5bb049e3d120c6c019004e3a120a7c2650449049e2c4805d031a053c12c8127045200fc0df89b70a2e146c25d84f509e6393c4d183130b6e0b0c12782fc84b316242f480f90c46176c2ee8c5708c9049e0a782590b1217a4311835b097e105c3458127075d1a2e2f485890c460a3408e839884b3053c0c682298b1217a431182590bba3d720a7c18d0b1217a411486230bb218740a7850b128e0104405808b1e5e0e7c186825d03e2087c1238ea68afb22643178896829f06342f485890c4615f415883110d163ea40178059007e18741ad8c07062e07140418027033638641dd83a5185a04d402582311d3a2f6c344816d081a02241f1814e8afb06342f485890452188c1d789fb0afa176c0af854508c927ee2f485890c463ea401780590c3a04cc0458233072a3a7440584e5081a0eec03e8347009a0f9c19883b50d120df40bb8089001d08a62c48f23045206342f486230bb2142c4fd808b05620c5c768ced118593c8e0c685e90b12188c30e803f04520ac4791880b01163cbe3458c0701053c8e2f485890c4600fc03e81c5004638647914229831a08a412c4e43818625c234cc265043e0c4c253c24704011236246862f094d09662c485e90c4617641d7839f0a1627ec045830d04ba09642becfb502c507c60e781f084b327ec0458ea31c32390c03e81ff03e108a60c685450452034c58341f58af607d2114cfa9007e0bfc2c485e90c4618741da83af005e0e6401d8f2f038a080c03e826510160974045825b04522dbc18e83a502c63d047518259019615f434c4f2f82c6386601380230c3a0bdc75180a717933ce40454b97855e05fc08842bd8bd20af42f48fa31c3106362c485e9031a29645e486230bba2e5c4db8f2f01de146c7dccfbf0a2d3cbe7488162979327dc5e44ee981323ba25e4c5890bd2188c16983ae936f109450046b3849607822ddc24f0b4105060a08162857b09cc5e4418d831a15c42c485e9040601f415e86230bb2187428583b7042a085c2dd825b011600bc2db825d06120bd476e82290eb615ec14c83a5077206643598f2f03e926c62238145136e26c426949b7899a133c1d981451c690af603e818d0ae216242f485250a1606fc10a82170c46187401782d3075e0af47db85bb04b60c242bd862f136d050e0a184ce9f6f296c54d4f018c62239a0c6c571031934e630589890bc926ee17089ba913b0c847d0489b9166231c16f88dc8f1f1e3c44d889c895712ac78049b79a7226da7d5c0df0bc93e964858c7312493e6e4c181ef136d06360c680411f36030c04183d104d608fc61682089f4718346a24f9b831a16242f48f9b06460f44479809d1e72188a7d0c27504ee00a24c4c27913113e6e0c686e50b1239b673685b692e32f9c2db46e580821b9224dc95912e2126c4b44f99814e0dd223ec47d08e61792736c5890bd216ee2dd862293ef0af431789f6831b15140c6498984f600a23c7c2e305ca22d22ddce6d01150d462dd844c831b01f42c485e9031a0c8c1ac83b6831b01040c6805d0b1217a41a883450c460c247cc82d3075e27dc15f878f13113e6607c898a86a3010403e85890bd20d440138f99043e0804311824701153e6612f81e1185a188a788c4dd158d2ae614b829504e60b42253c4a71e222ae24c5cbbb052a09d401449899312262a516ca310b2e28b2410c0f9052d06362c4818d0b56087a0c6c5890bd2063405384051042022c3114f91886a13842354ac39c1e00a40788460891b2b0c7c8848c9f2b01f41ee4f938bc60aba15ecf93057a24fa7c9ca63057e263a15ec2bd113126fe17082e3137d2b0e5468ac309362bf27c8c4a1093a2a126cec2bb113135be6748d6f0232367278ec49f1e393e3626e84db121927de3c788da939727dc17289ca9f0f389444082b711053e163038f8481af035c06c85e49f0b09ec1574f7388263dca7bec447099d2b462f88ad09ee70cdc24d8e0093270afc4c9426380e2098c1104ab39566128c2478a788f8f109428d43a987ba1f1c1d48e2e92ab1294256895494df12942568a6e92af1264256895695672acc24b8a70986330c41404981857226023a2c74509093dbe7098bc09edb0c841bb4f6b8a3e15fa7a1c4051e852a561cd8a949ed310c44864f618c22290217dc24105f53d7e3a78612884f0cf42134a37951a18cc51b4f5d85620a3a7adc2c906213ba604e8504884f0cec533441f884e107c055497f9dd20ae44bf4f479e8e0a024d1ce4f062d13262bf89a309913d6630485e5192314a46484efd866a3bf27abc34108c93d5602383531ea7009c0e44f4f8b160f82333c6670ca1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1044ba4ce78bd617b4080884585a627dc5da811916ed201642280eb1009339607580e91011338601c86ce8fc733840c781870fc5338646981850fdd337631c863111b9332e319892e9083332c42084a31055332e24b848f105126ee17189ba9993278c50c82df1485287650e89e705be291a663c8831d9e2352662c1311cb11d9e07c87668fa318d43e8473d80ba018439e4cc3802a007c0e544c587363ca42624c1580ba0184110805d002a018400f859103960872029cc1500a532fe22e835498cf16343784947868e319c4a34cbd89a6051c2664cb5870a2f62657c5eb097532ae1c28c78995309940e34c23817602e46114bcf97be16d45e74c298c5e242a38fc0470e3e0d5243bc877124d04862e08280823b04740908b0e97cb18bc4254b27871a0e3c6304b2180220752579c075044927fe1e883568f970f543e549d181da20d224dc1830a29122e2f685e70bd6122c2f4849b03622af46558af292eb17a42f586e08fff212407588068f6f18cc56b458389920e6c2c185bf1af913261cd84c88edb01c4112470388ea138a36ac24b17c919e62f582af02fe3eac3c681108ceb33741c38dbe8ce700643814671807a021a239cfa30051104655c82d2872f187c10f81f086bb0c1411686d4860f1824173c47317c90b5e0cd86d2855717ac1ac42a5807e2802141cbc90646022a0f6cb8f095e07ae022845e83270b9413882d6832310941ec41538baa3e4a09cca5d13fe0b944e8411b8496077a072c3f50ed902c61248200811f0fec1bc406580ca055c0a98d4280cb34ec0ac8d9080a734b46b281551ab900d64998897036221f2009c01300ca00d404780b10116097475e8052816302c43b4408f88ba023a058c0b100250336010835281631174037c5af0a3500d6009845d0a82146a009c0130a36384c28a401380de046c058828300ca05a401a850705fe04e41ae8b8f00aa004c28887b70e8635b47df802301ca05b40c886730cf219c475f8f3b012a0334035806909820eec10182ab032633c41df8cee83270a6402a82a1054607ac6888cfd072e064a0f5c055077e342467d83e703270ba40c9866f05da18bc3b54193844e08dc0fd8ce081cb33146608cc9009a0f9c15082a3198632f40b782371d15004e5c78517191a115c037811b01620a0c01a850705fe04e402a85eb0e862c84009816d032219cc3388ebf1e760334183806b00d2064c0f5804d0cde039467784c319e907ae68784c31a11064e1cb8d1307e63422072c2030d0a089c0f680e519ce130c67240e583f6008c0d482a50225004e0588b8f0e8601bc08d8139006a01940b4828300aa0bfc2838ccb198a33046638171009a0c7c0c886750ce619c479d8b2700d2089c10180e50026064c0f581fb197d03963a180cb01ca044c74c82c319861ffc173880886bb2e3c25a8e63054f35b428a4139823201be0588b8f05060bfc28382a70a2e146c25a87b71ede01bc0168975032219cc79d806b0a2e146c3db806502d200b44ba80b105fe141c0c886731e7601a409c84111b0a0d743f5497582da25d209cc2030776012428b851b0f6e02c402a82ff0a0e064433986711d7e19bc11387431f7e32a401180cb027207ec09d81ed1ad61304155406f85062e3c153851b096a3dbc28b8507196e1edc65a83e7009a02c402a82ff0e863efc6548023002e0094065816d032219cc3388ebf1e7619bc09c8caf00de01a41dd803718520d4a657c227040607b46574f6f80ca05a47d688348557100c1d842a7855617ac5c78399054d384e5c785110302118421e811085570e6470942a782fe3f5c08882a705560bc400e8017004a3eac20f853b06a515061e58540829313040a4428382a217ac141815513561c4a709c5eb0e7e0c4a6afc5570bc926ae3b881348b87037c08b454187f2170a141c5eb0a3612d422e82830a8226ac6abc58d0b1625640338a669357146c28b87b708ba12bc0aa815912eb1d0c654454182b20e64311428382b2146c22e83990bd6188c317851b08ba12bc0ac81551fd6355c28d84af066a25d42dc85bd0bea17cc4f382c313560a0c35486430a8214c456749758a36121c19a8974954b005c7f449758b1a162c2c48aa500ce256c4ba89790a3e3dba552caab154a147c7098530995335746af838519513fae1588f3e9aaf3fac3a18d569fd7048c3a18ca8995f07ec657414782fa051a6b6c181022935ae6b683bf1ad53fa601283529c3b060470e4fe7834609140ef474381b61d0a7f2c40106520dea7f1c1c705d63f7e13982c300860a427eec00b0da300443684fdb8b1a087a7ecc0d302253f5e0bf81149fab03b45c84fd381f239927e8ce0f08bd3f3e17983149f9b0b0c7324fcb85861d42595c51f0c8619245958532932338bc4c840cd819a05b409d4f3581720142787c26f0b352cae79a81af03d2087a1a5c5930695251e2c78946800f0b740458007204a1eb20ebc54b16563c3c0eb484390863dfa7e4c0e71efd3f1e38e8538898f10d409884c69cd309dc148466d9cd219b47bf4e478482391a7e1c05d00c60f7a7d1c9891f453f062b585e49f7b10cc2294f1183060be227bc4cd09a613dc0be80aa9ddb0edc0454103808a040a56fceed1e222b7a7d4cb45136200a27cbc0a71e0b2a6c045418d8a4e0632199c44106652c063068f0495a32c04568425f8446) (ReplayFast.packedGroup 6 0x36c68d80570316152c1fa8d1d02da06220f9c13b011a34a406f80dd16822cfc2ac85ba8313412c20a413b9a22348c06d8d1b01be04ec69684070802102469a84d51a5e403c69b413b83e634c404a8d210312344469183e3011a34a402580db1a36015c0c5800f027634dc2058d3502ea236474d904b06c504ee0cc83e301b6346c0c58bed0a961a1c5c28fb302ea04ec69a831f080634ba0f9c1891a22348c1f1809d011a34a404a8d2101b6346c0c5801d07f60c2c1fe8d2d1a6e34d42a58175170906265888d3110d6328a09dc6ad1945023606d8d1b0196008c04681890cd207cc2058405027634d20f9c08d01be03745a08b3f0ab21684046413b9a5e1ec416a813a820f041c6ae41d9890235720c4c08d0312036c68d8173012a3484025805701be03740c5802516822cfc12b81d91a6a07cc1f383e51a5a34bc24085631fc907ce01280dd01be023406d8d1b02e6015c0c580951a42012c0c48257003a003c0ec8d350d3a34c40f98d1d1fc234920eccb41167e0fcc696856317d1062600e800f015a2c4405583ff1a61023606d8d1b02e6032c00e8023001e34dc0ec80ad162202ac69883fb07fa0fe46968d351a5e18ac261808d0dc61afc09dc2011a4502365888d3107fa34d41fc8d2f09860234334863b0276139c0c48d1c83b334dc06d8d1b02e60254690804b00ae062c181856504ae3c6431d8f1303b211a42b38d2d0a961b441b6456788d2036c68d8173004a120423d8d351a6618ac3e9875b1a61076606d8d1b00ae062c0b980951a42012c2b288d91d3600940ec854b06ee34b20ecc0951a42008c00782011a46076414c81148acb0fdc1fa83f11a6a34b469784811fc90c0e2a48d3701b6346c0b980951a42062c01182011a462e1401283f707d60fd469a82e99a6234b4156c4810e31025606d8d1b00ae037c06e818b16822cfc68f829905520a8c6948d2702e60ab4696804d1b32159469b8edb07ea348c16a856711b2025417483031a39159e76d8d23003a003c0568b11015634c41fc8d2f0af6230a156cd1f01ba037c5a08b3f055a1794011856703c1357e59f8b41001e04543048d5e9b33008c0f04d1f8046077a0c5cd1f044e008c0ef8d1f031634dc11d82a91a51062e68f82270046062a2b2c5651f8135f65a08b3f0ab135ae0928d329a3f34841188d23044e34460118200820f10140834307801e0442173c1711c4507d613c8ee71ddd05ae11a81f4801f328c0078d1f1a62366469680a7071634ac27f855b060e34da007cd1f1a62003c1f48d6a801f328c007805702f2346a007c2e71a420c1c69b800f04563442007cd1f1a622c4400782e71a4205ac7d84b11817e3472007c5491b3234b468f8d3105ce3484025816b014e35f41ba8a05064234bc02d8b11001d35f61738d21046e35f26cccd1f1a620b9c690804b02d605fc0bc81811a52346c69a8d1d046e015c05f8ca3070a388a6c8c0331a55347e68f8ca29afb05fc6944d1f860e34562d48d3690d702e42da8d248ad702f468e42e7994634740528b41167e0c1c59081231a6e349c15181e51a2a15ac173421d8ac20782102cd231a3e349410e820510d50c1e1838b219a661b6e0928d1c860f34740528b41167e048c69386db1a420a8c0f283071a291b6e0538d7d0246349c30c8d911a5a02dc0b5804902fe34a411d81791a36015c12b863b1e323d4478981811a6a18ac36d8b2108d23662590cb2106d9366669a8d1b02d6029c25e84bb0a0e325c27384c31a5e2f6c1918f0a9b2311ec3e683730976362619584648db715242a586db1a5935f61fb8d6b830234d26aec40906f534ee2da8d309a2b077c01181129a2316ac6924d0981ba3eaa673c1711a3932ae2408d34992b0e141c38d310a2234ca61dc16f045a19ba5fcc5a901912b861928ae0817706040884051817601425c2c05918752dde0608239070a03925abc3cb1a552d465a08b3f0c452d1e68d816d1a3915662ac8b56945f162c5df49ed93da341c1c28e0093db0df41c08d1493870a3c7328973808603fa09cc139145e0b7c4f6484582720b8c17089c28dd32f7c5eb83c3168d1a6e744862f0c6a25ca262c435098919565888d808c37186c6c483c11a61186e1e183bd1a5d01a60348d08836b179c2f581b38a2e12fa0d1c56f0af1065613282d280d3179c2f6826505a601a2057ccab191d01a603488450bd617b413280af176a3c8408c8b76815f179c2f6826513ed01a60ca80bb015e3444018826504062d440d180690dd219520d1c5e702a2339a0cac5e70bda099416989f70b6a30e2057c58d1a2206bc11188450bd2179c2f58265040616d42d585790a9235745af8c95015e2fe42b081a318ea0e04630834f07ba1a2c0228b850bce17b469d40af815e00c42f485eb0bda06545f786811e76186c34d8069036606d41dd815101ce0ce41a7810116f535762f385eb0bda09941c7838505a627dc61e8c351a8711ec25d4357808e0d5a5a8c5e70bda0b4c4fb8b509a77047c1698c389a27179c2f682d313ee2f4a4ffc0410bd217ac4ff4105808a04124ffc32313fd34461328d11108a09942f385ed1a26048c6cc4d138bd617b408c8b0716ed34462f385ed05a627dc5da484581a6342413285ed0bce21125bbc5e70bda0b4c4fb8b769a13099458fc5e70bda0b4c4fb8b1e99f70d3c21284be92eb)) (q (ReplayFast.packedGroup 6 0x79e12581e6882b0b2414785d709d5102628e8eb2880310dc4a8845f008a0d4c012832706460c8424281811d32043c642808b0f190af613982bc824306c438e86a5024214ca1ffc1c7039616347dd43f988f21d0a1f7c40b030605941fc83ef00be393c5fc43f9849e3c421f7cb5b0e550f8e23c8d6c879b09bc618416f880605ba002c3f100090c7668283bf1a0506ae18e81ab11f10dee0228e0306a90da63ae837286cb006401180fe835706ac18e833711d10d8e07a80ef19210d7e022872c867f0a34583431d993606aa185c80501d2039c4d2430785be0b9451c430387de2c2a180c165007a058a174c33d1b250ab62c682aa84af00f473c412981ce0acc09486651721094e3ae8376849318d455042478bda3e845e485e4848b26fc4e6424395be2bf20f9c58d145d076601180170391075e5738ae315c907561a4846483a73f7c7e5418b8b2608920c4c2731f960b0c7e6830f055e010c59a416f86462f6a09fc3f9079a2a6a09dc5e917fd04de05281e081cb099418740c793da0e2c68640ad81da2fcc22a409583de064a048c12b0ff102360de80fb052901e603c834907bd01462c98f94806717842e982ae80230fa40bb866e801f0f4477c400b817a0762004c3cd1402006c72a4005863a2baa000c005015a328c0248033001e062c2348001018e34c468e80091d6a002c0878123024a04fc6938d331a420a8423d8d291a5a05bc11b83851949002e0028001018e34c40c583e707d232ac69640098dd634746518d6b000a000468e80c71a62062c651847b08f234b469a83850d8d00060c580011a5a11ec69986db1945000669281891a4208ac0c584690002192c75a8ec10012002c07281d500220da2005c18b08d200043258eb5001234940c48d2104563b04019800f1a620f9c1b28011026d0026000864b1a4a0624690822b031611a46518385070e34c469980e508f2002c69a4001994634940c48d21031611a40008d3508f22c82000c22b07e6339c00280ad1946012400480e51a620e14508800100a1002e1f98eb5000a02b4651804906da002c673866e800b062c0468d31012a024469681891a4207cc651847b090234cc69a838f0a120014377813a826f04dc0e940d188ea032e2ad8b18812b02446968033001e04442408d3507d20fdc68a8d30812300cc00780cb01220252065c033001e04dc0658d31194607cc2b581891a4208ac07285a91a6e03441c08d2b0486075c2a08d2e848700cc007900c812b403404a40e58a96345204ac09507da0fcc69780e51a6902560658d3103e60624690822b0ad6025468a40e5819634c41fe8ca301ca0e0464a8b57085903960658d3103e60624690822b194615ac0728d14819706246908ca303e62ddc065423d808e151438b8ae08313328c019800f031107ce0f98d24840b2cc47c185711fc507e62b88b3083e72d0459f874680a30e1402841a5834a07820ecc22f1e31062e019830683133474087813f82460a8c6934005845600cc0078eff1ea204dc002413b8ad6106a083c3211915032e69b85a316a102562a5800980123f741b6408d96822cfc38940059e6a00140e940338316032c01280db1a36015c046813b012a34dc121824f049209346928d291a4634842b582d5009607cc0198d2d03b234d40838d2f0f620fbc7584033811a025469b824d1a4206241248d2306c60a640078115011a025469b824d1a42092469181990316005c1218d250096036c68d824f1a520b542b580dd0276015c06f80cb00462d0459f8205006604fc33586690d1a095c36483f3040634d40e484830e4d00ce04680951a6e093469082431a4a092469181890332062c0ea8ca3009615ac09d80db1a36015c26080330c9a3e9c1f683e706be34bc6988f351c363642019c4c1011a025469b8243049e036c1248d1b1a52348c16a8017049a348410281990316328c054802500463cb431486c903f2080c0e48bdb0a5e15146978d2b063e0e6c1c08033067d062604680951a6e0934690804b01b6346c1278d290492348c16a82431a4a15ac09d80a900ae062c06580250d023d4475f8f19027e0fb40c441f3812a34dc06f80dd1af9025609d808d01b6346c02b80df01ba062c5a08b3f012a349411f81f3047a09142af8d2c848b348402583f51f4e2c4469d423d83e61a0404680951a4a08fc690823d1a4606641228bed1a59091604680a9004a0dd20f9c0db1a36023404a8d25048234a411e8d2305aa08fc6908199027602a40c580cb004a3cb475f81f9027e15ec0c4c4c117b634ba04ac0db1a36023404a8d21049634a41228d2305aa094c0c48d2706020c5445a418981ba037c01182a31abe078a04ac56b012a34d41fb813b0096036c68d805703163c6478988d91d36003c0c48d2d0a962fb420a80110532317c1b64189811a02a406f80dd004a2d0459f8e36812b009404a83eb07ea0ba204ac04b0ad604ec04680db1a36015c06f80dd0316009446c869f1d36025469486c31a39025605482471a4606645f680951a5904ee06d8b46812b2d0459f84810abe0dea046cd1d060634b40f98d37004a02341fb83eb1a6a0ab4698408d81b6346c0b6813b060634b4012808d0a920dd2046c0951a42036c68d805703160074007813b015602b404681891a510c0e0f98d37003a003c09d80ab015a023469480951a42) (ReplayFast.packedGroup 6 0x278a681c17f06250bf604d8099013a0bf472846ad87ee1ab2680c1d9052925ce147829103b225ca430c62f10c1339e538821e99cb03b45b04cc589ea057264ac5eb192932fe397831298bf146c372816897473c044784af78c5e2a3631a892e9513034c05d4a87807e010c0b44a7b8cbe2e8a06cc0d9020529e630889f689e313c428b4a758dbe022a538ce83044110a6214842101550f6e502875b07b50b0616088d494cf009c00d81c893ab005c04149d18c6a2bda4acca7515b1050e21f814291f309cc1618fcb1fc60aba461c63510ed1b7e616872e8d7b18bc79146938c5e23722fdc2730542044406982908a0703ec2fd44d38a0605f4269468380d21a4a0f5c1eb08c119ee0f684af06a6230a33bc4ad14f5110622082ae8c9f0fec1b445fb81e600a2220c2f3022109c613d8b96841f0bcc055415b88823d62095c9f3151a275465f812b1d9a20d45058271151a0b942fd8a870cee056c53f82ad12b2083c4ca82b30dbe3c9a107ca0b0cee20d40ad8a7f055a256421c861d1692355c54481ef03261aec177864911f2083a0adc27105ca04c476986bd0c9e056c53c84e1086a39620adcb8f095e230c071815a8cef20d413882e514e219dc4ca89d10cf6256462f82850d461ad439081ef151119ee33b8995056619dc4ca827105ca3f5435186b50e4207a439381af13ea2a2233bc67b14fe18742f6873515ea299c4ac8a8903de147c0c986b90cee3aca33dc2710bf604c42198ed30d721a0c28f8a88825727cc5468ecd197e27cc5058a8d14ee04ac167429b88663d347bf412b93aa0ac413882e50bf604ac35c867b053504ae5448ed3032604ac0f481ef02c625641468726997f27cc51b4cab895e230a0aec4af0a29056e0ad801302b929de18b8311180e287c0c1817b0a2e32ec0b28301140127ce31788f093af1b1c26d84e114ed27263178637147126ee03e816491f306bc3f38bbb072a32f2332cb5d0cca1452183c2df13920b7c18389f285bf23e416f89bb13ad0b6e0f782da835306a40ff4ca584d2396a16dc39b086a04c416d84ca994712642f9884381ce210a094c187092604a264ac4371eb12cd62328b35087a10ec0de81b7005119e62ae85530cf10efe1378f32877b325465183bf077a351a651cdd90786352a64dc19f039532566a68deb0782376a642cc851109299624c8a64991b06c41e64c85836221ba62fcc5f1329320e7cc8e9e925b177c2f1892c98bf06c44ac4c3182f6058a607c0c30109302e2c98b48904f0cf44134bff85423f5a4e7c9cf1ebd2fe62c986f08dfb284c475444f886603ac37e844e97e7006c7174bed81d60acc4354be98b2601f41114a1181c63992213ca71084e2a1a4e8c9d114e1279e50889e697c3163c1f04bc181a604425c2cd0902212cd659a829496ef03e459a8812968303e45a0881296b7162c5a449ed894a03a44f64b57870236d25a8c747062d2d1e2478e449683178c2304b3f81f2119259ac5e308c92c8604181609623190c7594b0b81f22c0623285e305212bf630184ea95eb16345a44aeb886a3312572c09d01052b8e2ce828290ef21dc4474ad19dba2f22564cedd011501b6036841895030df45404a6390ce2164270885094a3027c17c40058776001232bca4514c6138452845ef8be617ba036c65700d92ace317892e9563383c2324a8186362a02239cb0108e52a0602683f51e2929f6317883e888f111c2228028919718dc4654105994204142854805885616da067c0cf100a206a53acac915e929b626d84d914f529ae733861294bf3d2444c4a2f87d634f2268c4ef09a1286e0bf83110d25284623484ab09262a0a4f6c33d1ce63aca4f3c4ab14f212a456549cd82fa100c73789b1804a3ce24d3c3dd19060f624d2c51d178124b61b4856e829705f40a548f993762832066c0150199236672382f89097212c2508836901b339442580e713511b8602385450dc1033e0678805900a2094172880c918710dc22f48b58aaa13fa435cbf31cb91ffe3ff80e901ce269a402c2e105be2042084c0b3021102b619d80ac8f971f2c46a47d3927e18c449646fd8dfa0a123e5c2bb112117be2fa85ef13cd1ec67c08a5e8ebb2b7c57844f98bee13e2377c0230ddd0fb61f68c0e8ba7172c2e9472f9d7a3cba0c8c58b03211c9e1328fda8dc71844371414f8b1a053a0f6c43703d905e60bc8e948e2f03143e546998b1a1a6227bc43f09ed09ee13d8faa8ddf005c4d846e38bde2b422acc55915651b6e13c8eee8da3162c5f046c986423622363ca751502137453e46c389c632341ee46bf808639821e8c04106460f441a946ad82ee18ac7e240c7818e27b41c3838306fe3412063c0c70d5a0e341c48d0a8d5b37f41c78d00818f031c6ff469f9816378a34ec4b50a25174e2e985e10bb2094a346c0f701e232421c8cf3707211a1e2588401034d1a062c6876887ff163413283ff029d06b60ed81ac8cd70b1c1884669896a11822e1c5c30e5e1182332ca1b062119362c987688c97038c79e463b8946360a314c577069d031e0638e068ad7187421c8ee30df5159e1a7835500820f722b2c1b11425153e2998b9d049513e629185970a9d050e27c81428ac714ac1004559895a12642528a6a8a133c7478d8a6d092e2ac2273c45d06f5135602c8eae8907011465f441b81a61d12125c26f0509))) (q (q (ReplayFast.packedGroup 6 0x16dc2a9855b02b6301409545b389e6145a2d1c42b094e211225ec72b0b6d0a5e0ea8297062501961648065097a12fc2468417182512f60ea8065038615140dd828d182e2ac2032c1d505920c4c03284bf091a105c57a829783b23a62032c189059215e430481d50512305c16185ed00ca2a947aa867315c20ab45984065831210dc0ea828d08c9014e0298c0d07020194000829702aa356a0adcd4502b600a220acc031b020e046c243ad980232da187c61b0caa35fa14bcd630702359213bc955094625a20f3c0a71d3d0796012835483ab064414a82771d320c4a0c8cfb5062506260c881e5061e15dc0c8818903ca0c3c16482970aea07541a78355062e0c4476c8027064630b42fd81e683ab0b243b380f9104207541488f550bba319a187c189097603e40b4812700820c9c1a98321061d0c9e07c81630ece2eb41a081d5144238640e4898a861f03e40b181270bda2a941878f550ebe3a8c7fa430f824e03e40b4804106a60c9c7e686731afa204c2ee85d703461da20f2c1910312079416484eb0aee17442eb8ed9052203e41a741e58322062409381e501f22d045a2846083cb062409381910ab20d3c20b8b5a8323062418781e503220b242ba8b0b1456023c28b84b88323138c0c484bb097a1d9c07c8b770d92064459a8169150e2b941b941e5861e17b40c483ad059215d458584b9062e0c4413085fb03ca16cc28b81831d550eb60c484bb024e1d9c07c8b7708ca2cd42ea85db0bbe2a1c5a482eb03450c3e0c485a3161619942848417169216c41878729075a15d45138d4a875b1ca42d18189161619942848417169216c41878af5182610541d68e6515090eb639485a303122c2c3328509082e2d242d8830f082a2bd460980f5075a2a165338a848e53168c0c48b0b0cca142420b85ed0e26031c5d145a3882a062416182c9051a049c2338559082e2bd44eb44158bda062417f8b771f9610542ac8127082e2d2438985b10b46162c0958247818e15e42a4856119c606ac6de8d071c0a37345f78239017238e20cdc577024d06260c48c17048e1ca41468ae30336121c2308467168b176c21d804716032eb41a94ae3837615140e18ab08337062439482c90586091c2bc819b16020ab41328af5082e12f45988f7917fe2b8a598cef901163af473f8e8296030624161872913af0764089419b848e0624394828d05920b0c2f6846508ce176c5a485db0e26275c0cd8d7c93af168c25e85df0bb617542bc81a3125a101c28b472983120b0c1238bbb02251b1e2c485270a15185631789348883311462443ad85d61b1a0d1c5a30345067e1d680aa83130c5c68d8b45048e067c6038fcd0956062422e84410a8a3d52220c58b055634920c4c2471f9a03cc1398189182615c42e886150881062660382470e52117c2ea85fb03111ca6123819f096a301c7f186c793ae15e230ace7716620c3a255cf31062d067e6ab819f097a12ac20b8747062d067e6038247033e13ac2bb85d50ba2175c5338ed9052203ec1a9845e833f15d4603857714ce0ddc60385771b22091c69b86150ad617b439484fb0d8e10740cf857716011ca62bb8d370c2a17b46028d93033f00640cf84590e51364e2bb8d371603072407d8b009b2316d46c449e78c6223c2255c4ab13cd34de023845d0e5134c62568d3695973e8469844ab89562b2a624cde5189233ca6c4c2c9062d1d1e2f687469afb3e2c08d831299bf337c6e183851b81091e1238fcb1ad73f6414a8d5f84ee044a6aec04506a9355e18b8d1b851e16c468d4a859a5a0dca307c5ed0e25091e542824717fe0c4a123ca850592305c6ab8fcd04ca0c3412380170225091e089811501be00940ec80a70ae214f430782469aaf0a3454245b3884a16cc311861d18fe30b26a6c9290c6224e2671cd4d19c5353e478862f11dd35366e3838b1b91352e69683789a7b3d4c1aa4d2b804a006c07f4a85968a29b61398d2a93af09cc30585fb055d1b1e4eb86c714da2a1269dc72f061d0a5e0228047052d34de24b89169a6b0ff428a4d33880e1f3260bc2c30e95301620683b506fa0ee234fc69f180a305c67841d588ba0d040ea4acb8952125c565498b85861d2c4c54c45988a33c41c18cec988b0e1c62245fb85e617ea698c503052134a66948ddc9a5f03a45e3c33b1ce62f1a2a6c5f90a993016602837d19d534b60548f449a570a3c14880431c5134a667983811bc9349e6a78cd498f7187409d4989902a26243c64bc38e3a1cc45e18c7b1ed534962128f7c99232b746488d388edb018402e82228e7b1cf4312876d015514c628f85311dfa166a691c4951da934862c88b4883ab07541484d1f894a3d82225c44b1785347614085bd0c25346e2ee8b489a2b0ebc3404d1181ce0a1a590c62f147d293608a8a4d1fb2026459041418226050408a4d0d8656117a0eac5e303a932962c58ca4840b099410240d988b603625c9c2b31725342e2128f4e8ddf00943774d0988763d5a5ccc16d1d222e62343c6050d0d270e13989c2945f08bc517456b8bd615aa61dc0bd18752d167ec8e690225283e19d8339141d29460508a50913b18745a2843f1eb109d62f6889d1eb1075613a850303aa3e82682c183143d288e10b8a2294e3044c7ec843d08c127ae1d7876892b338c44ac48458b1a29c43934139908a04e224ec9eb093a) (ReplayFast.packedGroup 6 0x29ca0aac80900ce267a070c0e102a9151e2b885468be317c453547299a6a146a2a3c7290a8e07f43aac5b314f11bee1b08d52892b18bc24a45478a8e07f47b2449595aa125454545478c5e151c0fe85b30dc6184c3a786a50c6e280c4c78fc91049151e2a381fd104216cc30881ed14b119de24c86768d8f18bc7a54699886a3c3a2a3c1fd0b6618444fb85b303fa347c308898d1482209c6a041ff815239aa0fec611024e07f413281fe8663042c1a68345131107fe19881fd0b66208460781ff090e17a42c488231056255c3f0882886631bec0ffc611024e07fa12cc9d517a107fe2b881fd04ca16cc0ff862f04b20cc42f889d08663184431786351cbe2f2c4218a2883ff07fc0fe8589181e17a431185d906d60d6c009c0130a1507fe0ff830b8bd2162441741ff8b120cd42d985e906b218bc74285b306163e942f8875483fb15c419841ad8a2e146c2578ee8835309e40d641978c16151c0ff81fd032e06a405481f508fe24b2198c72906621644112869900321b1c040871712e1208e21b895103d620ea198c5b31046162452d833083db2e3c0f6883b821603f2417c50b0bb2188a411c1f118250c2e1858abf104626d2415c4ad093220aa414c4ad14c9209e076882396ca356430948218c1216cc2c485e90c220b3c63547e180ce0dac311476598e6216a05ac2bf130101b605a806c8ebb06cc1838361027108e611c8c928e8f18342f2873d8542022a394c611024d1bee31786ce8dab3b142db46cf895a12945394655813e0442250c4a118e5186e4f684a50b72273a304c62f05730ae445945fb8c62249a2d9c00d0d79168e319893e831b06340ff420582c605a401f82048b3328541cd8a248b0717b437d45538fe623ec033887c8a070cdc1b08d5089ef00fc51144ab8b1a1cf2241c1310b0511de28f8523126111c62198f68888f3f5c7fa4427811a0a3c0db8aca883f068c21343e180ce28521e1c0d30051030e1a2850280ff01fc061836285cf00841aa8fc2833f067c173818f10b90d8e5f3880485cf067c41142e198ba30ac1c58b5684c3102c28242499b6236e41c58cd4848f20a4413882e848b03ec7e84189848e09140c442479bea33dc1c38df6848b0e341bf8cf884872ea422384ce840b05a4041809905ed07e65168a348367287412282e5137e27e20d1c1a303662af20e9ccc913960b8417189bc8387206c50b8067129d06ce19b833b1545068e19c833b1521067e0c3818514ad062667f83811bf1056e7ce8ae682872a7c3178248810f050c0cf84f680cb2b7c121875d09b22b5a006c1890bda019400681c31f96074c0438b5d062e0c4417982f102b6187c1d980c3144602ac20f85b2810f06240e1800d00ca3f4c0e98fcb010e068c5a18d8916ea00bc02c82650b5608142da857714ce34f418483a5185a103411c804b08f61a24044835b180a0b9a0adc5ed16ba056c18b41a3897e06ca0aacab7066e2a72070c33906762a3a006c065180e0384032800d02aa0622070c065180e019400685dd051e12ac0d18d3a801b019418b81c3001a01940c485ed01c229b20e1c065062e099403281a38622286c50f40e1895e0382006c00d00ca021c0c48c0702ab177414784ab1a7617741478ea7005e12ac1ad81a30a8a0dac4d581550c3e0ed401c85b50b5610341f0830907861d9441f883b0b3208d436741a383460bcc13085dd051e12ac30e85d10c3e176c53383631fc630b482183b7132234dc1f041a38bba0a3c2e882af03f223e2006c065010e1774148828f0086062418b8f83185a00340d38247136203fa006c065010e177414783171e620a440c48b7d0c3a174430f85db001a070c0ea84bf08ba0f8421081a31a750036045825b0e5e3e0c00644059206136c480436384e625ca193caf70fa50a5e2da83e0848f34b47ad41a384ca286c72740878e8e0c5c032c18905860b2460b8065010e068c14b824685fb05b47488134852f049c21287c705fa32ec095847509ea13cc6028e4f05061cac7bc42478346021c03282c9031206cc25f80f90bb6119440e82c9024e0c9a0d9c7e1091a105a0d1c08700ca305c16482c30312068c58b81a30c3a070c0458e7f024e04ac1a781b3048e145c23a8c04848f16a43f841b38a2a1cac3f841a38c3a070c0458d2d1cfe10b4186861f1ece16da043cb5b010d056e39f81bd0a2d038639f851a810f1d1c03280870592049a043c065010e0d3c07c8c1705862bd40b482fd11e5021e1618065010e0b240c4815b097e0c4c2f6860f0a2e11c423b86d509da060c23a8623182e1d7c17e8bbf0af2068c56380e106c634020adc437167d021e18982c90c1e15e40c480650fc2146c24682c305fe17b4043855b1dae04ac1238289051a07645438163113a2b1a043c2c90586031c095406585920b0c0c48065061a021c2ed85d10c3a022c0e181d502b60a5c0b783cb068e06ca14bc5d90c3e142c1468f311a16318a0adc08b0c3a3904099835b0ee2000c0958297050605bc19183cb07a2101420e851709061034184862b181a056a14bc5b5180907567208745004a26420e1cdad004a0eda0dec4f509e6393a0adc50d10bd021e3a3806580ca0c4c7b387f080cb2d6c0ea8065038606fc0438cbf0a862d22032c1d5051a06240328b8f069e0c4c1448c1705920b0c2f68579052e06dc0de858d0b46)) (q (ReplayFast.packedGroup 6 0x14bc2ba827f01eb09cc07a8e65026e06dc3a8427f8562112c5d386070aea16b423884eb090e113c29b855106ca166c19d851d0bf2113413f86f311161bfc7c8444f8c0e13ac6038ba708e2121c29781c7089e2e9418b85b10de21d541cf444f990a239444288b704de113a2d6c2b10c0e13ac25a8487174e240444488e111fe241c21a851d117209bc32e84e1121514de46882bb11191156361888888970ac422585ad0da21d440d78e6501c6239c481833b0946115437c86430a6e24aa368c2b10b5a3994071844b0c0e13ac24386d10c6223c45e3893c8da318c4485436586ca235a361c2bb11991ace7618c088897112c15885ad04e63994213802704e6181c0d38575026d18fe31f888a8cf301d406445ad889619e42d6463f8576233a2fcc5f70bf2244a2cdcd9d11b9154646482bb11090d9615d889281eb09cc07a836505260764175cb971cea029408840f584e61d4473280f501de0bac5cb444b8b36112c35982b10c0e13ac24385750a5e337447389290a3a284c38d87230c7e196c2a8890306761b0a2a8c575125209cc30381a7121e17f41b0855103a22e5c07981d905251b0e50884548d67112c2d6ccdd111e0aec469459b856206bc3a8844b0a5e166a1b2c365026f04dc35985ac826f0abc09b8bc08b37166c31c887688970034158852f1cc60c5c2d885b50bce0d6422581a7038e1b441cf8ed90d85112e0e384b909f61da41ad840d073e112c20e46d18a5e1b42202c40512151d5644a81b110f51c961cf86228da321dc3188a5e8d8714bc1a781ab1b36048c66c46bf8c62226220acef10d910eb620a83ac8d632e1429681108d5b18c43f746939de2342232fc4b51cc50c4617983108b8b12bc33281ec84e3177c2f182708a6b0cec4cc427f88661714639827f0df2190c29a465589462ff2277c39b0eb209bc4c6439186720e444d244d189de39ec26845f58f6e29121efc4e30d860f7a214c58b085202ac36889a68bdf04c450545bd8eaa003474244c789c2131a2d6c0d3172d166e2978cc68433164c10c8608810f021c7d44557803a1952019ca510aae00ca173c01505cd129635e84a1801a0efa24ec33d0d7d12662c58e48877f0efc57b44958ba2395a225c50d10ed10be24c8c78877f02d430882cf14ed0cf60138db285b33ed4644816284b32efc12c82f68573071c14040b58c5e0ae435e800d0c5e2a3405a844b0bd60b643178611067a164c3118359093a0efc13685f513ea06bc2f585930c46147c13284951ef21c9c35485ad0b2a07a421783351c590efe2f585930c461dc41ac89c710220efc4f4449d8ee218444048985135e0efe09882cf17350cf619e82d90c5e12844a283bf138d112e25282d90c22166c5ea862f093a112c5e5459b9756129661484a505b218bc3fa862f0896197a252c62f135202d431782d91742129424a87531719129625284250b1616f430989af0e9e0eac2ca8bc2889709b42fa851f1faa209c35486a30c86112c2cd44a184da3ccc43f42d98c5e02d4250859309e221942f58a330c460d6416c813115dd13c644a862f158220a4432449d9022127441389e289432be427880b5112a18bc3e38487095e17bc25086130e9e04844a78ca312d9197e41489e28b7b26a4309874f0dea203472e44f18c5e225442389ef0bea2e4432f875714de184a250c7fd1012206c2f781b114d512562c98265084a12521d5c42509e22e042c58ca50b6e269c1d58e4e816b14bc05a42b58676128205ac6bd001a02d415a85bd016a18240d7869304da18bc4fa8aaa8d2718bc4ed45bd816a18bc4cf40b58c6e264c05a8609035e1a4c5ca80b58c5e02d42de41cd8086073407e45bd8c5e18242de81c704ca0ab42c687690bb62cc43588464898b138426246098c6e1822349c62f14060f3419c89c88c13182434942b5910e0ad445046098c120a047e58e848cf30ac460346098c120a02043c021010d06a629581a88ce3182c33c461b84761ab2255c2651089038631a80e089330e0463242e98c5e2032140caf7050212ac13e8498850318bc14082e9118e1fd42c68769055a26ac098892485d319c431784ab11fa1fd4485893d01da3adc1748a7b0e4916f63fa861b121512ae006833c8933151c14086110b1a09946038ff5059e0bc417984ab0af2167421185b6892b3b5c2ca8b2a867b18bc44c428190463f2c338862f067a1f847a4849512ce04843a7863515422084392865f05020a1c2de80e30c262e3c24c8a9690432cf455544958c5e2a3431786710fc23d244118fcb067a125441081210e9e20ac392865f05020a1c2de80e30c26121c62f8466905714e429983350b7232ac33b861290433d2441087250cbe3dd44a7449590463f2c338862f067a1f847a4882b02421d3c24a87250cbe0a0414385bd01c6184c5c78676892b2cf429c8533066a16e465584950c2520ae7a487fd10421c9432f8d109043208429c47e18c5e208c7e5889886a32cf444a433d91323d2419e8a9306a21c9432f80eb050d0d465348538867b22647a4833d02421d3c3f087250cbe0a042de86cf0c250cf64b5833d06a214e2414c4a5104d1f863f0853886a31c8c32d84a5067a0d444e746718a8e18520d6cbb10d9619c404289c10359208e00685470c5e21fc49a88b3113217d4090874f0c2612b447848218672256a3f0c33d0672) (ReplayFast.packedGroup 6 0x17ac03c80270a52021c04c8bc11f7e0dbc1998a9b075e090c2d3815f0e260322043c0210b3a167c07b85eb075e04f47818529004e0dbc0438a9b066504f605586230b4a07cc0be851680f311645ae80f70bd61a3469c8f8f179101c600982811986071c24e833d07fe2f24038820e80a3162c155849900f218442a4852f00a230842108425077605442d485b50612097409e83950a823a745ed8edf09ca3c0c1da836b06320fd4234803906ce0db209ec08b15921b7c03e83d503e2119407c81c680a301e440e852f094a004c09e8bad0352022c02881c9075e07c414f8c2c8353004c0d482a3075d06a6720852f0ade363c2ce85ab17b62edc1a08a6716ee0e7c6028c84827b17ac01386db03b604f45ed8e41032f16742b7413d9c32004c0458051039e06a41d781c7051a058a03cc58b0bd614bc2ed85e300f23bac13884a51c1e076c0cb832f0279065e2c58eeb04e2383c2ed85eb00a2065c12381a884e3017403183dc80f310ec21b85e30bb6162c2f584250c9e10845ed807904e21f4470742718bd612942d481f484a733bc67a84c31981056e0ad8959159d091e5a481c6848b0bd4045423d819a2a94339823c836718cc464415b92b2056a0c4c48f0926240a08ac78f1135033e31c88dc80df00341688575001a01bc17a808b072a04cc3ae84e480df01bc00e811280df003416881b31ad60a340678ed900de1a047aa81d913820812037c00d05a218646b5800d05a23b640d9834f051217b4122800d05a201bc71340cf801a0b4430c8d6b0512003416881b30bda033c76c8aa50ce6185c57040cf9ad60a342338d6b051a0a2400682d10bda045428482470312023c0674247860e0bd46d58cff023235ea08acd6b051a00340d985ed0e6a094c18382f50f16045404c8e83048e2ce442042479bee2d341234253819e28ac0478518848b1c4c0c4406f80de1bc2118c8c903cb18cc47841d3802e07920d9c00d0aee0b4204dc09b0e81033e17a80ce8313031c30b8252819f0624067813903a606cc1b080e90946361a0d6cc4f1a5104de20a837681df0fdc1fa8de681871754138405f809608c2009c013013e028402f8063011603bc17c405f8186017c15885e90dba1d42077c00d0187004c0618773057e1e12061c57700bf017c3c08013826e0ac400980ef1cca06b400687510aee06ec08581271386030c12284af04971f8c1ad41ad80260ac409b80ef0ea2399402181bb035a0af209bc0ef0026017c158800d05822e9c52a40ef81de15c402f82bb01de15d416040ef802609cc15881370ea2399407782eb0c0e0aec09382e8824724dc49d8523024504de158801306220eac22684511d1a003409b824b0b12151431786370852112a125c3110026113415883ab0752092c22881371d1a34ac25d8377089d04de0098311089a092c15881bb04e604dc2e88b7888a30ac40098311049611340dd845088a7003452c44518b1e09cc24a8136889f23bc49b89170aa634c437d444d80260ac43a8444b9486297452388251472254c2818a3e8853023c1bc8b190da90eae0df875087530c4400982b10751092e12580128753181c1398e65026e06ec3a8431180260aec174c05f056203d4160c2c1126503d6139860701ea399407982eb0ea10aee006801380260ac415d8c0713ed0aee2bb801300be0ac460387ca8463066411884d4835b14940d6425985d21ffa0d6c10b005105e62c885270372142a0a3c61d17f1004e7428013028e15dc4fb40138026096409381468027004c2b881468247245c49f88fb1246131449d401385620aec00985c502f209640918099013a268a091c1010ffe21f40428123000105e665d84f509e6268a091c7f300ce23ea009c25900261ffc08085590976359c0918cb880270aec0a385e9056216241888269075206b431184950bb217741ad836b02f2004a1d4c425068e2f847988ef5128d0c462c48fcf062a0bc418881ad075210ac06443a98156108c25e851686230c541788fcf0b120d8c21442598aee051a0bcc7d705d5051e15d805f0562051c5d38932828f051c02f85751265051e0a3805f0f95051e02f814712660ac479f85e7056205e418b831106b209a412c41798576197c30385e700be0ac4401810106220e6435841478af2162c15885e7028e0c441ac8178828f0aec32f858b084a0ac42258cbb028e0eac77483a9134e2fcc03f43ab875613442d585bb0629112e2c58017004a0d5403f8d0a872726b44038941133a260c44a8f9b09050d963038cb285772bdc3e9805f0aee09fa0bcc1791782058a13fc5fb126903fe127856e80bf03fc02f81b78b7a06da125c27305620a420dbc5a311b503fe00680fe823f28c44318ad315da09bc57540ff8b7a017c44b805f13ee0ac460385bd00be27dc29781c701fe2424075887d03622314125854f0d5616fc32d8453067623ba07fc05f0b7a21f40d882b10bd609fa02fc11f0562017c0db801d002a39945ae80fe836f069c2ab405f823e0054051805d0042017c29782b10ee60aec3bb8e63036e2e9c5ae84b50ec604043bc837306aa014a0dbc11f0efa18c43c4411f856214bc303844b174e13ac25a857501ea06dc243844d08aa15441b2833b18121c8c329865b0c7e10c41b08451023e0e4a226c61d0bce2d4213fc3170b621c920dbc2b10c0e112c27584b5174e)))) (q (q (q (ReplayFast.packedGroup 6 0x47c15f430780fe3c1c2a38c1309ee00e2182c595060717a42c485b7100a108c03f8f0705b7188c2c485770b6e17a4564808b024e060c36f816f0d95047e137811f155a2c0c56b8af110ce0b6c4bd411f8b2e189c08f42bf912a165c4dc42478072304a0b7c2ab15d2339a03fc577024e32ec21285890bd201fc2b883590c4612542ed85d90bba003c123816f057d01fe2c485e90c46003c03f43018072188a179c75b1c3e0bca17ecdd51ba20e1c67442f3865a142a175c2eb09ae1414762805f0f62148c2fa82f3155a2bc451a843509dd0bce29185970e1e131451e42eb8bee17f456b42e98142028c2d042d5868e15e20fbc1f7116501fe212858b0a8a15c47a7803f00fd0b464408869036222aa160ca5f12690afe2c583dd1c86269a157c2d3055d0a5e5b6811d17c506de11c800d036d093e784846482833f640a042398026264c44b82b31161087607480e712f90856009889e82bf059418083d681ab00f406a815f01f908464288361106908262c485e918260d6477c821d0772096c1b08a94812301f40488be883ef18c445441f396022bea0ccc8c3006905d620585ba82cf134c27d412f8982386a096c3fb1c6d04260f986f0818714ec06b40c181a6066205fc4c1076102f600983bf12fd02460b381e9012102663448c2c81131fa4073888880bf003c104403981161b7c73e8b6f006f004c1d7400f8c3a066c1dd820300be3b6c00781b90422151410a84a701621e9c3d683951c82139478683b5135609741b5830907ea00e40978108801f017c76d819b0ee21dfc30e85dd0bb217442ed83bb0b22080c123834313560e7c1d2804b001e08941b58c2d006e0f2c6c78689081a0c240ba8238801f3b6c1d2804b00c218741dd800f00ea0f54109808b04b6103412e83e5018208ac749830919161cac1dc841d063e0c0c0ba881680bf17641a5861d0336164402f822315b607dc0078ed10115017e2c88545052e05b40cd8f310b22026403a820300be02f430e854507b239041ca80bf01863c3412e89ab005e04cc206808909ca0e9416a83e71659030e0968308817f3cc412e86c5081902f630e854507b2390479887710efe030c7508edd074e02f460f8c2517662e6460d8beb0a9602fc54040bd9d4202f40b6c2fd06b5030e1278f42817b18742a283d91c823c343b8877f07763014517840c80bf3cc474e808b135600bc12e835b04b616a40b680bd06123b742bd83f100be0e9204cc5910a8a3f0c0528099014e030c01287491791030e2c885451f86066c06182bf1e620b44160831305e60012168c0a70132029474e874901150b062a28f31014e02640528fc31e2e06043a489ab005e0974099841d081a0d6c18289fc857f15142c88297852e088215ecd611cdd0aee07c8b3485573c14311428996da188a138c14f150e0ffa126c01311320acc45942478bd2142c30f85e4848717fc2fb89f0845300344e441e3892e11aa0efc66700d5066622e810282d70ddc0128112827304e40b58cd3070633520b5c385070e36e209ccdb519a20e3c6db412b8e5601741f7411b898213ea049ca870389001601080270256046c1d281390116096c61682f51cfe34b4253800d005e0e5c0cc833d1ce200141278748800b080c017830902d615142bb868f076a049c0498005095504e61d2861d0bb2174400d8025004e0e54720868b09ca301409f85b50b521cbc184856f0266152c18981388237187430f8edb03c6046c7c581df005e1524099808b04ba296c052824d00b20e547db8edf061216dc2728425009a140430d841c825727cc10e812b0aea227c47588b711da23c42cb82e50d9a08a4099421d8c3a15dc53f8127106a17bc4d542058ae22f9a0eec0130566227a0edc2c500dd073e03c80e48383039c0c3866c835309bc0d4864b169d06a60f786411efd06763a781af170d055666f8675071e0e0c66d413d989a361a07fc5771a9d03de4cb8f751419030e0e081b90051027e0098e24811b05544a140878c622462041c22b18a901e6167800d05a101c643b818f198d01460388051094a14bc30880791f9a2ae404181d90ad60812041c07100f212947e682731fa61d9c02885eb0a5e163459a808d0c46176430e8ef901160d4c7658c3105f21b2407f407980a21294009852f010601e41408047067a0d4a03cc079094a004c30882d31a29020e03c858d00e2316203cc051094a004c29781c705021af2038c07908b617ac252801301f21844297805100e20b4c1d780f708ba1c4c1a9832108822722038c0f101ee03e42f5813d0b3e1674038407981f2014425280130a5e184403c845f0bb6020c1408681038d020e22f843b086e176c07880f701f217ac16980c303b607745618e35012e027c5e6407980a212942978087027a020c01080a1014601e2041c0f701f214bc22c85eb094a004c043861100a204f416983af0db603c40148713010602640ce836f0221067625280130339020e2528013010e03e4308852f00a2116409e82d3075e17ac36d868d0e26020c0ee821d033b1a7c4e440838bd603e430882d3075e1c4c07b856f1ca61d7c04183bd119504f607b80f900260a0466181c7067a072c0ce868d0b1a3b5c0ed856f04c61c6433d8714810f17ac25280f701e2116407c80510a5e18442cf859d00e203e4169859d0b3e116407880f70026) (ReplayFast.packedGroup 6 0x175c071829101d21f720b7c4eb0bae038c14880eb02dd05ee6b68df082e713ac2eb80e30522398c0b9888082eb13ac2ea846082e7038c27585d508c213ac2e88ed90aee398c07589df13a62bf44f08b4313ba27641c889030cca203c27585d701c60a44731821c82df18c4447415f8c5e19da0abc1bf051d053621b841a82970924669838d1b5d048e00982f4823f1d9c15d41058c0a17b414583251db23b9207bc013058e0eba076c4a90946240a072c08901d203ac3ee40c3808a3bc407e80c31dc902f62ea843703b613aa059c61d057902ae05e8a78812717243b8861f1c32024c10b83b302f618747c481cb00be3e5a04cc4a31a5d025e4788f0111e2026445b80ab11c6025c4428d4f0bce0774059851b000210942ba88ed11be23ac23b8597098a06a4472886f0c3a1d7a059c097110a07746a788b70156238c25a8bf511c102ae11880b301560b743358d4e8167227c05588f105ca22da055cba30132353c5d384b303ca232428d82c7015604cc378878b02bd02ae04c8d4f05b22e9a050c61d000a3bb204cc8f10366353c0068885013202844708ba30966238c0ee8bf5116d028604c88f11a9e12d4780409993ce239c6a78e63113e003444287e517261a8c35a86a90c8600042ba88e911d6147404c8c850a65026647880990e4e07a40c988b6813302846a788f1013202ac44f409981fe025c44281af01420ac404c8eac81570b1c0d940a191e202cc05580a08167353c47888e101660d9478040b39a9e23840d3809701fe32b408940ab8fca025c44280ed1a9e06bc0098577050e026647486a90c860262050c0971a9e227c05082dd05be232407287048143025c44287e501da06bc13682850d461abc6a781dd16d6238c5d38f008133353c2ba86fc812f0034118408d8e1610cc24f89a0810b0b1c0d3403b8362147c13781ef1eea26cc7a386a90d4600ec17786490d6a1ed410685810b0a1c840598157078208ec1f881731e4901fe6bb86191b15019e162860704e6004c2f683af06be2c54149405d8ffe02d440140539dee11b200acfe71cfa087a000c5e90b120d642bb800114c2005402e819b00020034029801309e1014e00a805d0336000400688951c6613c2000c067000201fc02e8547035e00542b880531d0a18bc042899f132e26144d789a902621c1a042c827157e17c450c40678b660172000c001090e1452029c05d002a15dc0938be50aee049c03f805d0a8e151402980150ae2019c37c86450c9229f4042862f106e216c1cd83c51a820f242078385001a202c18e4085866e20dc4168abb1061019e0338a7d066e3eb2033c62f10961d9202ec0150ae215dc000807f126e0214093808d10c620f441a884910b2019c19b8e870e661cdc37b865900b902360468085002a15dc2b88937121223bc491893b066e03a41cd8fbd161a3a1a046c07f0aee23ea042c577127d01761e2887918e5014e000805300ba16d428b405d80ba15c4502857700fe16242f485b7100a0bcc3ad801b024e0204180405d800216a428b40538772304a01fc1191ae500562b880010b12057428b808f002a0ee43b44015810a00040ae80151fb200040ae824e802b02142c4808d002a000428b8ec9007e091a00ac0010a2e3b242c48097002a017401c8768802b025c0d78013010a000428a84870ae2145c0ae808f0aee01fc04c8465156210f40dd81b91402049c0a680a10dc6184c3a786a50e620054029886106c2213c41c884d1576214a050c9370422014c47740998002145c764857700fe16242f4812704ae0c0204bc0850b12023628585d90ed1021600085170ae20574047857700fe15142a38209126d019e4318859073620f200ac62f01ed00060c0800104c200547d78ed70a0a02a42b8858900c20c1c2bb893700fe3c1c17582f901163482030c2611f5e16da00ac577002a15c404c807f0002048a00ac07f1e0e184409380011dd2021412385468003005403f8f070b1215dc27980610ae2025c0de8363024e003404280670a8e0c0c0d787d70b760c54158862f0a8a14f42d48cab020a146c243880d00020c3c04681c3154e29aa033c01500c201fc2bb8571126e025c0de81270b120d8c042809909ae052c05082b1002624fc18a824305ba05d431680670ec2148c39885810afe05bc2cc40a1814216a435040a180fe135c04c8577002a018404b81bd024e00342c4839302963c1c2b8893706c6021427a84f3015616dc28880670a46028408f816f83de25943fd896f02621322033caa915da28c4431897700ce04c469f40a18a46160439987390d4e19fc33080a1023f20642cc894d07c23552050c93f1eea3dfc39084f9035e038c16e81d112a206341284097802a01842b88099012e081c1848c12812f162403f8f070ae239b403f8f0709e616242f4842b0b5216d416d406189e613d42c4862500c215c41b140618aee13cc27a8625024e01fc2c485e902dd005603f8f070b1217a4030805d002a0c04111401580fe15dc00a80990b1209ac2b882e90612028200ac127012e01842558015003e00340e281fd0f0902862f487130b6d026608f80a3012e165403f8f070b1217a416d85710142008400f84d70b1217a40f080990c45047e18283070b1217a4311859500fe3c1c26b858901161cec0c1857711b215c47278937024e07e40068ed709e6)) (q (ReplayFast.packedGroup 6 0x10e3a88e650086004c30383af0bbe319c2c1409f8026184c68e85b9173d02262f584bf091a30f2041c2f1041d01f604182b30d7e020c15981b700fa15d4449407d8562020c15981b7111e2e9c445807d011212d44448431012e121c300801306c211bc38086f5175e05043ee4083802608e404185751159020e041823901ba027c1588ba701fe004c10a824d114a228c5d786f90c8e1534457409f856212d4044809e81ff08e400982b101ba2e9c0a087de81bb004c4548631049903562c58f768107004c440407d80263e1a027c04f012d01ee03d82490712052a03dc129199d01de7dd8224808305ec02084371dc201dc32685eb00ee05cc21b8add01fe19ec03e8453086e17ac03b80ff0c1a326c020407780ee020c0098041086e03fc1d7807b05ae0a7c141846480f7004c020843700ee03fc03d8025075e009c2ec861f0c1a15bc2d580b10da6088423283d101f901ee03d80838bb2183400983af0546065a03dc0131e72042c07e4077886e01dc23d845e80ef11ec21b860d0026042c08f404181aa01f40098299008201dc20883ae80ef187c10182ff04ca087c76d83a5073e0974041822b1e823b1a020c58d01aa01f4020821f04ca2e3c52c40418eda05ec0b9878d086e17ac2af86db02163254020821304bd01060bd817301aa0a545c7807d00260894020807700f6270430484a70ac60374189809b027505ee07f807d0af103562c680d48277067c17040d58eda03fc03e81730c1a004c21b85eb0216035422e8045023e0c9464882d506a5047e30e80fd0646264207ec3af1d32022a06ac0fd023e01f409d8195021603f421b845f08f611e409d8e990546047c101822501aa1da43bf83b9083a0e94786808b026609741ad816d07e608dc76f82548277004c4f540fd81fa006401e825e81fb32ac085876d01fe01f40b980fd001a15e41258c9481ff04ec00983af0e7a003c30e83b706523be463f8c0501fd01f60b984370bd63bec03e834702f6176430e81a71df21d1a0bdc07d0b223bec0b9878d0a7e1db4198407d96e612c421b81eb1df605ec41d8c67034e062403e89fa83131834200417b8962289a0bac36f0af105ce2ee8680828f02e41158e3b010504a6124838f0295037653f899514162a0c0e08834812b398c04a80dd08d229c206ec0dd011202541648e63028e04a43ef87dd0fde1fa450387f48253051c04a808903120b2406e80e50202398c0b9812916e222a2094c12916ce240a0b9cb71111d051e731809508d20a9a06ec09501ba044e24b809681bb398c04a846901ba044c22380171499037620b8ed8812b022405080dd11fe05cc0ba89150592222c0758e63114a0ac445d8bed1efe243435181470d6a21cc04a891882eb128c471417381120b24050888b01ba23fc73188a5056223d413688e302df03ac19b84a316c1037606e80a102f5021e043890e81bb022405085771222398c4528575122617fc15882c911161fac0738b910d52190c351826d0a622452050c0dd014215dc04482c902de398c0b9895101ca0ac42ba8175120e228c4828b910d52190c0c8856510e106462c9819082eb0224164816f02e6254407285e7012e128c2c58b8b0c4505ce080843708be0d2471f416f8aee05bc04482c90562398c34380e50aea228c48281ab120e05cc5c8416f81120b2422480eb020215dc04b834f035618ea074c3370ca9037604482c90bce037444380e9111e04f42bb8687012e105c444834f0e263dca09ec4a9012d03a6074813c81bb037409ec08905921814731813d02de15d40ba413d8112025c16481a90326254444480e5094632e409e83210aea15dc5918a050acd064e0d4860501120b2473181b301ca06b40c941b383520e6459186f0832710dc0c98744835b15d470f41a98112025c1648463111203942518d83067615dc448418b869e0d54020818a8327110c230419187321bc20c6c545162905d67788c8282df053408040dd8aea05d2050c57502ea15d42f385770c0a0224731878b0142340c087844301ba1bbc296816f0bc902861868269014204220bdce63028105d673185e70b163b641ac8e17000a105c0b788e306ee0ee41c1837f081a0ed42da842107960f545688a7482df022473185d103aa0b6404540e981122d7428a81bd032203a20aaccad067d03a6731878b02c502265a18155001a222c074808915fa2d0c731809706c2125c0b58fd91b0d05560aa84eb0baa2bf45a18e63012e05d40b782b303ee2d0c57e808902aa025c27585d502ea05bc159857704fa1744731866508be319c08081c705a235a20bac4a3092e117c47f416f835a023c58e41558aee05544748b4315fa3db473180e909d61744633891104fa0d840b781c705a2125c6e0415589d617446338b4315fa3db473181750a5e09f427585d10bce071c16880970e2605520bac2b304da03a428e833501122fea0b9cb9d181105be15984971bc903a657e8d4d1686398c07485b51ada1462074cfd7062902265a180e9011205cc47f408981d213ac2eb80e3052205bc0a8808902e7038c0ba416f82de05cc07484eb01c617543f486690d5905ce074817309d6175c07182910baa2d0c731866508c2240c26e817b056622220bdc49302f505be07484eb01c61754230890a81d303ac07484eb0bae038c148889881d305bc075866509d6) (ReplayFast.packedGroup 6 0xb3c2f485ed00d2071c2f380cc81ab035403486830bda179c16689f70bd2071c5e98cc705a20bec16082e3185d03562e385cf0bce17b406a8241047e0aba06ac01300d231bc2f485ed038e179c1698b1f1a262ed46638125031e30f443b84790a2d03365e980b1807600d2055cc39070a30d2054c0130bd217b415182a908f22f4c6218c2f187e18ac160409f8bd2179c2bc409d9baa0bf4674838f071a374c70f8dce8137176c0ea8244810311e45c2407381560ae2033cc15198608643b6405f95f6062a028c0cf125d00661338af2801f16442f48b5318f6019c00c805f001e020c155400f8b22099400782050b6d00662c88265001e16dc0cd85e9013a014467380b10032020403b400f83360994000859100e605e4007809b013e02741008ce6801f17a40078712813f09940008591085a3fd40628eba80e7066c2a28717029d019e2bb805380f2301a028c00f0c4500ee31782c0803f18dc31788dd0c5e00ec57b8051180e01045a9800100260b0c029828102aa007c215842301063fd200fc00100260a04020833d06ae06bc2c68ed71fea0bc475c801f04c604ac28b401f9dae09942c6804100022034673809d0b76156c1d6801f11d1014e212826516a63fd433c806280a32bdc000803b002618bc02884af003a0ae416081c717021094029851709da13cc27a81bd17a2394406a80730255014e2c5839f02022034144405195ee00043e3800d00260ae201dc15f002618bc30985f3123100be017803a808f00bc30d4043805e30ea005c02f001500460178010806700bc3314029805e19ba010c02f1d1d007e305801d0026007c3a7862f132e027c0af86cf00a207b200fc71d0d4a0d4459e8f751411007600f82c50039007e00e85770aea010a00ec007001a28dc1148007808e007400f82c5000e00a40108517006632ac544403388f212ea003c5ed000e188c01980290a86001c2f687130b1a07647dc80208067007c16280328043007401080c7008f001c3074033801a1042003c01d00420ee41da800706fe105a003c61d0bb600a400f82c5003a00840068c05076a144420e835b000e12ec232828d01f202a42128608800f0ee420e83f3009a004c086810b1cde03f415082a3026a3a74029813306d60eec0038ce08053007c1628452803f007400980210d3e0ebc307401d803a15c4033401d80ce182c0108273001a17b4009801d003e0ebc4a5804501a60d7c22d85e50066324200fc02100ce007416282730c1617b415082a300520c9400f800d0b163b94208401f8042019c30582a1054600a45a4401d8c16007415082a3003e00a62ec81970505007e30582730bda0c9406f401d808e182c13985ed00260ebc192818d0ce200740fa801f005102a632b818514c5019e010800d019a019c2bb8001024e16cc0cf80a881bf011c0f940cd819a019e2bc82c500ce069c07a40cd84e6315a054c35b0bda2da4389813880c732ec39580d4803f011c006801f00c6294406681c90116302a010c0210642327c139800d0bda02a408f810b01be1f3427185e503fe022a054c021015215547b640a988f60084096810b021a22d42ec8321193e09cc00685ed014602a40ff83711c6a2b840f08045144e104436c412d80420c8464f82730bda006400f8023025a1764295881503420ddc50283750eb61cb43398813013a01042c589a6825b008c08fc321193e09cc2f68013025a11fc23d811f0bc904b60a587cc804304b401285ed065a006c1398021004e0ca409d808b08e60cac64883790297029c088413b825a0cb4195801b004a00840138273001a17b400982a1075e11cc64881ff06f104b609682a1193e17b409d84e306e60ddc04580a70aaa2e1209dc47b027604b4162800d02960dc42bc8127000201ec2d9819e82970dd45e482730bda11fc2af413b825a0fec30782a1179104b609d871900260ebc2f6827308fe04b209dcc9f04e617b400983af0276052c6458273001a15e41ba81570b121b520a5c575144e11ec1bb413b8abe15542b0827b02a605fc23f811082530ce429a40ff8002296206ec631124902ce31989248123061c0c28a48811b215431c881e80b7128c78f4059896a025202bc1a709620254165405581c60242017c02f0c5e1e1a029cc7f1caa1114267402f805e1e1c3198774805f014c006805b00b2015430e877f005e096c70a80b280ab1a4437840538fb200343cd80530faa1fdc39c86610d2a1eaa029c00101ba04a407f800d00aa023409d869100b6015c029849110ae1f0404a84b10f75014e38886610d2a025402987a309621e82029c09500b611a402984b90f3e03dc3b4413b812a015c3c984b10f2a1e4421a84d91f3e1c2c33e81e30aea1e0a046c05700b6016436b870d0c92023444a87f70f3a1e642c38572811b016c02b808d0dad015604a879700fa01543de84b10f7203ac3d289210d29015603e879700ae016409d87b90f5e1e9434a89b30d721aec0d786a70c8a19247bf80e300aa251c3e487f70f89015602d80550f66104c1e38691066a316209dcbf50f4904a606e87cf0f8604a43df843500ae016c00684cb111e1c443308695117d04a604a8487001a12c4447890301d620ca06ec0dd001a179c348835881ff18c43ed40dd8fb618c43e7401d803a009421381d8808703d45138013075e010c13985ed08f9))) (q (q (ReplayFast.packedGroup 6 0xb602e804d006a0b1c04a8013010a15d43f684fb124a00b40738047012e35e422e81371bbe33d41c08de680bb013401680dd111d013601a8095096612d4009802d121a22344808bf51179010e19d8096806b00c4491802d111a025401984b3096a025c243802d006a27944268aaf04da01f42bb8ce506762b1201ac03516ce229a01ac095006612d44804033924a18c448d402d801a1c3c0068035124a00cc016800d012e02cc40f88cd0132293a016c02d001a007446882b7114d00b6005800d003a025c01a8575009a18640378617017a026c02e8043012200b4231807b0516329c0a6402d8c3200b4230405d803a01bc655802d171d01362ba800d003a025c0d3804d096a0bd408a809c809b003449284fb008602446d380479f1a246a021c00d011900d6018857700023bca019c633149500c63178924805b04140ed4025920603ac44740118712025a005c00b0bd2179c2f68097002200d41c6802d080e00c40c084810ad20dcc2b6806d004e009400d8bf10f52057c08b8bd7112e24cc14c81b1028d00b60198011012e00d41c3838d071e00b42128c74806300c431085b7020e2c9a01ac035002100ce07c801180222ccc00585eb0bce02a4594809700862c941be8033165d010e0088b33001617a42f581d31f7d00460058011008602a42b48c648087004404b838b008e002c02184810016109420385cd09c6059a023c00b006218842db80d1191d010e005801100ba101c2e6870308ea14440b34011812e002c2f485e70bd600441a7805f005a0e2c1c081a318ea1444070402d812e17a42f5834f005a017a008c0970016179c2f5801100be010c1c58381006631d2021c09700be17ac016c00b0bce00cc08f40118016179c2f5801118f200b4019c511097d00b62f585e7097e00c431085b70bd617a4173809700162ef40168c71064627fc6ae8afb01922d645bf80d50e560564066402d80162ef42838c750062188460e80b90bd217ac1dd8049072a0f9471585670dda1bac18c8b4b00860e8462584c1030611e403040118bd217ac0e9809700160e147df83bb001600c42e68c8f184e10941e583d50172321c5b1802d1c3a130465e83ed02a2077a005c5e90b8e179c2f585cd0022002c04b804d0066011c242805f069e0f2c21284cd15ee019202fc42f071a0e1c62d404780661454023405d8bd217ac1a781ab18c9011e00883fb00ba00cc026809700e6002c2f485eb0b9a017c2d480470652133407c8c6500d2056c19d840480d30174008800b006616a4039804d07f6011c2f485e702e9011e2f385eb06ea152424680b90092179c64e804718a60a8403c405f8066002c01885e90bd60c846ae8afb00be0a5c034809e80bb00cc04b800b0022103c01885e90bd6309c1c3806d183a0d3c19086e1179e109402f8068806717ac2f480330bce33ec0084033802201cc026800b006631dc2f485eb084a06aa019c5e70bd612fc28380a9177205c40188c190172012462d85a907e631b411780330c7a2ee40b885e90bce17ac2f684bb08d213a43158c471f6a0a8416c805d16f5013604b800b002217a42f385eb0112326405484bf009a31f2044c097001600442f485eb071a02ac634407380e600442f485eb011210941a781ab186502262f3808881570d3c21280ec809b0e04212834f18d1002e59b80110bce17ac01a8b33097611a423d84bf16520fcc0268031163617a42f385eb084a0d3c5878b2502e20c6c2d48b3b00163c4c065836c806b00c458d85e70bd618842f6811d1612034c7908b07160a0894589820b04ee025a008c0fd002206d45994011806a03f401886210b6e17a42e385e70bd617340248c2300e604ac04b8385071602bc1a781d3020e0eec24280ab18fa307425f8e9907d2141c6258011083104ae0da8c8e819715242bc40af98ca11ec08f40118dd608b4008403581fa00c431085b70bce17ac0658035012e179c2f584bb015d047e62d8c61070a2c9207ec4870a2603e62f385eb091903d61c7809681bf18cc46640d5996a2f7a066c031183a312c5de835d16b102a62f385eb1a8501b60188b1b071a3062034c097095a122a01ac4bb166500c603485e90bda071c01885e701bd00c62da8035006217a42f385eb0c4217b403481c7019a0f7c1a7806d01621ba2036c0a9012e00d42f485e70bd625744b2896112c6348c4af40318152025c01a85e90bce17ac2f685b501ea31d4620838f069e31e41dd84b700d216ac28381c719022f6406a83eb006201b207ac5b5012e17a42f385ed070a01a40e380b117bd02a62f485ed0406071c05440df81622c4a06ac097006a17a42f58621019a2d7c1c2838b16b22d541ef834e819b17a401a85eb0c42033406a84e312ea0f640d58c6081ab025c01a85e70bd631d41c384bb191d033604b80350bce17ac1c2838b071e033425d8c78819b00d42f385eb12ea12ec63240a98b6a02a410180350bd2179c2f585ed0a3612240cc8be28153179c01a8cae813f2f1408c8b88806b00d4039c5ed00f900d604f85cb006a02a401a809f0b9601cc06a80cd021a027c2f485e70bd617b41b8848104ca14540e38e4f091a2f8c5c1876e815311ec039c5ab1c7900d606680d50bd217b4151803519522f4a01ac0cd0546035404f855d0bd2179c2f681af04ca022401a807301521f1a066c5e70bda) (ReplayFast.packedGroup 6 0xcc258802d0c0a2dcc0a68efb03ce13fa019cefb096200b43028b73029a0dc421b80f301f6014c17a82830e9609d2016c02d0aee00cc0168041008a0d1c1a281271762024c02580750ee204d404e8685007202bc0f8404b866200b2022c02d086e010400e804500960c2c3eb8a528097066c0164045805a011421b8ee0808b0d34185403b9bb633c40668de2806703fc016c01d007600b4258805314aa00b477d83350962014c01980e30082004c0228c37009621b2022c02d0962014c4c3803b805a12c43068ba7080200b42588efb021a014c2c58e97084a236437884f3050500b6019803b01e201040228cab095e04340ae851b005a1b940418164808b00cc02080e30d36001c0098e5f002a015201dc041000e00cc0e680451956397c34d81b10102011c01d8142810302b472f8007002606c431883cd012100ce0408b73086e119419a8007171e004c0568e5f0c6206c40198f4700a902b60038013111e323445f408196e62e3c020869a80d31454394877a80cf03a46f5402f996203346b94009801200bc00680e4806f020405e400981c6058c0568009006e019c032851b0012038c1fc816280cf05f40008e6f1ee227340ec8396806f058c0be8b5d1c9e100c02c808b061a00dc69640598b62017a004c0e302c602b40b48517136e002400b805900d23a8c04540598a2e038c0b480ad19760a9400481f100c900be071802f171e1d0c0b1402f801a0164073802e80b301642be402f801a01645ee8059000a3d8c0598001000e01540db802f00cd03a66f784c31b2d03862a0869681bb18cc46740d78032118206ac3fd09f9025e1be809681a30e0c04b40cd8702025a065c385012d03261c38096818f0e2c04b40c3871a025a05ac4a3012d02ae1bf809681430d8404b409d89820eda041c4c105ed00b6276802c810310fc01640758c3a00b2031c5450139002e0c0800a808b011441d405388d20282025c63310fd00ae6d086191b6d0086137826d010100560d88ea50155003e09183ae800b09945a98015000a01bc7fa8ebd00ea018a002cff5001e00141a780b5015a1634006809704ca00842db802b0e4e15e4656855b194209641d6402b84ca16342db8595001e001c0f48e2d00a9008600a8b53084610ac0418052802b00142c684bf091a105c02f4005805600140208013055a0034132858d0d0200545ff83ae800b0ab40028680802b022c7db8a5b0d262f22002c055039e0014016826505fe16341018d2d002a2f6c12e83a504b608ac025839d1e8205b40104007800e24ca019c007006502d6003841e8167001c3b54093800e1e12048c0071469020600389c480cf001c40c4055800e24ea01dc39f00f5007e0a2802c803310e401640078c6a001c55980010c29001e00380130949001e25286bd00320a04003801f0e9e1c740d780470a71001e31b8007003200ec02a8b21005700ac34040558032001c01d863716420ab400680550c5e285a02ac02d016a007c3a78709000e00ec020801900aa267c4cd84c71001015600c80b50c12067400f4007894a001c00f874f0dea025c02a806700590156048803a800f025c00f874f0d4a00640038281035e3f1c0948f75141d006600c80810075006600c84a5003e1d3c38486b70d4a1d3414c83bb007600b40498055018602cc21a851f0a4218bc31b8865026239343fc8f7b0996137c0bb823305da0e8c5a586c081870064252801f0e9e1a9404986b70076015406180410fd60064252801f0e9e1a947e440c3894a007c3a786f5012e00b415a8c28812718bc4634067856a3d8200cc5b3094a007c3a787310e3a1d4c01d8593112a0d440d780671c4209943938019165607a42ca87e70b6e0e5421080650106022a033c03b0a5e019a01dc62f007625e42d98093094200ec009801f0e9e048444a403b8126128400f874f0e3a14bc59e81af1f9600ea05ec4cd005902e664b802c816717cc34c40938d8e16cc04984a50026048471040938e9e007c2524077866e025a015c0770c3e099410f8edb04060bfc12e8317074a012c115816d06263d043f8802b004101de603861d001e0b640458e41012e01dc09f83d1180901de049861f00ee1b4c0b44093842e05940b4828d012502b600780ac815f1874783808b061a00dc68240ad801a01f405680af04ca0b6418940af862e0ebc10d805e815b003413840918b1a024202dc09701d2016c37c85c1162102ae0d882868153031c04b406180c23b92040c61d00dd01567ba8f7f035e0152005c00b0101027e00580c2813b002c11e409b80161ac204cc00b034902460058358811b002c5c2408980161d7a042c00b06d101ee005873480e7002c1af406f80163842036c00b01ad01a6005873e80cb002c389406180160c9202fc00b0c45017600585e4806726e41378a3480632f04088843d08c900b605988d1006600c4016805d012a12cc0a0405d806215dc00e888d117a00c402e80f71db2004c04b826f00c22a6402f816f1569017e005805d0062249402f854901ee0b1c009865f034e392c56c84fb1c62075c6f940618062017407b8ed90026025c47b8339079a319c43a405f806215d448f405d81662342026c3771eda3432023c339012d00d600e806e805b02cc468802d006300c4491402d805a017404a8487006a004c2bb8097123a1fb448080ad1179)) (q (ReplayFast.packedGroup 6 0x11ec001801f00260ebc006c0650071000e005801f0012000c0108013000e1c7c66b800d00e23332006c01f00260ebc044400380c2002c23d804f0016008400f8013000e000c06680cb00b6003408c80170066042c5838f211b7600242d785b5044a01c200bc0610042007c009800701220f541e58479021a042c0608017006e35d46bc814918a1005e00f8061000e11e408680c1006e01640b0400d80c2008400f801300a202441e58da308f204346d38037098601646c640038016018423c80090016007c08580131bce008400380171bd203bc6d0801b1bae06ac001800d1e4204640194003803e004c0b880b70042001c08c802f02023cac0a880030092007c00983bb00de01ac3288029044e08d40fd8dca8037007c0098da100c2001c273803e802f002c2d4801f0026379c0308021000e016c01c84e71ae6014c012400d803e004c6a380cd1a91002e00f800b0026025a005c01f00c212e407c8013001a005c0058023004e09e41bb8b970072115c04c4017801a007c016852f01f2029404d400b803e07840058061097201b43a1801f0026044405d80a701720de401c868b0095002e03084b9001a016c00f80f90026005c00d8b9706ee178401c83490e86044400580b9008a029c05f402d801209fa00fc06100aa019c004800700fa007c087817f00c6139c08a802c803f01cc030805501fa008403e83e300ce002400380d303a600cc028804701ca0464012801f09b633d2039c07d1fb23f5c031406788f605aa031c1151add00b60168ce880c303fc03e80610a2a042407f8d6c80c3019c004805501b6018c07c805b011e01840398ea9154a045a039c06700aa018c02d808f00c2036c2ea84210796059c05e8087007a33d40648de680cf019c07b80da80cf036c2ea806300b6011c047807900ce10841e581671be202cc05e406780c6016c047807901b603e40488ea90b85018e03380631eda02c46f2406780ce004407a8cea80cf37740638cf280c703440658cf280c3018467680c31bad018605580c919d5014e286800180a603d40658000802b005402ec05d1a1e034468c405d81ea032c705403d89b21384497402b80aa01fc074802b0152013400480a100ce380c79580a3078600f41ed8047035601dc041402b80b603ec03f840d005600d41458021001201ca015c07f00b603ec206802b001201742f08bad00c1017602d80fb00fe103406c80df053a0172015c02b00c6040a074c0dd00b501de05a8e0080570dec1458072801f03b4021807701d10036006800e800300ac000405380a6000208fc00d11ad01c60068070822b003408a411d86ca0002084cbf70001041e34e8000820b2e9c00040ff9686000207ec4b3000103ee30b800081f3181c00040f78c060002079c00d11a903b600688cc81d3003451d40e7801a220a06fc00d0595037630c800081b713ac00040cf896a0002062c633008d01fe000805b056201fc0628d85019232da062c00100aa016c30c804d056201fc02380b5010502ce27084db121d0286006801d0126045467e8dfb024a36a2020c0190082035a03ec00700f901b6000800d004607847c78f8480cf0de41ba80211c05018e29d806c80b7001c03e8da5000e01f46788125023237b46bb80c101a600e47df847b09c61d0c5e08067014e02e4701837280a3000424386190056349c0668d9e800b00846998004806b00d40034047801a01440068009126a028402388990b3602cc02d890b0042018c153405b808e00340048935014223f444c859b00b5011e000800d001224d405980a111fa001c00e804703b6024c010811512160d3c05a8df68167000405088fd096612d448c890b00ee2d1c37c8643016615dc49a40b38002102405940a1800215dc0628899014224d2062c0cf1216162c000800703b612cc06240cf8002001c01081da818b000405a84170de102ce2ba89388143028448580eb04fa01f44638043053601d403788c704de09f403e887f1e6624f2050c0010042246408980a1096a105c03d40a1925e00340674063801a237447e805b1216008448c811300c618e449740638002181c13e8365000212d420b8021123223f40238575127201340508dff00c637043408a5e80b7011c02d40b181ea33b2026c021009902be089813d15990256006802101b9020e06f800d8002025430c800c80b3036c041400d801a01f418b83af00b102b665880cb1ae502760008165018a042204bc3af00c9001e003800d19b9001e006800711a6001c6654093801a0bd2040c00d003a0452003c00d003a024c003800f0101001e00080070002024c5d389d68127000400e8ba71fb2357c14940918c520002040c54300bd01562ba8000802b382470680c91a2d00262bb8000800f003c633400589c6015a000cf5d064e0024006800500aa01f42be8e8100020054003407999e637740668de480af006405e403b893601a201cc0390075003e1d7800f0026045409940539a4e334c0688cd08097019c022c2530196379c6ca84c31bc100e601c8ceb0196375a01cc097018e33b2019c02f1ae100b66e780cd1ba100860168021171e331474f4021808a012c03e8039006600140588007005a008402a404b8066012a010ce5f004227d2025c00d1eb901160198f5c80833b9422f4039805a00cc2c481b700f227aa019c02d00ae) (q (ReplayFast.packedGroup 4 0x4bc001801d0b6a1b9c0f8801501e202ec000401581f2007404f83d300bd001e00285db00c90006001801d0012071c00580010a2a001c43b8113007a3712008c0210e850016002800b8042003406b8a890032003422f807500ae0c8c608805f079e0102003c001012a24ba002c021000603e4002800d08be02a400885e3010a029c0184005800e000c000892f012a00f4010811b01f2003400b841d009a155400587cc800300340008005082e0192002c50700420012000c50700420004002c631015d000600180f90002029c0108047000a2f0406b4005882e141c010811b09b6005402685550119000628380210002046c02384db002a346470687cd018e143a000c0210032035c22f80e3000a00ac000850d15120172001c021006a000a003c0cf0a35000600380008047001c5b0401f800e21aa00dc007186d005e083803d0029004e00e80928023105c20680110769000e06f8002801b037400140078562000e00f8013075e005c006801b002e000c00f806100120474009800709ce0d3c056842500b5006e0018009003e047400b801b069e10940e981050176145a00bc01f0026000c0828055075e0de42e9801680370184001801f001204740098039084a01440d5811919d5005e00f80f900060414005c0a70119000e02a80610016) (ReplayFast.packedGroup 3 0xc50006004c00a80050266002405a807b002e00040068df6800b0204001c00900aa002c00380030c660042001c00f0086001405a80eb0032000c00d826f0045006e00380050036252200cc00501d602d4003801f1181003e0038aff0c66002a000c001001d005e000834e802b0004076401180022afa005c055023e001e0238007001218cc07940078002001c0768633000e00044854007800a010c05a86b2800b0314073400380ea0222000c00b0006001400e800d0022001c22f846103d6000471f812f004226ec00a806901aa038404e401580420224754803b01150006006800708be008400284610016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32007 : (runProg 6 (evenMask 217) (s32007,get4 s32007 0) p32007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h68 h75 h76 h80 h84 h93 h94 h100 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s32007 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4941,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5517 u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),Z6448,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),Z7808,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z295,(R (R Z5073 u20 20) u84 84),Z295,Z295⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5686 u100 100) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u75 Z2233 75),Z6650,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3500⟩,⟨⟨(R Z489 u76 76),(R (R Z5149 u20 20) u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1611,(R Z5868 u127 127),Z1611,Z1611⟩,⟨(R Z2451 u127 127),(R Z6856 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3718⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5326 u127 127),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1822,Z6144,Z1822,Z1822⟩,⟨(R (R Z2741 u54 54) u61 61),Z7147,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4987 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1126 u94 94),(R Z5561 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u120 Z2059 120),Z6512,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z5091 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u75 Z1373 75),(R Z5737 u127 127),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2256,Z6708,Z2256,Z2256⟩,Z3551⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1689 65),(R Z5992 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2515 57),Z6888,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3780⟩,⟨⟨(R u65 Z847 65),Z5375,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z6268,Z1893,Z1893⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7446 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5012,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),Z5615,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),Z6560,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3320⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u12 Z1413 12),(R (R Z5785 u117 117) u127 127),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2295,(R Z6769 u68 68),Z2295,Z2295⟩,Z3608⟩,⟨⟨Z626,Z5206,Z626,Z626⟩,⟨Z1743,Z6032,Z1743,Z1743⟩,⟨(R u116 Z2598 116),(R Z6937 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3833⟩,⟨⟨Z909,(R Z5423 u93 93),Z909,Z909⟩,⟨Z1931,(R Z6328 u80 80),Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z7548,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5050 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1217 120),(R (R Z5649 u117 117) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2185 u110 110),Z6610,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3388⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z5822 u127 127),Z1557,Z1557⟩,⟨Z2413,(R Z6806 u68 68),Z2413,Z2413⟩,Z3665⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5262,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1773,Z6084,Z1773,Z1773⟩,⟨(R u116 Z2649 116),(R Z7073 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3882⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5468,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1976 u110 110),Z6384,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2962 121),Z7748,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4907 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4951 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z6464,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),Z7824,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5078 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1316,(R (R Z5703 u100 100) u117 117),Z1316,Z1316⟩,⟨Z2243,Z6660,Z2243,Z2243⟩,Z3519⟩,⟨⟨(R u75 Z531 75),(R (R Z5155 u20 20) u84 84),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u64 Z1616 64),(R Z5958 u68 68),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2459,(R Z6863 u68 68),Z2459,Z2459⟩,Z3735⟩,⟨⟨Z773,Z5347,Z773,Z773⟩,⟨Z1829,Z6154,Z1829,Z1829⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7158,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4992 u100 100),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1132 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2072 120),Z6520,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u71 Z332 71),(R (R Z5095 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u75 Z1384 75),(R Z5748 u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u12 Z2260 12),(R Z6732 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3568⟩,⟨⟨(R u12 (R Z569 u11 11) 12),(R (R Z5173 u20 20) u84 84),(R u12 (R Z569 u11 11) 12),(R u12 (R Z569 u11 11) 12)⟩,⟨(R u65 Z1698 65),(R Z6002 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6892,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3786⟩,⟨⟨(R u65 Z854 65),(R Z5381 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,Z6284,Z1898,Z1898⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7456 u80 80),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5019,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),Z5625,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z6572,Z2136,Z2136⟩,Z3328⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R (R Z5115 u20 20) u84 84) u100 100),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1433,Z5796,Z1433,Z1433⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6774 u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z647,(R Z5230 u93 93),Z647,Z647⟩,⟨Z1756,Z6048,Z1756,Z1756⟩,⟨Z2613,Z6994,Z2613,Z2613⟩,Z3840⟩,⟨⟨(R Z913 u84 84),(R Z5431 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6348 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z7623,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z5058 u20 20) u84 84),Z268,Z268⟩,⟨(R u120 Z1228 120),(R (R Z5662 u100 100) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2189,Z6618,Z2189,Z2189⟩,Z3446⟩,⟨⟨(R u12 Z453 12),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1574,(R Z5828 u117 117),Z1574,Z1574⟩,⟨Z2426,(R Z6839 u68 68),Z2426,Z2426⟩,Z3677⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5275,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1789,Z6108,Z1789,Z1789⟩,⟨Z2656,Z7091,Z2656,Z2656⟩,(R Z4108 u117 117)⟩,⟨⟨Z1023,(R Z5487 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6404,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7753,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4911 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4965 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1103,(R Z5537 u93 93),Z1103,Z1103⟩,⟨Z2031,Z6480,Z2031,Z2031⟩,Z3071⟩,⟨⟨(R u7 Z315 7),(R (R Z5082 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1337 u94 94),Z5715,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2247,Z6676,Z2247,Z2247⟩,Z3527⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R Z5159 u20 20) u84 84),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5972 u68 68) u80 80),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2485,(R Z6869 u68 68),Z2485,Z2485⟩,Z3741⟩,⟨⟨Z782,(R Z5353 u100 100),Z782,Z782⟩,⟨(R Z1839 u52 52),(R Z6236 u80 80),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2816 126),(R Z7299 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4997 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z6536,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u7 Z336 7),(R (R Z5100 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1394,Z5754,Z1394,Z1394⟩,⟨Z2271,(R Z6738 u68 68),Z2271,Z2271⟩,Z3574⟩,⟨⟨Z609,(R (R Z5178 u20 20) u84 84),Z609,Z609⟩,⟨(R u65 Z1704 65),(R Z6012 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6896,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3803⟩,⟨⟨Z882,Z5401,Z882,Z882⟩,⟨Z1919,(R Z6304 u80 80),Z1919,Z1919⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7464 u80 80),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z4499 u100 100) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5027,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1177,Z5630,Z1177,Z1177⟩,⟨(R Z2160 u58 58),Z6584,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3372⟩,⟨⟨(R u1 Z405 1),(R (R Z5119 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5810 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2345 u110 110),(R (R Z6786 u68 68) u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3642⟩,⟨⟨Z652,(R Z5243 u117 117),Z652,Z652⟩,⟨(R Z1760 u100 100),Z6062,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2637 u52 52),Z7009,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3861⟩,⟨⟨Z917,Z5438,Z917,Z917⟩,⟨Z1957,Z6360,Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z7734,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4672 u127 127)⟩⟩,⟨⟨⟨Z287,(R (R Z5063 u20 20) u84 84),Z287,Z287⟩,⟨(R u57 Z1248 57),(R Z5670 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z6630,Z2216,Z2216⟩,Z3469⟩,⟨⟨Z473,(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),Z473,Z473⟩,⟨Z1584,(R Z5837 u127 127),Z1584,Z1584⟩,⟨Z2431,(R Z6843 u68 68),Z2431,Z2431⟩,Z3696⟩,⟨⟨(R u7 Z714 7),Z5296,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1808,Z6120,Z1808,Z1808⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7129,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z4127 u20 20) u84 84)⟩,⟨⟨Z1038,(R Z5508 u127 127),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z6418,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z7763,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4977 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R (R Z5550 u93 93) u127 127),Z1115,Z1115⟩,⟨(R Z2054 u56 56),Z6502,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z5726,Z1341,Z1341⟩,⟨(R u12 Z2252 12),Z6690,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3546⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1659,(R Z5984 u68 68),Z1659,Z1659⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6878 u68 68),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3763⟩,⟨⟨(R u1 Z823 1),Z5363,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,Z6252,Z1876,Z1876⟩,⟨Z2839,Z7366,Z2839,Z2839⟩,Z4291⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5003,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),(R (R Z5597 u100 100) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z6550,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u12 Z1404 12),Z5772,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6744 u68 68),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3593⟩,⟨⟨Z620,(R (R (R Z5186 u20 20) u84 84) u127 127),Z620,Z620⟩,⟨Z1724,(R Z6020 u68 68),Z1724,Z1724⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6923,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3809⟩,⟨⟨Z897,(R Z5417 u127 127),Z897,Z897⟩,⟨(R Z1923 u117 117),(R Z6318 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2939 57),(R Z7479 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5034,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5637 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2166,Z6600,Z2166,Z2166⟩,Z3382⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5817,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,(R Z6798 u68 68),Z2402,Z2402⟩,Z3651⟩,⟨⟨Z663,(R Z5256 u100 100),Z663,Z663⟩,⟨(R Z1764 u100 100),Z6074,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2644 116),Z7059,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3866⟩,⟨⟨Z943,Z5454,Z943,Z943⟩,⟨(R Z1971 u110 110),Z6374,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2958 121),Z7742,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z291,(R (R Z5068 u20 20) u84 84),Z291,Z291⟩,⟨(R u121 Z1276 121),(R Z5678 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u75 Z2222 75),Z6638,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3473⟩,⟨⟨Z485,(R (R Z5142 u20 20) u84 84),Z485,Z485⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5848 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2440,(R Z6849 u68 68),Z2440,Z2440⟩,Z3712⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5309 u117 117) u127 127),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6136,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7134,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨Z1049,(R Z5512 u93 93),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z6430,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),Z7778,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4925 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4946,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R (R Z5520 u93 93) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6452,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z7812,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z296,(R (R Z5075 u20 20) u84 84),Z296,Z296⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5691 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u75 Z2234 75),Z6652,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3501⟩,⟨⟨(R Z490 u76 76),(R (R Z5150 u20 20) u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1612,(R (R Z5871 u117 117) u127 127),Z1612,Z1612⟩,⟨(R Z2452 u127 127),(R Z6857 u68 68),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3719⟩,⟨⟨(R u71 Z751 71),(R Z5338 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z6148,Z1823,Z1823⟩,⟨(R (R Z2743 u54 54) u61 61),Z7148,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4989,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1127 u94 94),(R (R Z5562 u93 93) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u120 Z2064 120),Z6514,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨⟨(R u71 Z326 71),(R (R Z5092 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u75 Z1375 75),Z5741,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u12 Z2257 12),(R Z6713 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3563⟩,⟨⟨(R u12 Z563 12),(R (R Z5170 u20 20) u84 84),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u65 Z1692 65),(R Z5996 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6889,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3782⟩,⟨⟨(R u65 Z849 65),Z5376,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z6272,Z1894,Z1894⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7447 u80 80),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5015,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),(R Z5616 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z6566,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3321⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1421,(R Z5788 u127 127),Z1421,Z1421⟩,⟨Z2310,(R Z6770 u68 68),Z2310,Z2310⟩,Z3609⟩,⟨⟨Z629,(R Z5207 u127 127),Z629,Z629⟩,⟨Z1744,Z6040,Z1744,Z1744⟩,⟨(R u116 Z2599 116),(R Z6938 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3835⟩,⟨⟨Z910,(R Z5426 u93 93),Z910,Z910⟩,⟨Z1937,(R Z6332 u80 80),Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z7557,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4623⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5052 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R Z5652 u127 127),Z1222,Z1222⟩,⟨Z2186,Z6612,Z2186,Z2186⟩,Z3390⟩,⟨⟨Z440,(R (R (R Z5129 u20 20) u84 84) u100 100),Z440,Z440⟩,⟨Z1560,Z5823,Z1560,Z1560⟩,⟨Z2417,(R Z6814 u68 68),Z2417,Z2417⟩,Z3666⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5264 u117 117),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1779,Z6086,Z1779,Z1779⟩,⟨Z2651,(R Z7074 u80 80),Z2651,Z2651⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5472 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1977,Z6386,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7749,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4908 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4952 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,(R (R Z5530 u93 93) u100 100),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z6468,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),Z7827,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5079 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1317,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1317,Z1317⟩,⟨Z2244,Z6664,Z2244,Z2244⟩,Z3521⟩,⟨⟨(R u75 Z535 75),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1623,(R Z5960 u68 68),Z1623,Z1623⟩,⟨(R u64 Z2462 64),(R Z6864 u68 68),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3737⟩,⟨⟨Z774,(R Z5348 u117 117),Z774,Z774⟩,⟨Z1831,Z6156,Z1831,Z1831⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7163,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨Z35,(R Z4993 u100 100),Z35,Z35⟩,⟨(R u7 Z1135 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2076 120),Z6524,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3231⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5096 u20 20) u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u75 Z1386 75),(R (R Z5749 u117 117) u127 127),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u12 Z2261 12),(R (R Z6733 u68 68) u80 80),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3569⟩,⟨⟨Z599,(R (R (R Z5174 u20 20) u84 84) u117 117),Z599,Z599⟩,⟨(R u65 Z1700 65),(R Z6004 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6893,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3787⟩,⟨⟨(R u65 Z856 65),(R Z5389 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,Z6292,Z1899,Z1899⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7457 u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5020 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),Z5626,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2138,Z6574,Z2138,Z2138⟩,Z3351⟩,⟨⟨Z387,(R (R Z5116 u20 20) u84 84),Z387,Z387⟩,⟨(R (R Z1441 u76 76) u84 84),Z5800,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6776 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3620⟩,⟨⟨(R Z649 u93 93),(R (R Z5231 u93 93) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1757,Z6052,Z1757,Z1757⟩,⟨Z2632,Z6995,Z2632,Z2632⟩,Z3854⟩,⟨⟨(R Z914 u84 84),Z5433,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1951,Z6352,Z1951,Z1951⟩,⟨(R u121 Z2951 121),Z7645,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5059 u20 20) u84 84) u93 93),Z269,Z269⟩,⟨(R Z1229 u84 84),(R Z5663 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2210,Z6620,Z2210,Z2210⟩,Z3447⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1577,(R Z5831 u127 127),Z1577,Z1577⟩,⟨Z2427,(R Z6840 u68 68),Z2427,Z2427⟩,Z3689⟩,⟨⟨Z705,(R Z5276 u127 127),Z705,Z705⟩,⟨Z1790,(R Z6112 u80 80),Z1790,Z1790⟩,⟨Z2657,Z7112,Z2657,Z2657⟩,Z4113⟩,⟨⟨Z1024,(R Z5493 u127 127),Z1024,Z1024⟩,⟨(R u7 Z1987 7),Z6408,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7754,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4912 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4966 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R (R Z5538 u93 93) u117 117),Z1105,Z1105⟩,⟨Z2041,Z6484,Z2041,Z2041⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u7 Z316 7),(R (R Z5083 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1338,(R Z5716 u127 127),Z1338,Z1338⟩,⟨(R u12 Z2249 12),Z6680,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3531⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R Z5160 u20 20) u84 84),(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5974 u68 68),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6871 u68 68),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3754⟩,⟨⟨Z811,(R Z5356 u100 100),Z811,Z811⟩,⟨(R Z1842 u52 52),Z6240,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2818 126),(R Z7300 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4275⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4998 u100 100) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z6538,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u12 Z1397 12),Z5759,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2274,(R Z6740 u68 68),Z2274,Z2274⟩,Z3575⟩,⟨⟨Z612,(R (R Z5181 u20 20) u84 84),Z612,Z612⟩,⟨Z1706,(R Z6014 u68 68),Z1706,Z1706⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6897,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R Z885 u20 20),(R Z5402 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1920 u117 117),(R Z6308 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2920 120),(R Z7465 u80 80),(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z4523⟩⟩,⟨⟨⟨Z194,(R Z5028 u127 127),Z194,Z194⟩,⟨Z1182,(R Z5631 u127 127),Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),Z6586,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z5120 u20 20) u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5812 u117 117),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2346 u110 110),(R (R Z6788 u68 68) u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3644⟩,⟨⟨Z653,(R Z5246 u127 127),Z653,Z653⟩,⟨(R Z1761 u100 100),Z6068,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2640 116),Z7018,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3862⟩,⟨⟨(R Z938 u20 20),(R Z5444 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1962,Z6362,Z1962,Z1962⟩,⟨(R u121 Z2955 121),Z7736,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨Z288,(R (R Z5064 u20 20) u84 84),Z288,Z288⟩,⟨(R u121 Z1265 121),(R (R Z5671 u100 100) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u75 Z2219 75),Z6632,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3470⟩,⟨⟨Z476,(R (R Z5138 u20 20) u84 84),Z476,Z476⟩,⟨Z1585,Z5841,Z1585,Z1585⟩,⟨Z2432,(R Z6844 u68 68),Z2432,Z2432⟩,Z3707⟩,⟨⟨(R u7 Z719 7),(R Z5297 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1813 u67 67) u100 100),Z6124,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u116 Z2694 116),Z7130,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨Z1044,(R (R Z5509 u93 93) u100 100),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z6420,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),Z7767,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4919 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4978 u93 93) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R Z5551 u93 93),Z1118,Z1118⟩,⟨(R Z2055 u56 56),Z6504,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u11 11),(R Z5731 u127 127),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨Z2253,Z6692,Z2253,Z2253⟩,Z3547⟩,⟨⟨(R u12 Z558 12),(R (R Z5165 u20 20) u84 84),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u1 Z1663 1),(R Z5986 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6885,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3775⟩,⟨⟨(R u65 Z840 65),Z5364,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z6256,Z1879,Z1879⟩,⟨(R Z2850 u56 56),(R Z7403 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4307⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5008 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),Z5602,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6552,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u12 Z1406 12),(R Z5773 u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6764 u68 68) u80 80),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3594⟩,⟨⟨Z621,(R (R (R Z5188 u20 20) u84 84) u117 117),Z621,Z621⟩,⟨Z1726,(R Z6026 u68 68),Z1726,Z1726⟩,⟨(R u116 Z2589 116),Z6924,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3823⟩,⟨⟨Z899,(R (R Z5419 u93 93) u100 100),Z899,Z899⟩,⟨Z1924,(R Z6320 u80 80),Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z7523,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5035 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5642 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2171,Z6602,Z2171,Z2171⟩,Z3384⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5125 u20 20) u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5818,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,(R Z6799 u68 68),Z2404,Z2404⟩,Z3658⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5257 u100 100) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1765,Z6076,Z1765,Z1765⟩,⟨(R u116 Z2645 116),Z7060,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3868⟩,⟨⟨Z958,(R Z5463 u127 127),Z958,Z958⟩,⟨(R Z1972 u110 110),Z6376,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2959 121),Z7743,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5069 u20 20) u84 84) u117 117),Z292,Z292⟩,⟨(R u121 Z1277 121),(R (R Z5679 u100 100) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u75 Z2224 75),Z6640,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3488⟩,⟨⟨Z486,(R (R Z5146 u20 20) u84 84),Z486,Z486⟩,⟨(R Z1604 u127 127),(R (R Z5849 u117 117) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2448 u127 127),(R Z6850 u68 68),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3713⟩,⟨⟨(R u71 Z745 71),(R Z5312 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u67 67),Z6138,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2735,Z7141,Z2735,Z2735⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R Z1072 u117 117),(R Z5513 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2010 71),Z6432,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3031 57),Z7787,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4947,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R (R Z5524 u93 93) u100 100),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6456,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),Z7814,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z297,(R (R (R Z5076 u20 20) u84 84) u100 100),Z297,Z297⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5692 u100 100) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2236,Z6656,Z2236,Z2236⟩,Z3505⟩,⟨⟨Z491,(R (R Z5151 u20 20) u84 84),Z491,Z491⟩,⟨Z1614,(R Z5954 u68 68),Z1614,Z1614⟩,⟨(R Z2453 u127 127),(R Z6858 u68 68),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3722⟩,⟨⟨(R u12 Z770 12),(R (R Z5339 u93 93) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1825,Z6150,Z1825,Z1825⟩,⟨(R (R Z2744 u54 54) u61 61),Z7153,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4990 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1128 u94 94),(R Z5564 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u120 Z2070 120),Z6516,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u71 Z330 71),(R (R Z5093 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u75 Z1377 75),(R Z5742 u127 127),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u12 Z2258 12),(R Z6715 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3564⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1694 65),(R Z5998 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6890,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨(R u65 Z851 65),Z5377,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z6276,Z1895,Z1895⟩,⟨(R u120 Z2907 120),(R Z7448 u80 80),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5016,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),Z5623,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6568,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3322⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1424,Z5790,Z1424,Z1424⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6772 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3610⟩,⟨⟨Z632,(R Z5221 u127 127),Z632,Z632⟩,⟨Z1746,(R Z6044 u80 80),Z1746,Z1746⟩,⟨(R u116 Z2602 116),(R Z6939 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3837⟩,⟨⟨(R Z911 u84 84),(R Z5429 u93 93),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6334 u80 80),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7561,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4627⟩⟩,⟨⟨⟨Z247,(R (R Z5053 u117 117) u127 127),Z247,Z247⟩,⟨(R u120 Z1223 120),(R Z5654 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2187 u110 110),Z6614,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3433⟩,⟨⟨(R u12 Z443 12),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1566,(R Z5824 u117 117),Z1566,Z1566⟩,⟨Z2423,(R Z6823 u68 68),Z2423,Z2423⟩,Z3670⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5266,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1787,Z6092,Z1787,Z1787⟩,⟨Z2652,(R Z7075 u80 80),Z2652,Z2652⟩,Z4077⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5473,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1981 7),Z6392,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),Z7750,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4909 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4953,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5531 u93 93) u100 100) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2024,Z6472,Z2024,Z2024⟩,⟨(R u121 Z3060 121),Z7843,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5080 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1328,(R (R Z5707 u100 100) u127 127),Z1328,Z1328⟩,⟨Z2245,Z6672,Z2245,Z2245⟩,Z3524⟩,⟨⟨(R u75 Z538 75),(R (R Z5157 u20 20) u84 84),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1637,(R Z5968 u68 68),Z1637,Z1637⟩,⟨Z2463,(R Z6865 u68 68),Z2463,Z2463⟩,Z3738⟩,⟨⟨(R u12 Z775 12),Z5350,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1833,Z6160,Z1833,Z1833⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7297 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4994 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),(R Z5579 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u100 100),Z6532,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z3237 u61 61)⟩,⟨⟨Z334,(R (R Z5097 u20 20) u84 84),Z334,Z334⟩,⟨(R u75 Z1387 75),(R Z5752 u127 127),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u12 Z2262 12),(R Z6734 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3570⟩,⟨⟨Z603,(R (R Z5176 u20 20) u84 84),Z603,Z603⟩,⟨(R u65 Z1701 65),(R Z6008 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u117 117),Z6894,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3789⟩,⟨⟨Z859,Z5395,Z859,Z859⟩,⟨Z1908,(R Z6296 u80 80),Z1908,Z1908⟩,⟨(R u120 Z2914 120),(R Z7461 u80 80),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5021,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),Z5627,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6576,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3352⟩,⟨⟨(R u1 Z392 1),(R (R Z5117 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1442 u84 84),(R Z5801 u127 127),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2342 u110 110),(R (R Z6783 u68 68) u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3632⟩,⟨⟨(R Z650 u93 93),(R Z5233 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1758,Z6056,Z1758,Z1758⟩,⟨(R Z2634 u52 52),Z6996,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3858⟩,⟨⟨Z915,Z5434,Z915,Z915⟩,⟨Z1954,Z6356,Z1954,Z1954⟩,⟨(R u121 Z2952 121),Z7708,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z5060 u20 20) u84 84),Z270,Z270⟩,⟨(R u57 Z1239 57),(R Z5665 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u11 11),Z6626,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3454⟩,⟨⟨Z459,(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),Z459,Z459⟩,⟨Z1578,(R Z5833 u117 117),Z1578,Z1578⟩,⟨Z2428,(R Z6841 u68 68),Z2428,Z2428⟩,Z3690⟩,⟨⟨(R u7 Z707 7),(R Z5284 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,Z6114,Z1791,Z1791⟩,⟨Z2658,Z7113,Z2658,Z2658⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z1025,(R Z5502 u127 127),Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6412,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7759,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4913 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4967 u93 93) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R Z5540 u93 93),Z1108,Z1108⟩,⟨Z2052,Z6492,Z2052,Z2052⟩,(R u116 Z3105 116)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1339 u94 94),Z5723,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2250,Z6686,Z2250,Z2250⟩,Z3533⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R (R Z5161 u20 20) u84 84) u117 117),(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5976 u68 68),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6874 u68 68),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3756⟩,⟨⟨(R u1 Z814 1),(R Z5361 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6244,Z1871,Z1871⟩,⟨Z2825,Z7355,Z2825,Z2825⟩,Z4279⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5000 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z6542,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1398,Z5762,Z1398,Z1398⟩,⟨Z2280,(R Z6741 u68 68),Z2280,Z2280⟩,Z3589⟩,⟨⟨Z615,(R (R (R Z5182 u20 20) u84 84) u127 127),Z615,Z615⟩,⟨Z1712,(R Z6016 u68 68),Z1712,Z1712⟩,⟨(R (R Z2584 u52 52) u58 58),Z6898,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3806⟩,⟨⟨(R Z887 u20 20),(R Z5411 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1921 u117 117),(R Z6310 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7469 u80 80),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4531⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5029,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u20 20),Z5632,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6588,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R u65 Z418 65),(R (R Z5121 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R (R Z5813 u117 117) u127 127),Z1461,Z1461⟩,⟨Z2347,(R (R Z6789 u68 68) u80 80),Z2347,Z2347⟩,Z3645⟩,⟨⟨Z654,(R Z5248 u100 100),Z654,Z654⟩,⟨(R Z1762 u100 100),Z6070,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2642 116),Z7026,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3863⟩,⟨⟨(R Z940 u20 20),(R Z5452 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1963,Z6368,Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z7737,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4687⟩⟩,⟨⟨⟨Z289,(R (R Z5065 u20 20) u84 84),Z289,Z289⟩,⟨(R u121 Z1270 121),(R Z5672 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6634,Z2220,Z2220⟩,Z3471⟩,⟨⟨Z483,(R (R Z5139 u20 20) u84 84),Z483,Z483⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5842 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2434,(R Z6845 u68 68),Z2434,Z2434⟩,Z3708⟩,⟨⟨(R u7 Z720 7),(R Z5302 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1814 u67 67) u100 100),Z6128,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7131,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z1046,(R Z5510 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6424,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z7769,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4979 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1123 u94 94),(R (R Z5558 u93 93) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2056 u56 56),Z6506,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z5089 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u75 Z1370 75),Z5732,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2254,Z6698,Z2254,Z2254⟩,Z3548⟩,⟨⟨(R u12 Z559 12),(R (R Z5166 u20 20) u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u1 Z1666 1),(R Z5988 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z6886 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨(R u65 Z843 65),Z5371,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z6260,Z1885,Z1885⟩,⟨(R u120 Z2857 120),(R Z7444 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5010,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),Z5606,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z6554,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1407,Z5777,Z1407,Z1407⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6766 u68 68),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3595⟩,⟨⟨Z623,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z623,Z623⟩,⟨Z1729,(R Z6028 u68 68),Z1729,Z1729⟩,⟨(R u116 Z2590 116),Z6925,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3824⟩,⟨⟨Z907,(R Z5421 u93 93),Z907,Z907⟩,⟨Z1925,(R Z6322 u80 80),Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z7542,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4591⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5040,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5646 u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2177,Z6604,Z2177,Z2177⟩,Z3385⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1553,(R Z5819 u117 117),Z1553,Z1553⟩,⟨Z2407,(R Z6801 u68 68),Z2407,Z2407⟩,Z3661⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5258,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1770,Z6080,Z1770,Z1770⟩,⟨(R u116 Z2646 116),Z7061,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3875⟩,⟨⟨Z961,Z5464,Z961,Z961⟩,⟨(R Z1974 u110 110),Z6380,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2960 121),Z7744,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5071 u20 20) u84 84),Z293,Z293⟩,⟨Z1288,(R Z5680 u100 100),Z1288,Z1288⟩,⟨(R u75 Z2225 75),Z6642,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3489⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5147 u20 20) u84 84) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5852 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2449,(R Z6851 u68 68),Z2449,Z2449⟩,Z3715⟩,⟨⟨(R u71 Z746 71),Z5317,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,Z6140,Z1819,Z1819⟩,⟨Z2738,Z7145,Z2738,Z2738⟩,(R (R Z4164 u20 20) u84 84)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5514 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2012 71),Z6436,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z7798,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4936 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4950,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,(R (R Z5525 u93 93) u100 100),Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z6460,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),Z7823,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z298,(R (R Z5077 u20 20) u84 84),Z298,Z298⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5696 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2242,Z6658,Z2242,Z2242⟩,Z3506⟩,⟨⟨(R Z492 u76 76),(R (R Z5152 u20 20) u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u64 Z1615 64),(R Z5956 u68 68),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2454,(R Z6859 u68 68),Z2454,Z2454⟩,Z3733⟩,⟨⟨(R u12 Z771 12),Z5345,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1827,Z6152,Z1827,Z1827⟩,⟨(R Z2745 u61 61),Z7154,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4991 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,(R (R Z5565 u93 93) u127 127),Z1129,Z1129⟩,⟨Z2071,Z6518,Z2071,Z2071⟩,(R u64 Z3220 64)⟩,⟨⟨(R u71 Z331 71),(R (R Z5094 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u75 Z1379 75),(R Z5746 u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2259,(R (R Z6716 u68 68) u80 80),Z2259,Z2259⟩,Z3566⟩,⟨⟨(R u12 Z565 12),(R (R Z5172 u20 20) u84 84),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u65 Z1695 65),(R Z6000 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6891,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨(R u65 Z853 65),Z5380,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z6280,Z1897,Z1897⟩,⟨(R u120 Z2908 120),(R Z7450 u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5017 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R Z5624 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6570,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1427,Z5794,Z1427,Z1427⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6773 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3611⟩,⟨⟨(R Z646 u93 93),(R Z5222 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1755,Z6046,Z1755,Z1755⟩,⟨Z2611,Z6993,Z2611,Z2611⟩,Z3839⟩,⟨⟨(R Z912 u84 84),(R (R Z5430 u93 93) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1946 u46 46),(R Z6340 u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2949 121),Z7608,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4631⟩⟩,⟨⟨⟨Z267,(R Z5056 u127 127),Z267,Z267⟩,⟨(R u120 Z1224 120),(R Z5661 u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2188 u110 110),Z6616,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3443⟩,⟨⟨(R u12 Z452 12),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1568,(R Z5827 u127 127),Z1568,Z1568⟩,⟨Z2425,(R Z6826 u68 68),Z2425,Z2425⟩,Z3675⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5267 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1788,Z6100,Z1788,Z1788⟩,⟨Z2655,(R Z7078 u80 80),Z2655,Z2655⟩,(R Z4105 u117 117)⟩,⟨⟨(R Z969 u67 67),(R Z5480 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1984 7),Z6400,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7751,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4910 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4956,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5532 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2030,Z6476,Z2030,Z2030⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z5081 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1336 u94 94),Z5710,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u12 Z2246 12),Z6674,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3525⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R Z5158 u20 20) u84 84),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5970 u68 68) u80 80),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2472,(R Z6866 u68 68),Z2472,Z2472⟩,Z3739⟩,⟨⟨(R u12 Z777 12),(R Z5351 u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1836,Z6168,Z1836,Z1836⟩,⟨(R u126 Z2815 126),(R Z7298 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4996 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6534,Z2083,Z2083⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,Z5753,Z1389,Z1389⟩,⟨Z2269,(R Z6736 u68 68),Z2269,Z2269⟩,Z3572⟩,⟨⟨Z606,(R (R (R Z5177 u20 20) u84 84) u127 127),Z606,Z606⟩,⟨(R u65 Z1703 65),(R Z6010 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6895,Z2560,Z2560⟩,Z3801⟩,⟨⟨Z864,(R Z5396 u127 127),Z864,Z864⟩,⟨(R Z1918 u117 117),(R Z6300 u80 80),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7463 u80 80),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4483 u100 100)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5025 u117 117),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1175 71),(R Z5628 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6580,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R u1 Z404 1),(R (R Z5118 u20 20) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5806 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2344 u110 110),(R (R Z6785 u68 68) u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3633⟩,⟨⟨(R Z651 u93 93),(R (R Z5234 u93 93) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1759 u100 100),Z6060,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2635 u52 52),Z7005,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3859⟩,⟨⟨(R Z916 u84 84),Z5435,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1956,Z6358,Z1956,Z1956⟩,⟨(R u121 Z2953 121),Z7733,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4667⟩⟩,⟨⟨⟨Z271,(R (R (R Z5061 u20 20) u84 84) u100 100),Z271,Z271⟩,⟨(R u57 Z1242 57),(R (R Z5668 u100 100) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u11 11),Z6628,(R Z2213 u11 11),(R Z2213 u11 11)⟩,Z3456⟩,⟨⟨Z472,(R (R (R Z5136 u20 20) u84 84) u100 100),Z472,Z472⟩,⟨Z1579,(R (R Z5834 u117 117) u127 127),Z1579,Z1579⟩,⟨Z2429,(R Z6842 u68 68),Z2429,Z2429⟩,Z3691⟩,⟨⟨(R u7 Z713 7),Z5290,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z6116,Z1805,Z1805⟩,⟨Z2665,Z7128,Z2665,Z2665⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z1032,(R (R Z5505 u117 117) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6416,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z7760,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4914 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4975 u93 93) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z5541 u93 93) u127 127),Z1114,Z1114⟩,⟨(R Z2053 u56 56),Z6500,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u71 Z318 71),(R (R Z5086 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1340 u94 94),(R Z5724 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u12 Z2251 12),Z6688,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3545⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z5163 u20 20) u84 84),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5980 u68 68),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z6875 u68 68),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3757⟩,⟨⟨(R u1 Z817 1),(R (R Z5362 u100 100) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1873,Z6248,Z1873,Z1873⟩,⟨Z2836,Z7357,Z2836,Z2836⟩,Z4283⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5001 u100 100) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),(R Z5596 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z6544,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u12 Z1400 12),Z5768,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R Z2289 u100 100),(R Z6743 u68 68),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3591⟩,⟨⟨Z618,(R (R Z5185 u20 20) u84 84),Z618,Z618⟩,⟨Z1723,(R Z6018 u68 68),Z1723,Z1723⟩,⟨(R (R Z2585 u54 54) u58 58),Z6900,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3808⟩,⟨⟨Z895,(R Z5413 u117 117),Z895,Z895⟩,⟨(R Z1922 u117 117),(R Z6316 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7470 u80 80),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5032 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5636,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2164,Z6592,Z2164,Z2164⟩,Z3380⟩,⟨⟨(R u65 Z421 65),(R (R Z5122 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5816 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,(R Z6796 u68 68),Z2401,Z2401⟩,Z3649⟩,⟨⟨Z657,(R Z5249 u100 100),Z657,Z657⟩,⟨Z1763,Z6072,Z1763,Z1763⟩,⟨(R u116 Z2643 116),Z7058,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3864⟩,⟨⟨(R Z942 u20 20),(R (R Z5453 u100 100) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1966,Z6370,Z1966,Z1966⟩,⟨(R u121 Z2957 121),Z7741,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨Z290,(R (R Z5066 u20 20) u84 84),Z290,Z290⟩,⟨(R u121 Z1271 121),(R Z5673 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z6636,Z2221,Z2221⟩,Z3472⟩,⟨⟨Z484,(R (R Z5140 u20 20) u84 84),Z484,Z484⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5846 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2438,(R Z6848 u68 68),Z2438,Z2438⟩,Z3710⟩,⟨⟨(R u7 Z725 7),(R Z5308 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6130,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7132,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨Z1047,(R Z5511 u93 93),Z1047,Z1047⟩,⟨(R u7 Z1997 7),Z6428,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z7772,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4983,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1124 u94 94),(R Z5559 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2058,Z6508,Z2058,Z2058⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,Z5736,Z1372,Z1372⟩,⟨(R u12 Z2255 12),Z6700,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3550⟩,⟨⟨(R u12 Z560 12),(R (R Z5167 u20 20) u84 84),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u1 Z1672 1),(R Z5990 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6887,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨(R u65 Z845 65),(R Z5372 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z6264,Z1888,Z1888⟩,⟨(R u120 Z2858 120),(R Z7445 u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5011 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),(R Z5607 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),Z6558,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3319⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u12 Z1410 12),(R Z5782 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6767 u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3596⟩,⟨⟨Z625,(R (R (R Z5192 u20 20) u84 84) u127 127),Z625,Z625⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨Z2596,Z6931,Z2596,Z2596⟩,Z3830⟩,⟨⟨Z908,(R Z5422 u93 93),Z908,Z908⟩,⟨Z1928,(R Z6324 u80 80),Z1928,Z1928⟩,⟨(R u57 Z2945 57),Z7547,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4595⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5041 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1212 120),(R Z5648 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2183 u110 110),Z6608,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3386⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1554,Z5821,Z1554,Z1554⟩,⟨Z2412,(R Z6802 u68 68),Z2412,Z2412⟩,Z3663⟩,⟨⟨Z683,Z5259,Z683,Z683⟩,⟨Z1771,Z6082,Z1771,Z1771⟩,⟨(R u116 Z2647 116),Z7063,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3881⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5467,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1975 u110 110),Z6382,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2961 121),Z7745,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨Z294,(R (R (R Z5072 u20 20) u84 84) u127 127),Z294,Z294⟩,⟨Z1290,(R Z5685 u100 100),Z1290,Z1290⟩,⟨(R u75 Z2230 75),Z6644,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3498⟩,⟨⟨(R Z488 u76 76),(R (R Z5148 u20 20) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1606,(R Z5856 u127 127),Z1606,Z1606⟩,⟨(R Z2450 u127 127),(R Z6852 u68 68),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3716⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5321,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1820,Z6142,Z1820,Z1820⟩,⟨(R (R Z2740 u54 54) u61 61),Z7146,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5516 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2013 71),Z6440,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z7799,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4938 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32007 ok32007)
