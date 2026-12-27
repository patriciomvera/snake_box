import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s39073 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571943833624) (lf 8560226109981379395658) (lf 90117)) (node (lf 725166411895472272) (lf 1053954470104891432) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 119311039013063) (lf 981894675970048072) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315742797) (lf 999900282278887444) (lf 7315742797) (lf 7315742797))) (node (node (lf 112160656195725) (lf 983047) (lf 112160656195725) (lf 112160656195725)) (node (lf 57727649128487) (lf 918828887755554860) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040730831) (lf 6124949611188743929864) (lf 16040730831) (lf 16040730831)) (node (lf 16577773750) (lf 1044953870872936470) (lf 16577773750) (lf 16577773750))) (node (node (lf 1220629) (lf 837755296490520604) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 116556286296116) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 7674638242969750470664) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178789) (lf 6494001601647080685604) (lf 3178789) (lf 3178789))) (node (node (lf 7969822190145161560200) (lf 85769960734748) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015844192430) (lf 8043699252721969889338) (lf 105015844192430) (lf 105015844192430)) (node (lf 61029942616135) (lf 972865489837752332) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424599) (lf 1044936280431722544) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 1105960) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 1053967664244621352) (lf 15235080355) (lf 15235080355)) (node (lf 58829040083011) (lf 112158239801420) (lf 58829040083011) (lf 58829040083011)) (node (lf 16040943791) (lf 8781695095570539806740) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695889) (lf 1053958870097805396) (lf 1695889) (lf 1695889)) (node (lf 15772115119) (lf 8486529189186280128556) (lf 15772115119) (lf 15772115119)) (node (lf 14027448521) (lf 7453151213295266594824) (lf 14027448521) (lf 14027448521)) (node (lf 3252619) (lf 891813891624452122) (lf 3252619) (lf 3252619))) (node (node (lf 116558702772373) (lf 8633850931400998748188) (lf 116558702772373) (lf 116558702772373)) (node (lf 11437512784544503578662) (lf 8043618185729653817398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087639) (lf 8560145008904202862600) (lf 6376087639) (lf 6376087639)) (node (lf 3326257) (lf 1044936279626416164) (lf 3326257) (lf 3326257))) (node (node (lf 837756402579759250) (lf 981879282806915112) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15235375299) (lf 8634103149472806371386) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 936849886958714892) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359079) (lf 936853188446388286) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1630343) (lf 116557292929076) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 100067101294636) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300482) (lf 981901275053113428) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 958563) (lf 7674584207470803320854) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 702645112806801432) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 102260353220660) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 7674539163777948139528) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 6494001599448057430048) (lf 3244301) (lf 3244301))) (node (node (lf 6715326495144419672198) (lf 7527109337371195686940) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 8633977046484216512566) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520355377184) (lf 8781650052977196253192) (lf 193520355377184) (lf 193520355377184)) (node (lf 3277119) (lf 8560081975002093977638) (lf 3277119) (lf 3277119))) (node (node (lf 87971467575444) (lf 981884780365135912) (lf 87971467575444) (lf 87971467575444)) (node (lf 1630279) (lf 125358016593996) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8560289126291302236172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506547) (lf 999913478834339920) (lf 3506547) (lf 3506547)))) (node (node (node (lf 900803498022609030) (lf 13690830859) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 88859811084653856798556166) (lf 112161729380396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027432077) (lf 1026940569861783642) (lf 14027432077) (lf 14027432077)) (node (lf 991349) (lf 118759605059606) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 10201251864) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 981894675969933364) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 828752500516749320) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 1071957877122252832) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007063) (lf 8633977032190565351452) (lf 119309428007063) (lf 119309428007063)) (node (lf 172627285393434) (lf 109963645616186) (lf 172627285393434) (lf 172627285393434)) (node (lf 15772442787) (lf 828744804203675660) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 8560199068592405823526) (lf 3342667) (lf 3342667))) (node (node (lf 10805829783) (lf 704552) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 126458467762266) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542600) (lf 828752501322055700) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506557) (lf 1044953873557291070) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 155659) (lf 954846692946640920) (lf 999917878491463760) (lf 155659)) (node (lf 88521290481808) (lf 1035944469373550632) (lf 88521290481808) (lf 88521290481808)) (node (lf 128106595147913) (lf 8634103157169387765832) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 972881983049285652) (lf 7315497005) (lf 7315497005))) (node (node (lf 385041) (lf 954873081225707592) (lf 385041) (lf 385041)) (node (lf 57727112224777) (lf 918828890037256236) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 7453115184498247565320) (lf 14966972615) (lf 14966972615)) (node (lf 206716307144808) (lf 6051252716781923729434) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 46732801155093) (lf 85767678656540) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 128649974693940) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 855785093397463048) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 972868789983297572) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 8634103132980131954716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 860289795624386718) (lf 8043735281518988918842) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029808365607) (lf 7674584201973245181964) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440987) (lf 7674737344151785357360) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 116557292929064) (lf 2483101701) (lf 2483101701)) (node (lf 24741763391523) (lf 128650914381864) (lf 24741763391523) (lf 24741763391523)) (node (lf 99740291233317385855918090) (lf 8634103159368411021388) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1076488969238724782) (lf 7305604289999667413014) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433759) (lf 9060679766) (lf 1433759) (lf 1433759)) (node (lf 128655344124076) (lf 1035922480349102124) (lf 128655344124076) (lf 128655344124076)) (node (lf 14027399313) (lf 8559955857719852957704) (lf 14027399313) (lf 14027399313)) (node (lf 3350935) (lf 8191210137324945391642) (lf 3350935) (lf 3350935))) (node (node (lf 47830836387863) (lf 85767678754844) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 112162400469046) (lf 105015777091751) (lf 105015777091751)) (node (lf 778319) (lf 8560181037701221892104) (lf 778319) (lf 778319)) (node (lf 3473717) (lf 8191246171619522560036) (lf 3473717) (lf 3473717))) (node (node (lf 1286173) (lf 100059182432296) (lf 1286173) (lf 1286173)) (node (lf 14295867587) (lf 1053944575440011322) (lf 14295867587) (lf 14295867587)) (node (lf 131407143526599) (lf 7305766414088694906892) (lf 131407143526599) (lf 131407143526599)) (node (lf 3441003) (lf 1071961177267748926) (lf 3441003) (lf 3441003)))) (node (node (node (lf 40134926016521) (lf 125351036878855) (lf 40134926016521) (lf 40134926016521)) (node (lf 125355869642914) (lf 8633895976193365557292) (lf 125355869642914) (lf 125355869642914)) (node (lf 1053962173398212802) (lf 1053958869091172436) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 974899) (lf 7674593214670058078230) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 94568200896536) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 13422362676) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 6493974564656153624584) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 8191102054232423186464) (lf 3162383) (lf 3162383))) (node (node (lf 819742003734659206) (lf 8633913981795782049820) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 8412670160794827784246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 6051198665889813790732) (lf 7181475939) (lf 7181475939)) (node (lf 3457347) (lf 936849888703545382) (lf 3457347) (lf 3457347))) (node (node (lf 1302559) (lf 900822184887795752) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 14227783764) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498665) (lf 7305586274501646270484) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424633) (lf 130856380727406) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1155085) (lf 1106006) (lf 1155085) (lf 1155085)) (node (lf 100617059360931) (lf 125355869110316) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465223) (lf 8634112179761805312100) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 8191210135125922136086) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 10201530392) (lf 3422740499) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 954875276826345524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419007622332438) (lf 8560027915313891016712) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326231) (lf 7674737335355692335136) (lf 3326231) (lf 3326231))) (node (node (lf 101715094446217) (lf 8633995046589074866204) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466155454618) (lf 119859250413626) (lf 104466155454618) (lf 104466155454618)) (node (lf 59930430971941) (lf 8559964867118130970636) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178833) (lf 8560226090190170095654) (lf 3178833) (lf 3178833))) (node (node (lf 12819095707) (lf 15704342568) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 128658162139236) (lf 1646665) (lf 1646665)) (node (lf 59930565173323) (lf 7305658332095684329492) (lf 59930565173323) (lf 59930565173323)) (node (lf 3408255) (lf 8560199086184591867974) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548883) (lf 85764591550471) (lf 1044957173837004894) (lf 548883)) (node (lf 3422871587) (lf 125351037157416) (lf 3422871587) (lf 3422871587)) (node (lf 15638143177) (lf 1053952272021405768) (lf 15638143177) (lf 15638143177)) (node (lf 61030076833839) (lf 8560181044298291658772) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385031) (lf 1035937874518523976) (lf 385031) (lf 385031)) (node (lf 10920940892388331913224) (lf 8634031084182186917932) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1712209) (lf 8559919828922833928200) (lf 1712209) (lf 1712209)) (node (lf 210014640652382) (lf 972865490777276442) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 86321931657363) (lf 774704901304713244) (lf 86321931657363) (lf 86321931657363)) (node (lf 29140480991253) (lf 1053962166686400564) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 118759604944904) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375401) (lf 7674638258362913259556) (lf 3375401) (lf 3375401))) (node (node (lf 120407194837147) (lf 94561490010152) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630403) (lf 954865383637680186) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798918) (lf 7305658327697637818380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375457) (lf 7674755358550294872112) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1105927) (lf 9060679720) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 918828887084269612) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206509478091) (lf 1053954471044661324) (lf 129206509478091) (lf 129206509478091)) (node (lf 1958097) (lf 7010483406417541988374) (lf 1958097) (lf 1958097))) (node (node (lf 1187857) (lf 126452897874022) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 954863182198259764) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 828744803935240200) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 8560181047596826542106) (lf 3178761) (lf 3178761))) (node (node (lf 84023517438318590189256710) (lf 85769960456220) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669479) (lf 125356540198966) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610177917086) (lf 8560199052099731406856) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424567) (lf 999917875538673700) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 119852807651368) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609417) (lf 119860189937736) (lf 15369609417) (lf 15369609417)) (node (lf 135805726941351) (lf 8191246158425383026700) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244399) (lf 999907981276201030) (lf 3244399) (lf 3244399)))) (node (node (node (lf 79791760605864921497911300) (lf 12214919222) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56627600613411) (lf 7527109346167288709164) (lf 56627600613411) (lf 56627600613411)) (node (lf 59928820162573) (lf 119854821228630) (lf 59928820162573) (lf 59928820162573)) (node (lf 13651122103079349665842) (lf 7305703369191469744150) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456905) (lf 1026904284635496472) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 14630469684) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650685304852) (lf 7453205256490795139080) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3293455) (lf 7674638256163890004000) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768329) (lf 10469687324) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515702) (lf 1026920777310191670) (lf 1515702) (lf 1515702)) (node (lf 15504023779) (lf 7010429357724455305228) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 1071957877524906022) (lf 3260743) (lf 3260743))) (node (node (lf 6375612447) (lf 981886979388424232) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 128657088397396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 828747003763834900) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539321) (lf 7453376422963449479230) (lf 3539321) (lf 3539321)))) (node (node (node (lf 81000833945388945089052676) (lf 15301640199) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035923583015338118) (lf 7527172396562072010796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 666609718516678668) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 8560181045397803286550) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 8412670144302153367576) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 1035940071326974004) (lf 11879702701) (lf 11879702701)) (node (lf 119311240331416) (lf 7453232278088559411208) (lf 119311240331416) (lf 119311240331416)) (node (lf 3277083) (lf 7674755349754201849888) (lf 3277083) (lf 3277083))) (node (node (lf 119307817394313) (lf 8412670146501176623132) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341807) (lf 12483231802) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426148) (lf 972862191302819852) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375445) (lf 1071975469710950438) (lf 3375445) (lf 3375445))) (node (node (lf 14966841503) (lf 1026930672914726952) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874249) (lf 8412634141893413404744) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630362445917470794) (lf 828759098391920660) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 83571943604235) (lf 8560226107782356140102) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 1335431) (lf 1053928083772227612) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 1035947767908483112) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 8486457149184428113996) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927727) (lf 8560226080294565445652) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723245044590002182) (lf 112159246434380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550774947) (lf 94566053756972) (lf 12550774947) (lf 12550774947)) (node (lf 5436416017) (lf 6124985639985762959368) (lf 5436416017) (lf 5436416017)) (node (lf 3162371) (lf 828753601236353050) (lf 3162371) (lf 3162371))) (node (node (lf 85772108734610) (lf 7527046286976412385308) (lf 85772108734610) (lf 85772108734610)) (node (lf 1387172460461588500) (lf 125352379449396) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122060489179290) (lf 7305766411889671651336) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178801) (lf 891813892295540772) (lf 3178801) (lf 3178801))) (node (node (lf 102815008776339) (lf 900814488306286632) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 8486484160886587736122) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 8191147079233580695564) (lf 128108608643271) (lf 128108608643271)) (node (lf 3514795) (lf 1044953872617766960) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 1105972) (lf 581639) (lf 581639)) (node (lf 55528894308389) (lf 1026915279751774252) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416439491) (lf 1053958868151484500) (lf 120410416439491) (lf 120410416439491)) (node (lf 1908913) (lf 8191075027137100775446) (lf 1908913) (lf 1908913))) (node (node (lf 5435957261) (lf 8043483061248158040088) (lf 5435957261) (lf 5435957261)) (node (lf 1351139264859242508) (lf 100063611633716) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5839151171) (lf 8191029983444245594120) (lf 5839151171) (lf 5839151171)) (node (lf 3293449) (lf 828752502127362080) (lf 3293449) (lf 3293449))) (node (node (lf 87421443301523) (lf 8486322014807327686684) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 7527172402059630149686) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610177917086) (lf 999917873659625480) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440955) (lf 828759099599880230) (lf 3440955) (lf 3440955))) (node (node (lf 88521223397517) (lf 12214255656) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358017413314) (lf 13422755912) (lf 125358017413314) (lf 125358017413314)) (node (lf 9076870068535266394278) (lf 8191291194421656813580) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3482023) (lf 118760813297738) (lf 3482023) (lf 3482023)))) (node (node (node (lf 83572548509830) (lf 12482723851) (lf 83572548509830) (lf 83572548509830)) (node (lf 30239724199971) (lf 8486340038001930223660) (lf 30239724199971) (lf 30239724199971)) (node (lf 1495254455284244492) (lf 126451891093590) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 1859795) (lf 855785094336987158) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 102264782405656) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 983092) (lf 16040468655) (lf 16040468655)) (node (lf 14564368533) (lf 8560009900915381501960) (lf 14564368533) (lf 14564368533)) (node (lf 3227925) (lf 936849888300892192) (lf 3227925) (lf 3227925))) (node (node (lf 101715631349911) (lf 128653330300956) (lf 101715631349911) (lf 101715631349911)) (node (lf 1515672) (lf 981884782378696758) (lf 1515672) (lf 1515672)) (node (lf 15772475619) (lf 972858892767887372) (lf 15772475619) (lf 15772475619)) (node (lf 3490121) (lf 972886382303821862) (lf 3490121) (lf 3490121))) (node (node (lf 4228112407) (lf 102262634922024) (lf 4228112407) (lf 4228112407)) (node (lf 127007083520195) (lf 15435874390) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257893) (lf 7674566191972782178324) (lf 15638257893) (lf 15638257893)) (node (lf 3391869) (lf 972888582937722942) (lf 3391869) (lf 3391869)))) (node (node (node (lf 112710479126669) (lf 15435874315) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663461) (lf 8486403088396713525292) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 5460866824533992112136) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 972891878788300822) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 981868287690981400) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 981901273039798324) (lf 3691421747) (lf 3691421747)) (node (lf 119311240331416) (lf 8560036922513145774088) (lf 119311240331416) (lf 119311240331416)) (node (lf 3178785) (lf 8560226086891635212320) (lf 3178785) (lf 3178785))) (node (node (lf 7969714099905612644488) (lf 981870486714236956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11732412989545260630046) (lf 8633977048683239768122) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15638241445) (lf 828750301761896460) (lf 15638241445) (lf 15638241445)) (node (lf 3490133) (lf 891813893100847152) (lf 3490133) (lf 3490133))) (node (node (lf 2214830097) (lf 954875276826345512) (lf 2214830097) (lf 2214830097)) (node (lf 14027399367) (lf 8043735289215570313288) (lf 14027399367) (lf 14027399367)) (node (lf 16040943819) (lf 855785094202769428) (lf 16040943819) (lf 16040943819)) (node (lf 9060401163) (lf 1071975471858434118) (lf 9060401163) (lf 9060401163)))))) (node (node (node (node (node (lf 155653) (lf 837753102634795032) (lf 999917878088810570) (lf 155653)) (node (lf 725166411895472272) (lf 112158239719464) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 114912455614601) (lf 8634058121173113978952) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742765) (lf 1044936278552674324) (lf 7315742765) (lf 7315742765))) (node (node (lf 112161729937549) (lf 1106040) (lf 112161729937549) (lf 112161729937549)) (node (lf 57727112241161) (lf 8043699245025388494892) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893198023) (lf 6493884492663606050824) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583272) (lf 1071975468637208598) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004465171) (lf 10469310492) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691405347) (lf 119852807929908) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275530) (lf 972874285662470152) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195173) (lf 828753601907441700) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 1269787) (lf 1269787)) (node (lf 105015844192414) (lf 8633995063081749282874) (lf 105015844192414) (lf 105015844192414)) (node (lf 61029942616103) (lf 8560009903114404757516) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490135) (lf 1071957878195994672) (lf 3490135) (lf 3490135)))) (node (node (node (lf 106663500726406) (lf 327691) (lf 106663500726406) (lf 106663500726406)) (node (lf 1466531) (lf 125352379449384) (lf 1466531) (lf 1466531)) (node (lf 58829979623499) (lf 8412697194487219961932) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 5903651740395191353366) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302663) (lf 116557293224020) (lf 1302663) (lf 1302663)) (node (lf 15772115107) (lf 8634103141776224976940) (lf 15772115107) (lf 15772115107)) (node (lf 14027432137) (lf 7674512142180183867400) (lf 14027432137) (lf 14027432137)) (node (lf 3260675) (lf 118759605092378) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 774704905868115996) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 8412553067204515938358) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778331) (lf 7674737322161552801800) (lf 778331) (lf 778331)) (node (lf 3375413) (lf 7305766427282834440228) (lf 3375413) (lf 3375413))) (node (node (lf 981871590655615122) (lf 1035922479140667432) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 13758963907) (lf 1026922977675739194) (lf 13758963907) (lf 13758963907)) (node (lf 135805324288199) (lf 118759604977676) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457383) (lf 118760007991358) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122313) (lf 5771788295) (lf 1122313) (lf 1122313)) (node (lf 11544076450) (lf 7822239236948668891180) (lf 11544076450) (lf 11544076450)) (node (lf 1053955576194228418) (lf 8634103163766457532500) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 958547) (lf 972867689532129302) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 10200875032) (lf 5436088337) (lf 5436088337)) (node (lf 96768634421388) (lf 1026922976333217844) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916739) (lf 8191047997842755108872) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 828753601639006240) (lf 3260685) (lf 3260685))) (node (node (lf 711652314142883974) (lf 8043618171436002656284) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7010591510958326464662) (lf 8633995060882726027318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23622975520) (lf 5534689831825006821388) (lf 23622975520) (lf 23622975520)) (node (lf 3309887) (lf 855785095410728998) (lf 3309887) (lf 3309887))) (node (node (lf 87971467575436) (lf 1026920777309929512) (lf 87971467575436) (lf 87971467575436)) (node (lf 47833655337027) (lf 126457528238156) (lf 47833655337027) (lf 47833655337027)) (node (lf 1908841) (lf 8781695091172493295628) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 1044949475108126800) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106507) (lf 14227767303) (lf 106507) (lf 106507)) (node (lf 88859811120682653817520134) (lf 116559775957036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114362968260748) (lf 8634112174264247173210) (lf 114362968260748) (lf 114362968260748)) (node (lf 958565) (lf 999900282413105174) (lf 958565) (lf 958565))) (node (node (lf 3422724115) (lf 125354526933016) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 1035937872303685684) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 7305649318299359805448) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227927) (lf 7305766425083811184672) (lf 3227927) (lf 3227927))) (node (node (lf 88520954912905) (lf 900805695434719260) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819325107) (lf 112162668904506) (lf 12819325107) (lf 12819325107)) (node (lf 1876069) (lf 7305586270103599759372) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 8781559997477323096102) (lf 3391821) (lf 3391821))) (node (node (lf 12819112095) (lf 14630469672) (lf 12819112095) (lf 12819112095)) (node (lf 1035937878814244998) (lf 128657491050586) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 7674584206371291693076) (lf 1925227) (lf 1925227)) (node (lf 3539325) (lf 7674755370644922777670) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286731) (lf 83571944112152) (lf 1044953874765250640) (lf 286731)) (node (lf 88521156264080) (lf 1053958868151468072) (lf 88521156264080) (lf 88521156264080)) (node (lf 14564335817) (lf 1026930674257133640) (lf 14564335817) (lf 14564335817)) (node (lf 13429720636300764741676) (lf 7674737328758622568468) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 647185) (lf 109960223178824) (lf 647185) (lf 647185)) (node (lf 57727649128457) (lf 954857684774584364) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714439) (lf 7674476113383164837896) (lf 16040714439) (lf 16040714439)) (node (lf 958573) (lf 828750302701420570) (lf 958573) (lf 958573))) (node (node (lf 29139004465157) (lf 981870486713860124) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824099) (lf 8053768244) (lf 12550824099) (lf 12550824099)) (node (lf 12765570287405265141786) (lf 891813890416492552) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260711) (lf 8560036937906308562980) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897410068490) (lf 1026906485001322524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 8412670162993851039802) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 972867688861040652) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473755) (lf 972886382974910512) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409392645) (lf 9060401192) (lf 1409392645) (lf 1409392645)) (node (lf 29139809902627) (lf 819749693805723692) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291233317385788735498) (lf 1026932873280389196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958121) (lf 972862191973908502) (lf 1958121) (lf 1958121))) (node (node (lf 1695903) (lf 1026940570868416602) (lf 1695903) (lf 1695903)) (node (lf 128655344107682) (lf 1053936878858616876) (lf 128655344107682) (lf 128655344107682)) (node (lf 941365585509941392) (lf 8781316786604770230280) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3514795) (lf 7453376403172240179226) (lf 3514795) (lf 3514795))) (node (node (lf 47832447000599) (lf 1026906483658752028) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 116560447045686) (lf 105015777091735) (lf 105015777091735)) (node (lf 778271) (lf 7674755336560062316552) (lf 778271) (lf 778271)) (node (lf 3506485) (lf 8560181053094384680996) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236565) (lf 426024) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369609411) (lf 112163608428616) (lf 15369609411) (lf 15369609411)) (node (lf 131407143526567) (lf 7453376395475658784780) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457387) (lf 909835988728627270) (lf 3457387) (lf 3457387)))) (node (node (node (lf 40134926082057) (lf 125353386082356) (lf 40134926082057) (lf 40134926082057)) (node (lf 15302230181) (lf 819749698234925100) (lf 15302230181) (lf 15302230181)) (node (lf 1679437) (lf 1026940568519524438) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 972868789043773462) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 7527046284777389129752) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 13690830900) (lf 7449485359) (lf 7449485359)) (node (lf 981901281160872082) (lf 828750301493461000) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211535) (lf 8560036935707285307424) (lf 3211535) (lf 3211535))) (node (node (lf 1253401) (lf 109961632350236) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 8486457137089800208438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 6124985642184786214924) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 118759605190694) (lf 3162439) (lf 3162439))) (node (node (lf 2214846491) (lf 918836583665713192) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 119860995244116) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 7674521155976508391444) (lf 66527500755017) (lf 66527500755017)) (node (lf 3449251) (lf 1044957171689521246) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143932933) (lf 704523) (lf 42333143932933) (lf 42333143932933)) (node (lf 127005875298467) (lf 126455380754476) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 1035953266674679908) (lf 6376005711) (lf 6376005711)) (node (lf 991351) (lf 7674737329858134196246) (lf 991351) (lf 991351))) (node (node (lf 5570224147) (lf 8043681219631762702360) (lf 5570224147) (lf 5570224147)) (node (lf 11215841098488869093392) (lf 112155958018100) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104422856248573974) (lf 6494001586253917896712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162395) (lf 972886381901168672) (lf 3162395) (lf 3162395))) (node (node (lf 119307280490633) (lf 918820093944234012) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 125356808634426) (lf 1564735) (lf 1564735)) (node (lf 13134604257418583777378) (lf 828747003226963980) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3211601) (lf 8781587019075087368230) (lf 3211601) (lf 3211601))) (node (node (lf 14966579355) (lf 983080) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 15301804132) (lf 57729796874311) (lf 57729796874311)) (node (lf 13355938164705535475786) (lf 7674593213570546450452) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3441023) (lf 8781560015069509140550) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548899) (lf 819740903148535836) (lf 1071978771601277022) (lf 548899)) (node (lf 6644097059) (lf 126450683002920) (lf 6644097059) (lf 6644097059)) (node (lf 14564270217) (lf 954875276960628812) (lf 14564270217) (lf 14564270217)) (node (lf 7449960527) (lf 7674755343157132083220) (lf 7449960527) (lf 7449960527))) (node (node (lf 385055) (lf 1053952271081603079) (lf 385055) (lf 385055)) (node (lf 11745468579) (lf 954857687056285740) (lf 11745468579) (lf 11745468579)) (node (lf 5436465225) (lf 5534689829625983565832) (lf 5436465225) (lf 5436465225)) (node (lf 210014640652350) (lf 8191075029336124031002) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117108257235091) (lf 6715389547731715719196) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387172460461703204) (lf 119854821228596) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120410684874907) (lf 999900281473581064) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457321) (lf 972874287541518372) (lf 3457321) (lf 3457321))) (node (node (lf 102814874558611) (lf 819749693805658152) (lf 102814874558611) (lf 102814874558611)) (node (lf 1663171) (lf 1026922976333447226) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118798886) (lf 7674593209172499939340) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408225) (lf 972891880533131312) (lf 3408225) (lf 3408225)))) (node (node (node (lf 73735) (lf 11543085067) (lf 73735) (lf 73735)) (node (lf 24741763391493) (lf 954857684640104492) (lf 24741763391493) (lf 24741763391493)) (node (lf 120410282221763) (lf 981901273039814740) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958065) (lf 7305631311597431685142) (lf 1958065) (lf 1958065))) (node (node (lf 1140957193) (lf 702645107438092312) (lf 1140957193) (lf 1140957193)) (node (lf 59926672416805) (lf 100061329932340) (lf 59926672416805) (lf 59926672416805)) (node (lf 5704933443) (lf 7305586267904576503816) (lf 5704933443) (lf 5704933443)) (node (lf 3211529) (lf 999917874867585050) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546404981246148614) (lf 100066027552796) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 126456051843126) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967062686) (lf 972891877848776712) (lf 14967062686) (lf 14967062686)) (node (lf 3522871) (lf 1044953871812460580) (lf 3522871) (lf 3522871))) (node (node (lf 1279039888305635348) (lf 126450682724392) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15369674953) (lf 125357748158536) (lf 15369674953) (lf 15369674953)) (node (lf 131407143297191) (lf 8560181039900245147660) (lf 131407143297191) (lf 131407143297191)) (node (lf 3285391) (lf 1044943977549987910) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605869319544422404) (lf 12214255627) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 7822257251347178405932) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495254455284244554) (lf 1035953265466703958) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 2023651) (lf 7674638250666331865110) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 1035911484024455192) (lf 14026940553) (lf 14026940553)) (node (lf 1450159) (lf 15301640244) (lf 1450159) (lf 1450159)) (node (lf 186924762046484) (lf 7674566185375712411656) (lf 186924762046484) (lf 186924762046484)) (node (lf 3326223) (lf 8560081971703559094304) (lf 3326223) (lf 3326223))) (node (node (lf 18143619751945) (lf 119857237147676) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416630936) (lf 1053942375477067830) (lf 12416630936) (lf 12416630936)) (node (lf 15772459235) (lf 7305577262904345001996) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 7305766428382346068006) (lf 3293511) (lf 3293511))) (node (node (lf 2080595991) (lf 1026922976333217832) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821732469624815622) (lf 14228062292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 972862191839690772) (lf 66527500738601) (lf 66527500738601)) (node (lf 3187075) (lf 7674737351848366751806) (lf 3187075) (lf 3187075)))) (node (node (node (lf 81000834017446539126980612) (lf 15301927012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981061849222) (lf 7822320301741961707564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 936830094205911060) (lf 7449731147) (lf 7449731147)) (node (lf 974951) (lf 7674755344256643710998) (lf 974951) (lf 974951))) (node (node (lf 14161191059) (lf 8486457120597125791768) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 1053954470104891444) (lf 11879686289) (lf 11879686289)) (node (lf 14564360344) (lf 7674593206973476683784) (lf 14564360344) (lf 14564360344)) (node (lf 3326235) (lf 972888580924456992) (lf 3326235) (lf 3326235))) (node (node (lf 119309428072601) (lf 8486457122796149047324) (lf 119309428072601) (lf 119309428072601)) (node (lf 4228341791) (lf 7527172404258653405242) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418583777316) (lf 6051252709085342334988) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3391829) (lf 8560289140584953397286) (lf 3391829) (lf 3391829))) (node (node (lf 1318945) (lf 1035937872303685672) (lf 1318945) (lf 1318945)) (node (lf 1477237857751474246) (lf 8486421118188385828936) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1630363545429098570) (lf 7305703368091958116372) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 9060024331) (lf 8781587036667273412678) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 1597575) (lf 85770967646236) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 1053962166686400552) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906121) (lf 8634031101774372962380) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503516619794991923246) (lf 8781587009179482718228) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 116557292945492) (lf 1187975) (lf 1187975)) (node (lf 15772000419) (lf 8412697176895033917484) (lf 15772000419) (lf 15772000419)) (node (lf 12396576851988690042896) (lf 6493920521460625080328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3187075) (lf 7305658335394219212826) (lf 3187075) (lf 3187075))) (node (node (lf 954848893111279762) (lf 774704903586414620) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1499191) (lf 126451891093556) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 7674701293364533772296) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211569) (lf 936849888569327652) (lf 3211569) (lf 3211569))) (node (node (lf 120407194820755) (lf 918828887084204072) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161600707) (lf 8634058113476532584506) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 8560081960708442816524) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391845) (lf 1071975470382039088) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 425995) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 1035922479140732972) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509461699) (lf 116556286312532) (lf 129206509461699) (lf 129206509461699)) (node (lf 15638077617) (lf 8560009908611962896406) (lf 15638077617) (lf 15638077617))) (node (node (lf 2214731785) (lf 8412417942723020161048) (lf 2214731785) (lf 2214731785)) (node (lf 11879686309) (lf 12482723892) (lf 11879686309) (lf 11879686309)) (node (lf 5839151123) (lf 8559964864919107715080) (lf 5839151123) (lf 5839151123)) (node (lf 3326217) (lf 7010501426313609642016) (lf 3326217) (lf 3326217))) (node (node (lf 100615582834835) (lf 819740902141902876) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 7822320307239519846454) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376005665) (lf 1044953869933412360) (lf 6376005665) (lf 6376005665)) (node (lf 3506491) (lf 7305703377987562766374) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 900819985864507432) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358554284226) (lf 116561923440716) (lf 125358554284226) (lf 125358554284226)) (node (lf 8781695141208057757862) (lf 8560226075896518934540) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359091) (lf 999910180299456586) (lf 3359091) (lf 3359091)))) (node (node (node (lf 900803498022609030) (lf 13422878792) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 56628540137507) (lf 8633913990591875072044) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027432139) (lf 128650914381910) (lf 14027432139) (lf 14027432139)) (node (lf 1859763) (lf 891813891356016662) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252833928) (lf 109961363914776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433767) (lf 918844280247222324) (lf 1433767) (lf 1433767)) (node (lf 118761551708308) (lf 8781370829800298774536) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277077) (lf 118759605141536) (lf 3277077) (lf 3277077))) (node (node (lf 119307817394327) (lf 10469965852) (lf 119307817394327) (lf 119307817394327)) (node (lf 1531963) (lf 8486529194683838267446) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 8191020978444014092300) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 8191246172719034187814) (lf 3162443) (lf 3162443))) (node (node (lf 6375596055) (lf 13422362664) (lf 6375596055) (lf 6375596055)) (node (lf 127007486189767) (lf 15704342614) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659657) (lf 972865490374623252) (lf 128108608659657) (lf 128108608659657)) (node (lf 3416479) (lf 972891881472655422) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112711552868493) (lf 15704342535) (lf 112711552868493) (lf 112711552868493)) (node (lf 22542605918217) (lf 8633977040986658373676) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 5534653800828964536328) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 8191291199919214952470) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1026904285978066968) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1026937269984591924) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 8781397851398063046664) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 999917875270238240) (lf 3211553) (lf 3211553))) (node (node (lf 7969822190145161576596) (lf 1026906483659030556) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911309487) (lf 900822188109135930) (lf 105015911309487) (lf 105015911309487)) (node (lf 127558718603428) (lf 7305631306099873546252) (lf 127558718603428) (lf 127558718603428)) (node (lf 3539285) (lf 936849889374634032) (lf 3539285) (lf 3539285))) (node (node (lf 10625473221738958618640) (lf 112155958018088) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564270279) (lf 8486457146985404858440) (lf 14564270279) (lf 14564270279)) (node (lf 15772442827) (lf 891813891221798932) (lf 15772442827) (lf 15772442827)) (node (lf 9060679691) (lf 8560289158177139441734) (lf 9060679691) (lf 9060679691)))))) (node (node (node (node (node (lf 286725) (lf 10201653272) (lf 1044953874362597450) (lf 286725)) (node (lf 88521290514584) (lf 116554004594728) (lf 88521290514584) (lf 88521290514584)) (node (lf 128107668906183) (lf 981894677983346760) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693645) (lf 1071957876316946452) (lf 7315693645) (lf 7315693645))) (node (node (lf 112161730035853) (lf 983051) (lf 112161730035853) (lf 112161730035853)) (node (lf 26940786647049) (lf 8412634126500250615852) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 828739306377019400) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583272) (lf 8560289131788860375062) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004497941) (lf 900805692213231644) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550856883) (lf 125351037157428) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275482) (lf 8191147077034557440008) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309861) (lf 7305658340891777351716) (lf 3309861) (lf 3309861))) (node (node (lf 50031738724379) (lf 8634058096983858167836) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844126878) (lf 918836586618650682) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731273252903) (lf 6125057699778824273932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 7305766433879904206896) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 109960223064104) (lf 872488965) (lf 872488965)) (node (lf 1859747) (lf 1053968763756265512) (lf 1859747) (lf 1859747)) (node (lf 99739700883462732043010058) (lf 8634058123372137234508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 828747003898052630) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 119855827861590) (lf 1433735) (lf 1433735)) (node (lf 102266259734690) (lf 1026915281094344748) (lf 102266259734690) (lf 102266259734690)) (node (lf 114912724066449) (lf 972858892499451912) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293443) (lf 999900282681540634) (lf 3293443) (lf 3293443))) (node (node (lf 30238247673875) (lf 10469408796) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957927) (lf 8633913996089433210934) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 972886380290555912) (lf 778327) (lf 778327)) (node (lf 3391797) (lf 7674737337554715590692) (lf 3391797) (lf 3391797))) (node (node (lf 981886983952629915) (lf 1053936877918584872) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14295834819) (lf 8634112156672061128762) (lf 14295834819) (lf 14295834819)) (node (lf 135805324288167) (lf 999900281742016524) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359083) (lf 999903583229689918) (lf 3359083) (lf 3359083)))) (node (node (node (lf 22541666164741) (lf 9060401204) (lf 22541666164741) (lf 22541666164741)) (node (lf 125355869642914) (lf 8043600165833586163756) (lf 125355869642914) (lf 125355869642914)) (node (lf 1053962173398221003) (lf 1026937271326900308) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 974947) (lf 828753600967917590) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 83570937102360) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 1035930175722176564) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 6051252706886319079432) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 7305658338692754096160) (lf 3293453) (lf 3293453))) (node (node (lf 819738705199775878) (lf 8412553052910864777244) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 918834387595395126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859683) (lf 5682263784414951669772) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 891813892429758502) (lf 3350935) (lf 3350935))) (node (node (lf 86321998758028) (lf 1035927976698888232) (lf 86321998758028) (lf 86321998758028)) (node (lf 56629748359235) (lf 128656551526476) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755045) (lf 6124994653782087483412) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375481) (lf 122060287705182) (lf 3375481) (lf 3375481)))) (node (node (node (lf 221195) (lf 14228185172) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 11543429164) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695823) (lf 1035947769116541018) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 1044936278686892054) (lf 958549) (lf 958549))) (node (node (lf 5570207763) (lf 126454038577176) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 1053952271081603124) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 7674584199774221926408) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277079) (lf 972881983854592032) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349909) (lf 8412634117704157593628) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819325083) (lf 116560715481146) (lf 12819325083) (lf 12819325083)) (node (lf 57731139264549) (lf 7674521151578461880332) (lf 57731139264549) (lf 57731139264549)) (node (lf 3457357) (lf 972891879862042662) (lf 3457357) (lf 3457357))) (node (node (lf 14966595743) (lf 15301640232) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177416278150) (lf 14630715482) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030211084387) (lf 6494001592850987663380) (lf 61030211084387) (lf 61030211084387)) (node (lf 3359103) (lf 972888583474593862) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548875) (lf 981868290710913048) (lf 1071975472529522768) (lf 548875)) (node (lf 1335331) (lf 116556286296104) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 8634112164368642523208) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 972886381095862292) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 981894678989979720) (lf 253963) (lf 253963)) (node (lf 10920940892388331929636) (lf 8412670155297269645356) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040845519) (lf 972854494452875272) (lf 16040845519) (lf 16040845519)) (node (lf 25502318700) (lf 7010483408616565243930) (lf 25502318700) (lf 25502318700))) (node (node (lf 46732801187861) (lf 1035913683047612444) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 1026940568519524404) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 909828288926007304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 828759099465662500) (lf 3309863) (lf 3309863))) (node (node (lf 87421711769747) (lf 8634112140179386712092) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 8486457139288823463994) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 6494001588452941152268) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 8191246178216592326704) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 125353386082344) (lf 2483134469) (lf 2483134469)) (node (lf 55528088969251) (lf 11543150636) (lf 55528088969251) (lf 55528088969251)) (node (lf 113813212455107) (lf 8634112166567665778764) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040927441) (lf 8191048005539336503318) (lf 16040927441) (lf 16040927441))) (node (node (lf 1695919) (lf 119855828107354) (lf 1695919) (lf 1695919)) (node (lf 128655344124066) (lf 837769590141796404) (lf 128655344124066) (lf 128655344124066)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 7674737332057157451802) (lf 3547567) (lf 3547567))) (node (node (lf 47832447049751) (lf 1035913683047710748) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505339063) (lf 12214517814) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376087639) (lf 972888579313844232) (lf 6376087639) (lf 6376087639)) (node (lf 3522869) (lf 972891879727824932) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236557) (lf 109955995041832) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369674947) (lf 116561655005256) (lf 15369674947) (lf 15369674947)) (node (lf 127008828350631) (lf 7674737324360576057356) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342701) (lf 936857586492899398) (lf 3342701) (lf 3342701)))) (node (node (node (lf 79790579942186610048679940) (lf 128651921014836) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 102266124582956) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 1035947767908483158) (lf 59928820162635) (lf 59928820162635)) (node (lf 811059) (lf 8191102048734865047574) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 8412490000317058220056) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 14227767348) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 7010483398720960593928) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 828759099197227040) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768341) (lf 112160655638556) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 8634031089679745056822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913024067) (lf 6493920523659648335884) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 999900283486847014) (lf 3211591) (lf 3211591))) (node (node (lf 2214846487) (lf 954865381221548072) (lf 2214846487) (lf 2214846487)) (node (lf 56630687883331) (lf 125358553464916) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500754985) (lf 972859992816402452) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473785) (lf 1071978769453793374) (lf 3473785) (lf 3473785)))) (node (node (node (lf 42334217805837) (lf 14630838362) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875364007) (lf 128654404042796) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 1053967665184194660) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 972886381230080022) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 8412634115505134338072) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 981896874993221684) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307448473) (lf 828753600028393480) (lf 119311307448473) (lf 119311307448473)) (node (lf 3195163) (lf 8191246169420499304480) (lf 3195163) (lf 3195163))) (node (node (lf 119309428007061) (lf 954848888681562140) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576148527) (lf 126456320278586) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 7305604284502109274124) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244369) (lf 999917875672891430) (lf 3244369) (lf 3244369))) (node (node (lf 12819095703) (lf 918844280247222312) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 15436021862) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545496281186) (lf 8191102047635353419796) (lf 1630363545496281186) (lf 1630363545496281186)) (node (lf 3506559) (lf 972891882009526342) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469212171) (lf 1071984269159415912) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 128649974693928) (lf 11208532131) (lf 11208532131)) (node (lf 15638012041) (lf 8043735291414593568844) (lf 15638012041) (lf 15638012041)) (node (lf 7449960495) (lf 8560199058696801173524) (lf 7449960495) (lf 7449960495))) (node (node (lf 647199) (lf 1053952273028038728) (lf 647199) (lf 647199)) (node (lf 12550791341) (lf 1026915279752052780) (lf 12550791341) (lf 12550791341)) (node (lf 5436448841) (lf 5682263782215928414216) (lf 5436448841) (lf 5436448841)) (node (lf 210014640521278) (lf 8560009910810986151962) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460461703188) (lf 1035953265466703924) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122060489244874) (lf 1044936277747367944) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391789) (lf 8560081973902582349860) (lf 3391789) (lf 3391789))) (node (node (lf 120407060603027) (lf 837764092583575592) (lf 120407060603027) (lf 120407060603027)) (node (lf 1728707) (lf 102262635151418) (lf 1728707) (lf 1728707)) (node (lf 108203214755541699262988326) (lf 8560036924712169029644) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440993) (lf 8560226095687728234544) (lf 3440993) (lf 3440993)))) (node (node (node (lf 188423) (lf 954857684640038919) (lf 188423) (lf 188423)) (node (lf 55528357437477) (lf 94563771777068) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206375243971) (lf 1026937269984608340) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040730801) (lf 7674566193072293806102) (lf 16040730801) (lf 16040730801))) (node (node (lf 2214731789) (lf 85772107743256) (lf 2214731789) (lf 2214731789)) (node (lf 59926672416781) (lf 1026920777309929524) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933395) (lf 7674521149379438624776) (lf 5704933395) (lf 5704933395)) (node (lf 3227913) (lf 6125057710773940551712) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279848181766) (lf 819740899860201500) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841255) (lf 128655075131446) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610177917086) (lf 8191291192222633558024) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359035) (lf 1071975469576732708) (lf 3359035) (lf 3359035))) (node (node (lf 1279038238836817932) (lf 8053489704) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369674957) (lf 126457259802696) (lf 15369674957) (lf 15369674957)) (node (lf 135805189808295) (lf 8781541968785162420236) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309935) (lf 1071965575314260038) (lf 3309935) (lf 3309935)))) (node (node (node (lf 79791760605869320014209030) (lf 900819990092513334) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 56628003282983) (lf 837764094462738476) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495239061920104460) (lf 1053967664244621398) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023635) (lf 972874286601994262) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 83570937200664) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 15435874356) (lf 11879702695) (lf 11879702695)) (node (lf 14564368595) (lf 972865489569316872) (lf 14564368595) (lf 14564368595)) (node (lf 3178773) (lf 855785095008075808) (lf 3178773) (lf 3178773))) (node (node (lf 88520954929301) (lf 125354795368476) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416630936) (lf 100063611895862) (lf 12416630936) (lf 12416630936)) (node (lf 15369789635) (lf 7453151215494289850380) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 7453376409769309945894) (lf 3342663) (lf 3342663))) (node (node (lf 4228112411) (lf 1035930175722176552) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 14630469718) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139051561) (lf 828750302298767380) (lf 57731139051561) (lf 57731139051561)) (node (lf 3219847) (lf 972886383914434622) (lf 3219847) (lf 3219847)))) (node (node (node (lf 81000834017453136398098442) (lf 15301640203) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1035927981531652230) (lf 900814489246040108) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 101166210785318) (lf 6375989319) (lf 6375989319)) (node (lf 974935) (lf 972888580253368342) (lf 974935) (lf 974935))) (node (node (lf 10403111059) (lf 8634031073187070640152) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 112158239719476) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311240331416) (lf 972868788104249352) (lf 119311240331416) (lf 119311240331416)) (node (lf 3440925) (lf 8560199065293870940192) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007049) (lf 8634031075386093895708) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309039) (lf 7822320309438543102010) (lf 4228309039) (lf 4228309039)) (node (lf 15638241507) (lf 6125039685380314759180) (lf 15638241507) (lf 15638241507)) (node (lf 3424597) (lf 8781650069469870669862) (lf 3424597) (lf 3424597))) (node (node (lf 2214846493) (lf 1053952271081603112) (lf 2214846493) (lf 2214846493)) (node (lf 1477237857281687560) (lf 8633995070778330677320) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 131407411962059) (lf 7674638249566820237332) (lf 131407411962059) (lf 131407411962059)) (node (lf 1105931) (lf 999917877820375110) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 1335443) (lf 9060122664) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 119854821228584) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769480) (lf 954875279242330188) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943847) (lf 999917874464931860) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302673) (lf 1026937272333533268) (lf 1302673) (lf 1302673)) (node (lf 15772115117) (lf 8634058105779951190060) (lf 15772115117) (lf 15772115117)) (node (lf 114912858317001) (lf 828743704423596040) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195139) (lf 7305703371390492999706) (lf 3195139) (lf 3195139))) (node (node (lf 116558434312338) (lf 8412490002516081475612) (lf 116558434312338) (lf 116558434312338)) (node (lf 30239992635415) (lf 128650914381876) (lf 30239992635415) (lf 30239992635415)) (node (lf 999919527894007962) (lf 972881982243979272) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244337) (lf 118759605174308) (lf 3244337) (lf 3244337))) (node (node (lf 120409073901723) (lf 954857684640038952) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 981886981401952314) (lf 15235342531) (lf 15235342531)) (node (lf 135805726957799) (lf 855785093665898508) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424613) (lf 891817192172601406) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 109960223064116) (lf 1237127) (lf 1237127)) (node (lf 55528894275589) (lf 1053936877918650412) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314800843) (lf 8412697198885266473044) (lf 129207314800843) (lf 129207314800843)) (node (lf 1712305) (lf 828752501456273430) (lf 1712305) (lf 1712305))) (node (node (lf 3288473609) (lf 8486204919017992585240) (lf 3288473609) (lf 3288473609)) (node (lf 11879686285) (lf 900822184887795764) (lf 11879686285) (lf 11879686285)) (node (lf 6107586627) (lf 5903651732698609958920) (lf 6107586627) (lf 6107586627)) (node (lf 3178765) (lf 7305649331493499338784) (lf 3178765) (lf 3178765))) (node (node (lf 100615985504407) (lf 102265050841116) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 900819986804178998) (lf 135802505322663) (lf 135802505322663)) (node (lf 23623090256) (lf 1071975467697684488) (lf 23623090256) (lf 23623090256)) (node (lf 3522875) (lf 7674638259462424887334) (lf 3522875) (lf 3522875))) (node (node (lf 88521223348365) (lf 918834384642424872) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358554316994) (lf 13690912844) (lf 125358554316994) (lf 125358554316994)) (node (lf 9076843046387410583718) (lf 999917873928060940) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391859) (lf 1044946176573243466) (lf 3391859) (lf 3391859)))) (node (node (node (lf 109960827576454) (lf 13690830855) (lf 109960827576454) (lf 109960827576454)) (node (lf 56628540203047) (lf 837764096744439852) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 8486529214475047567450) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 909828289865531414) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 112160387203096) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 954873077803057204) (lf 1564847) (lf 1564847)) (node (lf 52232641470535) (lf 6125057697579801018376) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293461) (lf 999900283084193824) (lf 3293461) (lf 3293461))) (node (node (lf 101715094462601) (lf 8043681221830785957916) (lf 101715094462601) (lf 101715094462601)) (node (lf 172627486793778) (lf 8634103147273783115830) (lf 172627486793778) (lf 172627486793778)) (node (lf 15504007331) (lf 8559955859918876213260) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 8560181054193896308774) (lf 3195211) (lf 3195211))) (node (node (lf 6375858207) (lf 13690830888) (lf 6375858207) (lf 6375858207)) (node (lf 127007486173379) (lf 983126) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257865) (lf 8191075026037589147668) (lf 15638257865) (lf 15638257865)) (node (lf 3441021) (lf 8560226103384309628990) (lf 3441021) (lf 3441021)))) (node (node (node (lf 112711552966797) (lf 15704580202) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112241189) (lf 900814491527741484) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448519) (lf 5682227753418909384712) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 8560226081394077073430) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 774704900767809564) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 1035944469373550644) (lf 3557187619) (lf 3557187619)) (node (lf 52232909905995) (lf 828759097586614280) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244321) (lf 1044953871544025120) (lf 3244321) (lf 3244321))) (node (node (lf 7969822186296669536392) (lf 1035913683047989276) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911309471) (lf 7822338323837052616762) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 7453205258689818394636) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 118759605272624) (lf 3359063) (lf 3359063))) (node (node (lf 88521357631641) (lf 1026932871938015272) (lf 88521357631641) (lf 88521357631641)) (node (lf 15638012103) (lf 8634031099575349706824) (lf 15638012103) (lf 15638012103)) (node (lf 130857656139978) (lf 936849887495585812) (lf 130857656139978) (lf 130857656139978)) (node (lf 702645113813434392) (lf 8781650087062056714310) (lf 702645113813434392) (lf 702645113813434392)))))) (node (node (node (node (node (lf 548869) (lf 900803497418096664) (lf 8781695125257353756746) (lf 548869)) (node (lf 88521290514576) (lf 981901273039798312) (lf 88521290514576) (lf 88521290514576)) (node (lf 119310502125705) (lf 8486529204579442917448) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693613) (lf 7674701299961603538964) (lf 7315693613) (lf 7315693613))) (node (node (lf 253969) (lf 918844284206678088) (lf 253969) (lf 253969)) (node (lf 57727649128485) (lf 8633995055385167888428) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714443) (lf 7305541231908302716936) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161204) (lf 8781695096670051434518) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46731190542357) (lf 954848888546983964) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 126450683002932) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224209946) (lf 8560081958509419560968) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162407) (lf 7674593222366639472676) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 8486529180390187106332) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015575691422) (lf 954865381355978810) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029808365639) (lf 6493992581253686394892) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391835) (lf 7453376415266868084784) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 116553870016519) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 126451891093544) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 8486529206778466173004) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 7010456384819777716246) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695879) (lf 128651921014870) (lf 1695879) (lf 1695879)) (node (lf 128654538801314) (lf 8634112148975479734316) (lf 128654538801314) (lf 128654538801314)) (node (lf 14027432081) (lf 8191020976244990836744) (lf 14027432081) (lf 14027432081)) (node (lf 3318163) (lf 1044936278955327514) (lf 3318163) (lf 3318163))) (node (node (lf 30238650343447) (lf 954848888547082268) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 109963377180726) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054815) (lf 8191246156226359771144) (lf 6376054815) (lf 6376054815)) (node (lf 3424565) (lf 972886382169604132) (lf 3424565) (lf 3424565))) (node (node (lf 981886983952621714) (lf 94566053412904) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15369576643) (lf 1035930176930496570) (lf 15369576643) (lf 15369576643)) (node (lf 128108608413863) (lf 1044936278015803404) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391851) (lf 1044939579503476798) (lf 3391851) (lf 3391851)))) (node (node (node (lf 40133852209157) (lf 119855827861556) (lf 40133852209157) (lf 40133852209157)) (node (lf 15302172834) (lf 8412535047308448284716) (lf 15302172834) (lf 15302172834)) (node (lf 1053962173263995074) (lf 1035944470581657684) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 974931) (lf 7305658333195195957270) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 6862963498122637312024) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 1053944574500094004) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 6125039683181291503624) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 7674593220167616217120) (lf 3326221) (lf 3326221))) (node (node (lf 819742003801809030) (lf 8486340029205837201436) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 9076653869361651925142) (lf 954863182332723254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 5903624713299868942348) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567))) (node (node (lf 87971467526284) (lf 12482723880) (lf 87971467526284) (lf 87971467526284)) (node (lf 47834058006599) (lf 13691191372) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 828744804740546580) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408249) (lf 127557845844072) (lf 3408249) (lf 3408249)))) (node (node (node (lf 614411) (lf 14227767307) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 119858310889516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 1053962167626055770) (lf 5436465227) (lf 5436465227)) (node (lf 958517) (lf 972881983183503382) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 128653061865496) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 109959216431156) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 972867688592605192) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293463) (lf 8560145022098342395936) (lf 3293463) (lf 3293463))) (node (node (lf 119307817394325) (lf 8486421093999130017820) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824091) (lf 12482953274) (lf 12550824091) (lf 12550824091)) (node (lf 59930162520101) (lf 972859992279531532) (lf 59930162520101) (lf 59930162520101)) (node (lf 3490125) (lf 8191291208715307974694) (lf 3490125) (lf 3490125))) (node (node (lf 10671579287) (lf 15435874344) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 126459138850916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030211084363) (lf 828753600833699860) (lf 61030211084363) (lf 61030211084363)) (node (lf 3383707) (lf 8191264204709729747014) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 83571944390680) (lf 8560289163674697580624) (lf 286739)) (node (lf 2617548835) (lf 119852807929896) (lf 2617548835) (lf 2617548835)) (node (lf 14027399305) (lf 1035937873511891016) (lf 14027399305) (lf 14027399305)) (node (lf 7449960551) (lf 8191246162823429537812) (lf 7449960551) (lf 7449960551))) (node (node (lf 385035) (lf 1026930675263766600) (lf 385035) (lf 385035)) (node (lf 10920940892388331929608) (lf 8486457131592242069548) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8781650092566125297862) (lf 8190984947447971807240) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449862207) (lf 7305631313796454940698) (lf 7449862207) (lf 7449862207))) (node (node (lf 83418980732527781374738436) (lf 85769960357916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 837769598262853778) (lf 1035947767908483124) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245066907) (lf 936849886690279432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 7305703376888051138596) (lf 3326247) (lf 3326247))) (node (node (lf 102815008792731) (lf 1053928082765594652) (lf 102815008792731) (lf 102815008792731)) (node (lf 11880144581317376917571) (lf 8634031091878768312378) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 65427854647335) (lf 828753600296828940) (lf 65427854647335) (lf 65427854647335)) (node (lf 3318163) (lf 8560181059691454447664) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 126452897726504) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 900814488306352172) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416455883) (lf 1035940072535146572) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040927409) (lf 828750302432985110) (lf 16040927409) (lf 16040927409))) (node (node (lf 927837191354318982) (lf 1035953267681312868) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 12214255668) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 6124994647185017716744) (lf 5839167571) (lf 5839167571)) (node (lf 3383707) (lf 8191246166121964421146) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 1053928081825628188) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 119858981978166) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967062734) (lf 8191264170624869285896) (lf 14967062734) (lf 14967062734)) (node (lf 3359031) (lf 8560226089090658467876) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 116553870114856) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295867593) (lf 13422477384) (lf 14295867593) (lf 14295867593)) (node (lf 135805726941383) (lf 972886380558991372) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162479) (lf 118760544862278) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79791760533807327459983364) (lf 9060679732) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239321546787) (lf 7379535393577343860780) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921869) (lf 1053962166686400598) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 8560036930209727168534) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 10200973336) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 704564) (lf 7449468967) (lf 7449468967)) (node (lf 186924762046546) (lf 7305631303900850290696) (lf 186924762046546) (lf 186924762046546)) (node (lf 3260687) (lf 7305703374689027883040) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 116558702215196) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416630936) (lf 954863184614424630) (lf 12416630936) (lf 12416630936)) (node (lf 7181459523) (lf 828743704692031500) (lf 7181459523) (lf 7181459523)) (node (lf 3227975) (lf 1044936279760633894) (lf 3227975) (lf 3227975))) (node (node (lf 4228128799) (lf 102260353220648) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 126458065109076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273269289) (lf 8559964871516177481748) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506553) (lf 1071984267011932264) (lf 3506553) (lf 3506553)))) (node (node (node (lf 80999653353768227677749252) (lf 14630469643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 819750800901554310) (lf 11543707692) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 1053968764695822438) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 8191246163922941165590) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 918817894920978456) (lf 10403094675) (lf 10403094675)) (node (lf 1369121227842846736) (lf 1026932871938015284) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14564360392) (lf 7305658325498614562824) (lf 14564360392) (lf 14564360392)) (node (lf 3244315) (lf 8560181050895361425440) (lf 3244315) (lf 3244315))) (node (node (lf 101715631349897) (lf 8043735265026314502172) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228341815) (lf 128655343566906) (lf 4228341815) (lf 4228341815)) (node (lf 13134604255219359170596) (lf 7674539165976971395084) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3342673) (lf 1044953871946678310) (lf 3342673) (lf 3342673))) (node (node (lf 14966579351) (lf 954873077803057192) (lf 14966579351) (lf 14966579351)) (node (lf 57729259986953) (lf 15704457322) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545496281162) (lf 8560036929110215540756) (lf 1630363545496281162) (lf 1630363545496281162)) (node (lf 3539327) (lf 8191291226307494019142) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 1035913685262712860) (lf 8781695136252470034526) (lf 1204359)) (node (lf 1351843) (lf 8053768232) (lf 1351843) (lf 1351843)) (node (lf 119311039013001) (lf 8412670172889455689804) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927759) (lf 972891878654083092) (lf 7449927759) (lf 7449927759))) (node (node (lf 647215) (lf 109960223457352) (lf 647215) (lf 647215)) (node (lf 15772016813) (lf 1053936877918928940) (lf 15772016813) (lf 15772016813)) (node (lf 5436448785) (lf 5903624711100845686792) (lf 5436448785) (lf 5436448785)) (node (lf 210014103650366) (lf 7305649328194964455450) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117108525703317) (lf 7379472334386467536924) (lf 117108525703317) (lf 117108525703317)) (node (lf 11363716796102272647188) (lf 1053967664244621364) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122060489244826) (lf 1071957875511640072) (lf 122060489244826) (lf 122060489244826)) (node (lf 3457325) (lf 855785095276511268) (lf 3457325) (lf 3457325))) (node (node (lf 120409073885339) (lf 11543085096) (lf 120409073885339) (lf 120409073885339)) (node (lf 1859779) (lf 8412697184591615311930) (lf 1859779) (lf 1859779)) (node (lf 131407277777123) (lf 7305703363693911605260) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490145) (lf 999917876343980080) (lf 3490145) (lf 3490145)))) (node (node (node (lf 319495) (lf 1026915282100977708) (lf 319495) (lf 319495)) (node (lf 29139809902597) (lf 981879282806980652) (lf 29139809902597) (lf 29139809902597)) (node (lf 129207314784459) (lf 1035944469373567060) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908945) (lf 972865490508840982) (lf 1908945) (lf 1908945))) (node (node (lf 3288473613) (lf 7526974227183351070744) (lf 3288473613) (lf 3288473613)) (node (lf 1351139265060642852) (lf 1035927976698888244) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 6107619411) (lf 972859992011096072) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 6493992592248802672672) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 8412535038512355262492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 12214796342) (lf 105015642841239) (lf 105015642841239)) (node (lf 14966964382) (lf 8560226073697495678984) (lf 14966964382) (lf 14966964382)) (node (lf 3391803) (lf 8560289139485441769508) (lf 3391803) (lf 3391803))) (node (node (lf 88521223397525) (lf 837769590141796392) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561924391106) (lf 128656283091016) (lf 116561924391106) (lf 116561924391106)) (node (lf 9076870068535266394310) (lf 972888579582279692) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342703) (lf 936859785516154954) (lf 3342703) (lf 3342703)))) (node (node (node (lf 110511187435657) (lf 12482723847) (lf 110511187435657) (lf 110511187435657)) (node (lf 56628540153895) (lf 8412553061706957799468) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495254455082893324) (lf 125352379449430) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2023603) (lf 8560081966206000955414) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 100065759117336) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 15704342580) (lf 12819243183) (lf 12819243183)) (node (lf 14295916693) (lf 8191075019440519381000) (lf 14295916693) (lf 14295916693)) (node (lf 3195157) (lf 891813892027105312) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507029) (lf 126454307012636) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416630936) (lf 8412697182392592056374) (lf 12416630936) (lf 12416630936)) (node (lf 15369789603) (lf 7674512144379207122956) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 7674737338654227218470) (lf 3457353) (lf 3457353))) (node (node (lf 6375596059) (lf 1053944574500093992) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 15301640278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 7305631310497920057364) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375485) (lf 8560181067388035842110) (lf 3375485) (lf 3375485)))) (node (node (node (lf 95118293082253) (lf 15436144742) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 8043681230626878980140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 122060287156318) (lf 7449731143) (lf 7449731143)) (node (lf 974903) (lf 8560199059796312801302) (lf 974903) (lf 974903))) (node (node (lf 12013723795) (lf 954846691940007960) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 116554004594740) (lf 1466419) (lf 1466419)) (node (lf 14564262040) (lf 8191102041038283653128) (lf 14564262040) (lf 14564262040)) (node (lf 3522845) (lf 972891879459389472) (lf 3522845) (lf 3522845))) (node (node (lf 6789122479188201341064) (lf 954848890963263516) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228309023) (lf 900822185827434554) (lf 4228309023) (lf 4228309023)) (node (lf 15369789605) (lf 6493974566855176880140) (lf 15369789605) (lf 15369789605)) (node (lf 3473749) (lf 855785096081817648) (lf 3473749) (lf 3473749))) (node (node (lf 2214830105) (lf 109959216431144) (lf 2214830105) (lf 2214830105)) (node (lf 1477237857751474184) (lf 918844283200045128) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 16040943843) (lf 8560081965106489327636) (lf 16040943843) (lf 16040943843)) (node (lf 112159246352395) (lf 1044953874094161990) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 1597587) (lf 100059182333963) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 1035953265466703912) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1026932871938097228) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 8560289130689348747284) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433745) (lf 1035944471588290644) (lf 1433745) (lf 1433745)) (node (lf 12550791331) (lf 981879284820557868) (lf 12550791331) (lf 12550791331)) (node (lf 14027448525) (lf 7305577260705321746440) (lf 14027448525) (lf 14027448525)) (node (lf 3227907) (lf 855785094605422618) (lf 3227907) (lf 3227907))) (node (node (lf 116558702747794) (lf 8486276978811053899804) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638307581975) (lf 102266795671606) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 8191210127429340741640) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 999900283352629284) (lf 3309873) (lf 3309873))) (node (node (lf 120409073868947) (lf 94563771711528) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 8486529196882861523002) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 891813890684928012) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457381) (lf 909831590682116158) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 112159246352436) (lf 1368199) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 94566053478444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314768067) (lf 8634058127770183745620) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857454665904) (lf 7305649325995941199894) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 5435957257) (lf 8633778871607937433624) (lf 5435957257) (lf 5435957257)) (node (lf 11611185293) (lf 918836583665713204) (lf 11611185293) (lf 11611185293)) (node (lf 6107586579) (lf 828747002958528520) (lf 6107586579) (lf 6107586579)) (node (lf 3195149) (lf 7674584212968361459744) (lf 3195149) (lf 3195149))) (node (node (lf 100615985488019) (lf 7379535384781250838556) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 8486403093894271664182) (lf 135802505322647) (lf 135802505322647)) (node (lf 23623090208) (lf 8560289124092278980616) (lf 23623090208) (lf 23623090208)) (node (lf 3244351) (lf 972874287675736102) (lf 3244351) (lf 3244351))) (node (node (lf 720662262378037388) (lf 954863182198259752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125358554317000) (lf 119860458373196) (lf 125358554317000) (lf 125358554317000)) (node (lf 9076870068535266164902) (lf 1044953870201847820) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424627) (lf 118761215950928) (lf 3424627) (lf 3424627)))) (node (node (node (lf 109961364447366) (lf 13691314252) (lf 109961364447366) (lf 109961364447366)) (node (lf 88858040197222780681601030) (lf 109962706092076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980237) (lf 8634103167064992415834) (lf 13758980237) (lf 13758980237)) (node (lf 135255098540210) (lf 936849887629803542) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (node (lf 1958063) (lf 109956934729780) (lf 1958063) (lf 1958063)) (node (lf 47834326425623) (lf 6493992579054663139336) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 1044936279357980704) (lf 3162391) (lf 3162391))) (node (node (lf 119307280507017) (lf 8486403079600620503068) (lf 119307280507017) (lf 119307280507017)) (node (lf 1414164371814629402) (lf 1053942376416755766) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772442819) (lf 8781316788803793485836) (lf 15772442819) (lf 15772442819)) (node (lf 3293515) (lf 7674755353052736733222) (lf 3293515) (lf 3293515))) (node (node (lf 10805829787) (lf 14227767336) (lf 10805829787) (lf 10805829787)) (node (lf 927851487757353094) (lf 125358956118106) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15638241481) (lf 8560009907512451268628) (lf 15638241481) (lf 15638241481)) (node (lf 3473789) (lf 999917877283504190) (lf 3473789) (lf 3473789)))) (node (node (node (lf 94568470151309) (lf 15704342539) (lf 94568470151309) (lf 94568470151309)) (node (lf 26940786663433) (lf 7822338316140471222316) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 5903588682303826657288) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 999917874599149590) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 819740897712603164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 1053958868151468084) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 7305703361494888349704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 8560289137286418513952) (lf 3277089) (lf 3277089))) (node (node (lf 7969822190145161576584) (lf 1053928081825906716) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 860289795624386718) (lf 918836584336949306) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731273482311) (lf 7674566187574735667212) (lf 57731273482311) (lf 57731273482311)) (node (lf 3408215) (lf 999900284157935664) (lf 3408215) (lf 3408215))) (node (node (lf 88521223381137) (lf 1035940071326973992) (lf 88521223381137) (lf 88521223381137)) (node (lf 13490512009) (lf 954873080219074632) (lf 13490512009) (lf 13490512009)) (node (lf 7315742821) (lf 118759605043220) (lf 7315742821) (lf 7315742821)) (node (lf 83571943735320) (lf 8191291228506517274698) (lf 83571943735320) (lf 83571943735320)))))))
set_option maxRecDepth 524288 in
private def p39073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b343e987c30d621d3c0278007079d460e01f82d5015d45fe0ea806522fd460618f90e2a2ff039c18f911ea2eb45d4224517d804a01ca8b3c0bd08de459a8bcc46700660e348bc517b806645e61f683d0a2ef02f423a858522cd45c68b88098a2eb006c05750dda1ba02628b9c4a7015d45c636686b500a11b4e369809889e31364278516f80660544098516d8bb2091a8b5c31b04dd45a635a876ca2cf0a2c1f786a180661a828b2c6c90131435e86b82608f7b1f6c3de86508d8b1b143865163806609ec014804ca2c31ad438e515f88c212aa8aec151017609fc16390e38066442c3c7870d04be003c00290e2a21700cc35c86e722151c1e38382648e831ecc3a050e7802a0264873869c828b00f40a247558e8a1d52354c6a90131456e15f9159842e090a365c6cb0131455e06582f4a2ab448c0fd50f1842a43c28a9c16506b1454601980b300de013c8a7c6b50d814536073812ea29712dc2908504a19700fc865514985ae0e128a3d137051a1c4c3e651378cc244da39bc7db0e6d45163b787450d8d0f7e020847d07220f7a362c78f0d89450e06582c105e9450606582c100fd23d647a8105021225d247ac8f5021a22fa352c78f0d4944fe16a826e8d0b1a1489ec68d0f8e1f6c3ec47138f721c4a89dc03d01da0512343c66109621a1a355c6ab0ef1432e16a90caa273423c29f51378cd61a123c3c7db0f0d44d630685b88f931f2c3e446d18da202623b9c7db0ee544ce33382fb062944c633a85250d2944be17d8312871307a41c4512d8b8a40f2895c30106de0d7a87bc0c921ed1f963f387e5217544a624080aea24f123429a5125818e01fa88ec66705f64472384c7c30e11448e37e86b58f861ad288bc03704fe445a890c15103f5447e01a8099220204da88ec31321560d7a39ac7e70e69446e06b8208a233199c18990b90d09445e013804c8d7f1f5435f50d1a1a20baa821c6510d1a410c3dd50ff8d5e1a5287cc6610d5e42ea383d0ff0e111aa636487d30d791a9e3aa80990d521b4a34dc7070e1a1a6c35386b10ea643e288ac6cd01311a8604c86c90d9a1a6c35086b10e9e43e687c8050a2271f0c3a751118e1a1e3c3a9510f871a13841eb510d81ce43f2885c04d000604ba884c06f0e370ba435f87d50e35441e23d80aea20b440404c50fda1fa0262881c7c30dc5440637190ff8f861b3287ec6cf20ea04ba87dc0990da20bb438fc6a70e3d43e600383d0a1ef06f403f46df8fa61b7a02cc14b00b143d601a802901760544879c04d219f026486786b0a1e30b8401f832904dd1bc63d986f0a1bf437c38350ef83a604ba876c7d30e0d43ae01d80588ddb1f5437650e9842e0ab23a5c7d30e95439e3ea86caa1bb437436850e583f6026486786f88e17027417a46e58dca1ecc38550e3825e0134870c6df21bf1f4c35846d78faa1b5a86ec25f21b71a9c38650d98fd21e9e3ed87a6a1af1c3404c86a70da1435616e82a8a1a703d40d350d181321c64867c7d30d91433601f82e121970854137405f8076017a864c66b0d26431e8158682a18b01041c883e28faf008412146af8fca1abc1c1c7d70d190e061c180a907011cce05583848d5b1ab439950aba1561cd2110c21f0442197a343c4d10ef21a1c355c6ab0f9d430e0fb853ea18319b42e58682a17f06140d950bd820205e285dc66b0d2942e63e387258fb61c923b4c69b0ed2126a85bc0d7040d42d633c83cb09c942ce0f88385015a14da858c6770d291cbe3f3872ea15f14f43b987db0f2542b60ff8117038142ae3f38722a0d70c54393c68d20d61c9a854c6610d0d429e1e58ff88f7f1efc32847758f961dd2852c78d0f321cea851c7710f0b1f9c3c250a18f0a1f9c3e2509f81aa0bd23bec7e70ef942761b4830b054d1bd637a909b8f961c9a84cc22505be0a9a84bc2dd0549425616d82a6a1271a0c848c53d211f1f243e58794a11b199425784cea117007c1db508986d2085c843c2dd054d421601d80d100b1420e01d841b00bd414e1cc9052a103120c1cc844893f327e460e85d3182d41fe69983eb1a4941f617587070fa61c6283dc09d014214c283cc04107bd016e01d80cf02c6016a83bc75120eb1ecc37250738b32168c32f5071814e008a837c6630ae641b6346879d20d71f2c3ee421b8432086c32f50698082120c1ef5067890a1122832c48d015d418e07984caa0c30794298505f803e047a0b7c0cf007605bc02c505d819e00ec0b8841300b5416e0b384f88417026c0518206840b082c04e8204883300ec20c805ca0b302a410350578076034402e50558076105402e505389061102100c1e5040141361c9904c8a6711f402083f907220f82297c533015614ba828c03b01a6103c02e504f8076034c207805aa09b116c825c47b088141262118601208f140c822c68d0f0a410e3f387d6a0830b7c154503f843a0a9281ec6610d0a15b481dc7c70f371f6c3cd42b7856e40e634687170f721f7a81bc65d0caa079c0f48346a06b108c28450338b66407a818c0f301fa0702817c6610cd616f42e085c30c1a1a14816c69320571f14814c7e70fc9409e330866f0d0d409607e81a2a047196432a85bd0b6e0b8c13746898cc2175c34450218cc219c434344c389861314011501f843a0b6c13b501d8a42406e25b8502a033125480c46838cc21a0a80cc3cb07e5) (ReplayFast.packedGroup 6 0x136a924c7a50f59491e0b681c0a48b0e0c17d873506c1490e17d8360a483085c153523f80ce48c291ec7c90f5148ee89e90a8a473452c91bd2330f1148d61b0873924671f2485452318a9217c2917c4b10a110e2616e8365071148b601b87532226436c915d11500160982914c06708e61e62754c0c9015d39a61c883fb20f11bee0fd86fb00dd38b671681d31cd138b67168e2703b63aa2716c1d903aa07747164e6983ae07547345227851648961c683ef24470f443b48050a443079406b86e2a43f00d427087d320ee04da90ec02b006a02d490c87c324371b7c35e5219836201ba90bc2c906f148562ac85fc8e870b24368874306f1484e3b4804ea04b079c07a81a08a1f143c81252118b02186a907c2d705e948360689054a417073c8d9520983b20c7c09752078342069407e85148d4b1a9413050dd80ca00dc16681d521b948160de8204a35b105c0304fff8ac246b27f3c4fb0a613f8e23f85368b5f16bc23584751fc516be7ff84691fcd0e762d485af0cbd0e6e1ce839b0cbd437e86f8260a4070c7c8a686e504bd48068b283b6a3ff1ebc3c48502a3fb085c12351fb8e12097a8fcc20f22c647de86f825ea3eb0ff41f051f3807a07b405751f1a29e01c28f7c46d0d91467601e919ca3db112c03851eb815a12aa832c1f120c947a630f80ae8df71afc37d51e7867e0cdc32f51e589120f9a832c2e520c9478e36c86c0a3c31b5c08751df8722122483c51dd8aee197a8edc41300bd476618d837ea3af11f483c51d58df207ea8e9c6e504cd005683a8014a3a311f425551cf872241e28e6c31b06a1472e1c883b6a3931e6436986b10eaa01448e3c007079d471683e8260a387138409b51c187220f9a8dfc019048546f61578082a3771c7c17751b989160f928dbc48b015d46961728384a32b0e441fe83baa2ff41b42b8517d8af20eea8bdc7830ca145de36f90eea2df0d6c1bf5167819a11840415165872e0e5432f515d809a4384877515188da126a888c2e5070d058e067816321d5443e3e087970a7900b61638279016e00b415887e2a213035c25550f581da050a86bc15121dd0d2e1f484f686870d0c32b834a8fcf44441e846cd807e1b323f1c06322111aa603186a88fc300dc86b4707806e1c1a3efc06722cd1f7616391768d4f11bc353469b80721a6a3edc1cd21e91f6616482ee8fab0b348bf47d388e2443a3e5c06322a11f0e0e691a48d9f00ec3674409808210223dfc04123291eee0e6916e8f7307348ae47b788d245ea3dac06322f901460198050809b00cc02640538066014a027c033009d015601980548adf198c2b745718cc615c20c3c065030d097e01b825e80e7018c039418980ca06220c5c06503150f4e01c83d287a300e41e8406f80c601ba213c067084d0f3e01c83ce87af00e41eb43d580720f52131c03704c5099e01b826684c300dc1304265806e099209bc035026d04c601a8130826700d40994135806a04d2097c035025d109603384248853019c214407180c601c203ac06300e90c5e3338316862b199c18a43198cce0c62269c66509a5134633284d08627199c189442b80ce10aa267c665099d15ce33185728ad7198c2b5456d8cc615b23d7c7cb0f7d1e063e587808e631f2c398479d8f961e723d5c7db0f751d8e3ed87628e2b1f6c38a469f8f861a7a36cc7c30db11e663e991648d331f4c34c475b8fa61eba3a3c7d30eb51cf63a3873c8e5b1d1c39646f78e8e1bda3cbc7990f2d1e363cc878c8f071e643c147798f321de23b3c7990ecd1d663cc8758871f1ee41c747a58f721eaa3d1c7b90f451d963dc87648eaf1ee43ab479f8f721e7a351c7e70d451e863f387a48e8b1f9c3d0460b8e8a182a3d9c7450f6d1dbe3a2876e8f1f1e3c3da47058f1e1c1237fc7b30dfd1a763ea869c8e071f54381468d8fc61a323e0c7e10d191eee3ec868c8f5b1f7c34647498fba1a32328c7c10ca11a8e3dd86508c171eb4305438f8e920e3a00ac6a300291a7e34f80148d3b1a7400a46998d3200528d9c0bb006646ca877c0e7006a43ba8d7c1cb235d46d606390eaa27f00fc89f512f8cce44ba819c03f206509be01f826e84ef00fc13b4273807e09ca138c03f04e109d601f827487c301041f04141807a05020a4c03d0291018601d8060828700f40a143e380820f8a1f2c04107c941a61cc90688833034c20c501f807e407a8d9d155009946c61578242a35f019407081ab030d46b62af80228e2f1ee438b5117817a445a8d5c1e1028f00f40a351a9818e016601d8058a29b075401b831f22990f9e02083e68e7f440c39f51a783ca14da3a1c78f0e851d863a287608dd71f4c375470d80c602dc158802d00dd1a9600a86a50e19469606f814d025d468e0f5916aa34303bc011519f847240f28cec1e1015d466e10a8246a33304ec07f519785be18a202ec03b00b9140628090428d9f177402e40998d9e0262204c40900b9465606c919388fa02ba8b5c0d90dc711fc05746a98d5201ca36dc7b30db51b36019809900661b343e186e322d604ba8c8c2af05d51da63a586b08d9302643b486c88d4f00cc03386a722f1463e376874ca31b42042e04c4f8a4a313a383c7070131462e06c91888ebb1f543ae518985a602ba8c3c03301321b243e986b100a2001486b518585e602ba880c099220204c23a7c0990d92)) (q (ReplayFast.packedGroup 6 0x329c66b936101be0734697806721fa0c6c1c48d1ea7bb05b427b53db871a1092974c1d325d14f6625884cf0ee21e1428281ab03f54f5e8818134a7ab1f1c9e9c72506254cb6996913698fb31f463f81af197931f60d881ab18f94eb6051809b029608249d653d180e2478e8f1810ea79f00ec03180670fee321422f8d0ca79b1fe488053cb859e0b1c68b862f19f94e062a39380a793010401d8d0b07d634529e3c041007632a41f58c9ea447004c0029222a78b010401d8cd907d6333a9e1c0410076173c1e58d28a75b00f401d93ac824b049c09290e6a783010401d93bf1ff60fc469353bf87da0fac69f53bd808200ec69c83ed1fe94eee020803d07da39b40a88eea84bb458c358825d0f314ee6020803f007633bc79ecf05050a3cea783c03f007633cc78382851e794ede13c827b1a054c9e9938312a2c3458417553b5814e4ece0518536a76300ec69c53ada7564eb464e803d00764ebe0a68cb0a75b00f49d5803b19954eae9d5815102a6371a9d5cdd5029e38ba372c2670dca04da9d4c0170239405e0a88edc9eeb028c04d82089a3f00f401d8cb9063e347a7b9d0171ee63d6c2c08f74a02f405c7fd85831ff9405e2c2858d202d4e9e13c8d06a74b065c0e04dc98e4a0c526e2c041007e00f40a881531b8a37242c28dcea74705440a98dcaa743426c3ca539f808200fc1f782831ead4e76663828119914e6e141828b1d814e6615d82f4a72f37dc64d82831bc94e563bd9132a72700fc01d9393272a3c1c1418ce4a72b00fc01d827d051233ca9c9c03f007634dc7b4827b1e5d4e460258ccaa71f00fc01d8ced1e720a14781538d84fe09ec786538b807a00ec72f8d0f02a23b629c4c041007e4e1e2a885bca70b010401d8d0b04fe3de29c1c019048d4e0633c917b21694dfe35b875107da0f3c003804ea6fb17e42fd85b6a42f073c90b537b858e48b29bcc2c70fc11a6e34d8260a6ef0ab49bac30506d14dce0f3815f02854dc6107936f859e09829b6c0c700c14dae24583e0a6d33b4c13f8ecaa6cf02ac050815b04114d9631385590b6d4d8e050809f0c514d8622f935f872611029aec0d5040d4d6e16580b722294d66110826e8ebf109c30d878f0ebd4d5e27f818aa6ab00d40ed86d0a6a70e8432f415582aa050a9a8c3b9077a136420e534f85aa0af410e82a6a69b076409b534b818e01729a4c7b30c3517d624385f50742110a478c41f0a3123463d2878a9177234447888bb021225c2478c105021a23c2468c8d11256041c57d481d903a20b4118884a903b08ec11a881ca68f1f1c3cd856aa68b182422953438a9215aa98bc6470c924c5a9a0c1e325714cfe2f590d90d211166304806d0f5a1d9422c533d8862118a99dc5230a054ce61d38022a66f199c98f50dfa1be014299ac66124754cce3be84e6a5eb1994180836f25e94af695e853e8ca319443bc84cea663108c80e532f8c1a1a4a6e8cdd51ba206b46a7532d8f8e1c94899532b862a4ca639687d121514c9e3cf8728a64b0be40828314a6470be418a53218202071298fc727225d4c762a4856ca637108c28153198962134298bc4d1262b0c543bdc72d0ef54c4e260851aa623009402645978b2e197a987c7ad0f3e15aa912c46f2449492692485eca61b12c42919048a6031cb4980530ba1521ab635687d0a6130bec83553078a461412982c025009e453c3da4d6f836206ac6b75303a516133a980c7d10d0536060d78d80a5ff0b6c97ec21d04e14bee870812ea5f30b5497752f78c8a192c27252f58c060e0c39a835ca5e7088c112865ea5e3407429087870f2614fa977c21504e14bb601b820f0d3147d61c891f4a5d711cc1c6858d07ad4ba60739100a5cf019c2388798a5cb0a2c7a752e3859a077488a52e1816e030463f52df81960af404152dd83d20d940d052db81aa4b660f180aea5af035496ac1e5015d4b4e16982bb25a3085c15252cf819e43aa966cda70056380a837c5c720dd1f963f287c4a59740ec34152c98a9215c2963d13d2041484e90983cea58b035c0648d56a58700942278070a583074c0738186a2d345a424d52bfa29e01ba95ec7970f8147b60598025216e12ac0d491eca57702fc2339100a5730b7405752b7a09a355295ac0df01ce3512959c69d0d65440601a9100a56315e412352af8ab64ab633f865ea55711dc2c083d08e37113c158871b00e54aa60f380f502914a562419294a20b07348828134a54f0d9484b52a586de40848158694a54701f40e352a1895e134294dc4af25354a7e29f929d8f2e1fb294dd13109a21dd43f5529981de068294bc2dd070d4a561cc83e0a5271e743d4529188be4a3e1c983b6a51b0be43968312a5171de43e052898a4614fa943c4c109b548fe2ff923ea50b19843d552838ee61e6c2b5864b099d142e296850aa50301f40cb81c4a4fb19ac2a984370a2a49f42fe4455892a11522f7c3830f4217ba93fc5250a7d49f6306851f0d2149ee3d692798f4a17c293bc395076d49d60cb9273886e146a938c51f217549be2a985fca4db0dac1b4526b886e1452934c7930a79499e0cb8516a4cb155c01152638a46141a930c77924bf1f3c854525da45e496e25887890eea134292cc66b2151495e16e8384a4ab1f1c85452538aae15540115251892214f2927c4c10a29493632a8514a30b0bc48c2524b822e) (q (ReplayFast.packedGroup 6 0x10401f803d0062005c7068f8b1cda3d6405e81db04fe0b1c22d84611fca36bc97380250d7a1ac4038804d0352052c08c4d2d89c209fc4154c8da7e613c41f480a7013612ac020803f007a00ec0188d031a4a32dc67a847503b618dc69d85850502116c2308d2d191a1f4c05b937aa7ef01049fb8e0d07da385a9fbc03b19494ef602093bd1f5e4fd61f68fbea7e7010401d863d0c724fcc457907f1a514fce9f893f29a6700ec66a853b1a654fce020803b20fe34ea9f8c3ed07de402a9f7c27b23f14fb615887b5229e01329f2c2e704fe4ee29eec31b070d4f463f29136a77b00ec68853b38b9620ba1e4c2c7041e0ac4354807307921b043848260a6f309e49bc53a7832e4dd2401c80326534ca489953a389b24ea28bec4d922f94e0e26c816d023945f60b693a89f5714dc69c4dd98146026c9f34cf98f8e1c949914ca7808200fc7ac48af9fda0fc47fb45bf8f8e1dcc26942138426084435144f1807613c42df93b5194d1fce3a8911320ea445400481308b1716142c588b08b7f16fc1ac85bf09e200ec0b693b51a711d662a485ff0ad916fe1f4803b09e23a84688458f8aa215ea2c5c5cb0ba222ba2a0d3a719f1049601f803d007633b46588d1719fa083c0e684770b1a09e406087f326f103ae3ac87ce81d30b1c01886cb0da24de434e90db0b1e162c07480eb04be1a8c09287c50d06203a278c5410b7e0fa49ee84f08b7f16fc2e186db1eb63762703c5470ad537ce16691809bd300f473c80a30136052c0a882091ded37662df86db007e00649588831103b207413d82851eca18ec79f481d9e123cb413f863b1e2516fe2a084f10db60fa4051809b008216fc6ec881d27ba4f9c775481d87d24f7405d83e9014e026c020803f007a39b47ac8fed02a20a0c255844b08c236bc012804d0d661afc03887b50352005c08f82af008200641da8249103a3c9a6ecc3e900824f747fb45bf87d213c42a093dd07de029c9d990108a8315042df83ef276a387a6e2c0311b8a07348794cfb8e4a0c622dfc0a70146010467d45bb8b7e194c2dd45418db615042e180411c1618ec6f9803f1bd209fc7d5454189e21b6c31b917d0a824e0c6f14541807e37ac01e8dcb0b8609ec6ec8df50fe620c489b862f0f9e386c3cb8477059e1f6c2a04dd99c2e00fc6f582c7017a083c13d803d1b96028c9c78dd9274607343dc916323020c6c3588e0721da4444130858d1c354e3e051809b27c145f601f8deb0b8615e46f1827b1f5720c47add091226d13c636d804109e237f46fd83ef0c6e380a278c4f11eb63e360b38f749eb71b6c0208f5b0c6e3efa7adcfaf07de3f1a278c3e9007a3d6c0a584f11cc2054476d4f5b8db60fa4053809b008200fc01e803b1eb605fc4078faf1cc23d2c7df8edb07de073425580bb226e3f1c316863b08b61f147e48f7d1f7240a423b82cf0b1a09fc1c6918126f644c41eb4f5b87d23a8278cc01b22f93abe9c6938e9b63010401f8f4505064e1431d8fb28db70fa402087f70db63ebc6d88dfb1d4313642774db18db601043fb803b1a163ebc1f8803d1cb600fc7a28493092a12641f480a30202053c01380df1b621ac435986b90dbe1afc36b871f24123e747578d9f1d423c640bb935d03523ca608784cd09dd3c663fb80410db60d2c7d74ea1807a010472d80df0076342c013814f020200fc7a2809b00623de49c282c705d60abc041807f08be06a47d5810f00ce13343cc84f903a605dc0dc8ea09d5f00ec0208d0b004e006403887b5035e0abc9538ea09b6300ec0208d0b007a396c0a78fb3007e3d148b18f19100315e49c146db8fee010401e86db276a39ba36dc7f71002029c05180410db633ee29b8e0e901315e416082448db70fa424c84950fee33ec40493bd09de13340b9814b0146026c0208017004e037c9da8eed09aa3a3c6d886db035206ac0408eaf08be14540d146db807e01047ad8027014a043c36d86b722c6445c79491431f193a3e0d893d09adb35b474781af1af535b60d881ab1ad94ef605380a327c920264008cfb07e21fdc1f480a70146010401e84f7277a39b47068531029e4a1c407880b10124fae89b93e98d564232400c0a3013620049f3c1650411200605380a3100205b49f2c53727794eee36f812e9003040467d83f10fee0fa427b93bb101e202c33791370f8e1f14392877d10020c5432784e4a7c7010401e8e33029e375a9a3d347226d4f7e3f98798a78319ac3484d1f886e17f2682c31f059a441267dc7f719e300ec02093b51a4d330e288853499730fa427747f78fee4ed49e047f787da124c24a849907d2029c051803d007600c4315863919864f7c67885371a72344c65c8d0509ee13bc26a814b02da05cc28a8ca719ae037c0e687f719f6350416590fc99f70294051831b070e347a3fbc03b00c61fdc22f8c8e99e313ec051809b007e00f401d803119ea33b467b8caf19f633ac28882cb19e2019c1c684250ec21b4c0e68cc727c305cc10453df87d2126424983ed0c56330c05380a3007614dc69c85171a5f13542774cc3814e0294051803f007a00ec01880190a6a34e46898cf719723504167858d1a5e330c03281d30d961b4c37687b30c36178c27b82ad02da05cc1ad8ca7235e335a697c03b007e029c051853519ee3504167803d197200c400b81a309ee052c0b68173038e) (ReplayFast.packedGroup 6 0x18e47288cf1222e09fc8b047db802e06a405180e909e20fc465081a10362010404d803f195636447ae80810c72117c79d8f5500ce119c6398365191a3c147a982c90fb5348e29b85149957073407481a9002e13c41f88ca10362054c05d8041195636cc31c8d9719e209fc8c092dd1b5132ae27880e9013601fc15e81cd002e028c0d083f102a602ec0208cf11b56348c6928cab08ce3fa26d5c09b08be0202692ccf10146005c0e681a102a602ec0208d23195611b4233862b1fd5348e0338f8706ca09fc8c08fd099e3010400b82c7059a4b747c24cab839a054c05d802700621e64358804d18e63232650c1ab0352054c05d8041013600fc01e80311ada3a6c7148eb10102073422f8eab0c72019c2338e9d222e0b1c86747838cde13943c1925e9927324c0e684f101d200f4020803f1c8e054c05d802707d2029c04d84ab089618dc7388283009a11843598d630d7e20c2649c4f101d20fa4053809b0956324c64a844b02a602ec0138041006218dc31e863119420a0c02686b10d661afc4188d971b6a0b1c22d92291b5532860a980271b663e3c4188c97a29e445a64ac0a701360fa48af4c93814e026c1f484ab09e20104074803f192611846c84c93807a010401f8e4701be029c04d84ab0896054c05d80271d1e13342778f58991b4f9402093b9116309ec787482b814a026c17a44f18076010401e8cb301d2342c278882b199e073406f814d02621b841f488b11a46321e29d86da916300ec0208ccf014e026c2558c87005622c2643c44b0d7e00ec02088b1106306c44184c7381360afc03f48b188c2321a455c02b106302d4038482b808200ec9c78d24905302d474744f189e218dc1f484f1014e026c255803b0082349469484ef105220aa416c603247520ae41885d1076a20b2414c041007634a401f8cef0bae4f0c14088b119fe18d42dd44f1807601046918d0b09e234940b98ccf0a7633c2075c68301d60fd2278c03b00820fa427b8d2487930c7c3dc4125856201ca074cc8d07d2029c04d801b105203a41db84d9024a0f241f683ef095638621e4c03b07d2006c1db84d9014e026c9e384ab1945049664683e9003603a41db84d9077220a409284f1014e026c01d8579079205cc255882b192e14ec651482b807e00f41f68dcb1bd6378c270882a87930d2c64640e9824a323400b938301d1096e3b984d081d322ac01d882909e200f407484e11926372c1f786371b9d03a645584f1105211d40928c8d007e00f464a83ef194218dc6e58deb18e6076c1e48d5708be384c1c686391bea019c163827f017a0fbc0188e0d222a052c023911301d20f5c007825b223d0f2631b844b004a02cc1e48df5007e37ac052809b00620bd431782af1c360b3c35443c98166009401f8deb0062006413f82c707921aa46f182af0af20912650cc95089611d401f803d1c3237bc6e7845b08c238546ae8067071a00940598ca107ae4bac71086351bee09fc1638dc5271e377a650c0b3014a00643a6875d0d7e109c3da8c9b8bc60abc1534c958076112c23a80a3007e00f401880171946324c64c8db108b611840ed8ca118f20e3464d8ca90b0a1f4c3a6875d084a13ec27f8c9503464e3c0e34c9b807600fc64c80310c5a18ec6558c9b25d6444c9ad4db180c6019c63c845f194122ae6468125105200ec1f684f10146026c29d93e1192d20a60928c8d09e2028c04d8041105222ac705853b27c2375a699c25f1a5b052c18d8352997f083c12f48ab824a45f464646ab8d5644da414cc8d07d213c428f80a7013612ac22d84ef09aa14541da84910a4622ac45685d1226e03ac1f94125808200fc01d8d2d024a342c6d886370c623ecc41885bb27651fe63968318824b34b41f487f9007632342788829193a00ec00d83b708b63434230844b197e345478c8f8d0c5a18ec6708125199532fe1c6803b007a32c40ed803f19da11d40518031002e16143e9874d0eba109427d84ff197e068c31e81b719fa4b84140937a905313c423a8d2d07d2006c3fc83b708c2116c646803f007a00c41f78d3310523ef47328f4f1b4e019c0ed84e10166371c7c08e0d02964e8a6e3c03f1e9e00f4732801b076e116c7de80310c6a3f3c9d482cf25d6052c3f9482987de34b41f487f91e3218ec7578829106216fc89b4d3387de34b41f4801b0ff20edc230844b09e200fc01e80311b8e379c6a78e0303b600940598f191bc209ec1e4863b1be11fe6696803b191a13c4020803f007a136464e8dfb1b8e379c1f784e11c0634cc6ea8f750c76052c3fc8df09a6700f46e3803b193a07cc0a88177101534b66468041007634b426c8c9d1bf60fb46fe4d2d8076323427883e9007e00f40188d2d08ea34cc6fe8d0f1cbe3d241f781db09c23f0c78c8f8d1e364e2c76c802904f602ec02686b10e961b7c09a87bb0012004412e83d69a6713c4696803b191a0fb464e8f8d0a76332a696cc8d09e201046fd8fad1f1a14ec76b482b84f620aa646c4f127e632349de93f71a5a028c04d93e71a6534b69de8d2d00823fb46ec853b1dd534b601f803d07da3d9473c8f931bd21fe2646d3f309e234b464653fb8d064fe685c83149a5b18dc69647f988ea00c40ed84e10ff2383605e827f058e1e6488086b100060132696c03f007a38341f78f991ede34b47404e0d87d2029c04d84ab0896)))) (q (q (ReplayFast.packedGroup 6 0xfb41f7880909c2138c849480981d21fdc0a784f107de0fb4080803d0076202c89b81790f9e07cc3cb85428fef00ec05180a71f5613c4270886886970d2c074810127590d2e27880e9007a00ec00c834b1962037c64d8d0f08d24f243fb81db09c2367c67e8c73005600bc642880919c131ce6398da100760d2c1f480e9007a32c406f8c9b1a1e13c423487f703b613846c886e10dae35ec9e4803f19da00c46538f1919c2083c34e838d1a1a117c64280b927964402653c03b007a32c406f8ca698e700ec1a583e901d200f465880df1936343c6c886e10dae35ec9e4801b076e0ee4266857919c200bc6394da19b221b8436b834b007603a401e8cb101be0fa40318001279e32142258cf09b3f00ec01e8cb1007e33b416380c527991fde1a5803b09e2326c3fb8d0e9b230d2c01d84f11936343c074803d1962037c64987f69af70d2c01d8c9b1a1e321c6654d6d82ee13da64dc0e9007600f41a58cb101be13c41f487db190a00ac64d844b08b63434237838d1af61b846b681db276a344a6bdc063007e00ec67680a5006200643ae86bf0d3a109c10785e319c20a9c15782bb00e602dc67e4d6d869600ec074803d196213c406f80a7014604c427085371a25358e015806301be073441880b50d821af4881869f0f3209640974c9b87d21fc6053809b09551f6e053809b22bd0d2e27883e9014e026c1f683ef069602cc3ed8fc322be369a3edc34b017a13c41f686390c6e3dea36ec09b00360ee40418cf10ac60abc36e8705047d0d2e27883ef07da00fc1a587db1e923f0c8b188011e351f6e0748027069601343ed863b10023aba3edc4f107de0d2c074803f1e9e445c31e8f80869713c41f783ed01d2009c1f480a7014a026c00c86b10d661d1c35f834b1f8612ac225845b08c23ef46d3846f071a109c64d807286971acc1a586370fb603a427883ed007a397c06f83e90dae1afc013801b0fe20edc653c4cd18e7329c08747f18896117c6b18da08fb703a427883ed007a397c06f803f1e921acc36b86b1004e0fa400d8fb700ce0e349768f1b1e3215e426683b9021e06a4639846286971ac436f86b301d2009c278810107d200fc01e803b006205dc3f88d6d06963b6c7308f4b1b561f0c0e680df1f7211bc1c687da9adb00ec0748101007a05dc3f886b10dbe1acc27883ed004e00fc0188ed91cbe3d243e181cd01be04c41e183c70fb71f6c34e434b807603a4080803d02ee0d2a649c1db0ffb138409847db84b21e62278c4f101d200f402087fd1cb6053c01f8f450fb6009c1f480a70136324c7d983f105063eb4255844b08c2367c059804d0d661afc6b1c071194f06a41054c9389e21ff402080e9007a396c0a786371f5a02fc01f8f450062324c7d881db08d618e47bc8d63058e445c9ef86b099271ff402086371f5a147c36d47fd8fb613c40208c931ada3e2c6b687db01d213c402080bd1b52053c6bd87fd194e09fc16388011e4e47348fc4cf18136006c04083b7035236423fec04107d2029c04d87fd19e135ee6d483e9008235ec4578daf029e029c051809b008200fc7ac91170d661afc8f64dab8036116c8269287076d35ee6d4814f017a009c1f48041194e09fc88b86b10d661b7c35f870310023c9c6d7820f003635ec158844b047e158c1dc4d7b808200640388073035e04941578d7b254e3a5a6d4c041007a39b26cbc2b100dd35ee020803d1c7e3c8c06f92089adb4e3c3ed4cf1895622ba649c63900824e3c31e88ae8ffb118445747db89e203a402087db0ffa3b3c6788c931ada01041f480a701360fc42558ee8992701046498d6d8c723bba678c041007a38cc06f803f1d8a04049f1802707d2006c6bd80b31ada365c360806f00e20abc22591bf1d7a33c48b14d979ada01046bd80b3007a38cc06f803f1d8a04049f1802707d21ad436c804d22c6043c1418ebd099a3c647774d6d808235ec059803d1c6600fc762810127c6029404d81a91ada365c77181d9059a460413d93991d79365e00b92dc8ffb03a4020803d0fb638cc06f803f1d8a040427893e3002e445c35886df24123b8c3fe81a91b2e4b746b64d9781d213c43ed80410ffa06a408093e3007e3b1488b86b90e3e0b1c13f80bd0136464403f4c9387e2118477447fd808200f471980df02024f8c01f8ec5222e1ac436f92091dc61acc38186d70d7e02f401383e9021e13343fe8ee90082006c1db844b08c201c46bd47fd807e0104762827f017a0fa404d801b00320fc47778f19076e0eec75e844b0ac6083c038823f1af60abc03f92a703811f6e64987db0ffa13c4074815307d2010401f803d190e3d5c7358f89222e32847f64d91899a043a6b1c041007e4e147a247fd990e1ff43ed8c9309e203a4080803d008239ac06f81530176009c1f480a50136006c17a92a30c723fc49cf804d19e30edc35984cd23c11ff63ed8c9309e203a40a98101007a00ec3fe8cf102f1349637591d499e313c407483e9190e00f40208e6b007e3d5c0a980bb003232848b18f2519570aec1214ca181be054c0138c8d8d661b5c79447db992613c407481530176026c020803d035206c40d587db1cd636b475681cd00fe0af400b803d008239ac01f8f571f1233c413f918125ba3f4a3edc0e9036206a427881530176010404d803f007a0fc465087db1c8e358c738807f055e) (q (ReplayFast.packedGroup 6 0x18e48a18d3719ca4e4c2c2802f041e1a9236ac1cd071a11bc03380df014a00ec36e8d010c72450c69b8ce527261614017820f25da1f8436a82cd021e20ac68d46dd839a0e342378067014e028c01d8031058e326c36e84e10eba22ac69a47f187d2052c0b982590036162c37d83b90896037c05380a3007600c43ed8c89191e31fa37dc03f007633cc3ed8c808b170fa400d83b908960eec26680df007e00ec015858b1052331a2c5c06907d2006c1dc844b014e028c01d80311942334c668846f0df6162c66492e118fa076c29b8cd68b17010401f803b0c7618d466c85bb0b151bee16382cf199218d466d425982e6052c06f83e9007e00ec018801b1132018c01587f11a5633cc669846f071a07340d880b51942112c1db84cd021e1bec36a86df0d3209643e147f187d21fc41da8cb898fb00c4650802b00d2018c06f803b002e43f436e831f0d7e333403881a925ba31f2650c02b00c6037c0e680b5198a20c244cc1730296037c1f480a7014600fc01d803111321f6c3f88c8918fe32042258c8f80ce11bc1c681cd0c7a320c06082c719361b74270875d191e22ae7f38424913305cc0a580df007e00ec6958cf319a611bc1c681cd1156340444c81310dd21d541eb85850c7234da44cc03b113122ae01d8d2b08de019c01f8cf30296037c1638c9b113313849da8d348d53093c3fb834b02e6052c07480df09e204041f480a7013600fc01d801b19421aa41db8441099a22646798cd3039a32c468088ab058e030464580810382144469a847509c24f32658c6a907d2006c1dc80a7088622642a98ca1049e029401d8cb1191618e48a1857a913313c424a889909c21b6a658c3e900361aa405387f7076e13342208ca1049e0d2c0b9814b09e203a401d8cbd1155329e30e85ba915700ac27d80df19a607340d8810f0daa1b7c3758c93031234d42888cc08d530fa43fb8ca1049e0d2c0b9814b01d2037c278803f007600c4225845f0d5232c46538cbd19e6334c0e681b1016a22ac662c6c10d7e440c36e8131012e0f0c6b14cbd849e1fdc1a581730c72321c9e24ca7849e1fdc1a581730076329a658c03b00c6322c1f5863919211aa622f83e90fee3284127834b02e600ec3548063194f322c6438c7e8d53117c22583e90fee3284127834b02e613c40748101014600ec00b8ca719a6332463f8469278a031435481db03a6335c65e8511038e068a354c02b007600fc66382c700621aa415888011989329e22f844b07d23284127803b194e321c6454ca7839a093c0a580e901be13c401f803b006206c405a88ab0d7e321c36e8cf3058e3402650c45b0fe1326e0e680c122011b7637086dd0d95323618d8388905700ec00b81a903564b7466046fb81be1e6436a8f288dbb0f1c09843c5836202d437d424f87d2093c3ed86dd049e13c41f780e9004e1fdc1a5817302960fa401f83c51d9635d440087f101663ad4225863b1d820a149f643c5849e18f436e824f0fee0d2c0b984f101d20f1405980bd1aed0f161f487f108b6112c0b9814b10560fbc01380df006235dc76983c510023ada415c3ef004e037c88b827f058e1ac435c871f05d620ac6c18d7d1002019c1c692ed1ae520ae15780df222e1ac436f92090d661afc1f780270062005c00c83c500e206a40d7882b10023a549538ee690573aec96e8e888dbb093c27880e902961b7464a83e9014e026c255844b0062323405d83ef004e20ac37090750d7e1adc41891630c7a366c4008d8690570fa4053809b0956112c0188c8d07de037c0518c930f760f0c1e38d630a6e370431d8d988dbb093c27883ef01d2052c1f481cd0176009c06f80a7013600fc255844b0fb6116c31b8d951ec220c4747846f071a1b0435e86c322061d1c37f8c9327b21092127c4f107de0fb407480270fee0d2c0b9814b007e326c05d824f0dba3da4415804d0c722004783482b87da00fc01380df07d2029c05186b10d661b7c3a386d719261eec6788f6707860f1c225845f0a623d7c27d84248dbb02ec1f68031191a20ac36e8ca122c6329a650c6dd006232341f483ed004e037c35886b30dbe1b5c3dd8cf10786117c31c8f911e22019c97646dd81760fbc1f6802701be0fa401893931e5e013410786b10d661b7436f845f0f7640041e180670d3920ae0188c8d07da0fbc4008f95058220aa646c1cd0176037c88b827f058e1ac435a86df21da1eec1e583c72455093e1f683ef191a093c4008dba849f0fbc1f6803f049e20047b4424f8362018c05d802707d200c400c8ca1009a093c37086bf236201ba127c1cd0176009c06f87c30f76094c12783c3078e439a646c0bb07de0fb401380df007e00c46588c8d1ed20f147974cb181760fb405380a3007e364c6c491630d621b7c64985371b71323605d83e907da009c06f81b119623434646804c9a1b18e47834cb181760fa41f6802701be00c41e28ca1222e329e31c8f10994306c465043c580c60f1264dc3e907da0fbc01380df007e00c47638ef9193635fc03180b310023afc1e2c20f078a458c1e192b29937326c4008ebe993700fc7638027006209ec10786dd08be18e47788ed100ce0e349599116878b083c13d80630166458c35886df21da4bb409883c501260982642c773099d31ce265865e901706c40d58d708fef1fdc441480983e6150a3fbc4f10fee) (ReplayFast.packedGroup 6 0x1df409184e69033145c264865d0cb21954256836910960a6440c48a192b2323c5ed481988662064011488999f24082420c98f191e316a40dc2f9021a4fe4810481986d603a440c881b1082222240dc041007e206c335902f21521f1c3e28773205213443499131021a183c4be481b9152323c40d48199142206464788a69c0b44c4584484b8a2e0a6426484331d0e107c011884b076220f26fccdf91c0a1a3c7004e898136008a3d4c7af0f513a1e330866516013a0e0ef80ae9cf700d4882487388be21ca739c585113138863e391369bd31a343d6873d0f4a37a2439c45b10e520f6074883c931b48f434448f58cd640f2439c5130866107c43988f5131a060c7108afa91eb21cc289843311ea26364c686531cb7396c73592d31cdb18e42bd4e6b8586397e2bc863e9cb718cc16f90e90585393e2778c94931b4bcc15680a505a6008c16180fb23b923d67148e33204a144c0c1841f0776375c72d8e4f0cca23d46fd898c9c7707dc471498d8cca38ec08684d3272a2daa47ac98d1ca223d24c6c6690cca0d4433f8e5f1292263c4bf898d05f612bc1a589889cbf0434269939516dd396e20f8e558cca2b5c729cdfb15a5393e9798e4e91eb23d46fecdfd1baa14ec7004e5182f6104c0bb4e4f855a0b4c7234e4b821a390a720cce5058521ce219819f053221cc4208e4090e70a640cf843310e60ec4724c02310b703a442d48738cca0a640cf8433083e21cc0114e47848e0b0a721c4d30ef60c62720c023113b03a44444841883e0ec40118841114222743338dfa9c7f043470a484b909637ec426487390e637ec43e4e218cce2f345e88e2116c938ee4aa893d1c42256271ac21d05b60ab2719c09f013a0ab400e81a09c5303bc08f4e218bfe491257fc60f214d2bee57d8aff1c37198c6fdc5ff1bf538566ed8e170a763872709c4d10c9e0c526fdc54924f537de91e91369beb0bec91a4df18cd648ea6f5d13d226d37a62f8864d0a920d845614de395ae17fc5694ddf95b2377c2e989aa9bbf2b6456b8ad3226e152491e85f09bb314946e54dd783be081a3afc4730ebd372e33b92a49b8f11bc91346dd81821b726e2c0bf26fd36e69cd93689b6b018c9ad42ef818a0bba6d8c03725c536be0ed921e9b5b11dc9084dab859a480a353c0bf0d4d32be3378cae9b53075c9ab4da18bfe4d0a6cfc2d725b5336e01592188a1712dc28547d981821f623e9c0390fa51f2e01287ca843f087c66d4d9983d620022b5c0cb0ad520c6015883082ab07840aa4d978bfe4b226c8c0f526e536260f891109b0f031c36747c3806a1f0a3dac0b30f69143e0f5850e8bef17dc84c4d8185b640fa6b2cd65010535fe1c984429afb11142218021073e499c1554d7b854e02b42214d778b1a1a6a6bac64b0a1135ce0cb85189ae301949214d65813e028415380210885358e24682df015d34de2448e689a57065c63e4d0d842a09ba680c109254133ce91b901c99e30b5413a4ce5803a091a3a7c74f000200349094cdb864a09ca66bc21504e5098e911826299a3196c2de4ccd8aa615ea664c3130c9e133a663c1511be5331605e869a998319741a44cbda1c2013a65cc153004e482a34dd2230d3532d62468cb183e214d2657c4af09d1202e4058d811d2132b69d58d10994319fc2a885b6915f22bc83f4c978576422264acd3b115f4fc44574c8f821a4a6a414c0251051322e10782cd04bd32260638080990f0aec2bc8c7f842e091263ec4c10a2d31ee0f592989163197c8b288ab8aba008a44cc66b218e1a422cfc59f26d520ae10e9094905302cc95f804c902f3cf413f88b09003121466147f78abe10d42fe47f181aa08223edc027017a0132381c1ed070d1bee10a82768d8b0b54138456b857a01fa278c6050ad50d2e2a385c5049f1a0c3de87c6824b16349b740e9814e026c01f803d07d203a4278824f06961bec01383ed07de392c73c8e810fb618ec6b38e55016609fc255862d08963a0c2c688011c86049436293708df700f401d8cb6869700f401d824f069613c437d8703271e32b2381c3ef007a1c0c9c786371c751c0e1f6803d271e38d237dc03d049e13c40748101007e07cc37d802707da0fbc0a9870308961fc40e387f71c9239f46b286391062325c72947f7807a010401f86370c6235a47278e870b7606c42c688168fe31c0c1f487db0896054c05d83ef07da00f405380a3007e00c47248e7d08be18e47398e5300ce11bc1c682c7222e1ac43a38799084a074427d85351cf51c0e1f4815301760fbc1f68027007a029c04d803f003612ac7248e7d0772158c2bc86391c82394c13d820f22c61acc35f87030dba08fc8de8d648df703a4127803d00761bec63d81b103e613c408081c7190e32d401d803d007e32bc02086370c6232ec2dd8585102d1bee01d824f007a32546438cb48dbb06c46cb46db8372020236ac4ad099d1aa625884ce8d4b12c4642458b8d2240ac8544259841e4de2127c34b06b213c4074834b0fee093c354825902e600fc01d858b190e331a2c5c4f101d20d2c3fb824f0d52096423481730296037c01d858b19a24f1403386db0932076c2709101058e18e4664458b81d213c41a587f7049e1aa4643825987d205cc0a580df014a00ec018801b04b20eec1dc84cd0896162c37d87f11a56334c6458067071a1b5404480c11a02))) (q (ReplayFast.packedGroup 6 0x198c58c4ddf8982145c6fb842f1c66396c6ef819b23120ed422f8e409bbf130428b8df7030610cc20f88a125e60ed43348ddf1bea199c6fd8e6b0cce37ec5f54df597de37d45b74ddf883e377a747ce1b15a539ae6fa8b6a9bef10cc20f8c63075e0ed46fb4e5381d2225a6fbc84f1aea37ec074888e9aeb03a444a484f8cc2199c4274c63833e3b1262ec66f247530f600e801f055a02b42244ba5815202ac7734b9b85ba2b1e0f48384931b1e1c934473b81a60172394c183248517c600f811c8bcb1cec89b425b8bca1ca4320825b083e17c45668ba50cce3a3a2f8c5e504b61ca43208b9b0be22e9456345f393c62f845d8898d0be52b1e20f8ecb158d2e96778807d0c6e18e473545f19736107c7658665083e17c46fb8ef09737107c7658be2930f00740d349838af20b0a420c6671305129625280ae8f53042418a472b80362102394c5e504b61ca414c87a90e562e6c4c3866b00fa107c29190a90f8e1f3c3c3879724c614fc0c181f303851a1e0848686930f199c20f89871bf631125d0c5ff24612e6e14c87a9158f199c20f8dfb17bd260e6fd8c608e57179412d807d05321ea4394841f1306261c6248c430a462b1c931933b0306193c0e281c3020207cc18a872b0f2e14fa563c7890f9244dc2e98a0a930f12c420f852326761e243c387750f2614fc26881f302024a8a4c1c2990f521ca461f8c5f18ce19ac4c18985a1521f1c39d87250c9e0c4a4c1c239143525d60fe80ae92e307fc08e472985321ca43d4c07d07561ea4420c0a708911ea61d58449004602840558193038a070c08882088e7732143e34729883e2bec3328ecb0be32c446fd8b0c84b71794420825b0be1093e2a5866d049d142e333930884b7199c20f8e5304b637ec2858729171625c40c292430e761e3493147299ca6096c20f86671bf6142c3208e35210212c4394894505f61ea44c385bb0b86323c4c547a98a9619cc3d44729821a107c760450b8c8238d4840841f187a260c5cb810d18c244cc99687290b861e942dd85f318b9096e729841f130a096c5c78975030a490c39d878d0a15096e72989850c8238d44ac841f021a2b1c258908117522e8412d87c7226e170c2e285bb17492b1e0c2922f214a490a4c2c6411c6a42045cd8985187e317c0868c67265a170c2e285bb18c5190e85c91368c83121c16f8ee68be321042f28e53158d14266ba86410c8617c446885089aeb0e0c93d87851ae9394e75a82ad00420894224849f1ca537de6fb8b129de337a41568eb5815a3ad26fbc5c30bb22c3c6fb85f29bd3089410b857a958f107c57d8de30cca0e0c3c28ac71bf637a45618b0d030a24aa563cac7162224bc0c2922e9dcf0ab401084489dc719ac76cd2371c7d142e2858c389daf079c07a81a29da342a4767c7c70e4a1dcc7094ecd8c9e1342763d3d5226d19163338dfb0f5649ec4c587c70c8a42a2760d25b1c7d3afe8228e3e9d6f14b475b4ebd86fa0d1a75bc3cb1ff93aae7bd8ecd0a763dfa619c5230a4a30ca723c54b24f521062f288411d6d390e67d87c69c7f12c499d4c9595a22b3456c8c8f89624cec439c66b10e52106243842d093e02ac05080a71081313e5888b1d1d7e2c22420ce47057a0aec840841f040e3b147608841189e0ec402e86390af6194c2a892ff1c7e0dac27788af12962ebc6478bac915f22bc64a4ddd89623b1c9174c4f8cce3a3c1868c4f1bba0da2627c36b1d7a313c4ad89550ba6240a6eec1831c523aac6ee895b120617fc2a4866b1d59210610382bb1c860ec402e86390af6194c2a892ff17de27a45db8e3f0bae2102721cbd112b22fa44f4810d0472390a760c2bb1bbe0ec431c8ad70af6154456c89ab1592175c7604ecb89624cec763d0a3099d3b1614c80229c9f393c27788ae9c8f0a647234aff97fe311c57f8c3a9c7f0c341b48e2901ea0d341a88e3e90830dac4204ec195a22b6456a85230c1e226267cc95b19f2255a75fc52d27a13af63338ebd189e3a3a420c84117a13af64a98ebb12b5313e333810d1bf64a6c5eb48b5821a042445a484190824f442918c4e9d77148c9e84e4788be39ac7234ddd92aa2f7c755810d0a4637740d68d5a9d6f179475ac39308913ac63338dfb17be4bc45eb4eaf818a1b226efcde31bbe2b4a756c5d3233d3a3e7478bd09c7f05dc71f4eab8cce04346fd925d17bd38fe27b8cad11be38fc45a4e9d8f0a1e42439d0a10d05179643985e49d2f199c6fd8ba29cb7006405282ac90e710bc2198e9710e601f40e281c30a2e03cc72d4e9b8152082272dc8a1023a07f472d4e97886610bc4398e9580fa06540c88e5b11413a2692190ab225d396e00c8217230a0b0a439c07d052a065c14c92810386145c07981550caa197474483692682078c104803f10330e1c0b283488bcb21cc28b86591032179472d47a98f5217ca72dc41f159a2f4472d86671d1f37ec5e647e58fca42a267cc60f2191212e1e585908bcb21cc40c85170cb212b442585e519f117ce2a5860f0be5179672d8665083e37ec3328beb17ae25545b5866f021a149417d92a10ee21de481486a30f8217943484cf9883e33e472dc45b1ca7117c72d4cf98cca394a453d29f2261212e43988191c6a145c32e8655095a212c56b48a1855a0294011484b96de25645ed88a10a4a043433a836b06de134459a8771069a) (q (ReplayFast.packedGroup 6 0xc5a773cf7514dd39566f18ad8914f14944534de39ef63dd4036891d0cca28b456b86031bd60ec44c5cac90bae26aa4c4c6652605247648e8de30cca3dd44c58c6d131e065c28b8c5b1556197433a85250c0e26224c5c91d1bc63dd420f8e1b1315315e8988b0a931719944c581970a2e315c552865d0cea1494301898986d20dac87f491d9bc601b42178f751dce24747b389891caa3e32320c64120413e3649086071ef126264c4866b032e42a428b8c550f8a1974292902906d20dac85d4e97a7aa42a248ecee71bc601b47ba842f123a17fc7bc491d9ece247472ac1970a2e19741b482dd054e00644b893411d2e070248ec6651caa2472773cde31eea3b9c4978a3d162e065c3038517161219741b4836b1f193b9e7ba841f2126199477350938a9217fc332927aa0ff032c31f497180f2070c4b881c49bc73dd46f1907f1ef604343328c6d155608ec30387f8a0ff3dd46f1907f21261994850c5ff21331d243ce8a6f212b08ec6cb5093821a199455286030e921dd49508c56a0ff3dec6f1502f8ba237aa7afc60f16353ca62e88da09bc719946f18df115b13b9e51c8e558cd620b26bec6031f6d35ee11d8c2f85f20c4a614c39f26a51fe63fc868c95f72a246178aa38c06391a40cc5d91ed216ec31f8ca121951d9e1138f688c8b17fc32245ef8a96183c2f544398c06180451841559af635944158d7d032e070c05680ab087241c428b81c5213a088c32a811d02aa2062036cf751af640bc2f7806d0ece2a8c4958f5f18712bbe3378f529547107c70d8bcc8ecf3dd46bd902f124e35f421c83bc80db17bc7ba8d7b205e2a8c333806d0cce107c3b34aa3883e3dd46bd902f0bde2bea036ca911836310c495823b00d91d9e70d8c17151a19143b34a87a51a1a32495c92b0c0e1814543492b9546182461446458c06180454245ef9eea35ec8178d6510563c6c20f8e550c8a19942f7898f15562bbc61845ef9f2a37ec93d85ef131615142a5860d032e41fc63546459caa3dd46bd902f1aca20ac20f892b1dce191479489889dcf065c0e28e9782023b42322c41f0cca37ec322492b8cca3c6c20f892b147a2bcc4978aef8c12065c0e287c10a2e04043bc84ad09a124ae3328e971dce37ec306854512562bbc0cb907f8b82195428b4e559eea35ec817841f1caa2f1c5f78ad917d629bc3008549174208ec9498570a0731824036c06d20720ae272acf751af640bc20f8e549af7007400f8d7aa07f18243b3c06d08af1f043b38456a05f0e4c2219071044a085c8154e559ef63952815c57b0bbe0eda7fec6011f6d3fc611c89ea9fdb18047e8c5ff17813ede3358f529f57183c56a4f958c0217fc61544f189e23e4681d91369f1b149487c4f898bba16ea7c3c4ef1e953e1608693171e213dee086866b0b7e42a27bac25b1ee93de63328df09eeb0a647b38e8f87263a3a7b4c5510bb215ea7b3c4c9033e145a79ec47b08852bbe5778b171e7a2c527afc67518923d4e333923a9e7b18047234f299c36199c794810d1da230c4302928b09a53b4698b8ed09e53199c4c7897f12d219bc7944f3b895e3212322c9650c021912797c66b1e53181491d4f25860a4aba74bce970bdd3c6e1cc848308853b9e74b927a9d6f19741b44e978c02386c5774e8fa0e2110a735c5ff0f5537de17c84b72085377e0c18506987b19d487f4ba586a205da592c641226d22862a485ff108341b42b6464185f24f522f9cf191bbe2e94320820708b617ca367c7c70f0e4072320c09f01423b9a2f9c3af1e3613dc6ef8f19187a22845d286411c6a420420f86cf1d1e17cc4208e1b0b7617042e186690cfe1a0c0a483510f8e1c94592810102ee0e4c02e80a108912c96899831505f22c8a450c22507422282420ce1b1d2e21044c581851bed17ce20f8e1b17ae19d45928bb31c3617cc50fc5d70b96287a2f9c6830f8e1e1c80e85f2964b19048408c0b17ca3adc63546cf9e3613546ef8f1915ae0ebc78d84f7187a2e943208e35210239ac2dd85c30726112445080a1044a1b3c2e0867f02920d445f78b2502ed39ae320841f1e4a4bcc5db86691e523cbc34187c70f0e39aa797c5d10b9631a2794c667175231b462d8c6718de149417d84b727013c9615682d30bc218fa592c101226e1f1c3929133062a0be45924f239f463f143478fc89e37377c78c8c3d2102107c1d7845b0726117c22488a10142085c161863900ba22bc5db8e1b17653c666ef88730e560a64778c07d1de23c3a788ce4321513c3e26184db072604540114ef187261364011819303893ade3078eb690e70ed414c8ddf0e56130c4394ec1a53a14f2758c7ab0fd244c2439cddf052a0a644398ec11de23ac2783c11323313c161c980229d631cac20f84db0726008c0898e1b15a63ac471dce3b12a93b066ef887305323b0414a8ef185321cac1d784f70726112401180ab061a044c1b480ff02760e1a762c0ab070d3b06395841f09b60e4c011811317c625644738bdb03ee4bc275ac53f211e1a0a74ac4db07264682735cbe3203a2f6a439cddf076a21cc20f8e1b075e060c6fbcdf717d539062928c4a9bef2ecc5eb8bdf0cd6498c29184b70f121e1c3e487810f261a0c27283eb0a7921ce1d78183083e2fa45f78be3176e498c2e888729bbf1304219842f0a2e37dc74a8dde9c6719ac9194df58cc2) (ReplayFast.packedGroup 6 0x26343c98a3716261824942443995da2bac25b8af315ea40d421c8661208926368a5852113194a9621184951d3b14f474e8506a53f1484585529d890a14da946c5250a462c0a945c661226e1f1c3d591d588724752936c0a5054d40d6579903515d949a6918836903c6070281ad14b206a2baa932c6611bd5497e9228368a4bb491401192558326421a7efca9f22962a62772cee51fb614ec7ef524586160c34011523d89c2037c03392baa46f07fc0e380c702f148d685492338ce219bc596506b8cce41aa918c1c1038a032410450ad822e07148568082a3f347e4915c4c11a56065c913c51b090a431c29b5223876a35fa90fc4232301486618585570cbd484624a9344a3f30ed48fc9203a3aa18043018a60a21b00d488651f9876a3edc8fc866717ca46042118bc6a3f33edc5f751ed8a96183c2f651e1a3c218043018a88a3c32aac3048c30a3bb149476093c0984b2a743048c24a3ab29b43048bc4a39b14945ea51bf84620c4a8dec5bd0b72457e2459078a18f02a40f8909ca187149444c50c1847226926b2c1c5038235942178ea88e2f199c3a487ad21361c5c18b82b900d24c82850c10103e60702837c231185d40f63388f52a05f24440aa4f2f8a4a430a78cc4e51c871e043c44c63a26e40f43e3864d27a52c5e72191369623148c87f4985930a318c863498598c617cc036841f218226145888b171bea3cbc78c8a3c9e5f181c1c18785203a2c224c2d1bd218217cc6318667083e26147db8be918b7181c53649859556316c4c28c6c98c7318c2f98ad698c717cc0368d2b18c63d9c8178bef0cce2fa47978bc4a05f0e4c1d98d7500460a641d9866712b22f145368bb708b3125422c4c6f8c720b0a631c5f300da130428b83af1aea10cc7b383b500460c2c6318c6f147a2c5c58e8df5205e2b92637c4c118de3fc48508c6d15562d7c303915e98df42846368aab182231bc303823b20dd42863338be914da2edc817c607205d3906134837b06852d662918e408e572a7c6bd8b588be717cc863806d1e321cac85085f3147e180c0368b13083e0ed46fa83830f0a407458550a1a14246f678c806ca14301b43958667076a42845f5515f84762a1a7f8c67f0aba197a778c23b0472269a395c5f3218e1cac14c8ff090e7196432a915e8e5701b42f9872b1fe23bc44395087a10e0da2762c0ad1d8946c624a853ca34317444ed519f8bfe4cd24d0c23b134146061c187852676192c93d517d8aba19fc8afc26b0b811a163308684a27b17fc497487380da21cc7f8c06d076a3fc2888d13921513a3e3ce857095f70e4c1dc45f39ece17cc888913d15b22bec7478667083e457c5e34afb8cce3c6c20f8393088611ec243881915f6457e3008e4717d944f62f990c1876a01b248dd0c112361f1a888c5f300da0ed42f9892f1ece18043018a611d1e19ac8548bc30f8a40a46fd852517793a3e7b482411d1d43a63008acaa13341a42dd45f38be643a456c91110bfe199c84c5111a1d22faa2c8c54b0b2143a62f98ff1925e365e2ff90e88be7365c0368d2b0be53fb63e892589b2f44443338fed1f2a2fac3a4879d1fe2365a7f6d1111fda3eda896c4ed09b5445e243863e916319fc458511195a6107c70d50cf8a461e243f59263212742ec0c1926c950f199c54350818c0217fc60b506d8cce1eaa2f7c6030bdd3dd630085ee99e7407461d425b8bfe4b2c9a1406d80da096c20f8bcb17a619ac6798bc88bdf17bc86c8dfa9d7f181c3d54c5b98b640746334e3f895e31426bec23b0472265a367c6cf0d0531968369342943709bc2e049858c0e4112278c10909a1096e278806d04b6107c7658a9d1622286c118898495471cb475f498598ce19ac4c244f180da13c412d9081072611242438447093e206420f866515463192587c6030f812a8e20f8aa31dc635f45334aa38cca2a8c71f85231dc61e3458d87ed1bf52a8e51b8aa3161d37ee30786730d21096e036825b218d31862588988923b0be43de925489e313c4036841f1bf624747718c60923b2f9448e8d7d153537ee8498f751bf5424e7ba86651db337c45894ebf8c920c4a6fdc6651d7d13c603684f104b6107c6fd9093219d37ee3358ed9123a3ff461144f180da096c20f84f116322c4c2588dfa89e319ac88885491db22bb427885d3136144463358ed9161937ee26787770f4a2e82632ca6f0c060e0c3c287a10bde38fc6324c618cca37ec3328aa518c2180c75f48a184762282882c0c900fd43a63018a68a19f1994615930d18c1431e1c98446a173183431f50aba62a134a853c5250d2142961188a0a8b230f2c2e5859121511d163a287c48b231f343d185909f1b151c336912c8cf70be433d86a29eeb17fc3018a38956f19b455b484b8a96183c425406d80da3dd4773cbd317a225fc531498fa4ca15ea4bfc603125f19ac99a491d8bfe3eda48dc7a70bdd20b63bc908c80db20b47ba806d1222247448d8665131e248c30187c10ef242344c0491b8cd642a43e387731ea6246c301908d12fd246e33590a90f8e1dcc846891a905b24747ba806d122224c4332882c92233d9c21781970a2e19741b482dd08be0a9c0e1897100324d02416c66b122220b44974e55860a378e33f8348923b24746f18e55021a107c773866517de180c34687c10f5a1cb43bc87a509a217bc3278bed0ece))))) (q (q (q (ReplayFast.packedGroup 6 0x2284331868d0e5a17cc17b830525d61cac33183830f0a39040c184b10a92410c33b8717157117ce45086630bda0e0c3c2868d0e5a1eac3f481550be62c746338d7b0a4639045af8183183517ce2f688a102aa198c1c187ad0f3e1e142f981831c82425458945f382aa228433187ab0fd20da41b5913118a2148c87f86490e2e315a0aac155053f1974913415597de065c1b4836b1142198c2f687490eea0a7c0aa909d0a3e040487f864709a10a7e4509255032e0da4843801906d6198c4b885f306fa0a7c217851b1ae6147c83284890d2e21cc3078c3d18b117ce0cb8b09218e17cc28c48a18c0e17fc55545ed9892152454886630bda31048c08501187517b65808197152608ec6248a910cc60e0c4508a870f42170c5a78305210e47b44158225188e17b433f913495df198430192c7156a2bbc5a852f1818a126a975cb1d1af62d7a395c6070cc62c4c393872aa5c71d1c35e52e1818a0b2c868491d8ce2247296dc5210f114b26254863e9523181c2ff8a90a477198c91d52bf8ef6134292ac01d24a91ea617c87a8934308e44d052bb85f219f43d752ad8306070286cc30d210d1a5e2f690d90d2d14061c187850f561fa433a9131229614041b5818305ee0da2766c74920d61dd4766471784761c5a47cc5230a4a23e28e6c52323994a7e3078a6a8bdb15242f6528b80da14620aac19702aa1462913c197244e499a942ceb1186949b694d8a34a36f4c9c98e48d183fe036a252c4871852112224ec49d094917ae46885eaa1ef01048db47898f1243da92ec1972625263624a898c92571914495524787360f9a91cc109262948de1719358a43f19bc91c5219815612aa857c3d90b6d11162428444a15b1e1428250a5892a40be85786a88f131e243ba86a89db3042498a93189c7f1f5c1db4cf3a53a146a584d29706d11dde0b992468873028429b407980f210e4584877698331eac3f486909613065c5848c19215a197428d8c618726309624284429613177c58483a70cba0c2c18690710886146a60cc197205e14623bbc07908721ddc74391d51db210e43bb8c19160201e457a8e8709622c7494f9048983301e43bb84391d0e47546f8477780f21ddc8f08c190872310471f898898372aac182836906d61a543248313046228a260ccc1923c2318260cc4390cce47843e0878d189230742118cf28eef01e43bb8c251f6d1dde03c91f90eee10e48ee8c191836199c5488b4d05f21d2484d90a5062530663bb843923ba306460dc4230cce460260cc3050cce19ac29187c121fe1e341b583690306452c61c47778872199c8ee83832052306c2918dfb18321d968ac8f6888a712c42118495099e114c3b28776a3f319ac93086a8a123424485451dda3ba18243008a90a3bb306c3018a7ea1ef12c428250ada08a421a84ec1c1038a0324041504580420eda81ac6a518492c2658490890af540b62a892ac9ebf108c7714e9d8d1a1cb418986492475309661286010c062a0a720c4b1260d32b665685cb0b9a27ba695c52314cd32b65fd85d71411313e338866d16952c6e17c867106412c2632d8557210d2bfe5e8860f179d2446335902d21511e565738b1b0b9e26d203cc079087224440cb90c70a6e10bc28d84c9014e0eac0118de90b861954244848d0cb220ac2e083b1095a02b484e836b0a3e1e5474393d1163a28fc585860318791e569e88aff099e1dc43ba8795205214fc0f981c102024c5c34a4aff89de2bfc6244911922235ca572cf1d1f7e3f247be8d111e9602fc16593ee8aeb123c057407980f20eac2ba407988720ec427783ab0af201e4297806d0bb218dc31c83e308c64d2c9468f971a723fd48048f3107da0a144d645759bd215d2403d00b1dfa14ec808429f80320a7c0574575a4da497203cc439076213bc03c857506a62b9400b803b007a026c05180e9023a0824656880695cb10e41d5925d003a132c5728de895e741e42dd457580f210e41d884ef0aea0064936457587620eac2ba906315ca37a492e4ae587561764340921924b915d6922925d003a155c265865f0d023da484492a906a22c2203cc52f08720ec4277857500f2005c04d80a3023a08240e384611c2a22740748109100d01e62ba852f087201b41d5925d003a04741ac83b1060a49a40c7801d02860eac26588b107c614bc7208de90c6e18ac247846300f202ba2bac3050a5e10e403683b109de15d400c80411aea421c57281bb08c6124431b8631194203a4448888b112e183c8ee4ae5830600f401d8179037203a4231888b111a12444c6457587562bcc92e9063243215d4196925f037637a431b84628aeb0eac92e8de9060a0ec41d586370aea118c32f934b21ee06ec572817e95e70c141d883ab24ba00742ab84cb1162197c1f18af3065a0ccc92f9237031e0a7c6f480af0c6e18ac2474af395e637a2584c17d246e0172579c63708c64d2c0c0817d03722b9619f925e909b39847a58d111efa3b6c1e48fa2908f050c1a144398872130469581970a3620fe242922288730eb41da844723f20ecc2978ae5251a10e40c190ad09ee49148018847109a108c41f4ae5a3f20ecc1da852f251a10e40c19087215a0da48448de909ee0dac7b485c30c56313c9458f5f202510e6946843915ca12545798b031612108c74e4ae595ce28bc5728ae10cc2182490f4af38a7a) (ReplayFast.packedGroup 6 0xc7c84a5135837203d40bb42598b1a09624c6c7770306473489a913717722f945e3898d17b944d63e387cf0f0e1e5c931853d176212545df50dd850a09e46764e3da52201dc9b0885b098202bc787819109b238f428b4d65832207f40e0482190420b7c156862b1bd120862a9862b0af516fe30f861d0bf20a6c14b829d0aa6178c15785bf0bbe15ec96982bf104123462c28f6c904335940d48821267223441ac913504e23594410933907664374468835909e6368c7be8fb91e963ebc68880b70b0a00946e35135a0a2104c6fb8fb9071a0ffc7d748d1837e02bc02b84a911a1359686e8d649c0b34547c0827f1e9d06fe0c6811103fa06fa6b2c5df035238146b283590076015c0b4816f267202bc0c681bea1bb0e9c1f34d6587d206a47028359029643740b98d649c0b3f1c2058e04a1bb0fa40d4814b1aca102c702816d038d3ac625b852d2169270629189c08b7f187c30e85f905360a5c14e8553055e16fc31586330c6215ec1d68227057e4dac13883ad0352178c75890dd21f200ec45788251122173444b50f98986008c08a84daa1bb3fdc802838d21b93ac60d485e309b2071c0e28eb103be060c0d38017015e07fc1ac8e05157226ac74489c68b7f187c30e85f905360a5c14e85530bc60abc315857b057e09c427783b707220e2c9698227211606a486e90f90956027406b81a7037e040462e866b0b7d43e60d491351bee0d6487c915302d2070c457818316f63a245735135835219ac89a8df6935b172c4d64df79b463df47dc8fbf016e113c2338df6a26b0d642df810121f3071c0e281fd034d43767b78dbf1f323fdc8028037058e018c05b846f1bee113c8059051095634ec04e80d704fe495c77e90d1039e3f822dfd0a90b7e32b2863c51f113142b676d8fc50a763efa5cec35906a204f40bc4789973a148c3c450a596023a245c850a180fa118a414cd111052368a2f9c5f309a131768108c5c99fb3ce49c68cfc8e9f00e43a750959a263e947a68ea51efe3c7c05e938d041e4372849cb6506de2caa810c52317c93f7e5c3852d17113ede07880f30cbd0a7e335829e9ea7028405582089d73136c0b981c69c0b3ef4702838d1f653ac602e81ff00bd25d60ff89749d1f078c1c24ab995723ce41418cfc9c7b07940e04e3389de3ebc7a58f7d1b463ee47df83eb0502113c4f64e059f7a3ecc7c08da71f8611bc05b844f1bef109c97180749af713bc4578d659a761f2c6df4821910620842e6887698cf00f47d38f4f1cca0c7c4284c638b9a44da62ecbc717ca2f4c8528bb898af1a0432f4c518a6e145a624c3cb1f6131065648ad115962b3429190a498372d7c321c643225d2d7e5b48c8f16c92c7601e80a3070a0d0a577c4c90a2d211e1ac884695730a041458cec955b095c5564a9f890e4d7a54ad0eb08392a1e11d8c629497065c28d4a3d87da1a6a453c359068520de04f809d070d1e366708e3d1e063c3478b83c91d711c5e0958e608d2f0b5c1c346458cfe16e22f9c4b1095e2f522f4c37d015d14068568382853f19d433b8b5482ab1afc03a407980f205545f4850102aa01e42f9829f060a17a43c686030c8a20dc1d492448bd3198449786970c062a345238a95153612bc77185e9123917ce280815500f217cc91587170c062a5454d8d2b0cd6306a38bc92f0a0117ce280815500f217cc4978603151a2a5454d84af0cd634ac55c45f380f205540cb836906d617cc3018a8d152a4a6c85088a68be7065c84380190e2e0da41be837b06d6489c256807902aa140433087c1250a1de42688101038235940f985f31ae51c5e38b922b0a02055403c8a390c06291c54a8a9b0a4a12dc5439020947319f45eb471780f205542808717125e180c5468a47152a2a6c257897120411e3618286970cfa40f45a8469795de28e233ec66118b914060aa807917d505560aa85010cfa1a5c18282f718b6198c346872d062608ec5af46978cfa14044508697155519f62808663163a1e3451e4501a27a14042a485ff02aa0c143318c4114962a6433e829f1bee2a7a620c5010a9217fc331823b22fd14060aa865d0a02489c58948ab8ab622aa54bc19706d125c62968a868e57193c28241558e5605544b885230cd62a5c61ec6630f192a5e54b8c1b896e2ae25afd03d14912c3e303869695732a1c8544a9d89622a1e3e387c50f0e40a48498504946f030c36447e58cd61f924b8c5ff02aa23c63318df08f4b44c471987ea8e570554395866b0f4a48ac4b8872b0c0e3edc0aa47a582aa19ac39587a511e225c654e85ff1ea523c6303923a8f4b05540cb836906d61e947db85ff14d91e9630381970cd6198c87f851f25151cae0aa86630e5648ac3d24873a6661f12395c1550cc61cac3d2ca370f1b181c6f8472b82aa065c1b4836b0e5628d451988a7214249b2395c19706d20dac30386630f561eb487c87e90f4a147c70288f117411c5e0cb8b09218e4a2a34bc6630476191e2b887488be7147c95e45718f3a426c189864d0ae105560aa84fb1142198c280874907061e1429185f303063f7c282823b0c963a3a2f9c6630f561fa41b4836b1d621a5454c86490e2d14064508663163a28fc5858549161e148425b878d0a02140a0aac15524562f922f6c5dd09ed055603c8beb1142198c0aa85ed15562a7c2a491810a022a622f6c1550bda)) (q (ReplayFast.packedGroup 6 0x3fee15f8f689dcb19fc2fbcf830cbd06e62ec863f095602b423e85bb194209ba034c1b900d20abc8b385f7076a020c065863f14fa4d8a601c5251729262e897898a8bef01a415785f701960b4c17a45f7837201a415791670c7e29f42fb82af048608549b1808307564dac225860d2522459c9a584ef115e2ee49a586610cd6162c854851f0f8e1f143b990290d2607747728cad0d521eac2678603095a14546014ee5a00a34ec8058f6f1f32019c2338033017a0b3436445f7855e17dc2bd41b98c7201a415781b92522117c04180a126c213041578083014202742e185370a2e060c7724f71a486271a772cee5226e2b645b889eb04623a22772c7c70f9a1cdc3ab8e4f24862db45b08b6320322d9a727cac9159e2b2c80c8ad4837301a472781b906a20e042bc934b09de3df478e8d111f460a14736ce6d137133f667e8ce1271a3c0a0dcc1b900d2393e15783b50106027c1578fc1055106e603482af1b0206e2685c231225d32e689b8ae58f8e1dcc2c58523099e2f2a4d1c349131b03e432f41b9837201a41578fc121a90a4e04f809d070906e603484ef03720eac2bc8fc106360abc8b3934b05560aa416f801d015202b416283e10a6e211c4c6814b15ca3dc43478ee50a5605940ac8cb8837301a41578083076e027c01082a480d30a4c8b380690196020c17a83b5075602b40dc89a288ab40342eb845494eb3fec9df900e93470f849a58e4f14bd17d61f583f11a1506e631c80698526459c0dc863f0c1a29d420f929108be121c2fa93610af613041138243043619a403444558b96268a034ca6f00d242a43e387250ec6162c22a912f1459403655485cf134d3f3631082a494eb0a4c0dc91670c7e29f49b18083076a29d253ec55314ef45642bd4a758c1a459c9a58a770af6090c010936b09de22bc53a8a7d16ef14942c54a77a2ce4d2c32c85450aaa154c9b58b770a2a13bc4578a75145e29cc53b8a4f0cea12dc7e641b9852606e4948845f010602849b08083013a028426085c30a6e145c0c18a6f226e1f1c3e687370eae40349218a2ca01b293c52c8a551fb740645284f83860e3e0a7ecc03f014a2c7251ec333064e197a3c6c78d253e29b23c6c89915562a245548a3d23c2152c339878d267d3f3617d86670ca13e6e09d817883733f0414982a9013e020c1da82a9015a47d42bc82a9013e020c23082dd05be0b1405680a910564d2c29b84ef131a34ac28c81b9215a3b961ac835102960c6c7b8868f1dc93dc679a8f9b1a7a3dc480680c527dd093e330824e9f8318ac9374cfda1ba33f2149c2bf05253eae80a8fe10d1e40427c1c30900453c3e23f84aa9dc318a431f4cbb997613846944e6d86de271a733c0e9104938b617182709c1b30cc946810911f13596297851b032214dc246847f0c7d2dde2468537015218a251ec691104319cc5f6458b8cd6162a3f6c0371c191e363f68797205214f424a844d17fe19941c1429380fa1e34149841f25220e4c9118447014e121426085170306065401185570af6170c1b08525177a2f645d78bdb17ba180448d44558a4a2ddc22a8b7e85270a4c31e829305e238b41d68a3d10424d2c1f184f71aca06ec1ac86390af6155c87c827101460e146fc4d6589b6196473644d78982146c0dd928685271e3403e882100ee0a4c6f48d650c7d0a4e3c68e5b1c5a0eb451e882109ae0a4c27b90f889af18dc72d92ff00ee0f8c27b8ee10376135c28d8e669dc313dc1f18e5b25fe4a1c733c35904b314bc24780af0392096271ecb7106de2cda12ccf7d1f7e3ee47a58f1d1f5e3f247e2846b018a019c12c4543892a150a716ca3d0f1a01f41db85550af618e403e83b700424bfc15680a905ba01dc10484f900fa422c9a5814306b22132704c51f0a2937e67df8fb91e963e8c7d78d111f923a8c167858d03aa1a9a6b2d1eb0559348e2e6889083fb008c0fe8d23091d07f601180af03fa06340e04d238a5e065428d4b9d876e15547364a3d8f1a01f44108a3d015a0ab40108de9076e170c31b83e3091e147c29784c10a36060c1b0c361173a226456c82fb16e12e7668b82fb1a3928f651e8117269601dc3c68e5b075a2e7497f82bd00fa2084255863f0b86359428a91cd022e359428a84ab09b6396c1f08d2303060d846fc8bef17722f949528bc69bf3193c89b88990f8e345c3c382fb0a0a2da2691c1c10eee4d047e68f4d059e348a6b2c52f1aca14da5cec1170986135414980af03fa2e740c04d2383821ddc0ad8fcd1e9a3eec7d88fc11a2638b42c686a6947b4bfc15e878d00fa208403b934b076e00841c88395055a02a416284ab1a4628f21b0c36117de2b645f68bc70cce37ec30086ae86c344dc44c87c70e6e0d8468ecb6f0c1e2db268bcfab15ad2e9e5d4860f174d28f629a8a3c99733f647ea8fdb1cce382491e8d1c947b4734277898da0263cc47cb90031fea3db469c900908e6163413c80bd1479114e30084528f1b20849a581a90aa649bc14b857b083e4a549488393057a4bfc14d85c30c6e38f405380ab08ca10f424290711e1e495c08a898d1ea60d6491880f50f1a37e484a91351ea2345c7c18fa91dc209e465c51358d1e3e747d08f771e86342476a80c30596163413c8a3ca12b398c7a68f7f1a263e941e48edc931b0454232807d2696263489a81c126ce47347318f4d1f4a) (q (ReplayFast.packedGroup 6 0x32761c4838703c6070a64ac557196d1116222806c991f008c0c9925e98bb344478e882904f63d2a628c11123312e0e7998d3b04f63dba5afc2c305e20ab2555c5bf24dd2aa6292910e9533078c5844a778c122ef2535d3890985261e2e68bb492374eac66593af19391dde5dc8bed0ec7173c4f544558d52299a12ccd0b13b900b63b2802c832318243018b82805b00b41da876300f209643b192590f9a1d5c33081911be218243018bc4832311540c84763805a0ed43b18e53005a1ddc12ccad916e229bc5e382590cce44bc30487268ec700b41da8762903b19843048dea8ec700b440e92590f8e1c943e4866110b61ddc3b1841f24de18342c5851f249e1d243048acb16c6403489747638ec6246c3b18725130e44bc11889dd2422276a4c3cacb24222b2248dcb6324222d823bbc3ad0eee37e240ec45524b21f343ab81908eef0a8c92284c321f21ddc782419194c2297c535901914c900b6016819100f23a1c40e8f69044e246c537481d805a064403c881d04b23a1c48dcbef15b22dc4301931e903b3a1c52e8a93147e2aa455582fb0ce6152c32884af1531096656c823113d5064653e806903222d7c2bc8191005a176403482588aeb261c1524259886e4a54315863925fe09640e281c320b6454c02d8cfd1f923ebc2ba8f4a84b336642778a6f204209620c8c5530c5649bc8ac81908e37065c62e45efa6c618fa1b0c1f106d106461c9902a805b06440168079244e01e41b0857a89af02a405592191dc1115622a900f2025114e24f911686c3155c1554269971a183c5c742599e6236f41588f96832309642e191370f9e1e5c2ec802d00f201a41b084d708c60eac2bc8491093e18b425381910a3e14f20c8c5c3226e1f343ab87c70e6e1f3c03c885b15de1464229802309de246c0c181910bde02bc134871b13562b2440e83f68e3708c47b844d780d200b403c825906c2176421791970af200b403c85d9083e170c89b87cf09de135c38d891b94c620b453244d798a2135c3478f348e371c6c1188ad71592246c56a471b93d2279c48d89da8bdf17bc38d823115ae2b3455d92f5155d1c6e4f489df138e4bd44dc45ef949a44ac52044538e4a13bc79a84531a2d0d862e191370f8e1dcc39285d906c2107c23184910bde1c6c62884d706261a3c3278cb88e3744dc3e78797201a14f22f7cacd0d522b421b0c5ef192a323c11889df1dc6278a12cc5d9251e18ac016807904b218dc2e18a7700d21c6c0c183b706c2131c704471b8386071428c905b00b6454c28f90b31f9234446d18fbf1efa3ee47d18c5105a200a405e82850e3538fe0e19153038900b653e80691c7e00b45afd26f0c5a118a016c5d91c7e170c53b8069086e456497f8435083e06a491e8b5f0386071482d91531e3a3d2c6d1802d1ef92d7e20f91370f8e1cdc0c18c9524862d7a91ed1590546216c64780230326070c0e2905b22a648f271fce3f072637e271fc5531c7e40aa7d5c98f032a070a60dcfab02e63f2c7e7868f1f4d262e4c58c1aa4db18f42314a7794ee01e49364aef832a2bba936c2d305510bd605682f494ef154c31c8a76a4ab4b4c7b442598b86176412c5219813a486291ecf1d1b460ac47be523b83ce050a385c0a90e1548ae149920e85eb028417a5227842e0aaa911c1e701ea050271bc01d0485373628f93d0996f00848154ca5996e376c65281511b99335606f8130996f335465b81531c6d33560a6814f19a916be23885aea3030b741565167873e110289ecd111efa09fc7a54e878cce3a1a89ac34502c20d3286ec2e104e13bf6172862898833bf469d8f991d021ee47b74c1b96da172c5b044d7a26e135c86445ef8bde306c64a478d89c24ba212ccc5d18820964335900d0f1a08c4342860913b9403680682311a55323e5318c8f14cd3ff693782171f99246e301891a8bdf29bc8108bef0bde2fb26bac523165d221e6ba883d01d2394c7fe8886a1ab41c401184ab014a3b82856c4c9032a412483fcc250a35412628a8517088606548384ffb86a2213268ec52516fd314689b858b09af1f1c68b872508a744bc68e42599882317489b87c70e4a44bc5b28b6116d22dbc2298b6280d301a412c83b509ae17647fd807922ce020c30e907e907f195c9c4924489af09641d683b500d2135c03c8083013a028441f84411bf120fe0cb84c118a1135e12c8069053a135c41f898489af0afc26b8069053a01dc12c83ad076a15ec32c865b0aae225c25582bd052a3b8244bc0a720e2213e87c8777822a1dda26bc069053a01dc12c83ad076a4d2c2bc862b0c6e18e497f8299052a135c42790ad21f1213e86a934b09b213543bb90ad00451dde0c980ff0382056c93444d786b2045c1f1877709b643e426b84ad109e35d4074888b110e223429290488eef045c3bb84d50306065c0fe80e9112e222c90f888ca1ab4d2c182924506a242b60748cfd10490966034929104b23da415f8079202b1874937501388aa2662807c5cd14f10966034825900f24a446fcd26f0c5629f212cc07d076e09642aa82bf0af50966034829d0af218dc12c45758b1a289a12cc62b0c7201f41db83950722006c010807725224d2c14a92ff149637e48b284ef04b20d4419693770a5e063c2ba4df9a5fe0c141b3836306a213bc6fc500d8a46278a034c06922b63da2805c6552379) (ReplayFast.packedGroup 6 0x19f2691c30106413416306858a9a0316347394cdb8fca0c7c4399026999700f418f8e62997302ec0fd9123009d22962928523114932de7a28c9d89c23d32633c2fb0d4531769598050983713843dd4bb5808200fc01e8bb18cfe01a432d834c973b0b7c979937695e716cc71646dd80561b72177c2cb05dd260e0a689828b5f147c2d74aab816a336a535c6671be9097601b825c8697198c1a5498b806e34123f9c03521f91d0e0e787428fcf00d43f941258b1a1f9c0924983839a33523ddc1511b8a0fb483a87bb0022000c90948b18cc63afa44ec6630f55225e68082fb2471223608691328deb42fc37a9132910f0414995485585b24b5a427cdff1a22053c730483d8a4642c2414cd810b8120868088ff507de34e23cac32d0cbd17de32a865701fd17a65da860f176d16fe37686b28a6b19ac41044458b62197a0dcc7c7206a47720d3c1f1070901a633f85bc805b49143ca401b80360ed4222802d034e3da4120822700360eb42ec80690a6a06e42df84d921f220f472980e90c823f6442a45bf838a071c7a981df0412442417984530c7d06e6034802d0036069c2ec8f69048214d422283ad0aa206e47ec81ff8cfe130c2fb41b9834e3da411381b9107a394c074864110a906e600d8069022e071c0d381b90c4618944ba41b98036069c0168069022e071c7b48241088a07fc96981b88a6b0d641a881170cfe29ac29a4445805a069c7b4824100360eb42ec829d107e221c3ca41fd8c0219f20d3c445003601a40fe85bf002e028c7ec83591c7e045c0d384c10a6916fe016801b00d20eb44c18777088a130c0118115038a071c0ca80f50a6a16fc05682f12212110431f8aab232d16fe5638271068514d675c835883fb00b400d806913061ddc2228351070209cc0fe8e5301d2399c6918c6683fb00b403483ad13061ddc0118115038a06540fe82c31bd62aac2df904d0c7d07f601683ad00d2260c3bb8023022a071407d8195038e077c26182f305e218f431987f10d020f8c0fe865f0aa6111a222c02d088a1ddc29a8305053a006c1d685e90f2a005c04d90d48f2b130c42780228bd3006c1d6802d088a1ddc29a82f310b617a23bbc557048215ea2f4c305191e130c1be8897257114d6016885b003601a41d68295053232746474445805a01a44c1406d9c6a114c2dc405b9bd20ab200dc02d00b63da42ec824100360eac036844508a618fc24f845b15e6405471a44538c3a1894156406d80b6006c1d5802d1ed209042ec8069053a111414a883f00da118c24f84a70c622bcc01f826f0bd2323a036c3ab0bb201b4229845b08923664286863f06d240b46c44445805a006c02d863d0a6a41a4850401b80b617649479015005a3da412080691bd63da41db8391003617642a8928f24ee422c1208f25088a14d414a826f0b7618c42778e331f8d14d631e8633103111161a8867f11620c942de405b805a01a402d84450a6a332c3bb824105761e542bc889d0c62116c9374535805a01a44c185350eee0aec44e84a70412063c0f181c506d203c408e453593060a74161863d07564284036848520ce36649da8fab1b3e497a222c05b005a01a42228ccb04821ddc29a8795855a027c74d4535805a01a402d8359088a332c3bb8f530a6a442427c82af0352178c94783b7071637da3c4c1df034d14d615d802c888b016c0168069053a111415d82950eee15e429a4777838e1c6e0e180ef023914d67a991091dc111161618639211615ec08e865b24d2071c0c787f080b700b403484451ca6016c4148ccb0e36090415682df05ba02b40548227075615e40118111254607140c18195214a14d43c48c1b1d121e5238dc241052e4b4c1d58579004622740df849f22e5016e01680690eee0b0c10b805b0e3615e46f5471b805a15e46b2405b805a01a43bb92ff088a052c15784ef0e36016a3bbc445029600b415780690352223482b8579076e0e4431e87771af522360168069173911160168445111a01a44148ccb0af22274828845b093e0eac1f1857725fe0904113814b055e13bc02d863124de396c156802301520b7408880fd01ea03ec29b817d0cbe0d44334831b2152262c65b489da14218fc22985f9232d22360168069088a20a46658241029615e41d583e320ae0abc0d484ef0c7a32e48508d7b115e38fc20f8cad030637745d881951c91222e24f933c9053052c01682af00d20a742778c5d048237c497f805b0756222a02dc1a9038a070c71f805b227a20a2445c183032e064c011889d01d2222c96d888c9be30abc0d4863d197237c48504c5d80d200b414e82af03520b0c97f82f30c7a01748508c5d1be301b46cc8e3e930718e44c14445805a01a42228ccb048237c46b28dea93171f1c392898a9bd74b4c156809f015a0b7c6f54d65a4ee4a3c9698aab1aca14526f8c069005a11142bc8cca9bd712ac31f4ccb98de15ec6f4855316bd11160a5802d055e01a40d4829d09de2e742228cb91efa4bfc7a585791f8e0a04414805d26c6034c31f4cb98c72415c97c8fc71a2220a41418f4a888b00b403484ef173a0a740a58e3f032e11142978351060a0c6c2bc83b724020e44334833306620cb415d90a90f8e1dcc65b8cad099e1aa42578c4d0b96300265bd0051b7e3dbc7cc8fe11fee4044740806708e202dc0ee8db109c24f5a5cecb9d0585)))) (q (q (ReplayFast.packedGroup 6 0x121490a436183d60d82674c2571a451506785854119d13c2e785827f04f63c52785cf0b050a3d0271cc1d30396075c71c4cb3806632ca17ec2fd062932ce01a803919653d8e719828522c13c1e2608305033e3c1a7b0c11301fd2a1e3358607150d3cd629193c09e534b2c794435d86de0c041ae4e8b896e4c6a6b5cf351d1635aa7aac61d24293cd60d88d6a9e633e742c28f429e4b0b341324f0d96da0dbc5994d7788ee35da776c0b300a13b8e0e780c30da53b8616f82ac9d933afc7908f8104f23d3a75fcebf050e09f479c4ebf9e1a0a047814ddb8cca1eaa6e9cdd31ec23fa42c690069ba7374c7aa85811ec5374e2c285831fd535e66ac8dd3035a376a6b5cd79035635aa745c1af1d153ae651189b50476269a58cc231046a2c62515ca2b156a08c45234a2b847208d45154ead84fe3652719c0291c653a6e14580549ce700a40274e6f9a220544730413181ce04c2733c0e70311396e97982a49ca707a41b292069c9b38641f68e109c9312149af4cb9839a054465c4e3f9c3e13847084397872e0ee2713c1cf1c4d38ce142804c9c1f0fe41ef4dfb871a11bc1e84df9804a013a6fac47b1afd37b6180835e9a8307ac0d04cf783de051a66dc46d05624b82665c14d1a9d331606991ac997b07841044c8b843a0b6c1374c779a1a027c8754c61a46207840e04c3181ea48ea58ec147150b0274030499b89060e641f3491da45a0f44456c00d00261f82454c51b18c2145a452c47908da14f2451c035006e0c8a44fc0bd22c2014244dc5210a7d1bee17186fa912b19042b4903c91231f14813488f8cce24722b2c4af0cce24742b2864091072a04544899b0ba6175c5428a710766217c53f46ab84d6090a268c4af0d56134243ec66d0c1e1a4243bc6590a2e146c1d08c2490db15642dc4869887e145242fd3e924b1216e01e925f01ea008a428c58d0b063eca422c2c7198920e663688258c0a30c2409c2a1052a01e2407c1df0341203601991709007169c8fa45bf804e03840d580bb031216fc027421f843e0f9c9238021066209ca371c0d3007607c437147fb85b602ba3fac46f071a0f3a3c8c3f923bd117607081cb0311089615482a5044a17f21a9c1db23850b06418921b0f85082e20b80d31e1d03a6066845d0101029e899877b254100c605e8050802b20e41058015110621a40538031204e03a4292858b0c1a0d4a018c20b110621a41ac8030814f0b041058015110621a401883590062029c0518537029605b40b985251a0a03a401f803d007614942c587f51c9a3b2467b87911bd91fd6020803d0b1a35047768e6f1c1e1e4605d87c3004e32f21a9c66f008200fc9f48353104a22442e085590aa2151444a888f0bfe3ab21a9c041007e13b47c4889e85830c6c105888310d20d44018c0a7014614dc0188851204e1f14814803f0a4a0d4c8984031814a00fc01e803116390466302933480630c141a440158232029c0518537008200fc01e80150cc219ac92c87c5205221a4292913127623fd47b68e7f1c3a37e416684df1a02037c0ec814f025e084c8e940158232029c05185371152010401f803d007600c4292867527623fd47b68e7f1c3a31dc3fd802709be053c06f880f02f207cc16088a3250e22b429f87930f221e1c8148213203a452c898838d002a4532160c5250a7e3cec3c94165832e3ada08cc101014e028c29b803f007a005c00c8119023e04740d4814b0fea14949d88f6d1cfe3f140b280e91df602ec4018df9059a0f249f78f971e62090c15782c10f9636f2401c5250fca4a6c45147f582320404422889b1da222a208cc11910d10d4e6658f4c82330d4c45280a7014614dc4418839276219d408080a3008200fc01e80171fea3db473f84df19b61fd40d481190346052c75990ef0dce436c3f28f1104f6322a3fac675007e3db401e8e7f00823fd426f8cdb1072040405180170fea04640d1814b1d66074c07390ef0dc21bb499481868feb19d401f8f6d007a39fc0208ff509be336c9d881170fea054405d81cd101a19d43f282cd10b51fd6051809b04123bea1a9c0a7014614dc1a988691072082c44193b10cea130428b81010146010401f803d002e3fd47b68e7f09be336c3fa81a9023206840a5835b26561f9417f82cd03b2482439f83788feb00fc2608517014600f400b87f52496068440983051bea0d323fac03d1cfe040400b811924ce06dc77d815110051dfe25784e51e761dfa105c20b11051bfe7e38faf0b0a3d2a105c20b06a71494434420b86a6052c3348653006242a43e387c50f9e1c9439b878720521e5c434820b063619fc41c87f510ee37ec3f2858b10fa183416886170bfa107c80e886d086e217c29e853f092e073c04c86ff0e8207ec1bc8ba5a26621960d5924290b742a43e787970f8a1df43e38787096e487c80e853d09ce0194233910c900b037c25d84e6841721a41a986690caa00f401d883910a2216c17c880510ca13b4925820b217a4caa402d0a90f8e1dcc01e803b2542444408081f317490d4e402809b01460824053803d007614dc71983531cc6405c6894e33814600fc00b87e506d6211a092c477041e0492704c41f0bf937e601f803d1eda0c7c73f4df78bf2110a6fac36b0fc937c60c2914a9a83010401d8d270b1a35026eec10d2645371608b912c9af70bec1af4d658c0a) (q (ReplayFast.packedGroup 6 0x11b42398d571aaa0e6405583f920f14dee0738065039202a436640898156027405480a318f2022416882cb1aa2353410e934103da07a46a38d431a8a05449b98d4900520a248ae9379863609ba9b9d0cb06fa4b4a95cc04125714dbe1678283091211f42418d5b1aae35541f880bf0a56119a9b4cd4309c2356c13582e103e20e1a9adc5b31b194d5e0f68148a68b0e2c91ed23d1aa10e2e16482d11a9a357c06c84812305062e18d804308d202fc9a286b10e9643b40c5838b04c70fbc141858504c54d161f680bf02963a6c02a8e731a9a0a0c6a48d4b042a432c19793451a85062e0a5846918f202fc2be83ed00721edc8bc83d5001a001c0088d55009e1ac435d86df0dd61dbc8fa8d4309c24d4c6ad812d090a1e6424d844b1c9213ec28885371a8a07c40c5836d1aa14d4e0a5812f1ab207340b98d46a68b02fc16a83eb02960c6c19482711aa215f40ec8cab1a9239cc358874b0dbe1edc008812ea687470c06890eb00ba3944068933fa1d605d46ac4cdf99be35620a2c26f003a051299ed285051235246a7832f21954cce01f83390cbe459407c84c309954bd697a8d4ca6570b8c6af9329815a02a4347931c801f076401a831f0dca445488f8709001e099a372c00900161b92993cd4306763542990c33b0292263607b898ca63f39a46ac531d8a6e356a4cdcd551336354a98dc14b02a24c560a08d42a6271384948530f8e9648ec819901f1aa615f42d083d507de3572986c4011ab14c260f88536a60f353c8788d48a60b178c15653038b0a4bd63178d5ca5e300ec06880ae83430d6c0d481a0a5d7073c164879882b305646a7518b858e462c6a652e9890214da390d2c508d211ac6a987211ab54b8e8b28022a5c3353c96dc32f1a854b2e3178d5ea58f14ec6ad52bd9ab243448ed52b39ab20fa4868805ea54b14ec6a3529f87a216146ae529b819e4b1463c9269050a00a494252918292350a371c4750dc6356a945c1e30fe14a1605f8050a4d30fb486fd1c318f11ec686f8d4b0f62444c17785278afa4bfa22bc32f1a9d0bbe1f684770f6e45e41ea82ef1aaa149c22b8d5aa497057c827439f890a0e7a91ecc8b24770ca46a74ccb9c6a0d6c1b28d45256a36a487792c11ab6052c66581a90402351a91cc0370da61f843b08013085548c61c48d44a44f07240e8921b9fc6356a909c2650e0e43b4000900ca38705bc6a74419850209fc6ae8c7921be10646ab50df85da357484b8c791a9e470c6ac50d182ea353a84bc0c5059e09fc1f68d769beb116c6fa4def8c5a3572371c4690dc6355a6d6c2c7006e1f8436890d1041a1e3c157861b254e425c2f18363210d1ece2c18def0eb7000400590de88cf019c23391868e43079424485368e071c0c6a881d51b323512381c4850bf23bf222bcd991a8a07540e98d511a860b8419d870285df003416580c508d200e436986c90f660bbc30d857d0b1a0e2e97f8d4a85df0e34638860108ad0bb616580c508d200e41f5872105de0a2c140828718f2353c6a58d4902de43c46a38d51039e0bb4955838b001a0e3436986c91aaa1ecc29d844b1b5a356c2f18c2485db1c8417782811a96031416582ed055e1d4c3c78dad0bc620aa390c58107d60b2c234871d0e321c84889875b0ede4aac1ea8dad25e20e2c1c685250bc6112c6aa8c251ab548460a392099a9e47d60b08d58a3a743ac0ae8d4ea38705d484145978b3a165a2cfc3fd0b3d374603b81c6919b2334476c60911d9232e30288ca9ad735ac6e851ad96620dbc5b5518f94820dbc5265121817644828b9cbd312b6043456c517182a204d28b0c48b15e616cc01083e6a2a7037c3f9514588f21e62780c0b326093ab624d876b0eba109a702c14b06b137be1678283230d363624583e698b331642e98a12827304e407f4ce1a28a126a436c61d10d9324600883ce9907320c7908f4f04f63452641cc83050609f46704c839e060a2467648bd917a25cc084892c990332446c68c83050232026c6c28305163632648cd9b1d5a324255ccab91c0936e66dc939d19b1379666f854099d733ac46144558c0e1152675c1f71205337e0ba8cc499334e5c64c8ca904fe37ba66ec0fb034132666f28281193115062a08ceb1e0233742a08ceb1e02337a8a6c9ab1afa2792675c541050e0a2413e8cea99bb0a0466e42b98c120ae27f7c17500c134d669a83ef1fdd44f61138feda25e1cb47f64d79901635e2896c359068d17ae21186010bd6140a6f2c2830516379276ac6570cb616da72cced502a23962780c28305160a247805123896e1412668c65719a1445e1b790fea22313641dd510d8fa6463c6d450fd8ba608e458b50d58c021eaa85fc01f098e42f628d8d410a293ca62e88f28a14b0a64830c023033e497a17fc2ff02060c5282dd14f0f6940ee81d856ea06b147c935502b8f36405e9e9864d0add405628890608267037c0994211841e084418950138ade403e32683128ed31da43fa500d8d6201327cbc41d1f2e401e2308080a00b076466a4feb8a8e4c3a7ecc2171e093eae4c2851498cb17fc632497792ee04244984f97819a031c20e4f898cfe0d327b8c29d054609127b6c2390c850e7e1cf850d08913c567db80229e170d141a481ed1346050a63dc51b18f6145242ac48d10a933a621b8d728d5b0dbc33885cd19d21ab489b4d23891a) (ReplayFast.packedGroup 6 0x11b4045820d009244543848267063e1a5c6a845278032076c0e681d91ab6351c6a884891b3d00460ec803501161ac43a58123001200443cc82cd0592352c6a693430a4e31e266fc1d9006a022c0a88af319be1ac435a874b0dbe04bc0048011150a357c293d1611aa6149c3db4cdf8116459402783e907da0fc46a98d5d0b4e0f8a579c1d9006a022c0008007000600a40978d490dd2440c97c87550afa1edc6a985b31abe2a1623682d1222900c613f8030923b052c10447fd85ca1b9e02483868d6f0b64894414582b6446a024c04923a6354a09acd4d25963572045c0bf0186437a024c08b1aae01246a181e11a8e07bc96340498116355c23480491a9607246ac81351a8e030c0a284e11ab607c40f58d511a8a4ad4166831f00ca1fcc0a5815118f2104c54241458116355c09a8d47028a35440f892c6828b022c6ab81351a8e11a406187bb18f235640248d4b013a0b3400785851aba106c7f78d4e826b022c6ab84690092352c8e181df03ca078c63c8d451ab6354405f84e10fa9022e0458c7919be353a045c08b1aba103409a83df1aa504d60a28d5103d2351403281f11ab607b46a1923d011635740248d4b039211d427087ed026905160458d5d026a05146a181e11a8e02ec0f38d4500ca07bc6ad808b1aba01246a5827f0092352c1668037039218b43ec8d5f228a1c620a2c08b1aba1adc0a2862d1abd1ade0248d4b0116357435b827f02691ade0248d4b011635740e48df3017a04d2045c0491a960a0c04580bb1a8e07840ef81e31a8635146a8831f0ffa2bcc6d586e720ea001486d86b721a215f479247fd811602f46a681450c6a357a045c08b0092352c14181c923a6354c2c283ef123a0b346a8923d0ffa438402a523d83c607b46a381511a85474e055931e8f670a0c16787b2998f4bcc156408b8092352c141808b198e45c66ad847522e2354a663c0491a9607240f781f103ca350c6638d50a2e311c46aa930d20d1331e6638d46a217030405e90dfa1be351a3fec1c903da07a40f88d43256a1ff46ad50d1809a014c05f83ef1aae14cc6a94af383c2077c6a190ef1a8901260248c8a87a718d46ab404988ae43440244089a476354202cc5a704e101260248d5f1a8631e40a28089221501266a18049013a02a410e826f07a62bcc18d8d5300b231e40a88d4703be079495a8d5b22e20d4a044c0891ab145c63748755043a09c4579857d0b42354c6ae847507de1f9a885cd4703c635440f28d5b009208741e980a38d1e357a044cc79009205440448d5f043a0f4a044cc7902a202ec0e492b123760224000800300521fcc6a482cb01464dcc6a6408982a201248dd80bb03920224026800925f502260a280330092072405d91bb22ba43cc6a282d103d23542024c09d0112350c88591d30091442e04e814b221643ac63c510b8112350c05481451abe353c8b8832f1a19022605480890636434463c8049028a05440258d5f1a8e45c40ef81e5042a4bbc95a8d5b15e615f46a9835309c211d4374875507a9022604e80a904de0854044814b21d631e40a291711abd022604e80890091434604e8088826b18ec6a64089a67e353a024d2ff011235742d08d5f0092350c0f681ef221501260448d5d0b42357c2d38d5308ee31e410f80491ab607c40f28134843f0d446a74135843e351a024cd5309c2357c2be81c9063604d437487550fce0f5c024800d00221fcc168923c811331e40548289051635246a78d4d1a1a0cbc1948d430112351c15d909e87a702a413885a11aba2bcc6a9826f063615f40e48d5907a6476c63c83ef21a2356c23a84571a8613843f39077026943460f781f103ca350c0448d4687a73574054826f027a350c1e984e11ab607c40f28d4721a202221e9c0a904de04f46a18d5d063609c42be81c9026a1ba483a87550d6e434463c83ef00a6001c1e951719a920a2414292f4828b35640a581451aba39ee20884f68e9f1d3c6a641459a9e3564958814b015245c46a58e7b1a860cbc0a252b188ee11b42398d531aae35542009068a2e30a0c16781c91cf6350c0f08d4701761ecc1f483ef07e2354c1ef8d56a217356c3478d509cf705446a381e31aa207949bf47e789c20f5210fd1bb043d1d3e31d8d56843f02246ae8c790176354405580a31a920a146a68d4f0c5e357c3a78d530b4e087a3a7c1c905a211dc3a784e11ab607ac6a292b500ca1fca3a7c7e71cf6003429383d6814702246ae82152561022663c80bb1aa202a405180891abe442c8b882891a92353c10a8d0d25f24dec1988325063615f42d58d530cbe0fbc3a78d5b03d6351486b86e920ea1d5435b92e3009e132400387b707a2355c23792b6a2e345c48ddc31b191545c663c80bb039202ac8dd8d49005245740268d450d6207ac36f8d5b22e213849c0d31f1aa546ee0448d5f18f202ec6a8937b1aa60fbc3a780551ab61ac40f586df21ae3512885c0891abe31e405d8d51039202a46a682c905163d8c18d91bb22153d8e63c828b1aa20b2405d8d0d1a9200a47b182af043a40cc80f82a71aa615f42fc92251aa9022663c80bb1aa202246a281eb26ff1a3c6ad537b815216cc977474f817607241f784e108ea1d3c3dd82d10592355c6af86351a99022604481c918f201949bf8d530b0211dc1f786a126f60a2410a8d48a6ff08740448c7926f6))) (q (ReplayFast.packedGroup 6 0x356c6a68013041e084c8b583d10e22355c02583eb05211d3e7f38d530682350c06e8017009202c404580af1aae11fc23d8d5b1b5e3552204c2db20ee007420482e10e9b48ec1374409881235743a6808b22161d3a3a6c4091aba166c2d091bb1fce354c6af84770682350c0e98065011e037400f8017003a1fcc0a58d590e9a353489f8ee50986104427a474d9aa210246ae85a11abe46ec7f38d5308ee4ca400e853906b60a941578fe71aa611dc1a08d4303a6019401a808f21f514e61a08d4300ca074c06e808f0fe6052c01a86cb0dda1d0c0c38d4703520812204c1831fce354c1a08d43002e01242e1918705c633dc204846508d202bc6ab92c50e9a03640698d470d62353463c86df21ae054418d8f6288130d047f381830b86461c1718cf70b56350c0e980651aa600d404780dd003e005c00e8049013241d420483531ab6123429c84c91dca09ba8c3c5f71daa16dc32c80fea2c703ec07e85b49fcf0d046a18fe722c6352c18f8d510636012494b475b8eb6461a8b1d1bb1fcd362618f8d891aa144a60a88d469fcf007c6ac8fe721bf0fec1f14fe79fce12246ad83411a8611940ed847d1aae022c06e808f090635540338d590fe6052c1ed84f69fcf007c83c8da987f63562401c8031ab9348e69180509aef09fc0188d23800a097a2d9c5b30c7d102600e937886830d04204879185be357a204c341081211e61698d4c881310246a582db068110261a0809f08f209fc20c828118f2354c2048d5c88f3442c691834101ea3514032808f0f22356c23c8d7718f2470c6a3803722161b4438f82dd0fb235423c8cda908da11dc6ab87911aa536a601b910b1a460d0407a8d4500ca023c368871f05ba35446bb8c7923861f646a34d779a4603d46a28065011e0d04056801f009235dc6a9858d0e0e0c6c9084d7787ce41e42be83e9230d348e1a080ad013e03d46a280170092075c0e581d51ab6351c6a890652386367c1708d5f18f235346a58b9d1aa6425c6ab81451ab12e7602492b8933749a46bb8c7886830d046a88049070e0cac6a7409188ca037400e848b091a121c6a98d5b1aaa13fc6d4838d01210d061a08d4b006e03d46a2806501ee023c00e836b03aa266c67b8d2308ca122c24684870da6354c6ad8d550ec213fc1c68b9d0855348e4cd8cf701ea35140ea836b0682352c03280f901ee023c00e80491a4615f41ce85971aa635747b884570a6e178c2fc8d5b1aaa11d427f92389ee3012414082831a9a4bc463c4d23933603d41b580f7003a348c6aa85f908ad348e00f899b1a4636346a98cf701ea3514032808f03aa0d046a580371ee21b4c3b0838d0c5201242f18fe70855348e4cd8cf701ea3514032808f03aa0d046a58037003e03dc07c8f710da61d841b5801d1ab6437c6aa84ff08ae178c215838d1a45437e2fc90d18a2e11227b8d0d11ab611d4691cd8d1aa533de00b80490162022c05784811aad266e00b80491abe266c058808b015e355c23f937e973b178c22b499b9abe2e749bf899b003e47946a98d4f1a4647d467b4d238682352c2c6803701ea3514032808f03aa1b4486d836b01f203dc00e831b0666099c383865f041e10649bb8d491a9a154c7b892d2933711dc239899a973b2e746af868f1ab6348c868c0490a6d2e7607a836b01ee007422bc36905590d0622b83408b6b16b42da865e812310ac1ad9304811f0b1400e808f012209ba3a6cd57258a03640698d471a9a31e40a883ef1d3502465ce8d5f0e9a354c048808f01ba012418d830921a215f431382a701f213246a185391ab636bc2fc8d54a1a3023c1629077803a09c25cec08f058a007413782d1173a35423a6c08f0e9a0224047801f05a24d6c6af4b9da476023a3a6c08f058a0d0600e826e8123023c162801d04de023c0488d5f05a2022209bcb9d026d024604782c501ba00740488481091612342438d571aa6356c6aa874d04ee0c6c7f783411a8613841a98b9da0ee1fd21a0c01d011e0b143a6827701ea03e41a0833b17393fbe1f692b318f11d36048848b1aa6121c6aa838d091a356c2408d57011e025c06e801f002e15f42d08d5d07d60f443a686ed1fde0d6c9228da9054e03f46a24fef858a00741564f259b5e350a048c2c5003a0ab41628017011e007c00e92450122111613882a78b561112048c01f06b6023c16280dd009203e426480fd1a8611246a28d550c5215f42d98d53221a14e46ad408f858a005c00e80491a960b1c6a6808f0122461415340919a960b346a8808f01224c246ad4dab899214e2048cd4b059e357c2fc8d550bc60b346a8809106ca35141ad808f012e037427f8da90de61d84215838d270102466a58049059a495c6a8408f9a960b346a882c500920e141678d5f090e35542458d53071a12346ad8017058e35341668d51012e024404780dd003e0d6c92283651a8a13fc6d486ef0de6444c3b0842b0bc6325c6a4820f0d3e00a463c920d25664a7a293c2cf1abe0124240918a82b3076c0eb81d11a8635146a380f5009205640a1440580420f9c6c683e31abe149c2448d5b080a357434b8c7923864a9234bc58326dd10162028d588033007402492910afa0064293c21d1a950066293808b041a006402482cf0d2e019c6aa82d3042e120c6a492f1015e31e406a827b1a8e09840a890ed0d62458a34bc2cf006a) (q (ReplayFast.packedGroup 6 0x468c6ab82131a8e07343dd8c7925e2034424290eb1aaa052c03391008427084c007800d1ab6005c0968d4d0112352c8e192d718f20bd413d82bb1a91084e007800d1ab6005c0488d45025a35348d18d571fce354c0448d4b0b1a028c00983411a86023c10981cd1a8e470c4cd412d9fce354c0448d4b0b1a00346ad800f0146004c1a08d43011e005c20c8213039a351c8e1922118f2425c6ab400f802602246a58fe71aa60d046a1808f008a0b7c6af858d001e3d8a022d10b08f1004e0068d5b0026442c23c80a280273f9c6a983411a8602246a5800d1ab602446a280dd002e004c0e6812d1a8e470c2fd8c790892357c6aa858d071a01149108d57212e1edc6a6875125ae41d47a993531a9d011605691a6802701146a882dd00260c6c02286e71aa1004e0228d511fce354c6ac80891a9600346ad8017009209dc1a98d5f0812123497485fb20ca004c98192bd01b501167f38d530682350c6ac80891a9600346ad8035011e037418f827706a6357c204848d222a1b2c3f986b50e12052c009858507960f346ae80451a460f3a022c14b0112352c1a08d43006a0374128869d008a476c63c40138682350c04780dd0fe6052c01a91150e12444c0448d4b1fce354c38382671ee2004c6ae83d100960f3e8418c7886a709dc0448d4b001a356c0488d451fce354c1a08d43006a023c06e80170b1a0d4c88a87f30e0e444c384814b0832099c6a6801323460f446ab83ed210a31e21a9c00d1ab602446a280170092019c6aa84850a2241ec0574277801a356c0488d45009202b413b80671986355213bc2d31a9a02246a583411a8600d404791150e121e447f38d53011e163420c826481130b6c0068d5b0092022429c8d5e811309dc1a98fe71aa60d046a180dd003a1b3463c83ed20ee15f41ea875120ea09bc18d934d011109de1a9800d1ab602446a28fe71aa60d046a1808f003a09dc09483cf1abe1b3463c81511a8e11246aa86e50d4d0f3e0488d4501fa03ec00e844484ef0d4c0068d5b014602446a280fd01f60d046a1808f01ba00741e78c792386351c0e686cd1abe0a9c204827706361fca366c0911a8a03f47f38d530682007c00b801d04de09c4772859b1aba4d0c1768d4c879f0d046a1800d1ab6028c04780dd003a0f3c36681d91aa200743a645fb891a469a224c48520290f3e0068d5b012235140248067100235521a9c00d1ab6028c0488d450682350c04780dd002e00740248d57244211fc6a380af039a034c63c81510a6214446aa80670d99028e00b80490162022c057847f1aad003600e83cf1a96028c1709379079e352c05182e10682350c0ed8fe71aa613840488d4501fa03ec04780dd003a0d4c37487550892447c033800d1aaa0f5c1b2857d1c6a09dc2fd833d0cbd112600e873e81470f3c6a5801d1aa21124051910b1a9a0b5439fc74f0dcb15f413840a39aa23f9c6a980dd0682350c22483cf1a96076c270808f223e0b6c20480a288930f3c6a5831b003a4cac13743cf8682350c1e7831f0e7e35421e7c3cf1a9a3f9c6a984491abe163416983411a86076c270808f01ba1d3c372911e8e7f0f3c6a682d300924f72371c14b0fe111261e78d4d05b21124204c0911a8a007c00e806708123552224c3cf1a9a0b6467b83411a86076c7f38d5309c2023c06e911f06360c7c3fe8d50879f0d046a181db1fce354c270808f01ba442c1e78c792386351c3718d5f08924404388c14b23b63562224c01d00ce355422485f91dc11b8e88583411a86076c7f38d5309c2023c369c58d0832084a224c0911a8a3f9c6a983411a8603741ad83651aa20c7c1a9873f242d0f3e88583411a86076c7f38d5309c202446a2808f003e007413f82130b1a357c1e780671aaa0b7c204c4870bf20ab40cf8448879f0d046a1808f03b6353c7f38d5309c203748808d2d223d084e91688ad07ad024604882131abe10246a583411a86074c0328fe71aa6023c06e801700920b6467b83cf015e4bc406a80d918f2351c6ab815108d21e343f98d5b063636221e7c2131abe0d046a181d300ca3f9c6a98035011e1194243848d09021b4c6aa8d5b1aae1d541c684e11fde0f3a048c3411a8610246a58091063e354418d87110dcd02466a687110812352c7f38d530682350c00b8049012235443ea846508d21b8c05792c518f21ee46a347d59a9a442c1098d5f0682350c0e980651fce354c04780dd0092447c2708d5b0a73123429b40918e22442c1098d5f0812352c1a08d4303a601947f38d53006a023c00b801d009231c436587d50a721bb43ae84e106b6356c04882ad015e178c2fc8d55071a10ac27d907a98e33f9c6a983411a86005c024846508d202bc6ab80d3258a31e41e48d468e231e44109c4091a960d046a1821318e235348858711063e3d8e16e8d5098e30b4c109cfe71aa610246a5858d0682350c06e80170092084c63880b101161d3c0578d57063e11fc23d8d511ab635548b7910c98e30d046a184091a961c4418f8d5104261b9a388cfe71aa611dc1a08d4303a6023c03280350da61d5436890db0812352c2c680dd0fe61c1c1338419002635341e883e90096415c63c42139fce354c23b84091a9616341a081831a86074c0328035011e037400b804918e20c6c18480ff095a1d3c36886d30fe6447c38390db0eaa1384271841904ce) (ReplayFast.packedGroup 6 0x16c40a0c4750281077600980531a96350c0488d57058e442c02484770da6138490d418b9a86004c0298d4b058e4af463c827f221600cc0c58d5f0b1a11dc36988790fc21c1c3cc8005025640320c5c0911aae004c0298d4b257a31e413f8def0b0a0fbc43c88450fba05060078d5a814b00cc3cc9115101a47243588709000a0154095825e8123014c6a592bd18f2004c13f82c708d2442c1f6869b0b0a357484b862b1abd014e16d805281170f3c6ad405980460e9c1234053807e004c88592bd18f200cc02480531aae441c6aa80670116354c02c846f071a0a2c1428d5d1bde35246a78d5f25de43c4686832f064a0cc4165857d0b3635446a1865f03b2445488983d107d234bc6ac408b80a6355c01f8049232501660298d57007e012402c8d5b08fe1fea02cc0531aae004c95e8c79001a012402c83ef1bde35646af808b081207440ed8d471a86056c0a0408b85960e34237806722164af463c8033001a012488a911301161f4c36683d681170b2c88592bd18f200cc91486b1001a01242be92ef1a9238cc0a5911b1a8e0d4c98d405988de019c0298d57007e004c88592bd18f201646ae8def1abe0b2c04586a1101a15f401492ef1a91022e95e8c79001a012420481dd03b635446a1809102821ac40a5805480b3004c95e8c79009202bc2408d5f0b020b2c0ac87de80a700fc0248053015e4bf46ae801309220b9c02c85b31aa501662be92bd18f20fc4009910b00920bb46af848d090e356c6aa91790eaa1aec29d8e9b123a351a029c013257a31e402480531aa611a497e857d0b4216942cd8d5f0596016404582851a92353c3d890f11a1a0cbc30d8d51064a350c2f1868f0cbe07646ad86a71aaa121428691748117442c95e8c79007a001c01487b71a921d4c2bc82150e3e46441224059a57a31e4358874b05dd014e2d380588027004c6a6404584ee351a01ec3ed2509004e00986391ab9006613d820f00524a1411f87050d71004e95e8c79001a0124009857d0d6e00646a5834125f2098c6a48029080a354c2c083ef1abe0144243848d0d6235546ad874b0fea353c27092db2625006600980490b0616146af8d5305b243da009d2bd18f2004c01f8d4b050620bc95e8c79002600fc6a582830032011401e8d43257a31e4024859f0ffd011633f8041007e170c668803d069216ec6a992bd18f2062c1e940198026006405286e680334af463c803f1a960a0c0208d53007a084c6a185c3001a01246a88bb5059a07642d88df308d2052c98d8d572236351a009d2bd18f2003400982830512352c6a48d4f21960854198832525c5004e0098d5f009200646a586972311006602280131abe170c95e8c790092460c23280191aa63b540458d5708f611fc9a28d551ab6014c8658d4904260f52047c14b0281014e95e8c79071a023c3aa86bb00ce0fbc024867f081211e435080530176052c3f88d468117003404583d51a92432c10a867f25c5006616a800d00921efc1ee8d5720e209ac00c4045a57a31e40228d4b06824be46a4826307aa10146a94221844209c21ead2bd18f20fbc0148465001a012491280511aaa1ac4242874b1ab60f543f386cda5c24c4a022c0131abe4af463c8049059e1a5c05780450d9a354c23b85b08d9b35641c883fb07c11a5e16792bd18f2119413185b10d2e354a2d8c3ef0d35098e95e821318f1004e95e8c790092004c16c8d57015e022c232848b090e12346a98d551ab645e403387532226436c2d886b7244a00a46a492f904c6352a35bd2bd18f20a0c1448d4b25f235222d8c0490026355c95e8c79090e35542458d5322f21d5435d875321b6444c033848d1ab611941f8808b05b2098c6a585b108f24cf40278d430296167e3f8912888f34af463c800d000600a46a490cb042a4b8c18d83391e49098e95e8c79009236c413193dd1aa11116024853b2639106616591148813076c0ee9326880b0e4486f8d5880b3101402c43cf9a6e35621a0c0490682460a1a9c15125c10d0667880d51a8e03646ab82779a9e0c6c197832906620c946a18cdf1aa1099e0a18d4284a30e442cf42138176351c1098d5902e6353a109c0490176351c0588208825b102c25540918dd61b7c239860d083e322c97f831b06520cec90a80911a8602c466540a385864a9a048c2e1007e1d2c03380490afa169c2cd85a51aa600e41c6879907a24c846a187d3039a356c6a392692442355a047c3ef255502260e892e6802f003c8b8401381b21ada007c04908ca14da006cfe71aa602446a2800d08ea11bc6ad8d991aa900360488d450682350c04780dd002e01240068d5b0026003c0968d5f0812123405780891aae4b148d180d31a8e353463c81511935022604482131a8d0226128800f025a357c204800d1ab6028c00980891a963f9c6a983411a8600d40478017238621549348c791a9a472413387530eaa436c35d8d77024e0152133cfe71aa602246a59269002e04b46af800d1ab621546a68251238631e4422857d0682350c04780350026003c051840923921fd43818d5484a304b46af80891a9600346ad80170426351c8e1885518f209fc6a64213801e04b46af8409001a356c05180131fce354c1a08d43011e03740e687bb22021c4463c412d801a356c00780a3002602446a28fe71aa60d046a1808f01ba005c024812d1a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c16582c90012357c6a88d531bde08741f78e9b002e1ac48bb8d44800700446a880131a96000c04a8d43257a31e40058d4702a2003c058800d043a005c6a2915d005232ac6a44011801e03646ab80131a96000c04a8d43257a31e40058d4702a2000404b809301620b445798d5f009a1ac400893ba802f4b746e892a68027002c6a3800f0002026c2938d5701421112001c001001e028404f80031a960b1c1678f710269000e0058d4700024af463c804900063544164838b1a9a355c13b8c8a8007000404b80028017000400780d51a9a0b246a882cb1abe0b1c6a58097012a350c95e8c790012354c00586b1261e13842fd8d5a8017003c06a8d4d0012354c00082c91aa20b1c6a5929b260d002600082c91aa20b2c6af82c71a9648ec8194001801e00043908001257a0024007801701b50026000800f01b2355c0a08d5308d6022a000c0130016352c0008003a47602546a1800f0162027c95e8c7904de09d48668d49050a0a246a68d5d01b203542d38d571a8e354c9b487ba8003002c6a580130002052c6a78329069d000600180951a86074c6a280130016352c000804700120cd419e8031043a028a018c00f013600340294009800602546a181d31a8a0e2400940038026002c6a58001012a350c00780b1257a31e401990f3000600a43f98d490636062a000c0951a86003c058809f257a31e40248065011a00040048d45009a0d9435886df23b204ba005d2bd18f201446a4820f001e02c40098031007a1ac4876825f0636002c13080951a86023c1c4825d03a63512005c0511a92083c018803d0d6243b412f8013001e02c495e8c790066049c0058798807b01446a492bd18f200a401880951a86003c05880a1009a35640a88d47258a00f402240518062003c04d800d00a2024435881490e1e1c2486d87550252019c7ec8d5482534af463c800f012a350c0a88d47258a35640588033222a4d540948d5b1a6e354c1f691c700790526018800f012a350c95e8c7900a205446a392c501221ac40a48d331a9d052695e8c79001e026c006820d000a008c01e83911aa5024600992bd18f202546a18031001e02c401990ed00161e640e98d4506ca0a4a005c06500163514646825e80a300c400980951a86003c04f8049011e01440e98d4506ca0e12028c0511a9a00c404a8d43001e02c405092bd18f200cc3cc911521e61fb43588709000a015413083e9079615f41f28d52811f02546a1800f01624af463c8065011a351464690e280a300c400980951a86003c05892bd18f203546a381cd21c60c6c02380652461011e04a8d43001e03546a381cd01b2355c05880a1257a31e401987990d62011c02a4031801e028404f92bd18f209fc7b8827b0061011e1f69380808b39a46a94013812a350c00780b1257a31e46a881d90026353406a8d4702a201146a5831f1be60a0c9f78d5d190e3522009c013257a31e4023828504fe05246a482151a95011e00780b1257a31e401980951a8635440ec808f222a1c2488187990df21ac405080511a960c7c6f987071aee02442be8047007a47046a9405180264af463c8051005235240c5c215001e056604f826e80a3004c04a8d431aa2076495e8c790066003c058808f0f321ac404f800d009243cc98d8d47258a34340288d48811f003c04d800d00ce35540478fd91a910526007809f257a31e413f826f1a95023e00980951a86354495e8c79050a01146a5831f103d011664580139aa2004c6a58045001a08740338d55001e026c7824051a57a31e4142800f01620284028929b011d029609790e11c65011618d80951a86076400780b1257a31e40198799222a1be48818045012302546a181d9001e02c495e8c79006600340248d57258a03646a38d4d21ae1d0c6a281a12241011604a8d4303b24af463c8033001e02c43cc86b10142026c0068491008a353406d8d4f064a0cc40298d4900520a1494d880d011f354c1f8880280a708549714045801e4af463c80d50089004e18d80951a8635440ec800f01624af463c80131be64fbc141827f006335246ae8c871a99004e18d80951a8635440ec800f0162028495e8c791ab205446a392c501aa353413f8e691aa60fb40528001001647dc018400f8122354c0078013091205646ad40138122354c00780131a8607645ce8d50802702446a9801300a6352c16392bd18f209fc00680490292050c18d814b011e1ac487682650afa4702047c0911aa64af463c801300a6352c13f910b00aa0fa48e7400f8122354c1c880911aa6062c83c818b001e02446a992bd18f2004c0298d4b04fe442c24584831abe355403383e30afa023c6d68d50831702446d48d52811f003c00980531a960b1c95e8c7904fe442c019800d00921f84383800506360c7c879808f1a85003e6ac80911aa6010402492b11abe003c6ad846b08e2355c6aa8401220e189494a4095801a01240ee4091801a01240488095031607769048142824f0c6c00680490296049c98a412982960034024812904cd02460488d5703ba35640068049244e351c1098d4303b6356c131c47f234d084e0ad814283bb014c6a580911aae077400982c7257a31e413f910b001a01240c5814902860c6c0a5921283bb16342c28def1abd062e0488d570026014c6a582c7257a31e413f910b031615f40ee8d5f1bde) (ReplayFast.packedGroup 6 0x43ac04e83ff0c3a469484482af1bfa05bc7d74c5b882a03cc63b90eb013e00ec10a805925de19fc1ff80530b6e197c07e8c7721d6027c97790f1042a18749bb480b98ee43ac04f92ef0cfe085401d80530f873edc137c551048d05be405816f1b6e36bc6de416fa43a3a44779800b1df50166184805881e71054828821501e61b14716863e81e71054137919b0076015c3e1867f07fe0b8c1d38f8301e605bc1a385bf002503ce10a803b082a09bc1ff82e3233616ac626803b042a09bc8cd83a71f064ce43e1841318b603cc0bd4c5b842a00ec20a919b04de0ffc17183a71f06306e878836908a50b8e10a8ca1048d09be10a826f05c6432c20a8c5a8f87105482882150076306c123813b26710536632841320a24b3c63b90eb236a0c6c0588c71185639e463c81d91dee1f0c0a68d6f22061bf40fd4c79882641448788fbe985731dc33f821500760ce402980f9185531c68288e1698cb085401d82470aee0e9c99c80fd18ca31dc875809f1dca4bba632c2150076091c99c80fb01fa15dc632841320a231c40b78fbe98e308540bd865f0662306a632c215007603d402c4c5ba0a218fa600cb8b1916300497f4b8b872600ec10a8f0505c634347c18b8b0762466a626c3a7267203f477240f381e630ae81682469837432c13782e30c7d30068cd83ff19412ed6079811e9747028404e8536973b32ec69f41d9973a074c0e681d91d192e765ce81cb03aa38c25cece271c451fe6333810d0ff100fe01f802304e209bc264902c9717121c716935f09920a9a580c4871bed2bce0cf8a89899203fa50fc3ed1089119e14183f108cd282e4c2924e82b3056402e49d380763c52428cfcf10a23d3a4d6c381248a2c223cacf830f29268e32c85fc809b009c05d81530099266e2ef881e92ef195c32d85b892bf01fc2314949929230ac3048aa49293181c3028a8891432284552860318d925163038605110524f6113912e923b09dc2e049058612466247bc6730a461a523bdc77b263123ce5688925030a2aea46ac66318c9234e33893fa91832cc43028b288c9319246e448bd819e0172439c87315c6175c4d948ad8bb6163a454c95f0b9a241243cc1f921cd21ce2e689ac90ab417c0bc435f8c0a0d7a417c82f0ba6175c5d9482fa342279240fc777267120362bc9194900724f41b78932900302cc9884107900225dc08381051601200647b88c1021a23523ffcabb22562aba381c2fb04721c0a3fecbbb15963dec4a647fb93a617fc4eb47f39ef62caa3f6cad7129204345c747e786b20b823f1c09312b50c5e3bd83168fbf2b0c5c589451ef62e8a3eec6570cba331a3eac0f726ad01b632d86570cba4bcc03647d3a00640246de8d39089e3c02020c22300811efe1b791308f770dbc85847b9896e148427247b18bfe49923d6c4b71e323a2a020c4ed20d241e402083e31eaa02b492282ac8f3f044c01147918c0a4a0a202c67308090bbe0e582ee8f1b19d48534753886642fa3a7c5d31ed91d360f282088e87007485646e98cb21ba239fc27f25c91cae23793da8da31004368428987e20a220a2c1e10289084e0f082128e4302cc6fc471f804a3bb222ec1ab08b91c4601f87fa8e1f079c8694709819a401a383c2171bd5194633286508e0b0c244d147038bfe46da37cc6671d390d2e336834a8de703043a146e9898e402a373c66725751b9605e8dc68db70c1c7f846d38ba2287a368c47d22111b362928c0087bf41a41ef84628d87032404046b98cc2199c58946b787f24742353c0c90db504c60e981308d4300d40ec86d08d370e4c22f83b8851300a414492848d2f1444833469185be17e492045fb816e1f8a2f8c655198116fe250862307b6206210fc6530cb6087a2d9c115115516c650585d31885169e1d9801a8b43149488b459fa272409a06dc05700ee036a2cdd1c1083915b62608dc48a4f21cc3414501830a140223cc4b12632141408092ac888b043426944199cb23422204c5ff18b510162a5860f0b250f960e881cf27a10f762ac855d05590f5607b830e87a718243d543cf9c6e047a1d0c46d1d5d0b861a3834905c208821cdc3811f450e5e7618e4502a233b21c5c4b7089a140c851908c86bf08e433387ad0d1a1e7c396834e86a7181c11d879b0e4a0d3e807856c8683005c2dc433d88d21eea177c1530b7d0bb6184830726710b9e0828109129d0b6e24985291eb50b5633c92f70b290b363f487370f0e1cac1af42a58be20eea13bc39b20f109d600e8021131e0eea133c8bd04ce041c08688d284cf23cc0828afc84cb177c66642618bbe15ea12fc2852415097607781a2843f0e6c1f141dd80420a9415582df0fed06861d0844683170bec88c41499eaa414c9be4141827a0c1475e41358c4247a2094c48525a9049e2928c4c814730c41a3409ba4de0e5c2fe4097807e014a04ace6f1db5024e0868091a72a134a047c4b712e1023666688a881171c9c837405185464ce2024cf6f063e3a02023c3b1003501169338a4b06c24a7201ec2a3004500c68108690802f196c329834480270b9496c401181821062007ce25035a3582006c8d706de2362005c46b0172113c27f81890de61bc43b086c3084a001c03840098176306a001c43124290006000831b043d00060098d4b012a350c95e8c790016351c0a88001001e02c400680031a9a)) (q (ReplayFast.packedGroup 6 0x5c1a48c3103da3a8c86881431f72147467280ed09fe4a3447c8f1d1bfe042413e8a06994b418c65288f88eb70dec71c40a3905e19fc2e180a30ab218743ad44f1866a3c8a201c37d06d1028e33590a90f8e1dcc27983591f8a20bc25484a30cfe028c719840304da02bc71f91611f5e13c419c8e6109c238ba278c4f306b23f1432f84ad206e33dc94688f909e230ca71fc5c30eb70fe42db44038952128c1f4867f0afa170c2dc80691e96189431a84031e3602bc7be8d1115723ee40e480bd058e11c43ad4e338cb638d433f8345069207b492b40a38cfe38cc13680a31c730df40574e33860a0d141a4837b23e538c671885d30f062f5a718c78313c138be4f085d317ad38ae4d585d315a5389e26184db07521e7a665c55d1c4d3026297853703d6146a5f8cbf119963022713c6590ab61e7c26d4e2586b20d1c4c6c1ef1319388e4c287fb80b21452051c30501460da23efc7df0ba61fec4974e1fa10216c25f8cccb0c022fc270cc92b0f55385e3358523212137f628a8517130a2b1a6fcc62307b616ea6fbd2590f8a1df4814866b0f4a1e34292836b0c1a25dc2dd83c11f12048c2754df388fa09da6f7cfed16cd37b6563838503e237ae02c85169ba30e943cf44e98cfe12b432c865d00d20d341e0812309d1373e618834c9b9309ac0344a89832a2a226e3c4c10db60ebc1d280231aae15643a14dc18c1a24426dfc7a517ad36ee09e80ae9b6f1ed46df42cd86de20f42918185059936c625892bf226536be6d58bb89623148c17c86710cc220f458893d10fd215a49e94dad887e17f26d5cd771b551b3629186cc9b571e945d74da980fa070a6d2c36f20521cd4858851f1bda060c63e4d7986de06146bc8569223935e60c28d789b3f322c84c4d89821a4fea6bcc3830e6a44aa6bbcb2706de2d82241c62726ca120c90a4cdf99be4852155d2f3055535be18281eb06d1359e76b834c9ac708d47c64adf8cfa2b7a603c5cd180d358626184da98c3027c82c47cb835e1f2a092c38d024926669118c60923b196432e891c8ed70ac44cc413783b6037c09b4015802a1daa029c01500a5302e00a8c0a9abf00546b14d5d802a3a0a079c01501e5016600a80588f3f00543cf499b802a266a3cac0150f2926b600a89ac903f005440f45b3802a16ca028c01500a10bb600a82ec825300540944275802a09d2455c015115504d600a81349ab700549714013802a004a6acc0152149355e00a8ee49aab00548304d53802a494a647c015191d25d600a8974805b00540164d51802a3c126a7c01521f1353600a8f82893b005424e4d4b802a49126a4c01524bd263e00a898e9a8f005474a4d45802a4ce26a1c015268134fe00a92d69a7300546cf4d33802a4612698c0151d5134be00a92209a5b005483240af802a02ba011c0150045130e00a84c29a47005481147f98c0e08ec3fc4cf78a32131c79e4cf1821a029a66fd0690b81332e30285ff17e9331e71f8dce9987481c28c4cc1a7d21a0a65dc6070bfe29ea414c559105132ae2e985c513e5326e3c88e20991b00541518059002a0a8c64683ab20c132361b29272990f00540cb925d087e497a0b2c165149521a600a805910d2008a01ec015077249cc0cf803c98f300547ff40a5817a029263bc36503491e2600a807d18b60bc417992a3038a3a0c24f90a1086212142178789130a2d7a3c4c01d05321e22322c26b0c8926364c6814298e3089c3204c6b8602094c1b6832098cb36e40d88c80908b11bc42248d385f2234a62dc07d0585021e043804e931312bc4c44c4d89b20472622c60124c930ae68f865924d5303e1428cf498170a8c02c45c78b8e302c63585d5181d302e2e785c91815171e4fb8a230b8e289a60dc5251d69300632d86570cba16f491b8ed4971717f416f8e5a8fbb0b743ee480b8aae08542bd45af85f61c9489787bd044e15142bd458f889e1ed2004c5af1a6240047f48ef5001239da18bcf7b17990b8e77c8dbb243a38620ffce851dfe370490e8e1e8077163c1dd400f801e017405091cf00750566222810d062d00ee01d8215001e056402e809f25de0b8c2d5824703fe19fc4059201060a114a405c03b042a003c0ac805d013e4bbc17185ab048e07fc02f867f0ed622f41d58f830046274c77280fd183613bc0bd41ff875a07fa3e1cff520120fac808476b867203cc99942e3801e017404f92ef042a0564171800f00ba027c977821522d909be286848522cd07662fe8e3482df3b746d281ad1d4905560618a84826f138409b414d8cc6199462240f38cbe016626484c70045014e1ec91630045003e10a803b01e631dc875809f25de19fc02c80530f86003a01fc1550ed5003e0b780f318ee43ac04f92ef0cfe105401d821500b20ffc02980dd22ca46d4967814d185607648cd85771942313401f8b8b20f638bc7128e5d1ac2398c00781cb0015076620a80f321d6027c9778c2b029a05bc63b867f0076085402c83ff00a6028404e91b5259e104c13781d905c636ac153426f882a30020ecd0f101ba0b8c15380fd03b235e47158d671cea002c73f416f81e643ac04f92ef042a09bc20a80f321d6027c97783ff0076085463b80590cfe202c0a6812300a6037418d92cf0b6e197c5c580fd0992316c1a3907b02de048c0e68e3903b63a4a0b7d0eb20f6414420991b50afa) (q (ReplayFast.packedGroup 6 0x40b482f8015064a05f24f8c0571ed2154433f801b0b860ed41d584ef237a3534135800f01e6008c2978fb7205a4ccc07e89f1040a329477d8e1d1d6633ac0d585d7129527c633f8057076a13bc7b485c30aa20eac8de800f04d6008c7db801b1f3627c44fcc0a10156081a4f8c0571ed20eac33f85c30aa246f41358d4d076a13bc00780f320f2328430689f1115e1b342c549f180ae170c1d590790c6232824e9c6010846391a4d0c4ed1ba24a1a453cba312bd1f7e1d28d4e8e7718143d546d380b214722dac6070e9116c6300933480af015c2adc5ad0b61120e84884830a4a156a241c525090516c65f385cd13c9091601082448b5b17142e989e68b5717142e9860513fd16a62d4867d0ab516a633e84828ab728442e68c5289e331f4242833a89d3309c2e689fc8907171462c43dd8da632ac3698c0713e10f6639d817e868305dc0bd84ed00b90cee2608c7a85af26844d841a19e6a13c209fc4c10cbd01b60bc832b0301015e417806d027e015c1ee84ed0cfe170c665864505ad015e417806d027e170c0d08057027a0cec5d883a504d616ac1604057905e01b409f81a10c62188c31284ed0b8602bc02b841d22c2170c6fb8e2e86770f648b08d4d1f110686417806d027e13b433f85c30342274a16bc5b707b20b020d0c2d7199616da09fc4cb027e06841b5851f0fc906861ac813f0cfe170c19d8ed50b6e0d1c32c8c3103de33cc297413f905e0d64036867f0b8604fc05680ab09420f6c2418a0f1daa26141c28347186231f41d781a0827f04fc0f8c36b02831f942928e2e827f20bc036866b06b219fc33085c3028209ac0f8863f06763b542db83470ab2156c85483af0f8e3864699813f00450cee417806d0b860d640a082d784d60f642d682c18986355a0f8c5c306b201b433f849103e23b541a38c3118fa229a0f8c82f06b2100479141418cfe0d02036c14100da07c416086230a6d0b0641782c104da050403681f10b8619fc0d3853707b612142db852f0cb2146c0cf88aa80db050428f8d05105e0b040a0867f0b8601b42508485090618fc33590a90f8e38bc3b9934f08c642342d8406d8cfe20bc03682c104d6050429b81e503d6170c16b852f0cd60cec2ac8cf6867719ac0a08d6f0fbd0b5e2e181c1022222ac85780228583050427481f10b8620bc6fc85368287128425480ae82830b04335867f0b8605042ac861d0b6e0f042d48d1f13f105064178c4b05ae050c4c28a0f0281050e33587de828320bc0368c4b05ae050c160833b06520cd4135867f02821d6c02b836b0b862444306863f1a7234cc0bb8e29210d0b5e0a182c1066a09ac136882f00da19fc2e18a950ab2120c30e85b712ea16d4818886905ad2a5662582c1028609b44178a950156283c4c28384952b312c417806d02860b04194826b04da19fc54a8ac71bd616a2625c82f02860b04135826d094212a43ad84911bda229a18bc31712a92a560a08a94858319ac33f85c30582312c2ac861d19ef347c2db83c113f338bc99a8cf713f218145e64cf7895e14943c14c4b8582312c0a1826b0cd6339467b87dfa1521f1c3b987251c5638bc3ef9335225e42342b48bcc9b77132c31f4cf795de1fec219802299cb19ac85487c70b621dcc8468e2e8b63198470f87aa858319ac85487c70ee6050c33f85c30b62156430e81490fee16dc6a68d5705821b5461945b18cd642a43e387731c5e42342d8919f1799132e30684ca8343188c1ed8a0f034216da625c14304d619fc1828ce51c46170c2ac861d1eaa16dc2da851306d113c62788c4a99cb0c1433590a91c5e217c0478bca952b036c03c4a0f8c460f6c24740db92ea02bc69980da914f19ac4538a078a4a4242453ce1721222d64278c5d3141d132e5bb8e2e85af0f6426585b4828719fc2e1814309d20dac2d482d71b8218fa16bc36b0b860b5c27845a986d647343f244e980da20bc33f85c309d2229c1a2815d069913a60a1806d105e19fc2e184e919a244d420e44e98b86281c274863312ed13a6036866b0b8642a43e2877d0cfe0d3409d8a950b5238bc274865e952b170c45585b8940f20bc1ec866b0b8642a43e2877d028618fc2d48e2f09d2355a453c8a719a1274e2e1867f0b7225dc1a6813b115513c66e0886d0b7219646fe43dd86d637020a1c14306d637042e1867f105e37e425481430eb616e416e83dc828720bc25485c31bf201b433f81430b7633443128dbb0699050e1fc882e80db20bc33f85c300da128431183db1bf216dc2798a0680db01b428f882f0cfe170c27981430cb614dc04e84f1152a229e1ec8d4c89e3170c1fc8d050b6d050e279814300da20bc27885c3140e4c2433f8e2489e3050c136806d105e19fc2549309015e07bc89642c1878216d42568e30828701b4984853703de229a051d1b500f64d42036c82f0cfe170c279806d0942188c1ed8df9140e16da036c0a309e620bc33f85c306b201b430e886d09e20b02036c4f306b2028c41785c302860b04182806c8583170c503826b0cfe0c6c6729161083a46d48759165077a03cc9998da3019e274c2258e611db60b046ff4ce58b863efc7e2863f1e4634e429d8eda940f16b42d5841d210a18fa0a1c4f306b2028c7df8fc50cfe170c0a185b90e0a189478583050a763b6c747834303c2211a0a1cf4b1f8a19fc32c865b0ab6) (ReplayFast.packedGroup 6 0x1abe357878c8d8b04ec0888a888bf728944ff8a191ebe28221ecc55105810e16277817c85d727b4134c5cd17e506963d590d50c06220a08dc3ef07d6328a02bcdbd03623bea00acbbb0c12298a002c01500ae0ecc1ec81a5023606a43b280570b860c6c13484f306b245641578777053a30dc969915b1e963df46d18281058e02dc2fd82eb000a47ec38e42698eca0f640d28227023606a402b80150762170c279835904d201e44cd8777003e03743a18193191e27f42978ea305ba0df47dc8fc522b6075c0a18da300163efa134c3851336007c3a18268870b0e1449791d523ba3fb40848191118d0f6600a80570766069408d8057002a170c1ec86c5053a29f2362c5c322b2266c969915b052e06fc0a1863f0c3e036a1ecc1a5044e046c3b28057002a0ec41ec899b003e1d0c08882690326456c0e242698d8a19ac13446c5a51a345c2c54269a1521f1c3b987251fda0c4c32784cf04d2261a1ecc66b00f24cd48ea8fed032226542e68a58870b19ac4978f1123a9069608d876500ae00541d885c305da15ec66683b3074e196432986c50e8614bc0d287e706b213cc0768dff1c1a3f120d2c057002a1d9408d85c3076619ac1d886c50af6155c329865905da04ec08880ff031a064c1ec81a5015a09c41c2834c834b170c404863f1a660692404ce2d234a0d321ecd0a90f9e1e5c248840b081e202454a411b802a015c1d9811b0eca13cc1ec46c5992a351208dc01500ae0ecc08d41a5a4561b141a6411b80ae00541d887650b86046c25081a5044e19ac405866b21521f1481482270b862ec4502878d0c1a247e15d863e90170bd431f861f1015069608d80ab015a015c00a83b10eca170c176857b192a194c6a9827102760d341b583850cd642a43e387c50ee640a45da8c4a8237015c00a87650b860bb448f899b0276046c0d292ff13de301c579829d140e12b432a80fd130e0d3464b860d17f5281e09d85c301fe06645038d33232e18fa603c1a5044e1d942e1866b21521f3c3cb8bb1140a2ddc292860d0a7a1244969863e976342a43e387730e4a2b94846864f06262b3a503c4a9081e102c6eb8f9a93df19ac85487c70ee6170c080816d02d2134c2cd8a050922281a2f7cc3f0c0230520d2c5c300ae005417683b10eca247c4cd811b0276007c2bd8ccd0ca6110c97f834d1dfa06943ad84a905e618fa0d2c5c30af619644cd85ef034a03fa2f7c5c3199a266c00f83e70eee05b40b48f9716bd0b8606585ee8237005402b891f133604ec2e1877707621d9417682e1023619ac1308655044e2ec414e8c07020203fc4f78af3033231dc1a14bb1844e19ac2e180570eee2ec40808c27186e0d0c1b590a90f8e1f143b9902909a6312e8988a04986f0a5c1384c278cd6301a5d8ce5113de31845d84c07a1521f1c3b984d3125e3c44574cad70c022ba25fdd2c90eb506960f481a521661452405d0a90f8e1c94508864f10164cd25dac6a909a642340808af316063dec4bc491f80ae00541d887650b8629f433590a90f8e1dcc99a91d523ba111442f891f0b9a2422502cc370b9a28125d8ce511d1e0d0a572d261099d0b862e182e10276354a54ac1111f35284e33f862504da16e2507c3ff001e4e1a3b2c057002a16fc1d885c305da19fc2a887650eee03cc9af83b30a5e052450783a71aae12b44c3860d19420f0425692590f8e1dcc36a8c33125e400c2f3878318711d963b280569423496449787c7190a4772507c01500ae0ecc2a8867f0b860bb41fd9387194209ac30680f3205a12b44c3cae524b1259e3048a2e923f247c304896690170c4c8ea41df89aa197a00ac1df002a261c33585d70b96202c5038a1293fb30944c249f1a43242da4c3c98713b527be138800f18c205da405c5d70b9612544ff42e18cb6202a0efc1df05c2005402b801b06b2015c1da83ce93cf34446ff81531db5202e329811a87b30d641e7c205024237fc76d82670b9a33aa170c4f703bf00542e181df20a201740639057013e0284170863f0c1a18a4231858b086e1b320efc0570756170c1e781de85c3175c2e589e683bf015c00d8015076a0b844f783d90756353427785c302f2318497781df0caa0d341b581e312224d7409b90b883bf0b8402b801b002a0ed44f783d909de05e492c87c520520eac6a685c322b21ddc01180ff1016077c93e829d03490f665da83d893df0b8402b83ab1a9a0ed427780150036170c2bd898f199a196409d83d901fe202c0bc905100ba03442f7480b8b8631840ef8dd726ba202a1ecd2590f8e1dcc86284ef0cd6170c08081691c520f6445784d313de17345fd43d9a4b21f1c3b9849108b6146c2698c3321210b8602b83ab002a0ed4277801b0b860b841e7c13b1bd2008a170cd4d05c20d241da85c3079e1ddc4f8817f07b2017482b800f0c7e027c04e834326c60a741c249f18b863184138834303c63a3c1038137053a0bcc2f742e18b8615ec4c786590ca604ec170434982fa22f40bd411b8692046c1a3480b8bde04de253849f015d046e40590dc802b015c2e1867f0aa227f402b801b1ed227c400a84f70cfe0c6c2e1928f076e49dc845805f0722046c9c38ca1205a183419283391f5e3ee46888dff1cc2162c1f78136802b154433f85c3002a27f61d691bd04d60b0200ac5510cfe170c82283b724ee13bc1c89387001e)))) (q (q (ReplayFast.packedGroup 6 0x339402d81391336007c002800b015a02ac1c38777191e19ac0d0400b800a069402d812503b2339409c899b04ba007c3a184470b861ddc13980dd06a206a41c082a705e234cc31981c9031a26ec2009143038607943128fa11f3e3e9474f800b1b3910060d285c3000a07641c0805b027233944cd801f0e861ddc139835108260fec6418482854f06942e18139000a19ac02d899b04ba1ddc0d0c27306a218fc30681a1000a0e042e68f0d1e860a047bb425d803e064c1868d491026170c3148b090c7e078c15e81c283b3069409c825d133616fc7b4801f08860aec7b48139034a266c2e187770b7e001402d81d9003e323c41b82a684bb132c00285c3024a0d4402d813911fe170c0d2863f0afa04e40028d33039207c42dd8f1b04ba21cc1c0839b1f423e7c7a18fa9080e0b3c68480bf08cd09760c782bd13de34e40e141f1800a322a092c6310249068685487c5205227b2092c5c3034a06843bb80050272266c00f84a108860d440f8827304ba0aec1f490510a66102c6418faf1f723f247a581251e3909762e181a503421ddc002813900b6266c00f87430942110c1a881f104e612a412e82a7000a0e041a881390b8626ec20084171572120e2fd86251e610a9e00f89ff032626b40f182bf038509762e181a50eee0014139805b0272266c00f87431d7e14cc20585fb1f5e16047e441f18b861ddc1f480050afa15447b483f920a2102c6008d230cbe19a40f88635054e2ae47d78fb91a223df44228f4a83e3124400285c30b7643347e490910d1e3e8a0d0c1a1092219ac24141a1899600142e181419916383c2dd400d801a3e8a02dc005034a170c09c805b09520bcc050809f0c7e18a40d081a50b8604e402d84a905e636ea02dc13900b60ec4502405b800a170c09c814106a2016c502808111fe07c400281a5027227e41a880ad01560e1c15d899b003e170c3bb8b5f1ab2352442d825d1ca1016e09c81a5140a266c04085c3000a050405688ff094218fc161860d091a089c02d8f67000a19ac85487c520521f1c392858b137a17340934a058b8604e40a080050ab623fe6458df8833b067436943cf833a0f3c28c865d06c10f3e0ce851a83e313cc1e74141800a0a7c0d281390282266c0f888ff13fe0dac98480050272069485487c520520d444cd801f07ce170c3bb827312221a547b381270b0616047a249ff803e352414a8199015d23fe002829f0b8604e40d290a90f8a40a41a883811336007c1f3877704e6189448886951e62183428f812700b223fc31f84a31e7a145247fc99b0b861ddc02c801f1a660ec40cd84430a3918960028f0d0b9a39b20f8c141000a06867b48227034107662a8805b0c4a076447f41a1853e2ec45958641159905062ad81a50282068414a80ae83430504002829f21521f1481481f113fe1834349836b034127fe2e189a51c1e18fa0d0d3c10a3e28140d041f1828218cc4ff800506a207c44f781eb1e4528164c2819d1d6e14724ffc0050272170c1fd89a493eb261428c49ef8b86322c4bb8368828321cc0a049c186c22c224ddc3811e963e8c7e485831e19269664585ba87370014439839a92ff19f459648f38ce22ada093c523024d16c647987fe834b16c4335897f034924ae0cf908685d7067c86c41a5925e0bac2e681a5140218244d242eb85d6069461645b1827216c41d9897f125516c64bf85b1125724ac49741a18a4a06824c3c63f219616ea4bfc13907622436463892e91ff16ec1fc863e918f10246cb8be890e7001473685d3235920fe5488a8d0c06310a2d8cf69044e261a2b4c67126690bae3048601154d01de0c98c8f038a070407f807726ce350a09cc13910e616c441f8139118e0ed417588ff0c0215a247fc13913ea17346064569a07a15a2454c609207916c641f813907ba0ed42e585d7000a28944e289ff0ce216c20d2c661215206943e3483f91fe22a409c883e915322a447fc01b118f04e41ee48a9827221cc09c8cad027200142eb85cb138a19c485487c70e4a3774486483f90e632b47bd88a88ad300144dd85cd167d04e62b480050272231c2a885c30af60ed4113883f16822ce40fe8b3c907f190456b8adb0c022b7a2b4c00502722c9c3389335176617fc2b4864115ad20be19d92868e0f1c1c538860114f51c1e301860917e911669858b1a827311642eb88c7000a170c417801b1ed21ddc1d683510e0e20fc47f8005053e008c26182270f3e04e4584819f21521f1c3e28725205225fc30689bda7824a3461789c092ff170c15d8c8b0c7e475c2dd4707905e170c46383b50e0e3da247fcceb09ee081476d45f58bea343c1f78fac91073ebc1f78d1088b300144bf88c7053e3da411383b5110625fc46383b50036175c002866108b104e60cc813888b3264c47f84591379220e441933492ff00142e8897f0ce22fa46cb933492ff291c4bf8b5c918f20bc7b48227140a00144f792590bae1f1c39288c6940b20bc7b48227140a175c335925915ca1f1c327872506262b22502c66b24b22b943e3864f0e4a0c4c4d549ef935e19044df49ed9cda1a4a4c3c9870c9e28424c3c92f24b24f548ea48c7967630bc56e48838c824752405c0590336146a404c72520dd077e2bb81de8fcf19bc3368b068ecb01ec231434781f20d1a0e3c975038d1c762a89387072246f21ecc3ad07b1) (q (ReplayFast.packedGroup 6 0x228c3e787970f0e1ec45eb887512aa2ecc08189e50456149429f909103f207d40d5849322962f7c12980c521cd094e3388c6b04a62dac22c836b1ab10fce3e787970f9a1d5c29e84dd07e5119e34187c70cc21eac86a8fd0863b07f4005831d07660ec433886830f8e198423385eda1aa2b2a233c72508ce3cec6ee895088cf101c5dd431d83fa19c40058467075e1a0c3e3831715a60c745664317862e1984735446783fa19c4095800b08ce17b434187c70ee606943388645062d17b627692870ce21a0c3e3878704b617b22d4c6710016231c3424467820219c400586610d061f1c3928e6b08cd07f60fe801b0b5107f62d483b1001619c431281fd0d0a180442f8bbc83fb2f240fe8bba8b53002c33886250d061f1c324867b001619c434187c70e4a16a45698685185e365c11387888cf71dcc0808889159a4a8456746498c4a19c400586451782180434246458d061f1c2ff867d177a1e445e446258b4e1892314c4c120fe31f2312c00b0ce21a0c3e787970256045c31286291b7e46b403c92a3250207cc9448bde8c5319c48cf46258b522f040fe8bd68bdb2f045eb933117bd171e29291b088cf4c8c569412b82562cd409588e70b8e002c33886830f8e1c94095846712b1171e095800b0ce21a0c3e387250b8e2fa42d38ad70f522f422e3c12b13d2002c33886830f8e1c9456b84e9847230ba095c12b11ae171c274812b001624cc4dc8a41155e04141188b168b8f13a409589b9155e290400591370f8e1c946858079163d099e4dc8aaf04ce2cc2274c4e90256002c55789330fe626e41338b3124ca18041da8b2889d304ac1ab800b09d22cc42d38aaf165644dc08487c70c923c4411385c689d326e455782678a9217fc11c88f4825717b4095800b0c4a099a202d06713090b9e45a82e711bd099e133805f044e19c434187c70e4a0d5c3148c2f040a24944678ac903ee4e42133c2050ce21a0c3e687a306ae3da4274812109f237fc76d826719d6095c20244e986ae19c434187c70e4a13dc27483b509e2237420388ce8c53230c4d5932512051896005812b0bbe0d5c7e385fb876613ca2f6c12b0016169c1ab801b0bbe04922e3c01b1ed20abc2ef85c70eee09ca2e3c56307d2177c7e38f211e9e476c2058d1500323f0a2d5c4f91f8d14ce6a890a08257002c33886830f8e1c94095854f0a66238a2a7c00b0f610c8e6be914d046a28b20d2cacf211a2b32095c00b0ce21a0c3e2872f06ae16ac4f288e315a60be45eb867102560c8c0d282570a9e2f9a2d5c00b0b5319c412d454f82561c5c2f68e648a672b4c99289548a0318247bc424f895e19c4127431d8bfe376a127c54b049e0f2c2ca831d195d13c62788b1d0e2d13c638b8147227607844f344e991c22b3c99289508997180448c44838322296a233d32515ad101e33390d48803199c63343dd87ba171a1d2c6750f710cf605d833c87430eac4c7439b8aba19120f4c1e918ed0cee06b874c866f007c3a1414d8cc20532153c3630fb90a2619b87d4850f00cc879427d8066317212fc2cb07410976014825e841f030497541f19bca3b220ecc6670cf5069689d899883430cec22180ab253213c20c6c00b24c905067d38139a35a181c8c7412589e63f1a064c4c31b8903162a784b9111d028e25b852d0a0101d629087ac80b70434950403f96922ad47bd89368017002c09c83af001604e41d9805b007e16a202dc00b02720ecc8fe800b00b606940a0800506a204e41d9857d00ea21cc1c080c5000a06942e181410272002c02d807507020d441d988731e2e3e842be8fa903e216ec7a1827d26e243b435883ff0512342203ac29900e9016e0d28141000a0d440058139076615f402d88730702028c06480c58c663e841578f7719163b840628f43041a0b1c0ec40c99f42170c1f4863f130e3ea417882f32286432c1ed846d015e36747a181c901721ecc1ff8d088147028c00281a50282016c1c0800b02720ecc43983511e2e3e842be8633055e3ddc6458ee1018a0a1c7a1820d0341028e002805b0702002c09c83b310e60d4478b83af000a06942e1814100b60e041a8800b02720ecc4398fa11f5211b431f82f30afa23fc0f880811a663d0c6ce81c9059e09f4107806301721f8202dc0a30c66002c09c83af0b860694002800b01460bc412e82f306a204e447f81f11a6616ec1b08f1b057a0a64505818d098627fc0cc81251a7247cc02d90eb01fe136404a40a3801604e41d991fd000a06940a085c30c7e322c005813907660b0c14c83af000a0d442e18c890102063426188370192007c186839d024a3564051885b20f6246c47c909484bb197432b935912ed050600285c30c6205020ecc2812389068616391c4831b0e94011412589da374426d4075874a00b202dc8f902de3eec45b88b9084622fa005c00b0272016c0d284a307460ec4850807d089600140928005070221cc0d482af07d20d447d08d9d017201d4363876f093611a47ce83fb073504966a589850d2e270201fc5ab09d2180451085cd18d1002e02d81a9034a0abc09c83e9000a170c092835103b233944cd8777003e09cc3a18447001602b40558465070e323c0c681a1228618947d08f9f1b3a113c05c803f0935068600280ad01560e1c2b1862507d23e8c7d08f431e2e104c00c8d08831b06942e1812503b2) (ReplayFast.packedGroup 6 0x1b32095c3a7191d01de6a58d4f0986008c26c807680330064400812a91bf0a8c01648b3939e272c4e4901913a920062a989ed00311f8612b8d848b3b043498b8ecf0d05132e51d860915e109ee4b38ada84a7132c490404b805e44dc3e787970f9a1d5c129849523620fdc0e8804b04f60f146c942b5856a362a222cb03030a24a220ccf1d1a220a147be430f891a49ba04dccdd0ea500660628ccd013600641a883b5053a0e04420830e8447416c4004019818a026c14e8381199a207414f801906a21a0c3e3877304460c3e5038fa28447424c84687b88033088c062809b00320a746668553075a13041a88f6910521a0409f841909b2237c18780f701f631f43a98ba303ca0d0220cc3811f463ebc206c7b91aee0f2c786430f8536008a111c0c501360a7400c8ccd0aa6088c822908b061e26ec4f3859d1aa249ba111c0c5075a026c666862b0c7249bc16184410142020200cc2af199a158c1f48411081a10541a88c8b1e3a3d2c7df80191a21026e7b480c5199a154c04d82230c56347a111c0c5199a026c1da8c8b06a2207489b87c70ee6088c20c8f1d1e9607f413c920d1ef9106666683b50bbe13ba111c22313be1aa422289b08447242c35489068137026c0628ccd0bbe422c64a8d511f81026e06283ad14221304666808519160d442ef8a050cae352c1c087e109b218e472d8223013e02a4630809b00ba33746b580f702ee33f445988030831286676d81fd19d5284606283ad0aa6281432e86571a962e2c22080ad1cb528160628553140a0a8c2618c56940b03141a88553140a1f82503c41109dd1f861c0881d0fc23e8a502c4d518ad27be6b3836893db098400d49e78d02235a241c45b0c5a49ba0fecd111e3a09ec97f8f4a8323120c0c881fc903b170c666800a8fc3463c40e87e09383320c8428ec8937b18747aa8c8b20a616ea4ddc55311ad26e64cb860313d1149e3378526935b354c079499f902e33bc13c8cfe9333156466f498f94ce487c5324987978e2fbc2118be492df05d42a0496d93ca277464d89de90733e5441c493584ae2e6248dc91b12da12dc4b743e1846a0f8248dc4b1095e25e247fc17302ea1d0a47ccceb1db523b632a82dd034d239e61d8c4707962ffa470c66322fd1426211850891bf39ec94348d7a2ca31ca0d3cac7034e145a463cc791b5a008a461c607123122fe337866d18a522e6281901b116f12c461a48b58c0a1a32412cf951049223e7268ca890f718143038a6090e723a40fb895a909730445fb84231809211628f860d1855210684987b910be38f2414d295237217f23f9c19b0a2d1f86594836f16c51f767f188a68fab065c263843f0a351ee6596836f16cd1ece69a83f1277e349a3d6c7ad0c0a181c53f47b19a423f741f68fd68f5b2a343048c168f53181c47643e18cc62102112c3e126d64a5405682248f233f342fe409b9aa23f3404d474d8a5e1d323a9ccf30a2d1d368108fc48e8b3be41f68eee8e87319464c47179a063e4c1f68f8a8e0318746cf8f548d8f187441440499fc2012462046298c5233b2344c58d1a7919ee33d85830b0a3ed233dcf450b023d42324c9a716ee267a322cfaf27ea3442314cf4507da3d22312c625276e339c13f8f128c4b3cfc6078f088beb339c79683ed1e4d16a667a8f5907da3d9218fcfa51cc60c7c7a6459180163f1a26ec027004a0002233c5f51a2a3f0c1f68fb288b31d14341431d9756212c5e14317898218a41c9851a84cf0c143a98d4c849f19bc2c840c5849e031459a42538a86423c344412b849e03145a9866f00161a0c3e7812b105a2d32095c24f018a2d4c1298b410cde002c34187c70256045c1338b43062e292445885a716b90c5e337800b254607cc60d42678cde002c34187cf0f2e171a129c0c5049e094c5a683b3075e2d746b28b4284a719bc0058cc0849f099c129824f018a002c89b87c70ee60c5c558908d15650c5e0238317168e3dec49a4317a26e1f1c3b9908d1655099e12783b504a703140058266849f002c06292650c022ca211fc29f0d050316062823f15ae19c400586830f8e1c94536906f13d108fe062824f15ae08fc12983b505f219c4005831712b1094e0628ad704a62fa218bcd8917a1094e338800b0d061f1c39284e913d1093e11f80c515ae19c400586830f9e1e5c4ac8f7b17a2093c5e28bdb0766171c5db424f818a2f145f48d6517b508fe0628bdb018a19c4095800b0d0608fc5e2824f27d22f42127c1170f1231c456b423f818a002c43f887b035204ac0a586710d061f3c3cb87c520521494898878d1eb614fc1bb8375114a125c87240db8286036a108c99b003507f63008a5083b30a643cf41a58972439a062c31d03fa002c062823f0ce21a0c3e38773034a158c33886830f8a1df43e687a30f8e1c943309323185e1eac113802f0c063da41278ddd02062eb45e48867179e152c1e5821103b1093e4a58951129e093c4ab423f818a002c33886830f8e198411f90d5076a2b2a11fc563001619c434187cd0f461f1c39287c5185e089c1da8f690d0a4c8c01786030c022eac4308bbd178625342a583cb03b2040c108c5950972095c97682110e0208fa062c00b0ce21a0c3e380c5062e2b247948ad2818b002c33880c504b62b4a062c00b0ce2119c34187c70e4a16a499183a9185e00bc3e2872f05f2))) (q (ReplayFast.packedGroup 6 0x3c3409c8e0683fb158c1258381082210547d181fd1cd91ef61c0852f0ffe1ef47d247ffa51a2a1c69547bd8ac604e493241418ac60e040a0889c8e3701f438d92a28a7349d432c85388acf17ac2b347b995de21a2397c60d16ed17ae0c981110381163611284668acf1fdc4944539886e347c67483cf0a7115967f1846288ab008412343e18546323a166c60707c106160c28e40834b432442293d082ab36542c68db2813703140aa829d0136069444a892f0c0e28b20d2ca410c0e25fa0aac155034a026c06285eb059a115430e85591a3e174c4e386631af20dbc3d28bd488ab16b404d41a5834a026a166c155013606942e88dab018a17ac40182cd1622254a166c5c5086e3d541d789730aca25f20d2c5eb126603140d28437163e2cbc0c2921f165906962e985c5018a3d544e241558bd6026c5578925018a17446d5815515760b3456841558b8a10dc7aa83af15fa217c583410b8752130401e409b88aa16c422a809b034a44dc3e787970f8a1cbc81487c70e4a19ac33192650ffe0bfc3dc88d3164a0be4451810b045e159c3de88411e6a20f416684bd2512385c1bb885902a921065b487bf17a91ee689b87c70f0e35d45978b1f27a237c43dc47ff9006254c41e8932834b06942d8c29d0189069633586830f8e1cdc2d8409b88aa17ac062829d086e3d5433586830f8e1e6c39b884109820ebc9279273217a36ac28f818303d603743408537013611942a2856f0ffe08f411792430cd61a0c3e2877d27a2226478687b905a23d6c75a90b50932216442b81cf0349210606285eb08aa0a74420891d27a2196481a44558bd6115433586830f8e158c45888c1075e1a0c51692650f9e1e5c3e2872f20521f1c3928663148224544698b2505f20bfc0178567045e1a8c4518a6714be20cc79a9289097a0b6c58882d107ca21e2460c0c509820ebc93588c10a3e157c9e8803d231d115622a866b0d061f3c3cb87c70f0e1dcc39285eb0ac625349328979122624545168ddd14c525e625180c5086e0e8c4af809d106e25e41518d5492f304e46e68cc288ab19ac34187c70ee62534932897908aa298a4bcc5eb018a158c1dd855f098e23024b3c51f1855253630392648ecb04dc3b2491d91820a6c02c42599e6a096499d49139226290c52293191c8206ac94448cd8982230668f926b0c1a431a443c52512f117ae1f98227123a17ac3208b288bd7247456543f380b606e41f98bc080b706e41f98a390c12180402d81b907e62fa4274c29d14d1016e0dc83f30c0213a4304800512aa2f5c5f48a6915a62dac33782fb110e1a0c47187c70f9e1dcc3c3879700b637c45e68bdf0a4a46c45d9829b134113a606281b907e618245eb88c114d20a746ec8b6a89a314b42f54401929a2eec56584d117790fce466891d0bfe2f141f9829d10f50fce274886512ce2474274894d1596001489b87c70f0e0fcc5b18bbf1be22ef21f9c005226e1f1c39282ff0f8a40a439b866b16c60bec996912f1ae2217444381010216159c11788dd250e10042768bbd17561e943c6852509720fcc1b9859f02ab1a7c0aa4967923a259c4a6498f821a384a4b3cbbb1596043487e89dc924315646ab4865800a4992274c91d10ca2ca433885d315964c04274491d8c0a233643285d324c921964ee86050cfa2782268c10d09a120962b1882484ff09fc43245a18cea1682465c415141d21962348a1e905f0be417d89b68bd712dc2f547fd8c0a41b23d4c3610a6d1b1e83486c68b8f291c3568a568a8710f44c244cb919a1ea4465431d8982355a0dccf690031012e6a887fa80330c741d9804b063a09940dc899b192a177c1308019103a132c329865b25fe131409d91810699132e40e82610cb619644cd85df03263144262c359024906e618e83b3063a012c40e89ed04ca325432d865303720cdc4d641b9a26e06e40c6431d8036012a13dc3051b9e0da212cc60d1c1102161ac8fc68097012c40e866b0d061f343d187fd07660964932808517890966025881d0cd61a0c3fe83b324ca1f3c3cb8601176e171c48e40858c020c7448e404b8ffa0ecc025835912cd012e40e87fd076600641d68d4d00960a7433586830f8e1c9439b87cf0f2e021412c87cd0eae0a6c26180230f3e46640c1924316c62db480c8b6084b32d9c8998951177a2ebc4328542810b19ac34187cd0eae393a025c66b103a13149328259103a1ff466684c50766499404286371b02012a12cc6090d061f1c3928acb04b22d8a025c66b0d061f343ab882f04f6132c9968fed14be265c0258a608997293c7ed8a5884f709ec265901914611316262881d24c9131600c87fd12420ecc262896789ee017c1028a18898b0eb46a68929003a1314089813b25fe03fc953834292530a8c011492186b200643fe83ad1a9a19ac40e86830546130c011879f1e0e04ec07f8183105e263c304808f177d20be53b8a64902f304c3008c388ffb19ac40e87fd102e1a123fec82f0cd6207434187cd0eae09943fe8bc9179e40645d6482f8cd6207434187c70ee62074846882e923b2f6c3008bbc92172e3c3008b7c905f2b3c2ce8950902f1ff43008ad712b216745e84733815a1cca400c817133e338a0d0c82f250e0e4c0d0409b8982026c09f42ab9f6e047a154c67f10560aa482082ab015a24721f6c52f1f8a3ebc7df8d1107da) (q (ReplayFast.packedGroup 6 0xed48de86ab0075110600588f487f313847404215842a01240dc85df177108562bc804980920e4c10a84470882333405680a1090e4e6431f42158092085431f836387262c02191c24100450a2e26e804e842b0c8c10a8d9907260d8c7b3828a87ab1d1466c4363a5a60c8e2bd8393199a110c2ab82150a26366466680a1209235540408b5f05e9085619182150af50c8e2a98876850734247a182831f4d08561c98d4925a501266fa847b26be0124191821506c60f546a886550a2e33340cd8143052e45621eac3311be90d8e666855305da085c079421984320f5210acdf5042a3334024847b26be154c19880590436145a198c21719990a2e10b8022842b0c8c2548df5199a11ec9af80490caa08541fc828a842b08546a887f30e210c8e6fa8ccd08f64d7c0248553251e215c88484ab098231f4069821b064608546a88d4701de03d468683311ad90c8e1918df50aa6333423d935f251e13040248c7d04360e4c83c8ca70cd212ac06c80d3019a13348848857044e37a46a88d471aaa037407784f725a2052c1578363094b36e43a18c99190200ac8f18aaa86c727ac00291370f9a1d5c459818b13550c8e6fa839308f6154c666935f251e13040248c7d043641e4145cca70d01086e32f821b01f63542024c0491fc509be05d8054809311ec9af851104de02740f281ef0d6e4864207840b076618f431881c9015233341c98de91a92354496882bf03860a2c1a88ca104e201240028b7117a61f8c56c428b82fe04840928f7d109a34442fb828b0fb64d62174c03900ce11bc88a4279858e09e465f42a981820ac4174427384e64534569823114d10a160fb8956822b09ac2e1800b000a17442ac861d022a21b42db821d050a004c0a44285827e0a146d78363190d0a161fd87de822b09ac005861d000a19a4142811500260aa4463829b128a4cd2154c26b0016170c002801313790a16135800b0b8600147aa85d107260a1446f8dab075e26f2142c65509b618747aa843d1cd22692135c285018a19fc142826b226e1f1c3cd8da124ca18145e2426b850a09ac26080c5055209ac14280c50b1a196c45585b30646371c27b426b84d615142d984a50f12089c81d9136894b0a142528607268d12967c88da10ade430456b426b84d60ea46ab801285530ea46ab426b850a19742b68013098609ac25283af05511296252918c8553428403c82a88adb19742518df30986004c8be826b0c5a01a2142c285054615642b6867f060a130c32f42858ada3d541c988c10cfe15641428d4d027e22c2142c67f123a0a12460c61d1eaa10d4469891d1b0224842ee88c0923b156414d82c091a73d5421a85590c3a0e6c160456d91a618743808c8b002616ec4de856d06ae244e1fd8fc691a717742b1801315f63d52460c655133122c62ee81490cfe26f2451c01b049522762ec8700912b1f1c3e287872052096223ac6df0e96138423a8c911925221e1f883eb1a3121e654c836890af027c8f54845992e4522420c4f7040a21cc76d4019876a00622bac6550ae91f6e7308d110636213c6ff87db01be4bea2a5c005219113465138a290a961342257cbb917a62fb42578bdc906f148c44348038eee008a171c2e31cf90d1e1a3865e89a3285c5018a1d09a228a23ffc43721791ef633f85d91ed21aac38e47b3826e118a0c2c10d24b606123bfc7b314e91cee1da81b88e371834363c5531a3d17ae331873a8b5b2a4c08689228b57428420f8eca8b1b130436d85668aeb196432e8f0a8acf0ea46a744af8ce60f2c292877e894f12bc218c5252169106e3ad89fe87db49ac68f9273174607ac6af432382762a22178c23f00f10b5e0d5914a85a714e403c42858d8e3d52139c5630645097611381010f1107f608881c683bb0a6c2614141832a04e6088909c80270314009829d0136004c2b181410c7a04e20a0c09b018a004c2b181390c720bcc850843508620d440a08dab00ba41e4233414186a2004c04d80c50ac604e4319829b214210c469982f1070201f41d78533037e1c6c69f84f31e4504e68fe8c5a802703142b18013094604e42e1870107b904e604d80c50026128c25381dd0a7212440a0863d0c6204e41ab80611a2a3e041ab856304963c841428e1705ad04e629c849f209a04e20eec013094636ac2e881410702158c1a8824b1f4e3c848c782351cd9050600984a30ac6031431685e10ab23d5468f904c827317f440989750bd631e2009c0c50026170c04d81390b5a187440987f70c7e1c2c1c383e0827303142e1809b0b5a156430e863f1a3e1c2c1699157213e15d40e140138272026c062856306a207740fe80130bc218743fb82a30a72323c7aa883700c20502009c1fd03ba0d4404d80c5027214e400985ab047f0ea41f041fd82720e8c04d80c507c214e41b587ff0fc907762b183510136031409c853903fa07742f0801307c2092c79080210fee09cc3198ec92299004e7e18ec5106e32c49078fcb0c7e14ec0098ede83bb077409c41fd8c3a3d542b38813086225d20eec14b0136031429c866b0ac6092c1a881a90a5e1ffc7e58f1f1f8a106c75a86391a263dfc12e93d0828313dc83483ec8273158c09c8dab018a0d440a081dd086e118c7aa934b0bc216320a0c3510f7904e61a88139047e1f1c2ee814082730d4411f87c70f360e042b181fd1f4e) (ReplayFast.packedGroup 6 0x363a046c63b1e7101c60e9806f0dbe1bac3cc90ef25820b141b6831b06b60dfc7a140559ea20b2c79c40258e4202cc8f84007800e054c2058f4a800f3d2c0a9800707f63d12003c1b702ce3b0c0ab8e45039a05ac67680331e92030c0a983e918ea11a419e84e109be3d3420881bb1d32019400386c10dde44540088f3900aa363c01281ad00e2114473392c3208d0046026801105923d446968f4280ab06dc0b58ced0066059c76181571c8a07347a480c302a60cf42708f4d082206ec74c806508d20fa40039115058a039c7a784df09c60f04076806f18ea015413786b10e961b7c86b82451e0600a41288f4708be0e4c724850d011a4d42128c38d1bf609f42bf83030ca21a8c4488a0c848b0fa40e69141035217da02ad1431905001e7a783c119da01bc88986b50e42013c02a8d8f000e2ae464187b70cf60b648a141bb99da054c1f4806f1b3207ac7a382450d6a1c8402a8d8f1572320c0dd9140848b01343b682e9058a02bc2468f5122a20b2c225844f1e724b7c6c741b781da13ca030c16b00c101ce2f0863b00e5054e0768f86828f1da439041458c6e3d3a076c4d91e9501be7a580ed1d86052c037820481af18b47a8406f836e06a40a28d8f02a633b401280b30066018c0a38f4901da3b0c0a580d70c5a18ec7a88f390596091403786bd22360cec0e491451e99091615782b111463c0a06bc1471e92054c6768f4f01ae080e1f781bd9c1e3d1206bc1b7035203b476181471e92051406b81bd07be1b420decf511e9e054c0a38f4901da3b0c0a585bb0cf627cc55c928b1e861a3c19d8f4c81af05146c7815319da009405981471e9203b4761863509023ce488480d7089647c20dbc14708163d220a2c0ed1d8606dc0de8de7040633b40a78e451e96051c0a28f488407051c7a4814b26da105c7a541b781da3b0c0a5804d040646a467680ed1d86052c0f08e45029e48146f3414781da3b0c0a58205028e03b4761814b009a06f46f381b719da053c65e8e44836f46a40a3c0ed1d8606dc0f28f4d03c63d0c0a386330d1e3d420dbc14701da1b8c76141479e9601340a590eb19da12440768ec3036e39140f0824507d20fc43148f4f072203541f181470aea41ca122c25f0352363c026814b21d633b40128f39048a3c0c67e870d229e4a12122c25f0352363c026814b21d633b40128f390172091406b86b30d7e094403742458af247f20dbc25f0352363c026814b21d633b40128f39017203b4761814f1bce06dc74c81d3048a3d3c55c83f1250a1acc35f870d00de3c0c128c2af22b1091626c8d8f19da0094248841104a23d14314846905120efc225824484a333b40198f3900c609444068f511e0633f466d42899e72363c2bc8f0319fa0b0c3b5425f829603b41028ec2848b02e4670807081a7034c72240ed81da33b40a9c14b009a43aa076c04303e63d2c0a98de7072e03b40a58c4c81b314ec7a440d581ee084a058c1cf039a3d0c1448e4480e715e467e404d974601347a280a11cd23d2a026c09d013e02840268f491e9a14ec7618d311b1e033c676802501aa3ce47a58073048a3d1c058844b01b23d441c982cb04be227c39f8cfd0af210441dc425f9e720abc1588f031cbe31fa058c2451e8e027404f80a1009a3d2429d8ec31a62363c03180cf19da00cc06a8f3900e602c415782b11e061a447a8852b04bd02c604e809f014201347a4853b1d8634c46c780cf19da11ac03980b119c21ed2122c04d1e9214ec76180d51e72027404f80a11a62363c0678ced08d601cc1c6844f048a163c36086bd22261d1c3fa8521084909160268f49089e01cc058809f055e0ac478192410bc63ab206cc44b06c5035e39f871e81a730c474c40739e9601cc0508e6880e70fa40268f49016218a47a280d1018e033c01c846907d63ce46c78ec31e9e018c03986bf01a63d4416586cb0396073474c8d911c89034e0688f39007201347a48469019e3b0c0638d8f00c601cc35e820f1e861d1c06980d91e9a035c7a3872b09f632d206bc0d11e72033c76180c71b1e018c10780d71e8503660268f49019e14ec76140d78bf20a9c1cf859726c5034e0268f490896113c1b18f4680e7034c225844f1e8e0e4c03983b709b2379a069c8311bce05ac841407391661b742bc8f02809b01343188f50809b3d2c7078f4508ee036479c82cb01a633b401980cd1b1e009403180d71d8602c404e840b118236d436586b50d7e0aa40398287009a052c1cb90f51bcd01ce012873f0af222cc12282af00e62aac2258de709b21c42154c06319da00cc3cc87191e7233f41548f029183035c76181d117463d32459c3b92222112c4188de69157177c00d48778e52071242bc00527a121360ca84c924e51ffe113881c82e705cc10247f385320a8c03c47e389821ffa332c6651d99127624e85328fbf127485046e7896e1b9a3edc1831c811d1633392490c9a41aa3a1c3b11afd1c462bc83be8deb2fe4570810d12b91aae49d810d169d17ee2928ec10f1907ee05a81fa87ab0f542fd83ef07d6334a2fdcee907e2333a2fbc0bb22aa09ba2e8c4fb0a5d16b62d68a3e8b6745644f6456d9d7215b458c8ef1147d16362fd84f68adb288c58c8aa48aaf1a3455186848a2712dc29691fe8a231dcc392898e895304140fb86f4888f19fc1ec8305240100ee33f85510756))))) (q (q (q (ReplayFast.packedGroup 6 0x127205bc4dd0dc902ce3d888871fa60fbc68d40b1816a02dc769408d876206e2045c323037102262588894810f274c56b4083909a31e4466407383060dac9ba407184ae001a037c0490992069a02ac07d10ed013633684590b250106333808a804f355c9ac4011818a0d445f68e3d002100967b585851fe500467988fa6800f3d2c00883fb000d00467a58007072241e42448f4d1c1e3d248af90c5008233b40088ec301723d1c037802501aa056c61891ab0aea3a64839851d09fe3d3c1f888ea804b3d4400384891e9a00943478f42804b02ac92b8e551d89001e0088ec302f63d140088ec3009a3914013800709c23d347a58171040206a48da80111d86363c0698024809f0d948c0400781723d1c7a28e45000e1fd41f481b7004d001e0038de700de1d4483a81330262401418d8e9907123d0a013ce451e8a02e47a380071bce01bc6768027009e015403887f480ab33b47a280b10c51013e67680551c8a3d140088ec309c23d340f2804f1fc618a2027c0071bce009c05c8f471e8a11bc03780731e9202fc8b4804e80e700441318ec280e31d443aa90750d76021c66a40559c8a01c47a4844b1e8a004476180831b1e01cc7a580b3000e379c06f80b91e8e11bc033806f009a102c78781571e9a051c0ed83ef00aa4402041ce4500e23d2422580111d861c247a5840b2212120431b85bb1e9e006c1ee4071889602e47a380111d8601342278d8f0d86020c35381a91d3201c405f807399da41747a5407183a6001c6f380df1e8a004476180b91e8e01c437091030dda0ba40c482c509fe3d340f28d31091a3d4416582bd1e7101c624880071bce037c05c8f471e8a11bc01c80111d86019c0378c931e9a3d2c0f2905d19da18a4013804f00e21ac2008c01100e6036202acf4f0c7618b402a4073802207cc0038de700de038c04483e900e6391406f808d13061b8436b8f4b20a233b40bb8027021e133427c408d89c206f2039c08907d202e47a3801108e2074403380071bce01bc8288ced004e02ec0708e9903ce080c7a78e0f011a3d1427d838d0e1e035c14382e90a42444c1eb857d00e5035e02682c5015e12047a882d106ca3d0a046c0111c1e3d14292808920a233b41018f4f01c23a6404680b91e8e0e34044905119da080c7a780bb0066004423881d100ce0ba436591130eba0f5c215860f01ad02360f3804d058a02bc2408f5105960232070cced0176001c6f380e301723d1c00881d100de13fc692845c81133d2c0708e9901ca079c044924b19d9022605c8f47002211c40038de700de013401980270176013c358874b0e8e022416280af090211f47a88f45071a1fd46fd85210c2210aa072c011000e379c0378e4501ca33b401380bb009e1ac423a81bc81cb3d2c20581f302a6363c2308167175d03867a5801101723d1c0038de700de038427f82ef08ba33b4377904f2206057c7228c930379038e003812d1bcd00467a58f4d1a6e04a400880e3035e039431440e78fb2083c38c40e5a696363a071cf4d08fe04a402684ab002234dc7a284611b1e038c8ed815f02a5038e67680b187de0512008cf4d0252001c6f3806f009a06ec67680270176013c35986bf002211fc255844b08c2039a008c06f000e379c7a681bb19da009c05d804f0d761dbc35886b51a6e3d147a481af1b1e02c472281cd002102c67a681af1b1e3d240948baf1a6e3d1405c8f4708de0e3403780071bce06ec67680270176013c358874b07a219e435d876f0d6a00e4033804d18ea00440e580b1039e3a647a180f5255234b419f8f5122ca161c011820d0d32038c072917b1009004605c8f4708de00e4033879900223ce4076849a837704a40dbc04d00b906be0038de703620092094c3e901723d1c69b8f45071a11bc0038de700de0134205841308223d246768f4f0186009c02786b10e960f4433d8d5f03d607bc74c8e45035632e2076c44b25bd034e0b88cc481733d2c0038de700de034c6c781bb1e8a03b47a48025017206c40d78ec31d324174676862905161ac40948e4508ea06da094c0f5042503b60768f4a81a70e4c7a580071bce01bc026845f010206a40208ced004e07541f4840b1e9202fc02786b30dae04a41de84cd09da043c06f80e101a504a67a581d50822013422f80830eee35440948f4b03aa10440dd8f4f009a117c0408485090e3d34577867b0b76049a094cf4b03aa1044026845f01061ddc6a8808107264d842218aef032a04a20eac04d08be02041c983b70b4e1a6a020c04d00823d2a094c007009a070414b8128836f11247a640259e960094026804188260172012cf49000e379c015806f19da010439080250d62112c22786eb1e8e06ec7a281d51e9a36647248e9909f611740db8ec283ab01bc29d84751d8605ec72241bb87f641a2020cf4919da0fa431483f11e9e43142d18599072213bc27b84d50082197a076c45b01d906de0038de7035e038435886eb031201340eb81d51e9a3d0c2428d4282f705ec0ad8f4a82f70784026820882a7001c6f381b1005601bc72280df02a61b6408784cd1e96105c27741679c8a001c8278e0f02f63d141058c9c82af01340ab415382a6001c6f3804d0d8220c4225840f02af1adc7878cb682a707340038de7036201bc4c191030dfa07ea096c1a903621c246c740ed88f6013409640e79062) (ReplayFast.packedGroup 6 0x25447480051f8d01c60388bec839b3b1498441b19c8637c20b5c23913c5034634187c70e4a44bc4a18f7b171100ae0e881b1005646ca067c05f1f8e01740678edf01a24d2c0af8e65039a05ac7c08da7055e0ac48ac8f20851713cc6ff416b82964d2c0b58da7259a0f14701428992d6308460e8cf1170901c65aa8071142d0a1e303933684fb0d6408342798202015213bc07904df154c2d9410782420814439810684b31a942d5879324a102ee8108f7317d902c6366852f2022400c005884a80cf02ec0588d82809b44dc3e290290f8e1e1c3b98257009a019a12bc5290c2e226212ac1f50a5614fa01bc03700660a3a033c063222a019c57c8259097a12fc34f406780c6133c25a84b321cd013689b87c520521f1c3b982550c32013479a864b099e2be2032c2270e75018e032806310ea09dc41d4063844e018c40a8885008e06e2032c88504de21fc005827910ea09f43e387370f0e095c44280c500c62054032806700f20c142d3804710ce06e4917824110de0164022427d910a002c89b42798eb24a4c91f426f910a01941378875187a20cc41d8e89053a2162137c83b110a018c40a80651d12216414e88330df21824023886080c7018c41d806504de3a2442c803d10de221490f886a84df20ec137887504ef08e4411426f80c620ec4428f7b076a219a031c88503520fcc11380630f8e20ec442864104dd018e44281a907e6089c430866100c61c5439b90d510fe09dc15c883284ef0a7412b426fa26e001442942638cc622d212fc3370421095e42c8d711075094655f829d1461046691a87c5205204640098c3d04a2298459485b10f7e2d8a128c6050cfa0466919801302322ef20b8d1370f9e1e5c29291b10f8a1df486193d105a20e940b88eb1048b0f0c3af421d8ac6092a060c217058502ee05d80c11a0d084e5e38bef130e3dd205ec0bd058e41f413c420f980a236c5738b7b0952258a083c1071ba9083614c80788417151c2e482cc84132ab45624203a18a22ba100cab5021a24da0fdc445158107de46481f7122907ae1d5845483cf0b5c44d41e1a4de0e0402441d79c2604043c4822720250756338909b0f9230bc3ff8682839703b427b41bd8a462a720ddc437181249aa0dbc79b0472405a0d7c66f0d061f3c3cb927f218614941f286190c2e28dc29e418989824974933819703120e4c612829d2139062694082d282f74e848974129825227f20b8c66f0d9d059e1848c5082b712142a141578aba37220aac01d1015000e313800282a705b447f414d8cc2155a0a3cf7b16e90516002913680df0a5c14d8f55053a17649478d4500de22c2099c3ab100504c60aa8dc281cf2c4c58580e715e903b627680ed076623ec0988605075e23ba098c4ed01da0ecc47d88cf026208e446241318cce191a096c54911c1016e225805a81db03b41d984ed025a238c2e2811511c904b607683b3000a13b404d88e281db03b427683b311c504a601e840481db0ebc89b84ed01d9043e2f587c681db1f1c2f588dc81cf3a2c56b40e3947e2a4c2d6866481c3130493b40d98eb6031206bc30513dd02fe5a58a0915fa41bc547408795ea021c589407f928e190c496407b8c121d2201ec07f075201ec26083b5075e00f46a582d3141602fc1b087dc81972ae44f5407f80f60b4c03f843701b20f3c1508137114d01fe07080d701c600841dd84a300fe157405f807b05a6039a03fc0e101c600841dd80d7019601fa073c46305c2257a065c3c1017e128c03d82d308c6257c06580a10c7e465c10e85bd17464932071c07b01c6354402583cf00f60b4c3ee40e3803a0baa070c0d700f632341d883ab1a96038413a892b0741038603d915881bf19ec42840d78c6e035c231807b05a6449431586390b8601fc1e080df01b21fec28a84ad0caa1964503821d042e170407383b1029a03840718bec81cf189407289b924c903965f68a17079627da071c14d11420e0c7f587a123da31b2070c66b0d061f1c3b987ab099e20fa06bc437017f03844c2407f81c603644c280e31ece012c18580d900fe035c31b862b0c7201ec16985190a2a118c4af8655220a028450380e506ca20ac10b80be81cb0ff413b40bf90023fe47ac8fe51dd63e2c7ea8473006e02fa071c07f01bf01ec07083cf0c6e0b4c21c895e81af18dc03d82d3224a415423184371746261203fc07b05a6035c892905108c610dc03f898481af01ec06b807f85a62e8c03f80df01c310dc21784330d2e4c246a440df879e159206bc07b01b220ac06b40d9886e0a8c3fd40d781ae01ec169824b01be195432c80d909460164151898508c6257c2b580a10c7e150430691970c9216f473480e10016499479982b31f310386511890f136a1fe450640d98dd2431406c40dfa4d63eaa06cc24b09de3c9c7d78ff70ada00141a840d7991a0ec44c285150dd243142778faf1fee0d4400284ae81ab3e3c7ae8e711dde3f5c1e48d2881a728ac4d489930476270a05fc06701cd01ee06a80bf01ae067c03e80d30a1e0f3c03d8207053a0a6414a804f06ce0af46af8023026e0eac1d183a922ca13bc31f80d925521a046c385a51ff5036631f92af0bc1035e28d829900b1035606a84330532008a06ac0d3086610bc00e93091aa9034e14e89851ae6146428a84c71ca6356205fc3cf08c60a5409b40b9852a)) (q (ReplayFast.packedGroup 6 0x170c157862b0c724bfc1da831b00da431431289db13d6277c2d485f50e2e19ac9f580bd01d61a245ec40d180ce117c7e040b38bbe4d2c31c85d925fe019c2ef806d018a18944f5406d876a13ba033c5df0bb218e416192ff269606e48628bed13d620045ee83cb1771015e31983ad048200ac2618d4d06461e7c816813b01fe38b40f483428057183418d8241055e18ac015835b060a015c26683ad098614bc191902d06b2037409d8113083638b46c6814b07660ed407f84650c3e27e4240805d010207a465984a513b613441ea80b30efe00144f48157024e019c1278e5702fa3d0202bc02b0c560904068829d00ae106c8cb899b088d015e015862b06b2034414e80810c62090411382af0156188c4fc8e2d002a015c4cd81a3023e0174277806d26e9015e246848b0c46183409d908b02460c6c725928d00ae05b40a981ff000a134202bc41d02d2015c091c5350061015e725928d00ae3852018c91b099e1dc43bc90290f9e051401840d18c6204cc20d8487057e118a015c62b0482089c15783590296034426683b3075a130c1da852f22be01746a683230f3e020406e813b01fe18c422992ff1736375c1a684a50cd2276c1ea877f13d64a340938005031600ac4e740d18c1a089c0918145000a1f14814866b029a3cd4068414d800a4a3444c412395b2256c5f28015044e04343bd8318815f011c12f409796662f641138bed185e1cb43e8902680a700140a640298326084200ac9df012e2f2c5e98029058a014c2a98a63002a2f3c63187c7112a1c9432791bf1599025e5e9802914c600545e7809716ca277c63187c70e4a342c566409797a600a41628a630cc200f413b8bbb0372253c113903880a73b9c014c2c717a600545e789df0b9a4f441b5889915fe0a745b2837306de424c63187cf0f2e1f34389860f0c32095c157867310c62f242cf9091018607b412180970ec21ad488182c907d2053c22580531a020f348a3828f044e00a473981b902a22f34293822d097602ba029cbd313be318c3e2877d0f9a1e8c2e6878300a60b5425d8123025e0934702834285932f4c5e48015179e2eb427791b102e20f2c5dd8bcb085210dc8628fe4858f14945e442c5979a0a665318607002a2f3c6b189de802b2b3414c8bd117a6005414e8a63187a2f347b4822700761904595401596ca0a645e88f550c3a2b345e982c5179a17647b49255044e18fc22d806f002a4cda162c74f13bd0a6656685e3058a2d945e9800b031a190c2ff822705310b162f18acd058a0b1c5e68549057a11045e942c78bc62f4c01d80c4858b18042ff8bbb179a00f42ec83b117962eb44ef852309de14bc5e985d720210af611c89de85333da45e6407186a201c20efc00b0b9e2fb2072c991132a23f4049899c80572e7466383cb005636ca03aca1d1452285c50180e500e9014e33784ea807700ec2a8867f060a197c02981df0532130a029c0530f7a00ec2a8867f060a197c2568053028a1f1c3b98005053203cc2ec84ef0a5e133c619901085732df42ce894080771d9c0ef8f690482154415b8053007605143e38725225e19fc3b980050626193c17b80f30bb213bc2979011099e3f7a15bc0530f7a1cec12083d883bf1ef4029c55100a600ec0468241076605143e38725044e0c4c17b864f225e0ec433f87730cc21eac0ef84cf102e242c07989710bdd077e02983b3076201ba0a4cb7d10be2dfa029d159011900ee01d83b30aa200ec39d867f000a17641d6871d063a4a3429790111f960c940ef403b80a60ec427780050bb23f1c02983b106b213bc2a8867f028a1f3c3cb857b007607ac0238241237a0aac197800f064a05e481681f300b24a3429f40538372154433f85d900a63d540a4886d0092085c19a80f280a705142a885d9142619fc3e2902915ae0adc8988b7706d61834650839b0b72472c0299376856f00146228aea85630d6401342a9860a356401080f28527297442f8a5480c7018c8f741af80c606ba136c06322a5098603186a08487018c54241ed80c63b8a0e9c06321cd05f6031898a82af018c379414f80c61b22071c0630d3902660318098816f018c36540af80c61a7a04bc06321f5009e2ed809702ae22b4121867f004e001445688cb0bb6025c650855100d209b41d38d4d205a055c6a280f9068e3edc1d880f3153e05f407180fd0afa02bc1be8c97224e0afc8108f7f1a263ec405b8fba815f0e9c0138d4d0cfe15442ed809702ae001445688cb00d209b48168d4501f20d1c7db817d076602ba071c3b322b20a74057c4f31d1e394204bc67f115a232c1d380271a9a40b400285db0aa20fec0be8d45073618741ed80270bb619fc2a8800507f622b446583a71a9a40b40be8d450736025c1a282e51bc607b4057800707663a1c46b8323044e0ec46bf91e10a6e0a4c6b989eb01c60a0415b40278aa209842a885db056201a40138fb302ae053c15440278562176c0138ccc82fb03e47db884f02fa23a20a7c5db001e34540a78fbd090e1d0a0a7c3e90afa37ec3a8907505da176c2a8867f205a351418d80dd01f203f47db8e651d4e380c0e9814f025d009e2ed855100d2003c68a826d02ae0fa433f83a7004e351407c80fd1f6e39947538e0314fa456c0a782af0f96369a158c5db12250aa62ed891319410a9e0678ab883ef07dc61e8e3a83a3) (q (ReplayFast.packedGroup 6 0x961028c61233a375c7b0401180ce1ddc007800d0aa2284c156400d801e38d40078351018a00040338777070238f47d2902100b200341f483b1042a1452006c06706a2003402e828313d500361a88fa7000e0bcc7bb828113d5000600780670eee000405482ac8003003400780670eee42cc29785371fc602b4244848d103202bc13880010cb2194c3a99025069a0042000c0671fc614dc246863f0eee003c0568489103209c429780af090a015c00682af0af603cc113914300b219a434084630ea631ec18d902500520ecc0158bed1ba600c4012800105122bd2012c0250b0616047ab4001889e45cc000403185c604c42278bc68057002c932802b15ae1804200402b80164994788818b029218043f640298636089c014800b028a1f1c0a6818b24ca2d8c3008b6e80532ee44f58bc703be1254171400d801e42cc5d18057005243ac0158359001e019c2c681d1012a0032015c65b0cae2632014c0570a5e2e8c033865b0af6003c014802b00ba00c410c81ef0672477c7f1806908ce048a018c17f1d4205da015c99b01e203dc728402980520bb41a8402980ba02bc1a883271a9a0eb4094400f8062019c014852f00ae003c015804f00c21ea424680af06b2037c5f6800b1dbe04947e3828503950186014852f0062019c3bb865b060a0c342bd80c5039a35441918165075a09f2007c00f005100c601480570061003e030865b061a266c007406186c21ea47f18489091a206497f405783ca2e8c29780af040d00c6014852f0062266c18684c9033e0d843a9404f99a216ec24687a8806300a4297803d17463c3c03380e10062056c2468a4b0c7e146c82b819f1aa6067c033857b06460eb482f812909de0604954833306560aa2018c52f01c235fc604402b80ce12243d48657061a266c38e90c48053019c014857b0056003c018871d0cfe013c1c8915f23ae247a027c351000e03142be85bb0c1a0aec02789eb15720a0445e90511d55013e00380cf1f023ecc55c8d1504fe17ec50b4031805200ac0078067218a013c062803100ae0eb41a884ef0dfe2fb202bc0670af635246a5832301fa315a018c04f00ce00ac86289850eee00c414a838680633b14018404f8056019c0148985060a015c02783ad072a45948f3832d003613bc82f834900c1013e033857b06460dec1be83050eee0afc027801b0f66422c26191e70f2a03fc0ec84d900c3017c10281d080af0c6c033802b218a00a4007857b130a1ddc157937500360a5415d82bf00963b5c06b83430cd2015c19180ef03321ecc06e83590296012c84584cd1ac205cc0ba84a500ea276c005868301aa07fc3e3928d024e0f2c4fd84071429015e00f81eb09ae068a007d2ff1916019c2bd800f0eee0c1433f803b205a0f642238d5b1f6e03f407c804706d243c41c281068057019c014857b0eee0e9c01580571a92266c6a580fd25fe40b46454057a1ba433487880268057019c3bb802b00973d9c025402b80ae019c014802b0b7e0ecc1d883e9130a0abc03080811c1e0ffc038867f0076009c15580d7204209f4195817902961b0c3e9408180d201c606283510e99018673484130b7601a431980c506a2032a02bc029005626146b980670af6266c15f82950eee04ac2df8057013a0df40df80d906a216343a640578b7e0e1c06d82b08057019c014857b0eee00ac4cd812b03260a5415f81c3038a058c0f1811102863d4c2c6859a8057019c01483a7130a1ddc02b802b1d8a0f9c14a8387006306740a9402b80ce26143bb899b0056067c369402b8052015c1bd837d0286266c18280670af600c4382865f01fa2114015863e8063019c014857b076600541bd837d02861ddc1968669060a089c02782bb057e18fc3069363006202f40b78e4b2519015e03383a70af61ddc6a48d5910b6266c6a58295057603f40cc865f02861a0431f834300574d8c01540298ca6155402b80290aa2196432d829500c2088403883691336067c06b80ef01ea0ecc1d88bed20420d447438087063e1aac70040618052196c02b82950aa21554329865904420184038c0c51ab2035a030c0670eee2fb41f1885b1ab20d34810835100e231245dc40298cb6015c014836880af02ec76280ab01420dac32c898500ce1454059860d0c66120424580810036081c066805720422ee43bf87c309de01840af81750681015e30680cd000a055c27780570e75055e0338806819b13dc2a5902110e63bea040c48b0cb2145476280a10aa2019c3bb83b1133603345f690210aee0b0c027808102ce0ecc2798fc51fea404419488d0819b15dc0dc40b38cb2261428a80bb1d8a0c6c05580a1015a0dac32d855100ce0abc06690c508fa0ec44cd863f02d2089c422914301ea064c0778207076600540ab800503fe4a347c280b282d315440dc815797da408410940cd8142123c31e84a1093e006c2bb8081058502ee32d85510ca619644c28067232e491c28a81531a6618fc05d875b019a15dc16140bb818a02ea0a9d197013a0df406c80bba03e02ea0a8cbc70c022fba0a6c6610bda2b5a094c4ef10a9048e5d78bb9204e1f1481485e90f19047e0a287c520521e3456740678af2019a075c35902420a2a068c03d0252261421683610a6102f663089f91aba081c2018878816733e44ac406798de019c023870901a202cc2ef934b0bb2) (ReplayFast.packedGroup 6 0x1be198805501c201bc6a88869013a3022037c05501c2154c0378515199a145c10d868100aa0074070806f0a2a154c0258ccd0a2e086c97f80f511da0d0a037cccd00de38da04ec43d061d01be02a80e100de007461b829d0aa601244768705070101be937851b03362e8c09a40558aa633341d584370d8e0b7c10b8059004649cc9358155033e357c3b28790804f00ec0138a7d0eee016402a801f12421c0202acd511ea9009e01383a7076200ec6668c8b194e0f6c10b80590046015490a897700de37ac3d481e080df0e2402440558bf20e7407d851a8077027401d8be500aa031403782af04de2f7a037c09d17be02c40508be500aa031401d80470b4e0a741a8806f1642274497f8935000d02c6050809d17ca0154062803b17be2cbc02385a713c601bc3568be0814302745f28055018a00ec1378a9a813b2f9408c80558142015430180b080ab02845f2803b017a02cc02a8b97008e027202ac0b30076299c05085e317ca05143e38725019644bc899822702021e240dc8054819702cc0508be500762c340238aed0c0224ba05eca67007602842f18be506b60c1405885ff013a02ee068807d052a0c1493687b30182063c1be8456816702842f1854f17c902860508a6717ca028401d8be304de30f45ef40b190ca2f92045c07d075e0a5c445808b09ee0a6c2b340a181422f8c14e8b6881430284568803b17ca05143e387250cc244bc899822702021e243d58bdf0c0a2efa050cbe5028a1f1c392803b008e06e4113809f15a244bc5b4405597ca00ec0058c5f226e4cb43e381010e6e01542038c22813f0a74007403b8d722b445f280a100762f7c04f8c3d028a299c3e38725053a2da40b5912e80772b444a98f7b002a0ecc39d8031044e496432087c70f8a2cbc392877d06262f5401d91cd0c9e42d45f040a195a2254c7bd8015018a2f8c0a287c70f56101c2ff8bbf076a2f7a04fc07b01362d5a04ec5e3001649943008a831702003c61140939186259203dc31b0136031404983f3013a089c5698c2f21362f04330807b09d1027618d809b01260fcc1138ad31fda2daa049c31b01362f5c4aa80c515a6206c00a902711121f1c3e287cf0f0e1e5c1d781e717be042c044cda516d5021e1008b48808b130402240858a460962018cbb90062021c0428bb30cc202240a287c700361eac38380930c06245c5178f7b076a29ca049cbb315ae25847bd83b517f902265dc80310189021e5dc8085176600c4330800d001e05143e387250f560224300808703722dcc49e8ada810f011c1da8ac9177205143e38725010e252c4468bac8113003c56b8b79226644bc080822703720ed43c48bfd01262582042c0311772198406281450f8a1f3c3e490290f2e02142258749197617fc449808912c22ebc3d285250f1a49fc12a853d114a0b440fc814e8113031456b844b028a1f1c3b987250f36002c04481d717f90226449800b04d62ebc0d78c0c810b2ee401880c5028a1f1c2b1866117e21eaa018c031177202145d98a5f053a2ee4564808916c1025635480148117045c0e340898e9e276a042cc3d176500c65dc8661006205143e387c90e4a021456489db04620c64044807b175502261578bb9028a1f1c39289db1a1646fc327808b1c6e006c044803d0fc6021a044cbb9028a1f1c39289db237e193c2a983b50111022e00d8553177206e439d8087007a022644a86f4810f051c49f40859592297c5dc8031028a1f1c392855300ce15ec113912f053a2d82018cac91772021c39d8227010a2c9c33881d5164a1fac2e183b5006201d46bb932f03c100c62e189db0e0200c2043c085164e2ee400d8087044e33340338a2f122e3dec5394087977219045644085810e2ee40428b270ce2154c2e185d913b61a0c2b487c70c121c948378add15b62b8c04486ad15c200f455e4087855e29f2042cb270cc21cec1138085076a2b240ea8b2500f6276c3808268810b170c5928ac88103065c18b4075853a0032014c88f023600a2038c0050bc901a64ba81c080c313d404240578ce219b462788f30b3a24e2027c0cf08cd00c62e685d714f100a67058c9f07e23842012c661018a05143e48749002206e4113800f001a05143e290290016198401582b70cd600940c58b6d16de180468e887c804b05140a687c680230544007800d00ce1ddc008802909862b64333868d0e7a00c428593370202089c2bd83b3004a354c27b8729120900c65ca8ba70d5d00a60078011005100ae0a281b90f8e089c39287ab005643a456b402b801644bc18c87ed0c020ae2014ce8717da19cc56c828900522ea45d38c030c023062014c15122e6142a012c00f004a00a402e402580ce0044862800d0002003c0158025003e15541d683ab07260e5401889f1101e22bc28e80b08063417c0948a3d030100960338011005643140068001001e0abc012804f00ae0184410803103be27aa030cb7b12c62b9c0498bfe80af019c401404f80ce0abc0059011006204cc04540319a763fdc0a5831b01ba422c09d844b1d020fe40ed812f175e1b8445786bf0e1236da012c00d00ce1ddc1da879f004a008c4f88f9a80570d642c8835910810096862800f0052019c457800d0002003c3bb80231a9a0edc261802513f2201c0058bb88053019c3bb809f055900960d08025100e002c10781131f35)))) (q (q (ReplayFast.packedGroup 6 0x405a038c057006a004c0a287c70e6e1c9404e80b90f4e04040888cfb044e316c03e84a324da14cc20f829b0fe62e8403840b9875e00d400981450f8e1dcc02b80d901be02e40808cfb044e316c14a80eb26ea36a41be8d39002a1f7c21785f281d7064c08e40b980fa4a8c0e2818f0fe2063c0c9807d018202e206fc057075e036401a8013028a1f1c39b8725013a236406f8cfb0212005206fc013028a1f1c002805701b20ebc01a87370e4a0274335825b11b208e403889cd0d0e00ec1d1829b109a008a06cc3af015b00d417380ea80e308e44eb403580e2037c0098057006a10dc01e806385363d5402cc26700b249cc93583ed037640948598653015a08841a640358026037c0388057007605143e787970f8a1df481487c70f0e001494680cd1e6a0b4414e80350ab23d5444a841f096e07ec283403580763cd4946844b0fce03649448e1707ca030c0318035007213ac421407180ae037c03e8013028a1f1c44580e5002a01c435284ad037600ea072c08b00ad037e0098ad70bfe219206cc03b15aa3ac402040cd828a1f1481480050a9642ec75d860d0199024e28a803a810731f401d4057987a28b402b809b028a1f1c39280831afa44ba041cc3d0126293202bc05701be036404183af01b5038604a803a81b7010442f8014810730f42f18119000a024c01880db0526294c041803b02e2295206dcc3d145a158c02b872504e644ba06cc119187a05140878a608127158c06c8119187a23c406d80e1007618140a287cf0f2e00f404984cb1e5e2a02070c1f7028a1f3c3cb928881b723c4070803b0232036c0a287cf0f2e1f1c3c38773000a21ec94485231d7607cc23c836b047e0052070c2d310f5036e070811881b3036414c80db01ca08741f985e3075e016c01e8c3d0062026c0a287c50efa40a43e38787000a00ec69590bb11320b4453284b7074a42d4122901a81cb036c04d80e1828a1f1c06fc66108121eaa06dc0db01b2158c08c8c3d000a051418292650f5a0b4c01d808f1515036e08b80790312036c1d488de81b704640a287c900760c1461e86610e9218140478a8081b3036404d8005187a326c06d809b01af05143e38773007a035a06dc9191ef628c206cc07901b2036c01d81410faa24a206dc119060a06f40a240d9823205143e387730a72035e354803a81ab44e40a240cf95a62cc45e088a914d103364b3803a8197199c1c140b1807a00ea02ace410029013616582cf051901065ee8661159e01040588019028a1f1c392804d177a0fcc113912f16ce0f4c2038054809b032c5eb8bdd008200640a287c70e4a2b3c066864d009a0c4a066cacf01962f5c0268bdd00820064002903b0289032e1da8acf016225440298bdc8163010406580b117b9032e00d8bd6817f051400c40578f8e051408c404180ae2f740208bd7016301d4567866b150e44dc53287c70e4a1cdc3fe8bbd04b62f6c04e829d16cd027613c913280af2f740208bd7159e254404d81450f8e1c943b98057075e263c00a405797ba01045eb809b028a1f1c392879b159e01d45de83f30c0a089c1a7404193c201044a88acf17ba0ecc029cf7b002901060208a6517ba2b3c02381b9044e027c6f7404197ba2b3c1188057177a182402980411659015e02b83b117ad015e03a80571c4101d6002811880af2b3c5ee8725047244bc5b3879b0ba61d641a9805597b60a74532404d8472278200cc0c50112154c00c806700ea22741a88381013a20a47d3840d1f65006604480190062006c2a980cd0b86176402b86830f9a1c4c3e7879701aa1f1c3b9803b0d521c9405f86610f921d243c387c52052035c026803700aa033c306926f08be107c2bc8c8b24c62254944864f1d8e249c06581ad0fc101365218a33106a02c201bc03b056608c41148233006e249c944825503f2013206bc03b0d52209c4d789bf016302c444440d5811203342ec85531052015424185791916170c00c801b006200f421b8d1f08c6281c317934b0c4a17d438b80e505664992067cf350075033653e808880ab022400c81b90e220edc947926f1eaa183437d87d7053a0aec1a880548033022400c889d0189006604480cd22b20062066c089001a019c1a88ccd113a01d41da8c8b03c2183415d805580aa027415340cb95624fac5594089823200fe5eb8b310ce200c485487c50efa1f1c3c3807b007e031406588e3022e033401d81890111033629084b7203a42d420f8f5517cd032e0a5835709ee13c2059cb51204e1f1481480c522620a748d6403f806202cc03d803e816700545988ad324b21f1c39b80cb016649643e78797018a16c45348501178214e4944803a819749643e787970f8a40a43e387871662222408088710cc207cc05e93a5007602c43d540bda4b21f1c39b8b3101670d745b540b18a46372c291883d1e6a385c94491b106ee0dd4452849903da02643b086f1235e498c28285e7097a109a050c03d17250276018809d0b961d8a04ec5c3199a089c0188bed000a175c4e28641136501be4418fc680ab39b448889ea804f00ec01380550aa602742fe804900de0e9c6668553013a085c2fe843d05ba012e02c81a70096352c3d4409da5fe0274172861f261202841b28ac68143145c6058381234a15d409e85f0813b01bc02a8ccd0c3e012410b80591a8a146c28a819b0a6d) (q (ReplayFast.packedGroup 6 0xa42038c07100c701440048a6900a2092c1f983af017e1f1c392802b0bc20f7400480330462342c031803d16b214bc79b406387520ebc0188225173e3cac1e58b9280a301d401982310016018c01a81450f8e1c94189864f00a200ac1d88553076a13bc44a803b25fe29f421b86c709063ff44af862f08c6031c312405180c6002c03a80510aa600f401d8033046205143e387250626193c44a800a80a3002c01a801907e638dc028407580c60ed4038ca631ef62452031d15907e5015e2ef8a7c807f02a492b402b80560024031803f00ae033a01fc02b0012015c01f800b075e49643e387871eaa01be20f843700762d6445c406580762d642829123116d018e005829d0056002402b80bc80bf1e94020405780163d5402b8309060e354202bc00b0056015c02f800b0ab219fc32f84ad028a1f1c3b9802b001214942678c3480bf002c01581450ab219fc32f84ad0afa178c3e787970a7e14f406187c50efa40a4004866b278242ec16888a50c362f5c3c7826109cd015e2ac867f0cbe12b40a287c70f0e002409f803b1eaa107c5ac850280a73f1c2098ab88057002c7b49159004b17647aa83931ed2085c30e8297057618fc23d845b209a012c024400b80a60634005805f004a0ed406d4025818a05143e387250cc200940c891d500ae00aa02fc00b031a014c007805f00c64754768810d04a6180c304896880c7035c062405f80a6017c1da801480bf014c00792030319002e029800b001e01e2005c053031a03140a287c70e4a002c02385a70372242c113912f15d1002e029801b031a03140a287c70e4a002c1d881b9032224f48ea400b80a61334455801b018a05143e387870ee6002c057899b00761b5426287db02cd014e0048be900a6017c00591370f9e1e5c3e387370e4a0104004927f16d62e94569405f801644dc3e290290f9219ac062830500be00ec79a90cf0bce1a1202fc00b001200f46228bc080a7014c004895480bb00245b54059801229a46858ad280a70314486805300b2051418287c52052017401d93a7032e0dac93889f480bb1f24004808f219e307c2118c5480b3031418280ba80a7016404481450f8e0024330805300b224340048b6b011205143e387370e4a002404e8ad280b3243400491fd00b20ebc3c48101018a05143e3877309a62f3202cc0c5028a1f1c004866100a72fa486a8bc080670164019809f00a500ce029805d016247e4291805d00660164029835b24b2385c3f2858b0f8e1f3c236836b0c1a0b443c387972512030c0e7805f083e140c28384bf030e1bc404c882705e2204202fc3b524de01e448340338066017602c9159037100ce02c8033076200c2019c05900ba44dc3e787970f8a40a43e6875700a60d6c16d8255006a00f418d803b1c2e3aec79a849905a20de43a08099006600e41fa405d800a00d202cc00913c9014e00489e5135601640298019028a1f1c39289c700af0194897405380ae49643e78053120e20b4484405380a626aa02cc9ab00ae0ecc02e8059227a207202cd1370f8e1c9402c912e80bb26ac4808f7b13990166113808c80af011c0dc82270b4e26ac02b91370f8e1c943b9912f1992273202bc1b9044e26ac002882f0cd63a5a01ac3b10031002608c81450f8e17ac0044029a55e2482004c00900ae00d4014809b07e600140a282270f8e1e6c3ac829d178900a601480350012045408c804100ea2f0c1828b77008a183c02c40358052002401a81150cd601d442e8b63177a2f0c89b85470f8e1f143e7879b0efa1e5c3d2852504ae0dcc1b8856f24fe42440d780c3216a02dc56584b9097608f411780e280b3217401d8171035d00d604d800907e6089c0028b630c862b2a014c119000a499400486050052015c00485ff0c0a0abc02c803504a22b5a02cca01053a272a01ac1450f8e00140db40299596001400485630e9e25b2009c3a900ed0026004854f002600140a287c7006a06dc4f48009802600d400481450f8e0014113902a801301c402b8563001200a405682a50f1100a6004835900e200c407283a900be00a402780590c7613dc0374059806213dc322404f87c641a47aa402989ee081420c88f88013015c0098005028a1f1c3e68757006a01c405c80e500ba0a74031856300620a6c71380a51eaa118c2f090c5269613640278059205600a40b9852f02c200ec188877f024e002427e834a814b117c161406386360a5c09b813d08b6158c14d8e27052e04dc0e48491029600c422582af1eaa178497f81f10752118481583f70046088c06e8d9b014a35a202ec63d00ae004c072805d1eaa156414d84350581017602b801300e20bcc14e8031006a05143e38787000a158c2f090c5009e0174031902b040600ec297816d02e61dfc01483d5106e049c18881ab069613f493140b980ae02e406f829d01b1037e3c4863d0536044429940d9802605143e3877300ae0384031c43700c502e6009805718b60a7405c80d901be0a6c02c40df806a015c14e8013028a1f1c3b98725000a00ec35480df225e3c8479989cd25fe25ba06fc013028a1f1c3b9803b0d520af401a40d998b63d5430e863f01d20b0a05cc071002605143e387730ac617847aa843701c101c60098005028a1f1c01a81b700e20ebc00a87c70a22240a038c035002605143e3879b000a015c0388789044e) (ReplayFast.packedGroup 6 0x16840204045805e0a7c029809b000a1524535805700a2010417c8081007601fc289402f813629ac0298005008201142a485ff00de016c02b80630cea1494357850b05f64cdc87f86150c2600bc821822f06e6443c25d84b9092e074a022c09b00a600142ff854900820c14022803b239a01cc01d8053011e017c3c5842324f101ce06590290f0a44c4039914a81370ed42d38010813319cc47b85af0fd100160028bea802300140084097800a23a2047c00501cd02360028bec811300144734087800a20e203fc005130d01ee002882480ef00144a44075800a45ca038c0051c7901be002888080db00145ca4065800a2c2a031c00516e101860028b4480bf001457a405d800a308202dc005178d0166002890e80af001456c4053800a2fba028c005166d01360028a6e809700145c24043800a2e4201fc00512b500de00289d8806b001450b4033800a269a015c0051261007e00289b4803300144f54017800a2602005c00514190026577803a800f130401d40058032001456680090b4e00d2002c009006a169c0028009006a007c02381b9044e190c00c82410016005c00d83e9074e00fc5c3872f24dd001601980050b9a001a00cc019028a1f1c3b98005003e00240158035008e06e497f8033003622ac176899b05761aa4029803b0d8a0d6200cc0190066001c2e6802b003e002401a804703724bfc1a882bb1156014a003c01f001200ac01a804703724bfc1a880070576005c1c080331e1a3ddc14088ab1f4d002601a801f001600ac0198009052e0a6c138829b048e316c06f863906b22702004c009002e0172004c66b001200ac0198be710e22f04569855b18c6190c99682570f9a1f14342823704561df402f837106e600b402088052122113424b81d3097215341e6838e805b1494020401f805a00ac0048be7003e00dc01680170066002463186ad0f8e2024561401f805a007c00b802b0066002455a8b2301a62d6c2e68642806f00b400f8017005600cc00485c7154100b602b801f806a002c1378017028a1f1c392803300b2017200bc00b002e00d414e826e802f00b400f8017005600cc01b824b06a24bfc67e84151d9100de005801f005a1c2c15082f525e24564645803306a218e4641402d853a002a00fc035060a002c151801f152e0dac42b851f0f71007e004800b005600d400b81450f8e1e1c00f82a325fe0c145ac885706d60da40c1818f00ca0324423401f8012002c01a801f07c22d641b58856802f002c14e803701120c1401585e1006600c42eb824b0086194c97f802d002e0d3413d913502ba2e0a016c037011200ac01a800b008615842af86590bc200cc01885d7254e31e4016816700c1010e01a800b006e02240a287c70f0e0c1401585e1006600c42eb8009008617f420f82a300964a9c02688df004601840378138809b00dc04483050056178401980310bae00d400580090faa10ec6148cb116b20cb47e5404b952e0da401d8b591bbd010e01a803701120c1401980310bae0024306854b06d62a5c5ac8898806f006c01ac00b006e0a74026803500960fcc1138043003205143e387250f8a1df401883130c9e10c4020404d806a012c1f98227008600640a287c70e4a44bc0158b6c8087010c01b804b07e60904113800b006a00cc1f483b31a8a0a7400f804d0b9a318c32187c70e4a1dcc189803f0c9e49bc267860d16ee2e1a026c00b00860ecc0258037053a0fcc0158227006a025c002807f0c8616745c6404b80860ec401980310bae002c02183b5226e1f1c3b9855300da0052021c043028a1f3c3cb87c70e4a0014004802b117e00d401b82af0016178c0258be710e22dac5eb912f044e016c99a82570a4a2ddc3d2860b24fe3d6c16881ec8097002c14e80368087002403d80b3006d00d601a800915a500d60058037053a002c01b8067199a1ddc01a811f0c1a0a5c9378393057618fc22d904b1bda012201fc2150e6600fc025935e806b00ac019803515aa1ab45574035806e002c14e802b006a0fcc66b80330412010a01ac0370056002c0198009006a2c5455a829d0d5a2b0a021c351000d00de004804d006e010c03d8ab4808700dc125805b009a00240158b1510920144582804307d206ba021c009006e013458281450f8a1df43e687a300562c54336824b07e6014400580310bc20f2c75880430076151432d8653043e06942ca8ff706d6093489a84f6808700c41f98eb1007610dc01e88cd04ea1e4201bc0510016013401580330aa644dc3e387cd0f9e1dcc389879722b206e439d804324ca018c0368af715fa00dc38d8b7680db1aa4267803b095a0fb2021c00b22b202340dc855300623334241802b1052014489b87cd0e2600cc932806300da17d4021934b00e9018e0269159011a00c439d8051005644dc3e2877d147628cc2538a3480af002c02b801880a3013401580330012198400285cd00322c5451d892d011a00d4113903915e10136015803300120144125806300e208c403b804d000a173403d8b5a80ef002409088bb0632378439683550fa20512026c14b006601c4118806300a2092c1f98009001644dc5928643162e1f1c3e687cf010e1c943898797237e03343278077039e023c5bb85250a4e01344528f5b018609b2047c97b021a30d203bc00900a2092c1f980d524fe02845ac4075856a))) (q (ReplayFast.packedGroup 6 0x18c25b867503621392003c0050002001c0078014800f015c03180090002001c1d7800500160dac038837306e201bc020803f0022014c04e8f55001a028405d861f204a17f432992ff0699004633a82fb0cc615242ff8aa9266e142c82180b1015e08bc11e81030972074a005c005001619d4020400b8cc6000400881831af61cf43f7868d0d2a17fc28f800b00a50026004805680271d243c083a48013007403180050026002402640138002022c0094003800a000401c800300ae005c00d801f075e01143c987e9008200c4052852522621e3429e853f06e202cc0f688d52691007e02d801f0082006c00286630c0a1684028401f8006005c00083c10026077400f867f1eaa156430e86db0b6e091c2ee86390d360b0a00fc057000a016c00c80b706bd006e001801d00c5005e002801580ae2c3c026400984760a1a001c009005e000c002866300ae00fc02d80630c0a0bec000804120d6028c0808105000e00a2004c04d000601dc002866300121d24015823b0ae10026001805b000601dc002866300120062001c003002a005c02680050c0e09cc2b9401780061e7400286630b6a013200ac00300020ebc059800500020ebc0548663006600d43038aa8800700041d78005000602a400c4003804600041d78041007e029404680010082015c002801901721c0c89780530e461e146f880028023000400386630106028428f809d21fe17fc029400380060036003809d1812002e04e80070125000600a800113120102004c235041640fc05a801e80030004004860900990026005805a8003002c0068017010e000400880090421005e01180170352005402b80750121005e006800b00b600fc0058605000a019c00d803b004e207c1ac835100e6059a006c02f001a002c0258523008601b41c5902e801b002c00a84b1002e0c6c012800d010d009633b836f06021a2c01b87bb0d2614b41ae87390e621ebc1908589011a0094002860500b900de3f4873706b9005e00580570962005c01e82fb1db2025c0c28067006e0dac024805b007e180400d8053133609949378111057e187c31081c6806f0bec76c809709621a2c0338099011a00947b4855114260044113801b223a36c42df8183020201a200bc02f0d16018403886050c0200140298067004a0264046400b806e005c02b82fb008e002c00285ff00a600540278075215500de0058023006d013e042807d013a118c31887f70775011e0058036802f002c00b8037800a181c0264017802e008e0178062802f010400a800b000a17fc029802300ae225c04b803f00fa0a5c44581fd002d008e6788056802f128c850829b1aa1002e023800b00ae010400a8017007d002e00580530c0600bc026400b876213bc00583ab009e00dc01180550f7a227202ac08d014a010201bca7d013a3f02011c5230ba23fd200bc10d014e018a005c553008e019c1d88025013e43142bd84ef011a089c02b800b015a3fdc04480a5002d002e023803700b2002c44681850e46027439a829b2486060c03f80a100d6008a01dc06b103e49da017c09f053a003c03d800500a617fc02b801500ea1992007c00f013e001414e80530bfe198c03d800700ae00bc3e0805b007e01043cb80651e5e0404014c4db01da008602f8aa8801f003c05e8020801f027c002829d00a617fc00781830cc60e0c3c280548043003c0c1809f000a0a7402980bf00b5003e14e8053001e027c002937500ae008401780aa804301ec04f8005053a014c2ff800f00ae0da417b86630d1a1cb403a8314803f04b4029401d80f601e400f801d0042195c1828d4b0ab23d5430e88130732286a010c07b011e00143038079003e00ec00e82490ba2148c002866304e63d5478f841f06a2411c2568028803b00740108928803f0234002808f0416020400f408f80f60132040c081161e0012040c07b04ed00ee040807b00f2023c04a803b014212344d1408f80f601e403f82a31a96008c3d4800880ff01fc04780a0815715242ff86630e92386c21180610dce017203dc0ab013e001414e80530a920304040866300f6003c1b4865d0142107c93d40c1853a02ac04f800500a601ec060842300b503062a4866324f502fe30285088077020401d40ab853a083405e8295015603444c2830d1b3214cc6978da8815701f414a80470f66118c055818f094607146d48975054902f614e802e8177024c05080fb1a8102e6002823900ad02de04680050b92006205ac41f1eaa0232018c3c7006102ce1f580308163126401840af892600c2056c5cf006102a62ea8030814b0f2c018403b8a3200ea050c51b0075027621b803a812b10f401d408f887e00ea040c197007501fe263803a80d7132401d4065801e199c346872d0dee41ac17f82fd0c9a0bdc1b4829d0306014c03781b3036a1d1493d81f5016a01ac30986150842074a00bc06500da0bec0328159002d00f601e800480bf1254018403d8c0a016a007c03d053a003c043836b14d61eac3f49131008100f614e803d0076014c007802f000a29ac2ff87490eea0252017c09b00a600141d7803111aa175400c4013805e01f402f803d0a5e261493680c10025017e017809b00a60014535805e80e7065401d405f8bfe015c0318727225e097489940458e4a1cdc04e402f80a6026c00285ff14d600bc022805100c6) (q (ReplayFast.packedGroup 2 0x14001800100ce026c6668227000e00bc02d802d00c6017c0bd853c800f001c002805a800f015c333804d0082182401080010766000a002c003076a0002001c00300b6005c0178063000a015c131872d225e08e400c40038006001433180070012010402686070025002601780070a4600240018041007e) (ReplayFast.packedGroup 0 0x600041d9800700ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39073 : (runProg 6 (evenMask 217) (s39073,get4 s39073 0) p39073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h46 h48 h63 h64 h66 h84 h85 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39073 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3986 u90 90),Z7835,(R u1 Z4 1)⟩,⟨(R Z805 u96 96),(R Z5144 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1849,(R Z5672 u107 107),Z1849,Z1849⟩,⟨(R u62 Z2780 62),(R Z7134 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z4461 u32 32) u96 96) u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z977,(R Z5259 u107 107),Z977,Z977⟩,⟨(R u71 Z2013 71),Z6718,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7288 u44 44),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z440,(R Z4907 u84 84),Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R Z5380 u90 90) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,Z6834,Z2313,Z2313⟩,⟨Z3488,Z7490,Z3488,Z3488⟩⟩,⟨⟨Z598,(R (R Z5027 u107 107) u124 124),Z598,Z598⟩,⟨(R (R Z1601 u96 96) u127 127),Z5534,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2619,(R Z6942 u44 44),Z2619,Z2619⟩,⟨Z3719,(R Z7695 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z5179 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1877,(R (R Z5723 u107 107) u124 124),Z1877,Z1877⟩,⟨(R u120 Z2855 120),Z7172,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4574,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u85 Z1064 85),Z5298,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u120 Z2062 120),Z6742,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3322,(R Z7355 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z4933,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R Z1363 u28 28),Z5423,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2402 48),Z6854,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3551,(R Z7529 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R Z646 u69 69),(R Z5065 u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1704 65),Z5573,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R Z6996 u28 28),Z2646,Z2646⟩,⟨Z3784,(R Z7736 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4274 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,(R (R Z5209 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1919 u69 69),(R Z5766 u124 124),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2935 57),Z7210,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4749 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1114,(R (R Z5331 u90 90) u107 107),Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z6774,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,Z7412,Z3375,Z3375⟩⟩,⟨⟨Z540,Z4968,Z540,Z540⟩,⟨Z1387,Z5450,Z1387,Z1387⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z6882,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3610,Z7586,Z3610,Z3610⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5094 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1765,(R (R Z5602 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2665,Z7034,Z2665,Z2665⟩,⟨Z3840,(R Z7760 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4427 u32 32) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z940,(R (R Z5236 u32 32) u96 96),Z940,Z940⟩,⟨(R u98 Z1963 98),(R Z5826 u124 124),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7253 u28 28) u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4829 u32 32) u96 96) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z5355 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R Z6796 u28 28),Z2207,Z2207⟩,⟨Z3424,(R Z7452 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z582,Z4998,Z582,Z582⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R Z5509 u32 32) u96 96),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R u121 Z2551 121),(R Z6907 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,Z7621,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5118 u32 32) u84 84) u96 96) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1814,(R (R Z5627 u32 32) u96 96),Z1814,Z1814⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z7085 u28 28),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3878,(R Z7792 u44 44),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4010,(R Z7843 u44 44),(R u1 Z12 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5152 u84 84),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1854,Z5694,Z1854,Z1854⟩,⟨(R u62 Z2792 62),(R Z7141 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4474,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z986,(R Z5266 u124 124),Z986,Z986⟩,⟨(R u71 Z2021 71),Z6725,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7293,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4912 u84 84) u107 107),Z456,Z456⟩,⟨(R u121 Z1277 121),(R (R Z5386 u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6839 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,(R Z7497 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z621,Z5043,Z621,Z621⟩,⟨(R Z1605 u127 127),Z5543,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2626,Z6954,Z2626,Z2626⟩,⟨Z3737,Z7713,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4150 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z865,(R (R Z5188 u84 84) u124 124),Z865,Z865⟩,⟨Z1895,Z5739,Z1895,Z1895⟩,⟨(R Z2877 u127 127),Z7181,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4614 u107 107) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5305 u124 124),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u120 Z2075 120),Z6746,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3328,Z7367,Z3328,Z3328⟩⟩,⟨⟨Z500,(R (R Z4943 u90 90) u107 107),Z500,Z500⟩,⟨Z1372,(R (R Z5432 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6867,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3568,Z7549,Z3568,Z3568⟩⟩,⟨⟨Z652,(R (R Z5073 u84 84) u90 90),Z652,Z652⟩,⟨(R u98 Z1743 98),(R Z5582 u124 124),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2651,Z7002,Z2651,Z2651⟩,⟨Z3805,(R Z7740 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z160,(R Z4289 u90 90),Z160,Z160⟩,⟨(R (R Z915 u66 66) u90 90),Z5218,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R Z1923 u69 69),(R Z5784 u124 124),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2941 57),Z7222,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4771 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6782,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,Z7420,Z3382,Z3382⟩⟩,⟨⟨(R Z545 u107 107),Z4975,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,Z5467,Z1391,Z1391⟩,⟨(R u57 Z2512 57),Z6887,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3627,(R Z7592 u28 28),Z3627,Z3627⟩⟩,⟨⟨Z705,(R Z5103 u84 84),Z705,Z705⟩,⟨Z1771,(R (R (R Z5608 u32 32) u96 96) u107 107),Z1771,Z1771⟩,⟨Z2670,Z7046,Z2670,Z2670⟩,⟨Z3860,(R (R Z7765 u28 28) u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4434 u32 32) u96 96) u107 107),Z247,Z247⟩,⟨Z954,(R (R Z5241 u32 32) u96 96),Z954,Z954⟩,⟨(R u7 Z1984 7),Z5853,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z7262,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4836 u32 32) u96 96) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1203 u32 32),(R Z5363 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2213 u44 44),Z6804,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3430,Z7469,Z3430,Z3430⟩⟩,⟨⟨Z586,Z5008,Z586,Z586⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5513 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2573,Z6915,Z2573,Z2573⟩,⟨Z3689,Z7625,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,(R (R Z5639 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2725,Z7100,Z2725,Z2725⟩,⟨Z3882,Z7821,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4049 u84 84),(R Z7849 u44 44),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R (R Z5159 u84 84) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1858 98),(R Z5703 u124 124),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2838,Z7156,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z312 7),Z4494,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z996 u28 28),Z5273,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2030,Z6729,Z2030,Z2030⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7303 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z467,(R Z4921 u90 90),Z467,Z467⟩,⟨Z1296,(R Z5393 u90 90),Z1296,Z1296⟩,⟨Z2336,(R (R Z6844 u28 28) u44 44),Z2336,Z2336⟩,⟨Z3508,Z7517,Z3508,Z3508⟩⟩,⟨⟨Z629,(R (R Z5057 u84 84) u90 90),Z629,Z629⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5549 u124 124),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2634,Z6964,Z2634,Z2634⟩,⟨Z3758,Z7718,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4182 u84 84) u124 124),Z88,Z88⟩,⟨Z875,(R Z5197 u90 90),Z875,Z875⟩,⟨Z1900,(R Z5748 u124 124),Z1900,Z1900⟩,⟨(R u128 (R u120 Z2912 120) 128),Z7193,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨Z334,(R Z4702 u124 124),Z334,Z334⟩,⟨Z1088,(R Z5317 u90 90),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z6754 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,Z7381,Z3351,Z3351⟩⟩,⟨⟨Z515,(R (R Z4950 u90 90) u124 124),Z515,Z515⟩,⟨Z1376,(R (R Z5437 u32 32) u96 96),Z1376,Z1376⟩,⟨(R (R Z2449 u107 107) u112 112),Z6872,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3575,(R Z7561 u44 44),Z3575,Z3575⟩⟩,⟨⟨Z663,(R (R Z5080 u84 84) u90 90),Z663,Z663⟩,⟨(R u98 Z1750 98),(R (R Z5590 u32 32) u96 96),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2657,Z7019,Z2657,Z2657⟩,⟨Z3821,(R Z7751 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4318 u32 32) u96 96),Z164,Z164⟩,⟨Z921,Z5224,Z921,Z921⟩,⟨Z1940,(R (R Z5794 u107 107) u124 124),Z1940,Z1940⟩,⟨(R (R u57 Z2948 57) u61 61),Z7241,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4793 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6787,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3388,Z7439,Z3388,Z3388⟩⟩,⟨⟨Z551,(R (R (R Z4982 u32 32) u96 96) u107 107),Z551,Z551⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z5475 u107 107),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u121 Z2535 121),Z6892,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7596 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z714 7),(R Z5107 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R (R Z5613 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2680,(R Z7058 u28 28),Z2680,Z2680⟩,⟨Z3864,Z7776,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4445 u32 32) u96 96),Z269,Z269⟩,⟨(R Z966 u84 84),Z5247,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z6029,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z7276,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4862,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1212 120),(R Z5368 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2290 u107 107) u112 112),Z6812,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3446,Z7474,Z3446,Z3446⟩⟩,⟨⟨Z590,Z5015,Z590,Z590⟩,⟨(R u63 Z1568 63),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2585 u34 34),(R Z6928 u44 44),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3707,(R Z7629 u44 44),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z751 71),(R Z5132 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1837,Z5657,Z1837,Z1837⟩,⟨(R (R Z2744 u21 21) u61 61),(R Z7118 u28 28),(R (R Z2744 u21 21) u61 61),(R (R Z2744 u21 21) u61 61)⟩,⟨Z3895,Z7825,Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4106,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z5167 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,Z5712,Z1863,Z1863⟩,⟨(R u63 Z2843 63),Z7165,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4518 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u85 Z1054 85),(R (R Z5283 u107 107) u124 124),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u48 Z2048 48),Z6735,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3317,(R Z7322 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z4926,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5406 u90 90) u124 124),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6849,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3545,(R Z7524 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z637,(R Z5061 u84 84),Z637,Z637⟩,⟨(R u65 Z1698 65),Z5561,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,Z6989,Z2642,Z2642⟩,⟨Z3763,(R Z7728 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z879,(R Z5202 u90 90),Z879,Z879⟩,⟨Z1908,(R Z5757 u107 107),Z1908,Z1908⟩,⟨(R u128 (R u120 Z2922 120) 128),Z7199,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4743,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1101 u21 21) u30 30),(R (R Z5325 u90 90) u124 124),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u57 Z2097 57),Z6761,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3357,(R Z7401 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z520,Z4961,Z520,Z520⟩,⟨Z1381,Z5443,Z1381,Z1381⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6878 u44 44),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3593,(R Z7578 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z680,(R (R (R Z5089 u32 32) u84 84) u96 96),Z680,Z680⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R (R Z5596 u32 32) u96 96) u124 124),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2661,Z7028,Z2661,Z2661⟩,⟨Z3830,(R (R Z7755 u28 28) u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z4371 u32 32) u96 96),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z928,Z5230,Z928,Z928⟩,⟨(R (R Z1950 u34 34) u46 46),(R (R Z5809 u107 107) u124 124),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u121 Z2961 121),(R Z7248 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4813 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u98 Z2177 98),Z6791,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3415,(R Z7448 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z578,(R (R Z4987 u32 32) u96 96),Z578,Z578⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5486 u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u121 Z2544 121),(R Z6897 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3658,(R Z7614 u44 44),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5113 u84 84) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1794,(R (R (R Z5620 u32 32) u96 96) u107 107),Z1794,Z1794⟩,⟨(R u120 Z2693 120),Z7077,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3874,(R Z7783 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4451 u32 32) u96 96),Z288,Z288⟩,⟨Z971,Z5253,Z971,Z971⟩,⟨(R u7 Z1997 7),Z6713,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z7283 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4868 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5374 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6816,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3469,Z7481,Z3469,Z3469⟩⟩,⟨⟨Z594,(R Z5021 u107 107),Z594,Z594⟩,⟨(R Z1574 u32 32),Z5528,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u98 Z2602 98),(R Z6936 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3713,(R Z7690 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u48 Z773 48),(R Z5138 u84 84),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u98 Z1845 98),Z5664,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u85 Z2761 85),(R Z7128 u28 28),(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨(R Z3939 u107 107),(R Z7829 u44 44),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3994,(R Z7837 u44 44),(R u1 Z5 1)⟩,⟨(R Z806 u112 112),(R (R Z5146 u84 84) u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1851,Z5683,Z1851,Z1851⟩,⟨(R u62 Z2781 62),(R Z7135 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z4462 u32 32) u96 96) u124 124),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z980,Z5260,Z980,Z980⟩,⟨(R u71 Z2016 71),Z6720,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7289 u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z446,(R (R (R Z4908 u32 32) u84 84) u96 96),Z446,Z446⟩,⟨(R u57 Z1250 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6835 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3489,(R Z7491 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z599,Z5030,Z599,Z599⟩,⟨(R (R Z1602 u96 96) u127 127),Z5538,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2620,Z6944,Z2620,Z2620⟩,⟨Z3722,(R Z7696 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R Z4139 u32 32) u84 84) u96 96),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u85 (R u65 Z854 65) 85),(R (R Z5181 u84 84) u124 124),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1879,Z5726,Z1879,Z1879⟩,⟨(R u120 Z2857 120),Z7173,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4582 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u85 Z1067 85),Z5299,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u120 Z2068 120),Z6743,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3323,(R (R Z7358 u28 28) u44 44),Z3323,Z3323⟩⟩,⟨⟨Z493,(R Z4935 u124 124),Z493,Z493⟩,⟨(R Z1365 u28 28),Z5425,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6864,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3563,Z7532,Z3563,Z3563⟩⟩,⟨⟨(R Z647 u69 69),(R Z5068 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u98 Z1739 98),(R Z5575 u124 124),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2647,(R (R Z6997 u28 28) u44 44),Z2647,Z2647⟩,⟨Z3789,(R (R Z7737 u28 28) u44 44),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4277 u90 90) u107 107),Z141,Z141⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z5212,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R Z1920 u69 69),Z5775,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2936 57),(R Z7211 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5334 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z6776,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,(R Z7413 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z541 u107 107),Z4971,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1388,Z5460,Z1388,Z1388⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),Z6884,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3611,(R Z7588 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5096 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1767,(R (R Z5603 u32 32) u96 96),Z1767,Z1767⟩,⟨Z2666,Z7036,Z2666,Z2666⟩,⟨Z3854,(R Z7761 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4429 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z941,(R (R Z5237 u32 32) u96 96),Z941,Z941⟩,⟨(R (R Z1974 u110 110) u118 118),Z5828,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4832 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1174 71),(R Z5358 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,Z6799,Z2209,Z2209⟩,⟨Z3425,Z7454,Z3425,Z3425⟩⟩,⟨⟨Z583,(R Z5000 u124 124),Z583,Z583⟩,⟨(R u85 Z1484 85),(R (R Z5510 u32 32) u96 96),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2560,Z6910,Z2560,Z2560⟩,⟨Z3672,Z7622,Z3672,Z3672⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5119 u32 32) u84 84) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1815 u107 107),(R (R Z5628 u32 32) u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2719,Z7090,Z2719,Z2719⟩,⟨Z3879,Z7818,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4014 u107 107),(R Z7844 u44 44),(R u1 Z13 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5153 u84 84),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u98 Z1855 98),(R Z5696 u124 124),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z2795 u56 56),Z7153,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4478 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z989,(R Z5268 u107 107),Z989,Z989⟩,⟨(R u71 Z2022 71),Z6726,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3188 62),(R Z7297 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z457,(R Z4913 u84 84),Z457,Z457⟩,⟨(R u121 Z1279 121),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2321 u61 61),(R Z6841 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3503,Z7499,Z3503,Z3503⟩⟩,⟨⟨Z625,(R Z5045 u124 124),Z625,Z625⟩,⟨Z1659,Z5545,Z1659,Z1659⟩,⟨Z2629,(R Z6955 u44 44),Z2629,Z2629⟩,⟨Z3738,(R Z7714 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4154 u84 84) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z866,(R Z5193 u90 90),Z866,Z866⟩,⟨Z1897,(R Z5741 u124 124),Z1897,Z1897⟩,⟨(R u128 (R u120 Z2909 120) 128),(R Z7184 u44 44),(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4626,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z5308 u124 124),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R Z2078 u112 112),Z6747,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3337,Z7377,Z3337,Z3337⟩⟩,⟨⟨Z503,(R Z4946 u90 90),Z503,Z503⟩,⟨Z1373,(R (R Z5433 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6869,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3569,Z7550,Z3569,Z3569⟩⟩,⟨⟨Z653,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z653,Z653⟩,⟨(R u98 Z1744 98),(R (R Z5587 u32 32) u96 96),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2652,Z7016,Z2652,Z2652⟩,⟨Z3806,(R Z7748 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z161,(R Z4290 u90 90),Z161,Z161⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R Z5220 u124 124),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z1924,(R Z5790 u107 107),Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z7223 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4773,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u107 107),(R Z6783 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3384,Z7421,Z3384,Z3384⟩⟩,⟨⟨Z546,(R (R Z4979 u32 32) u96 96),Z546,Z546⟩,⟨Z1392,Z5468,Z1392,Z1392⟩,⟨(R u57 Z2518 57),Z6888,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R (R Z7593 u28 28) u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z707 7),(R Z5104 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R (R Z5609 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2674,Z7048,Z2674,Z2674⟩,⟨Z3861,(R Z7766 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z265,(R (R (R Z4435 u32 32) u96 96) u107 107),Z265,Z265⟩,⟨Z958,(R (R Z5242 u32 32) u96 96),Z958,Z958⟩,⟨(R u7 Z1986 7),(R Z5855 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7273,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z402 1),Z4841,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1205 u56 56),(R (R Z5364 u90 90) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2214 u44 44),Z6807,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3441,(R Z7470 u44 44),Z3441,Z3441⟩⟩,⟨⟨Z587,(R Z5010 u124 124),Z587,Z587⟩,⟨Z1553,(R (R Z5515 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2581 u34 34),(R Z6922 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3690,Z7626,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1824,Z1824⟩,⟨(R Z2740 u61 61),Z7102,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3883,Z7822,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4062,(R Z7850 u44 44),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R (R Z5160 u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1859 98),(R Z5708 u107 107),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u63 Z2839 63),Z7158,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4497,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u85 Z1050 85),(R Z5275 u124 124),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u48 Z2035 48),Z6731,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7304,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z470,Z4922,Z470,Z470⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5395 u90 90) u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2339,(R Z6845 u28 28),Z2339,Z2339⟩,⟨Z3512,(R Z7518 u44 44),Z3512,Z3512⟩⟩,⟨⟨Z631,(R Z5058 u84 84),Z631,Z631⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5553 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2635,Z6966,Z2635,Z2635⟩,⟨Z3759,(R Z7723 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4203 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,(R Z5198 u90 90),Z876,Z876⟩,⟨Z1902,(R Z5753 u107 107),Z1902,Z1902⟩,⟨(R u128 (R u120 Z2913 120) 128),Z7195,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4733 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1089,(R (R Z5318 u90 90) u107 107),Z1089,Z1089⟩,⟨(R u57 Z2091 57),Z6757,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3352,(R Z7392 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z517,(R (R Z4953 u32 32) u96 96),Z517,Z517⟩,⟨Z1377,(R (R Z5438 u32 32) u96 96),Z1377,Z1377⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6874 u44 44),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3579,(R Z7562 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5083 u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 Z1752 98),(R (R Z5592 u32 32) u96 96),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2658,Z7020,Z2658,Z2658⟩,⟨Z3823,(R Z7752 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4319 u32 32) u96 96),Z165,Z165⟩,⟨Z922,Z5225,Z922,Z922⟩,⟨(R (R Z1945 u34 34) u46 46),(R Z5802 u107 107),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u121 Z2955 121),Z7243,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4794 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R (R (R Z2162 u34 34) u44 44) u46 46),Z6788,(R (R (R Z2162 u34 34) u44 44) u46 46),(R (R (R Z2162 u34 34) u44 44) u46 46)⟩,⟨Z3390,Z7442,Z3390,Z3390⟩⟩,⟨⟨Z557,(R (R Z4983 u32 32) u96 96),Z557,Z557⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5477 u107 107),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u121 Z2538 121),Z6894,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,Z7598,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z716 7),(R Z5109 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1789,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1789,Z1789⟩,⟨Z2681,(R Z7064 u44 44),Z2681,Z2681⟩,⟨Z3866,Z7777,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4446 u32 32) u96 96),Z270,Z270⟩,⟨(R Z967 u84 84),Z5248,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),Z6149,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7278,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4863,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1224 120),(R Z5369 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),Z6813,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3449,(R Z7475 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z591,Z5016,Z591,Z591⟩,⟨(R u63 Z1569 63),Z5521,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2586 u34 34),Z6932,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3708,Z7630,Z3708,Z3708⟩⟩,⟨⟨Z758,(R Z5133 u84 84),Z758,Z758⟩,⟨(R (R Z1839 u34 34) u44 44),Z5658,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R (R Z2745 u21 21) u61 61),Z7121,(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩,⟨(R Z3903 u84 84),Z7826,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4114 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R Z5168 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1864,Z5713,Z1864,Z1864⟩,⟨(R Z2848 u56 56),Z7166,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4554 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u85 Z1056 85),Z5286,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R Z2053 u56 56),Z6737,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3318,Z7325,Z3318,Z3318⟩⟩,⟨⟨(R Z488 u66 66),(R Z4928 u107 107),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1341,(R (R Z5410 u90 90) u124 124),Z1341,Z1341⟩,⟨(R (R Z2346 u110 110) u125 125),Z6851,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3546,(R Z7526 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z638,(R Z5062 u84 84),Z638,Z638⟩,⟨(R u65 Z1700 65),Z5562,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,Z6990,Z2643,Z2643⟩,⟨Z3776,(R Z7729 u44 44),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,(R Z5203 u90 90),Z882,Z882⟩,⟨Z1909,(R (R Z5759 u107 107) u124 124),Z1909,Z1909⟩,⟨(R u120 Z2923 120),Z7200,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4745,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u85 Z1103 85),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u57 Z2099 57),Z6762,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3359,Z7402,Z3359,Z3359⟩⟩,⟨⟨Z522,(R Z4964 u124 124),Z522,Z522⟩,⟨Z1384,Z5444,Z1384,Z1384⟩,⟨(R u48 Z2463 48),(R Z6879 u44 44),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3595,Z7581,Z3595,Z3595⟩⟩,⟨⟨Z683,(R Z5090 u84 84),Z683,Z683⟩,⟨(R u98 (R Z1762 u66 66) 98),(R (R Z5598 u32 32) u96 96),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2662,Z7029,Z2662,Z2662⟩,⟨Z3833,(R Z7756 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4422 u32 32) u96 96),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z932,Z5231,Z932,Z932⟩,⟨(R u98 Z1951 98),(R (R Z5812 u107 107) u124 124),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2962 121),(R Z7250 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z386,(R (R Z4826 u32 32) u96 96),Z386,Z386⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5352 u90 90),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6792,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3417,(R (R Z7449 u28 28) u44 44),Z3417,Z3417⟩⟩,⟨⟨Z579,(R (R (R Z4989 u32 32) u96 96) u124 124),Z579,Z579⟩,⟨Z1447,Z5494,Z1447,Z1447⟩,⟨(R u121 Z2547 121),Z6898,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,Z7615,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5115 u32 32) u84 84) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1797,(R (R (R Z5621 u32 32) u96 96) u107 107),Z1797,Z1797⟩,⟨Z2695,(R Z7078 u44 44),Z2695,Z2695⟩,⟨Z3875,(R Z7787 u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4453 u32 32) u96 96),Z289,Z289⟩,⟨Z973,Z5254,Z973,Z973⟩,⟨(R u71 Z2007 71),Z6714,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z7284,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4892 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5376 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z6817,Z2295,Z2295⟩,⟨Z3470,(R Z7483 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z595,(R Z5023 u107 107),Z595,Z595⟩,⟨Z1590,(R Z5530 u124 124),Z1590,Z1590⟩,⟨(R (R Z2608 u118 118) u122 122),Z6939,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3715,(R Z7692 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5139 u84 84) u107 107),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u98 Z1846 98),Z5667,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u85 Z2764 85),(R Z7130 u28 28),(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨(R Z3967 u124 124),Z7830,(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3998 u32 32) u96 96),(R Z7838 u44 44),(R u1 Z6 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5148 u84 84) u107 107),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1852,(R Z5685 u124 124),Z1852,Z1852⟩,⟨(R u62 Z2789 62),(R Z7136 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z4463 u32 32) u96 96) u124 124),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z982,Z5262,Z982,Z982⟩,⟨(R u71 Z2018 71),(R Z6721 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7290,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z452,(R Z4909 u84 84),Z452,Z452⟩,⟨(R u121 Z1274 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6836,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3495,Z7494,Z3495,Z3495⟩⟩,⟨⟨Z609,Z5032,Z609,Z609⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5540 u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2623,Z6946,Z2623,Z2623⟩,⟨Z3733,Z7698,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4142 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z856 65) 85),(R Z5183 u84 84),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1893,Z5728,Z1893,Z1893⟩,⟨(R u120 Z2858 120),(R Z7178 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4590 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5301 u124 124),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z2069,(R Z6744 u44 44),Z2069,Z2069⟩,⟨Z3325,(R Z7359 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z496,(R (R (R Z4939 u32 32) u90 90) u96 96),Z496,Z496⟩,⟨Z1369,Z5427,Z1369,Z1369⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6865 u44 44),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3564,Z7547,Z3564,Z3564⟩⟩,⟨⟨(R Z649 u69 69),(R Z5069 u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u98 Z1740 98),Z5577,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2648,(R Z6998 u28 28),Z2648,Z2648⟩,⟨Z3801,(R Z7738 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4278 u90 90) u107 107),Z155,Z155⟩,⟨(R (R Z913 u66 66) u84 84),Z5214,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R Z1921 u69 69),(R Z5777 u124 124),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2939 57),(R Z7217 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4766 u84 84) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R Z5335 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6779,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,Z7416,Z3378,Z3378⟩⟩,⟨⟨(R Z543 u107 107),Z4973,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1389,(R Z5462 u124 124),Z1389,Z1389⟩,⟨Z2507,Z6885,Z2507,Z2507⟩,⟨Z3613,(R Z7590 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5097 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1768,(R (R Z5604 u32 32) u96 96),Z1768,Z1768⟩,⟨Z2668,Z7040,Z2668,Z2668⟩,⟨Z3858,(R (R Z7763 u28 28) u44 44),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4430 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,(R (R (R Z5238 u32 32) u96 96) u107 107),Z942,Z942⟩,⟨Z1977,(R Z5830 u124 124),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7255 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4833 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1175 71),(R Z5359 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u44 44),Z6801,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3427,(R Z7457 u44 44),Z3427,Z3427⟩⟩,⟨⟨Z584,Z5006,Z584,Z584⟩,⟨(R u85 Z1487 85),(R (R Z5511 u32 32) u96 96),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2564,Z6912,Z2564,Z2564⟩,⟨Z3675,(R Z7623 u44 44),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1816 u107 107),(R (R (R Z5630 u32 32) u96 96) u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2720,Z7096,Z2720,Z2720⟩,⟨Z3880,(R Z7819 u44 44),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4018,(R Z7845 u44 44),(R u1 Z14 1)⟩,⟨Z811,(R (R Z5155 u84 84) u124 124),Z811,Z811⟩,⟨(R u98 Z1856 98),Z5698,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2825,(R Z7154 u44 44),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),Z4482,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z992 u28 28),Z5271,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2023 71),(R Z6727 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7298,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z459,(R Z4916 u84 84),Z459,Z459⟩,⟨(R u121 Z1280 121),(R Z5391 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,(R Z6842 u28 28),Z2332,Z2332⟩,⟨Z3505,(R Z7512 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z626,Z5047,Z626,Z626⟩,⟨(R u1 Z1672 1),Z5546,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6960,Z2632,Z2632⟩,⟨Z3739,Z7715,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4166 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z868,(R (R (R Z5195 u32 32) u90 90) u96 96),Z868,Z868⟩,⟨Z1898,Z5743,Z1898,Z1898⟩,⟨(R u120 Z2910 120),Z7185,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4642 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5313 u90 90),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨Z3339,Z7378,Z3339,Z3339⟩⟩,⟨⟨Z512,(R Z4947 u90 90),Z512,Z512⟩,⟨Z1374,(R (R (R Z5434 u32 32) u96 96) u107 107),Z1374,Z1374⟩,⟨(R u63 Z2413 63),(R Z6870 u44 44),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3570,(R Z7557 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z654,(R (R Z5076 u84 84) u90 90),Z654,Z654⟩,⟨(R u98 Z1746 98),(R (R Z5588 u32 32) u96 96),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2655,Z7017,Z2655,Z2655⟩,⟨Z3817,(R Z7749 u28 28),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z162,(R Z4298 u90 90),Z162,Z162⟩,⟨Z917,(R (R Z5222 u32 32) u96 96),Z917,Z917⟩,⟨Z1927,(R Z5791 u107 107),Z1927,Z1927⟩,⟨(R u57 Z2946 57),Z7224,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4778,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z6784,Z2136,Z2136⟩,⟨Z3385,(R Z7434 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z547,(R (R Z4980 u32 32) u96 96),Z547,Z547⟩,⟨Z1393,Z5469,Z1393,Z1393⟩,⟨(R u57 Z2521 57),Z6890,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,(R Z7594 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z710 7),(R Z5105 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1779,(R (R Z5611 u32 32) u96 96),Z1779,Z1779⟩,⟨Z2675,(R Z7049 u44 44),Z2675,Z2675⟩,⟨Z3862,(R Z7767 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4438 u32 32) u96 96),Z267,Z267⟩,⟨Z961,(R (R Z5243 u32 32) u96 96),Z961,Z961⟩,⟨(R u7 Z1987 7),(R Z5858 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R Z7274 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4853,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5365 u90 90),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2283,(R Z6808 u28 28),Z2283,Z2283⟩,⟨Z3443,Z7471,Z3443,Z3443⟩⟩,⟨⟨Z588,(R Z5012 u107 107),Z588,Z588⟩,⟨Z1564,(R (R Z5516 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2582,Z6925,Z2582,Z2582⟩,⟨Z3691,(R Z7627 u44 44),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z748 71),(R Z5127 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R (R (R Z5645 u32 32) u96 96) u124 124),Z1825,Z1825⟩,⟨(R (R Z2741 u21 21) u61 61),Z7104,(R (R Z2741 u21 21) u61 61),(R (R Z2741 u21 21) u61 61)⟩,⟨Z3885,(R Z7823 u44 44),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4071 u32 32) u96 96),(R Z7851 u44 44),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z5161 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1860 98),Z5709,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u63 Z2840 63),Z7161,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4498,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u85 Z1051 85),(R Z5279 u107 107),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u48 Z2041 48),Z6732,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7305,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4924 u32 32) u96 96),Z473,Z473⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5403 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6846 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3528,Z7520,Z3528,Z3528⟩⟩,⟨⟨Z632,(R Z5059 u84 84),Z632,Z632⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5557 u107 107) u124 124),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2637,Z6969,Z2637,Z2637⟩,⟨Z3760,Z7725,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4213,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z877,(R (R Z5199 u90 90) u107 107),Z877,Z877⟩,⟨Z1903,(R Z5755 u107 107),Z1903,Z1903⟩,⟨(R u120 Z2914 120),Z7197,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4738 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1092,(R Z5321 u90 90),Z1092,Z1092⟩,⟨(R u57 Z2093 57),Z6759,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3353,Z7398,Z3353,Z3353⟩⟩,⟨⟨Z518,(R Z4957 u107 107),Z518,Z518⟩,⟨Z1378,(R (R Z5439 u32 32) u96 96),Z1378,Z1378⟩,⟨(R (R Z2451 u112 112) u127 127),Z6875,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3589,(R Z7563 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5086 u84 84) u90 90) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1755 98),(R (R Z5593 u32 32) u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2659,Z7021,Z2659,Z2659⟩,⟨Z3824,(R Z7753 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z166,Z4322,Z166,Z166⟩,⟨Z924,(R Z5226 u107 107),Z924,Z924⟩,⟨(R (R Z1946 u34 34) u46 46),(R Z5803 u107 107),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R u121 Z2956 121),(R Z7244 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4797 u90 90) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u98 Z2164 98),(R Z6789 u44 44),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3412,(R Z7444 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z573,(R (R Z4985 u32 32) u96 96),Z573,Z573⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z5479 u107 107) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R u121 Z2541 121),Z6895,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7612,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z719 7),(R Z5110 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,(R (R (R Z5617 u32 32) u96 96) u107 107),Z1790,Z1790⟩,⟨Z2682,(R Z7072 u28 28),Z2682,Z2682⟩,⟨Z3868,(R Z7778 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z271,(R (R Z4447 u32 32) u96 96),Z271,Z271⟩,⟨(R Z968 u84 84),(R Z5249 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),(R Z6409 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7279 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4864,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5371 u90 90) u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z6814 u44 44),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3454,Z7477,Z3454,Z3454⟩⟩,⟨⟨Z592,Z5017,Z592,Z592⟩,⟨(R u63 Z1571 63),Z5522,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u98 Z2589 98),Z6933,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3710,Z7631,Z3710,Z3710⟩⟩,⟨⟨(R u48 Z762 48),(R Z5134 u84 84),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R (R Z1842 u34 34) u44 44),Z5659,(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨Z2757,Z7123,Z2757,Z2757⟩,⟨(R (R Z3923 u32 32) u96 96),(R Z7827 u44 44),(R (R Z3923 u32 32) u96 96),(R (R Z3923 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4126 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z849 65) 85),(R (R Z5170 u84 84) u124 124),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1869,(R Z5715 u124 124),Z1869,Z1869⟩,⟨(R u120 Z2852 120),(R Z7167 u44 44),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4566,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u85 Z1058 85),Z5288,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z2057,(R Z6738 u28 28),Z2057,Z2057⟩,⟨Z3319,Z7346,Z3319,Z3319⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z4931,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1355,(R (R Z5413 u90 90) u124 124),Z1355,Z1355⟩,⟨(R Z2347 u125 125),(R Z6852 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3547,(R (R Z7527 u28 28) u44 44),Z3547,Z3547⟩⟩,⟨⟨Z641,(R Z5063 u84 84),Z641,Z641⟩,⟨(R u65 Z1701 65),(R Z5564 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2644,(R Z6992 u28 28),Z2644,Z2644⟩,⟨Z3778,(R Z7734 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4266 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,(R Z5204 u90 90),Z884,Z884⟩,⟨Z1911,Z5762,Z1911,Z1911⟩,⟨(R u128 (R u120 Z2924 120) 128),(R Z7205 u28 28),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4746,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u85 Z1105 85),(R Z5328 u90 90),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u57 Z2100 57),Z6764,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3372,Z7404,Z3372,Z3372⟩⟩,⟨⟨Z525,(R (R Z4966 u32 32) u96 96),Z525,Z525⟩,⟨Z1385,(R Z5445 u107 107),Z1385,Z1385⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z6880 u44 44),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3596,Z7583,Z3596,Z3596⟩⟩,⟨⟨Z689,(R Z5091 u84 84),Z689,Z689⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R (R Z5599 u32 32) u96 96) u107 107),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2663,(R Z7031 u44 44),Z2663,Z2663⟩,⟨Z3835,(R Z7757 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4425 u32 32) u96 96),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z935,(R Z5233 u124 124),Z935,Z935⟩,⟨Z1954,Z5823,Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R Z7251 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R (R Z4827 u32 32) u96 96),Z387,Z387⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5353 u90 90),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2200,Z6793,Z2200,Z2200⟩,⟨Z3418,(R Z7450 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z580,Z4994,Z580,Z580⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z5495,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z6899,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z7616,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1803,(R (R (R (R Z5623 u32 32) u96 96) u107 107) u124 124),Z1803,Z1803⟩,⟨(R u120 Z2698 120),Z7079,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3876,Z7789,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4454 u32 32) u96 96),Z293,Z293⟩,⟨Z974,(R Z5256 u124 124),Z974,Z974⟩,⟨(R u71 Z2010 71),Z6715,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),Z7285,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4904 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R Z5377 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2306,(R Z6829 u28 28),Z2306,Z2306⟩,⟨Z3471,(R Z7484 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z596,(R Z5024 u107 107),Z596,Z596⟩,⟨Z1591,Z5532,Z1591,Z1591⟩,⟨Z2613,Z6940,Z2613,Z2613⟩,⟨Z3716,(R (R Z7693 u28 28) u44 44),Z3716,Z3716⟩⟩,⟨⟨Z785,(R Z5142 u84 84),Z785,Z785⟩,⟨(R u98 Z1847 98),Z5668,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7132 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3974,Z7831,Z3974,Z3974⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4002,Z7842,(R u1 Z7 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5149 u84 84),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1853,Z5693,Z1853,Z1853⟩,⟨(R u62 Z2790 62),Z7140,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4470,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z983,Z5264,Z983,Z983⟩,⟨(R u71 Z2019 71),Z6724,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7292,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z453,(R Z4911 u84 84),Z453,Z453⟩,⟨(R u121 Z1276 121),(R (R Z5385 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6837,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3498,Z7496,Z3498,Z3498⟩⟩,⟨⟨Z620,Z5042,Z620,Z620⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5542 u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2625,Z6948,Z2625,Z2625⟩,⟨Z3735,Z7712,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4149 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R (R Z5185 u84 84) u124 124),Z864,Z864⟩,⟨Z1894,Z5738,Z1894,Z1894⟩,⟨Z2863,Z7179,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z329 71),(R Z4606 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5303,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u120 Z2072 120),Z6745,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3326,(R Z7360 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z499,(R Z4942 u90 90),Z499,Z499⟩,⟨Z1370,(R (R Z5431 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u48 Z2408 48),Z6866,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3566,(R Z7548 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5071 u84 84) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u98 Z1741 98),(R Z5579 u124 124),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2649,(R Z6999 u28 28),Z2649,Z2649⟩,⟨Z3803,(R Z7739 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z156,(R Z4282 u90 90),Z156,Z156⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z5216,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R Z1922 u69 69),(R Z5781 u124 124),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2940 57),Z7220,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4770,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5336 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,Z7418,Z3380,Z3380⟩⟩,⟨⟨(R Z544 u107 107),Z4974,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1390,(R Z5464 u107 107),Z1390,Z1390⟩,⟨(R u57 Z2509 57),Z6886,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z7591 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5102 u32 32) u84 84) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1770,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1770,Z1770⟩,⟨Z2669,(R Z7043 u28 28),Z2669,Z2669⟩,⟨Z3859,(R (R Z7764 u28 28) u44 44),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4431 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R (R Z5239 u32 32) u96 96),Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z5833 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7261 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4834 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R (R Z5361 u90 90) u124 124),Z1182,Z1182⟩,⟨(R Z2212 u44 44),(R Z6802 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3428,Z7459,Z3428,Z3428⟩⟩,⟨⟨Z585,Z5007,Z585,Z585⟩,⟨(R u85 Z1490 85),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2567,(R Z6913 u44 44),Z2567,Z2567⟩,⟨Z3677,Z7624,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),(R (R Z5638 u32 32) u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2722,(R Z7097 u28 28),Z2722,Z2722⟩,⟨Z3881,Z7820,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4042 u124 124),Z7846,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R Z5157 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1857 98),(R Z5700 u124 124),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u63 Z2836 63),Z7155,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4490,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z995 u28 28),Z5272,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2024,Z6728,Z2024,Z2024⟩,⟨(R u63 Z3231 63),Z7300,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z462,(R (R Z4919 u84 84) u124 124),Z462,Z462⟩,⟨(R Z1282 u90 90),(R Z5392 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2334,(R Z6843 u28 28),Z2334,Z2334⟩,⟨Z3506,Z7515,Z3506,Z3506⟩⟩,⟨⟨Z628,(R Z5052 u124 124),Z628,Z628⟩,⟨(R Z1680 u34 34),Z5547,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2633,(R Z6961 u28 28),Z2633,Z2633⟩,⟨Z3756,Z7716,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4170 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,(R Z5196 u90 90),Z873,Z873⟩,⟨Z1899,(R Z5745 u124 124),Z1899,Z1899⟩,⟨(R u120 Z2911 120),(R Z7192 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4674,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1076,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6751,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3341,Z7380,Z3341,Z3341⟩⟩,⟨⟨Z514,(R Z4948 u90 90),Z514,Z514⟩,⟨Z1375,(R (R Z5435 u32 32) u96 96),Z1375,Z1375⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6871,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3572,Z7559,Z3572,Z3572⟩⟩,⟨⟨Z657,(R (R Z5078 u84 84) u90 90),Z657,Z657⟩,⟨(R u98 Z1749 98),(R (R (R Z5589 u32 32) u96 96) u107 107),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2656,(R Z7018 u44 44),Z2656,Z2656⟩,⟨Z3818,(R (R Z7750 u28 28) u44 44),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4306 u90 90) u124 124),Z163,Z163⟩,⟨Z919,Z5223,Z919,Z919⟩,⟨Z1928,(R Z5792 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2947 57),Z7225,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4786 u32 32) u90 90) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5343 u32 32) u90 90) u96 96) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),Z6786,(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,⟨Z3386,Z7437,Z3386,Z3386⟩⟩,⟨⟨Z548,(R (R Z4981 u32 32) u96 96),Z548,Z548⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5471 u124 124),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2524 57),(R Z6891 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3645,(R Z7595 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5106 u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R (R Z5612 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2676,Z7051,Z2676,Z2676⟩,⟨Z3863,(R Z7768 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4439 u32 32) u96 96),Z268,Z268⟩,⟨(R Z964 u84 84),(R (R (R Z5245 u32 32) u96 96) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5864 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z7275,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4857 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5367 u90 90),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z6811,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3445,Z7472,Z3445,Z3445⟩⟩,⟨⟨Z589,Z5013,Z589,Z589⟩,⟨(R u63 Z1566 63),(R (R Z5517 u32 32) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2584 u34 34),Z6927,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3696,(R Z7628 u44 44),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z749 71),(R Z5128 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1828,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1828,Z1828⟩,⟨(R (R Z2743 u21 21) u61 61),Z7105,(R (R Z2743 u21 21) u61 61),(R (R Z2743 u21 21) u61 61)⟩,⟨Z3886,Z7824,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,Z7852,(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z843 65) 85),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1862,Z5711,Z1862,Z1862⟩,⟨(R u63 Z2842 63),(R Z7163 u44 44),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4506 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u85 Z1053 85),(R Z5281 u107 107),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u48 Z2045 48),Z6733,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7313,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z479,Z4925,Z479,Z479⟩,⟨(R Z1312 u28 28),(R Z5404 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6847 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3531,(R Z7522 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z635,(R (R (R Z5060 u32 32) u84 84) u96 96),Z635,Z635⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5560,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2640,Z6985,Z2640,Z2640⟩,⟨Z3762,(R Z7727 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4230,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z878,(R Z5200 u90 90),Z878,Z878⟩,⟨Z1905,(R Z5756 u107 107),Z1905,Z1905⟩,⟨(R u128 (R u120 Z2921 120) 128),(R Z7198 u44 44),(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4740,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1098 u21 21) u30 30),(R Z5322 u90 90),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R u57 Z2095 57),(R Z6760 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,Z7400,Z3355,Z3355⟩⟩,⟨⟨Z519,Z4960,Z519,Z519⟩,⟨Z1379,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1379,Z1379⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6876,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3591,Z7564,Z3591,Z3591⟩⟩,⟨⟨Z679,(R Z5088 u84 84),Z679,Z679⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R Z5594 u32 32) u96 96),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2660,(R Z7023 u44 44),Z2660,Z2660⟩,⟨Z3825,(R Z7754 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4369 u32 32) u96 96),Z185,Z185⟩,⟨Z926,Z5229,Z926,Z926⟩,⟨(R (R Z1949 u34 34) u46 46),(R (R Z5805 u107 107) u124 124),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u121 Z2957 121),Z7246,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4800 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u98 Z2171 98),Z6790,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3413,(R Z7446 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z576,(R (R Z4986 u32 32) u96 96),Z576,Z576⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z5482,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u121 Z2542 121),Z6896,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,Z7613,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z720 7),(R Z5111 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R (R (R Z5619 u32 32) u96 96) u107 107),Z1791,Z1791⟩,⟨Z2686,Z7075,Z2686,Z2686⟩,⟨Z3873,Z7780,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4450 u32 32) u96 96),Z287,Z287⟩,⟨Z969,Z5250,Z969,Z969⟩,⟨(R u7 Z1996 7),(R Z6689 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7281,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4866 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z5373 u90 90) u107 107),Z1235,Z1235⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6815,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3458,(R Z7479 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z593,(R Z5019 u124 124),Z593,Z593⟩,⟨(R u63 Z1572 63),(R Z5523 u107 107),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u98 Z2596 98),Z6935,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3712,(R Z7688 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u48 Z771 48),(R (R Z5136 u84 84) u124 124),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R (R Z1844 u34 34) u44 44),(R Z5661 u124 124),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u85 Z2758 85),Z7126,(R u85 Z2758 85),(R u85 Z2758 85)⟩,⟨Z3931,(R Z7828 u44 44),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4131 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z5178 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5719 u107 107),Z1871,Z1871⟩,⟨(R u120 Z2854 120),Z7170,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4570,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u85 Z1060 85),(R Z5290 u124 124),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u120 Z2059 120),Z6741,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3321,(R Z7353 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z4932,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1358,(R (R Z5418 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2401,Z6853,Z2401,Z2401⟩,⟨Z3550,(R Z7528 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z644,(R (R Z5064 u84 84) u107 107),Z644,Z644⟩,⟨(R u65 Z1703 65),Z5572,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R Z6994 u28 28),Z2645,Z2645⟩,⟨Z3780,(R Z7735 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4270 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z887,(R (R Z5206 u90 90) u124 124),Z887,Z887⟩,⟨Z1914,Z5764,Z1914,Z1914⟩,⟨(R u120 (R Z2927 u118 118) 120),Z7208,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4747,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u85 Z1108 85),(R Z5329 u90 90),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u57 Z2102 57),(R Z6769 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3373,Z7406,Z3373,Z3373⟩⟩,⟨⟨Z531,Z4967,Z531,Z531⟩,⟨Z1386,Z5449,Z1386,Z1386⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z6881,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3609,(R Z7584 u44 44),Z3609,Z3609⟩⟩,⟨⟨(R Z700 u110 110),(R Z5092 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R (R Z5600 u32 32) u96 96),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2664,(R Z7032 u44 44),Z2664,Z2664⟩,⟨Z3837,(R (R Z7759 u28 28) u44 44),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z4426 u32 32) u96 96),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z938,(R (R Z5235 u32 32) u96 96),Z938,Z938⟩,⟨(R u98 Z1957 98),Z5824,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7252 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4828 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5354 u90 90) u107 107),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2204,Z6795,Z2204,Z2204⟩,⟨Z3422,(R Z7451 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z581,Z4997,Z581,Z581⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5504 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),Z6900,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3668,Z7618,Z3668,Z3668⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1813 u107 107),(R (R Z5626 u32 32) u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2704 120),Z7080,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3877,(R Z7791 u44 44),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4455 u32 32) u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z976,Z5258,Z976,Z976⟩,⟨(R u71 Z2012 71),Z6716,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),(R Z7287 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,(R Z4906 u84 84),Z436,Z436⟩,⟨(R u57 Z1245 57),(R Z5378 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z6832,Z2310,Z2310⟩,⟨Z3472,Z7486,Z3472,Z3472⟩⟩,⟨⟨Z597,(R Z5025 u107 107),Z597,Z597⟩,⟨(R Z1600 u96 96),(R Z5533 u107 107),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2616,Z6941,Z2616,Z2616⟩,⟨Z3718,(R Z7694 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z795,(R Z5143 u84 84),Z795,Z795⟩,⟨(R u98 Z1848 98),(R Z5670 u124 124),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u62 Z2777 62),(R (R Z7133 u28 28) u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z3978 u84 84),Z7834,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39073 ok39073)
