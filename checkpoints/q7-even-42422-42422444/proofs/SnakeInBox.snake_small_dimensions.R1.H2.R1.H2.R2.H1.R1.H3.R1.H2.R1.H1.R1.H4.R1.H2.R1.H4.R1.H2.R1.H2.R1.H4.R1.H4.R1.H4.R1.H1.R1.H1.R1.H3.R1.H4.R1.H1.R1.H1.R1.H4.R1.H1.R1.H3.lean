import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36859 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864790088797028363) (lf 7969786166841337839658) (lf 90117)) (node (lf 11879637157) (lf 819749694074175532) (lf 11879637157) (lf 11879637157)) (node (lf 14027415693) (lf 136347898544186) (lf 14027415693) (lf 14027415693)) (node (lf 1153054011731607728) (lf 1103472078591655956) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 11610988677) (lf 963856092365504540) (lf 11610988677) (lf 11610988677)) (node (lf 62125695672337) (lf 900818886352912436) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415255) (lf 8486484168583169130568) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248952513) (lf 1130514567882424352) (lf 17248952513) (lf 17248952513))) (node (node (lf 14429659287) (lf 123155503644756) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 1008906378532044854) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451415) (lf 8855446079352376918102) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 1103492971191943216) (lf 3309867) (lf 3309867))) (node (node (lf 846764701413179532) (lf 9150404801462079504412) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1630279) (lf 1080963974583681078) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1103458883646619656) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539301) (lf 7674737322161552801800) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 126450682773515) (lf 1071971072872398928) (lf 1335443)) (node (lf 32438747504683) (lf 864785692092792876) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 1116998268757901376) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 1130525562193559572) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 963869286505037876) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 8265042163909842763828) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 9150620998433449492552) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 1130512369127571492) (lf 3260681) (lf 3260681))) (node (node (lf 88520954912905) (lf 1035947771264024666) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362526767) (lf 864791192469504054) (lf 4362526767) (lf 4362526767)) (node (lf 6510223393) (lf 8855446081551400173658) (lf 6510223393) (lf 6510223393)) (node (lf 3359035) (lf 134705074077790) (lf 3359035) (lf 3359035))) (node (node (lf 12953329817) (lf 8265006121918684200988) (lf 12953329817) (lf 12953329817)) (node (lf 126458200121538) (lf 1008916274136809530) (lf 126458200121538) (lf 126458200121538)) (node (lf 8121000009) (lf 1130500272620437512) (lf 8121000009) (lf 8121000009)) (node (lf 3391859) (lf 8191020978444014092300) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000343173) (lf 1008916274136809479) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 94566456393772) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079633) (lf 8855446067257749012544) (lf 16175079633) (lf 16175079633)) (node (lf 7986667575) (lf 1130514567211335702) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1080963976328511542) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 963869284760207412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930377) (lf 1026940568519524436) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195157) (lf 1103490771497566246) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 1117019161626607718) (lf 1269787) (lf 1269787)) (node (lf 1153027620096901280) (lf 100064014532662) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1153045214162190496) (lf 8855464099248444571744) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162439) (lf 1130517868967493702) (lf 3162439) (lf 3162439))) (node (node (lf 11476983971) (lf 981870486714220572) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 981902372551442490) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 1103463281961631756) (lf 15906676909) (lf 15906676909)) (node (lf 3539327) (lf 891813891221798932) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9740205138888510980100) (lf 1035953265466703883) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486564) (lf 1035922479409578028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544182333624451366932) (lf 1080969472141819968) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105595) (lf 1130517866014703642) (lf 2105595) (lf 2105595))) (node (node (lf 810733705035423890) (lf 105563317502016) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 106115288719541) (lf 1026919679543509044) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967331868874) (lf 1080990361923141716) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178785) (lf 1130511270018580522) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 8412526031313100505116) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 1008906379203444790) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 1080989262411546724) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342673) (lf 1130534362313244752) (lf 3342673) (lf 3342673))) (node (node (lf 15369412773) (lf 8855446047466539712540) (lf 15369412773) (lf 15369412773)) (node (lf 972891882211819716) (lf 1080987063388209210) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16108085478) (lf 1103489670241091596) (lf 16108085478) (lf 16108085478)) (node (lf 85765799510027) (lf 828755800930730020) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 155655) (lf 1026919677798285323) (lf 909828291610361904) (lf 155655)) (node (lf 11879637129) (lf 819749697295401004) (lf 11879637129) (lf 11879637129)) (node (lf 15906513093) (lf 8412616123096857378880) (lf 15906513093) (lf 15906513093)) (node (lf 1666396739890462770) (lf 1130496974890811412) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647185) (lf 1035913686403563548) (lf 647185) (lf 647185)) (node (lf 91882494649641645491191824) (lf 98963160514612) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804116066455) (lf 8412724213885960978504) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 1130534359092019232) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145171) (lf 131951596798036) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959775259) (lf 1080963973643714614) (lf 3959775259) (lf 3959775259)) (node (lf 12913288357932669026382) (lf 1026938369899003990) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3457325) (lf 1130522265537675312) (lf 3457325) (lf 3457325))) (node (node (lf 1269911) (lf 85767544586268) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 963875879145439290) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 1103464381204840456) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342697) (lf 5682263784414951669772) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1089541) (lf 136347495383047) (lf 7969885260326791331908) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 9150449846254446313516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 8855401031261475225664) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 1130491477466808342) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 1035926880543096884) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 9150485879449511854132) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 109959619362888) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 1130517866685792292) (lf 3195149) (lf 3195149))) (node (node (lf 119307280490633) (lf 1026943870544150624) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523309111) (lf 8265042165009354391606) (lf 8523309111) (lf 8523309111)) (node (lf 123710025179297) (lf 1026940570264436826) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244351) (lf 1103490773510832196) (lf 3244351) (lf 3244351))) (node (node (lf 123705863938201) (lf 9150449837458353291292) (lf 123705863938201) (lf 123705863938201)) (node (lf 4899528773) (lf 1080973869248479290) (lf 4899528773) (lf 4899528773)) (node (lf 1621361844068073544) (lf 1130511267736879112) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3408249) (lf 828755799320117260) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 126450682986507) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458380) (lf 8265123224305089069100) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839167571) (lf 1026926275271098432) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 1130534358420930582) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 109961363914810) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405335) (lf 9150566944242804670516) (lf 3691405335) (lf 3691405335)) (node (lf 1117015867454570696) (lf 119855223881812) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162391) (lf 1103496269055787046) (lf 3162391) (lf 3162391))) (node (node (lf 10404368996933625331722) (lf 10201579626) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 7181459523) (lf 8855473106447699329120) (lf 7181459523) (lf 7181459523)) (node (lf 3293511) (lf 1103512763877933126) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 1080949679992766492) (lf 1351717) (lf 1351717)) (node (lf 5436416009) (lf 1080981565829988410) (lf 5436416009) (lf 5436416009)) (node (lf 69826572574827) (lf 1130488178260787212) (lf 69826572574827) (lf 69826572574827)) (node (lf 105563317338123) (lf 828753600967917590) (lf 105563317338123) (lf 105563317338123)))) (node (node (node (lf 13490004101) (lf 126450951569419) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488437388) (lf 1116987273641803820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106488855) (lf 1008916274136907848) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105581) (lf 1103472079396962336) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 105563317846080) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 1035926878798266420) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 136347495776340) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326241) (lf 1130517867088445482) (lf 3326241) (lf 3326241))) (node (node (lf 88521223397517) (lf 9150395794262824747036) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953868501719538221060) (lf 8486529194683838267446) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099004218327990436) (lf 1080989263351119972) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178841) (lf 1130534362850115672) (lf 3178841) (lf 3178841))) (node (node (lf 8412526040113556504708) (lf 8855464061865049227292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972891882211819656) (lf 125351439925306) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1958118) (lf 1103492968776024076) (lf 1958118) (lf 1958118)) (node (lf 1026906483658555403) (lf 1071957877390688292) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 548875) (lf 1116991671687872523) (lf 8191327243009885143088) (lf 548875)) (node (lf 12416491657) (lf 900814488306401324) (lf 12416491657) (lf 12416491657)) (node (lf 114362766885004) (lf 900825487046672448) (lf 114362766885004) (lf 114362766885004)) (node (lf 2007251) (lf 138001058529300) (lf 2007251) (lf 2007251))) (node (node (lf 647215) (lf 85772108546076) (lf 647215) (lf 647215)) (node (lf 132504104607917) (lf 8265006135112823734324) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076770979996205891734) (lf 1008916276150272072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 1130496975964553252) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 1008923974476496982) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 864791189650931766) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 8855473100950141190230) (lf 15101321431) (lf 15101321431)) (node (lf 3244337) (lf 134703329247300) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 1035913683047759900) (lf 1318945) (lf 1318945)) (node (lf 118210990497987) (lf 1035933474257109050) (lf 118210990497987) (lf 118210990497987)) (node (lf 7584145509) (lf 1130491476527284232) (lf 7584145509) (lf 7584145509)) (node (lf 3457387) (lf 6272559594774731063308) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 105560230330375) (lf 8781587036667273412678) (lf 4630585349)) (node (lf 11544125602) (lf 8855337969871575646252) (lf 11544125602) (lf 11544125602)) (node (lf 12396716473473078771784) (lf 8486484164185122619456) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8523817079) (lf 1103478675795738646) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 98966248079412) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856932) (lf 1035926877187506228) (lf 169328347856932) (lf 169328347856932)) (node (lf 12691900407449987498056) (lf 981902372551442516) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326221) (lf 1130534359360454692) (lf 3326221) (lf 3326221))) (node (node (lf 119309428072601) (lf 123155503890528) (lf 119309428072601) (lf 119309428072601)) (node (lf 1432213955031777326) (lf 8855337975369133785142) (lf 1432213955031777326) (lf 1432213955031777326)) (node (lf 141302345441489) (lf 1080983764853407834) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440961) (lf 1103496271069052996) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 8043681221830785957916) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 119852807913530) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 1130514566271811592) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3187075) (lf 1071957875780075532) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 8456405003) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 8486511174787770613804) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 1035933474525855808) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 1130496975293464602) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190675) (lf 123155503644730) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107859607) (lf 1008905279691817012) (lf 101717107859607) (lf 101717107859607)) (node (lf 9150593986187843141784) (lf 1117015860944044116) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293463) (lf 1130525563401519142) (lf 3293463) (lf 3293463))) (node (node (lf 14698127515) (lf 6715389547731715719196) (lf 14698127515) (lf 14698127515)) (node (lf 13356277955) (lf 8412697182392592056374) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1117015860944126048) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 1103500669518282826) (lf 3244363) (lf 3244363))) (node (node (lf 12148056227) (lf 8855401011470265925660) (lf 12148056227) (lf 12148056227)) (node (lf 110514274869385) (lf 1026940568519524410) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856897071) (lf 1103473177566429196) (lf 62129856897071) (lf 62129856897071)) (node (lf 126454038577163) (lf 972878684917268506) (lf 126454038577163) (lf 126454038577163)))) (node (node (node (lf 221195) (lf 136347495776267) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 7379517383576880857140) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215052822) (lf 1117002666804412488) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1941693) (lf 1130496975696117792) (lf 1941693) (lf 1941693))) (node (node (lf 1252047979033059346) (lf 1026930676404617288) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 16711622839) (lf 9150666023434607001652) (lf 16711622839) (lf 16711622839)) (node (lf 794709) (lf 136347898544212) (lf 794709) (lf 794709)) (node (lf 3211559) (lf 1103512761998884906) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186381) (lf 7379517370382741323804) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490495683) (lf 1026920779055136822) (lf 13490495683) (lf 13490495683)) (node (lf 6913024039) (lf 126452293779558) (lf 6913024039) (lf 6913024039)) (node (lf 3211615) (lf 7674566185375712411656) (lf 3211615) (lf 3211615))) (node (node (lf 10847144912192639614982) (lf 9150620974244193681436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979607107) (lf 126450951569466) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 1130525561656688652) (lf 62129856716849) (lf 62129856716849)) (node (lf 1116978477548142599) (lf 891813892429758502) (lf 1116978477548142599) (lf 1116978477548142599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927976698888203) (lf 1071965575314260038) (lf 77978150488493595035746308)) (node (lf 101166211170440) (lf 94565114003500) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465227) (lf 1026926274868314176) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1130512368053829652) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 819754098428919860) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 9150449850652492824628) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 9150611991234194735176) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 138001058660388) (lf 3383707) (lf 3383707))) (node (node (lf 101715631349911) (lf 1117010365533585494) (lf 101715631349911) (lf 101715631349911)) (node (lf 864795044384964764) (lf 8486367065097252634678) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338081) (lf 1080981566769725526) (lf 6510338081) (lf 6510338081)) (node (lf 3391797) (lf 138002266783818) (lf 3391797) (lf 3391797))) (node (node (lf 1297089473536073744) (lf 85770363158556) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 117661167575234) (lf 105561572507706) (lf 117661167575234) (lf 117661167575234)) (node (lf 7584145481) (lf 1130494775062216712) (lf 7584145481) (lf 7584145481)) (node (lf 3342703) (lf 7305577262904345001996) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483200005) (lf 1116998268757737479) (lf 8781650096957661364312) (lf 2483200005)) (node (lf 1400994) (lf 1026915279752036396) (lf 1400994) (lf 1400994)) (node (lf 101553901350691461298454544) (lf 981890280339488832) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800679) (lf 1103489670912180246) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 100065759363126) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 98964502904884) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509721) (lf 1080981565829988436) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260687) (lf 134702523793446) (lf 3260687) (lf 3260687))) (node (node (lf 7969822190145161576596) (lf 1117018062114979940) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926222913568) (lf 1026920777310175286) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564909264) (lf 1080983765792981082) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195205) (lf 1103512763743715396) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 8855337961075482624028) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 7114227770) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177957) (lf 1130522262853320712) (lf 16175177957) (lf 16175177957)) (node (lf 3383707) (lf 828752501322055700) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 1117012562409111559) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 8486529189186280128556) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973385285) (lf 1080969471202246720) (lf 5973385285) (lf 5973385285)) (node (lf 9445854497302812229816) (lf 1103489671180615706) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99516071190661) (lf 131951596798010) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986675685277846) (lf 8486529193584326639668) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6376087579) (lf 1080989262411497556) (lf 6376087579) (lf 6376087579)) (node (lf 3244315) (lf 1130500274902138922) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 6715425576528734748700) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 9150566945342316298294) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1117015861346893920) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 1103500669920936016) (lf 3178833) (lf 3178833))) (node (node (lf 12148121765) (lf 9150566931048665137180) (lf 12148121765) (lf 12148121765)) (node (lf 119311039013061) (lf 119855223881786) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438324303) (lf 1103478675124649996) (lf 69826438324303) (lf 69826438324303)) (node (lf 136349643374603) (lf 7674737335355692335136) (lf 136349643374603) (lf 136349643374603)))) (node (node (node (lf 80999653353768227677749252) (lf 85772107989020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 819754095341912116) (lf 7449468967) (lf 7449468967)) (node (lf 135804653084887) (lf 8412679177889687191624) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249018097) (lf 138001058627616) (lf 17249018097) (lf 17249018097))) (node (node (lf 10268893331) (lf 1117002668952191048) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184565) (lf 900819985864540214) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 9150566962934502342742) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 1103489672657010736) (lf 3326247) (lf 3326247))) (node (node (lf 720662262378037388) (lf 8412535038512355262492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13490495621) (lf 1035927978309894198) (lf 13490495621) (lf 13490495621)) (node (lf 61029808136231) (lf 1117024657037197418) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 972878683709308936) (lf 3342687) (lf 3342687))) (node (node (lf 15503515811) (lf 9150666010240467468316) (lf 15503515811) (lf 15503515811)) (node (lf 14698504387) (lf 131948912394298) (lf 14698504387) (lf 14698504387)) (node (lf 1153054011731837136) (lf 1130485979774369812) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 94561892663303) (lf 999900283486847014) (lf 94561892663303) (lf 94561892663303)))))) (node (node (node (node (node (lf 155653) (lf 900818886352863243) (lf 972878685991010346) (lf 155653)) (node (lf 12416508069) (lf 7084369473998944649260) (lf 12416508069) (lf 12416508069)) (node (lf 15906463941) (lf 900825484228100160) (lf 15906463941) (lf 15906463941)) (node (lf 1153054011597390000) (lf 1130493676355878932) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 11611119757) (lf 981870490875019292) (lf 11611119757) (lf 11611119757)) (node (lf 11215908654132681342992) (lf 98961684119604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 118211661586583) (lf 8855419050058031251528) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248821441) (lf 1130517866417356832) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782161559) (lf 125354526933076) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711688377) (lf 1026920777309962294) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451407) (lf 9150593984532266614870) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375405) (lf 1130514568956166192) (lf 3375405) (lf 3375405))) (node (node (lf 1319067) (lf 819740902544556060) (lf 1319067) (lf 1319067)) (node (lf 56630687899719) (lf 1116992771602710582) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 1130480481410842632) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178857) (lf 7969885227341442498568) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1597587) (lf 7114014727) (lf 999917876880851032) (lf 1597587)) (node (lf 58827026571307) (lf 8043645201829859950636) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 105561572671552) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 1103512760522489876) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 981883685014552628) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 8486403092794760036404) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882121) (lf 1035937873914544200) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 1103492970386636836) (lf 3293449) (lf 3293449))) (node (node (lf 101715631349909) (lf 1080983767537811546) (lf 101715631349909) (lf 101715631349909)) (node (lf 8523358263) (lf 900819986669961270) (lf 8523358263) (lf 8523358263)) (node (lf 53332287299617) (lf 9150593986731289870426) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 138003608961118) (lf 3391803) (lf 3391803))) (node (node (lf 15100813465) (lf 8412580074508629049372) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 1026930672914726970) (lf 1646665) (lf 1646665)) (node (lf 8121098313) (lf 134702523547656) (lf 8121098313) (lf 8121098313)) (node (lf 3424627) (lf 8781316788803793485836) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074084997) (lf 1035937872303685643) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 8043744281021662281772) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353737) (lf 9150593972437638709312) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130791) (lf 1130517865746268182) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 1116992773347541046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 8265123228703135580212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622395033) (lf 1035947767908483156) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227925) (lf 1130512369261789222) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 126454038773862) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620096835744) (lf 8043744286519220420662) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1859683) (lf 9150612004428334268512) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 1103500669249847366) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 1008892084881096732) (lf 12013887651) (lf 12013887651)) (node (lf 4899512329) (lf 1008923970718318650) (lf 4899512329) (lf 4899512329)) (node (lf 1941677) (lf 1130484879725854732) (lf 1941677) (lf 1941677)) (node (lf 85772107743243) (lf 972878684514615316) (lf 85772107743243) (lf 85772107743243)))) (node (node (node (lf 1188989884648439812) (lf 1080989262411497479) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707655931444491223180) (lf 8855473077860397006892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761367) (lf 1116998269160849472) (lf 1761367) (lf 1761367)) (node (lf 2056429) (lf 1130522264061280282) (lf 2056429) (lf 2056429))) (node (node (lf 810731505810817156) (lf 981890282084319296) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639157) (lf 1035926877456089140) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967331868826) (lf 1117019159478976596) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211553) (lf 1103490771766001706) (lf 3211553) (lf 3211553))) (node (node (lf 2214830101) (lf 8486313007608072929308) (lf 2214830101) (lf 2214830101)) (node (lf 8338874188302428700867) (lf 8855446061760190873654) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 1117018059967381604) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391829) (lf 1103503968992739416) (lf 3391829) (lf 3391829))) (node (node (lf 15369281669) (lf 9150593952646429409308) (lf 15369281669) (lf 15369281669)) (node (lf 7969930299079227113608) (lf 1117015860944044090) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16108085478) (lf 1130511268005314572) (lf 16108085478) (lf 16108085478)) (node (lf 864776894657298443) (lf 7969759141945038684196) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 286727) (lf 1035926877187244043) (lf 936849889374634032) (lf 286727)) (node (lf 12416508041) (lf 9150404810258172526636) (lf 12416508041) (lf 12416508041)) (node (lf 14027366541) (lf 8486403099391829803072) (lf 14027366541) (lf 14027366541)) (node (lf 2023669) (lf 1103478675661520916) (lf 2023669) (lf 2023669))) (node (node (lf 385035) (lf 85772108382236) (lf 385035) (lf 385035)) (node (lf 11216124835161333678096) (lf 1116991671687921716) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061571270) (lf 8486511190180933402696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 1103473179177041956) (lf 3195139) (lf 3195139))) (node (node (lf 14429905047) (lf 136349643374676) (lf 14429905047) (lf 14429905047)) (node (lf 1414162721943142426) (lf 1116992771199549494) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913288357382577635406) (lf 8855464093750886432854) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3522861) (lf 1130525564072607792) (lf 3522861) (lf 3522861))) (node (node (lf 1826971) (lf 981870486714007580) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 981890277923356730) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108012517094375590) (lf 1130485978969063432) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359083) (lf 5903624713299868942348) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 136347495383051) (lf 7969930296323065118788) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 864785694911365164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 963875881829974080) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 1130493676490096662) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 98966247915572) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 900818889976905780) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 9150666034429723279432) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 1103500666968145956) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007061) (lf 1035951069798908000) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523309103) (lf 8412616117599299239990) (lf 8523309103) (lf 8523309103)) (node (lf 141302345490641) (lf 8855473103149164445786) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277119) (lf 1130512371275055172) (lf 3277119) (lf 3277119))) (node (node (lf 123708011454621) (lf 864776898818342940) (lf 123708011454621) (lf 123708011454621)) (node (lf 40136939708425) (lf 1117002666804314170) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361844068057160) (lf 1103490769484300296) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 3424633) (lf 7969759128750899150860) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 7114227723) (lf 13221601413) (lf 13221601413)) (node (lf 1351104630041640972) (lf 9150566939844758159404) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698602707) (lf 8855464081656258527296) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 1130491477735243802) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801122309) (lf 10201235514) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691307031) (lf 981883683269722164) (lf 3691307031) (lf 3691307031)) (node (lf 1008925627905540248) (lf 1026943867054456916) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211543) (lf 1130517866820010022) (lf 3211543) (lf 3211543))) (node (node (lf 10404369013426366930954) (lf 1117024659184746608) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4765294659) (lf 9150548930943806783542) (lf 4765294659) (lf 4765294659)) (node (lf 7181459491) (lf 9150621011627589025888) (lf 7181459491) (lf 7181459491)) (node (lf 3342663) (lf 1130534361642156102) (lf 3342663) (lf 3342663))) (node (node (lf 55528894341157) (lf 1116978477548601372) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286921) (lf 1117010363385823290) (lf 5973286921) (lf 5973286921)) (node (lf 62129856929871) (lf 1130491476795719692) (lf 62129856929871) (lf 62129856929871)) (node (lf 109961363914763) (lf 972878684648833046) (lf 109961363914763) (lf 109961363914763)))) (node (node (node (lf 13490135177) (lf 1080990361923141643) (lf 13490135177) (lf 13490135177)) (node (lf 3288719403) (lf 94566456573996) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 1026930672914825288) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105533) (lf 1130493677161185312) (lf 2105533) (lf 2105533))) (node (node (lf 47832446984211) (lf 109961364013128) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719513) (lf 1080962874132480052) (lf 106115288719513) (lf 106115288719513)) (node (lf 794715) (lf 8456585300) (lf 794715) (lf 794715)) (node (lf 3178789) (lf 1103500667370799146) (lf 3178789) (lf 3178789))) (node (node (lf 103914654638235) (lf 810733703289798684) (lf 103914654638235) (lf 103914654638235)) (node (lf 11953940559313576148996) (lf 1026920777712959542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074083391570215076) (lf 1117018060370149476) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211609) (lf 1130534363252768862) (lf 3211609) (lf 3211609))) (node (node (lf 1368103) (lf 9150611967044938924060) (lf 1368103) (lf 1368103)) (node (lf 972891882211803272) (lf 1080989262411497530) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1974385) (lf 1130514566540247052) (lf 1974385) (lf 1974385)) (node (lf 1035913683047514123) (lf 828755801064947750) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 286739) (lf 98964502642699) (lf 972885284000301124) (lf 286739)) (node (lf 12416589961) (lf 94563637608492) (lf 12416589961) (lf 12416589961)) (node (lf 129756332376204) (lf 963875879145603136) (lf 129756332376204) (lf 129756332376204)) (node (lf 2007219) (lf 1103489670777962516) (lf 2007219) (lf 2007219))) (node (node (lf 9961593105863934033926) (lf 94568201011244) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 16174817457) (lf 8486367063997741006900) (lf 16174817457) (lf 16174817457)) (node (lf 9076798002144061472918) (lf 8486529204579442917448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 1103478676735262756) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462613) (lf 1026938372986011734) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 8043645207327418089526) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 1035945570495938646) (lf 14967070935) (lf 14967070935)) (node (lf 3260721) (lf 134703463465030) (lf 3260721) (lf 3260721))) (node (node (lf 53330676293661) (lf 85769020981276) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007083520195) (lf 105560230330426) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121016421) (lf 1103472077786349576) (lf 8121016421) (lf 8121016421)) (node (lf 3539307) (lf 6493920523659648335884) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1409392645) (lf 105560230330379) (lf 8191327255104513048646) (lf 1409392645)) (node (lf 11544125602) (lf 9150485875051465343020) (lf 11544125602) (lf 11544125602)) (node (lf 12396644407632502259728) (lf 981890278997311552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 1130500273559961622) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 100065759150134) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856916) (lf 98963160727604) (lf 169328347856916) (lf 169328347856916)) (node (lf 12691900407449987481672) (lf 1008923970718318676) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3162383) (lf 1130496976098770982) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007049) (lf 1035953268822163556) (lf 119309428007049) (lf 119309428007049)) (node (lf 1432213954629124142) (lf 9150485880549023481910) (lf 1432213954629124142) (lf 1432213954629124142)) (node (lf 123709622460577) (lf 1117012562409242714) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522881) (lf 1130517868833275972) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 8265042150715703230492) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 123151745450042) (lf 5973286983) (lf 5973286983)) (node (lf 1630363545428901930) (lf 1103496267042521096) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3219847) (lf 8191327223218675843084) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 1008923970718318603) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 8855446056262632734764) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 8855473088855513284672) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161176) (lf 1130500273828397082) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 99516339626131) (lf 125354526933050) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 8855446060660679245876) (lf 135802102669463) (lf 135802102669463)) (node (lf 1117015867454455960) (lf 123153758814292) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326231) (lf 1103512761730449446) (lf 3326231) (lf 3326231))) (node (node (lf 120407060603027) (lf 7379472334386467536924) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 8486484158687564480566) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 123153758896224) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 1130522267282505802) (lf 3260747) (lf 3260747))) (node (node (lf 15369281699) (lf 9150548916650155622428) (lf 15369281699) (lf 15369281699)) (node (lf 119311039013063) (lf 1035947767908483130) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826572574799) (lf 1130494775330652172) (lf 69826572574799) (lf 69826572574799)) (node (lf 10201415691) (lf 8191327230915257237530) (lf 10201415691) (lf 10201415691)))) (node (node (node (lf 352267) (lf 136347898544139) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 819754093865517108) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 109959619182664) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058959936815292) (lf 1103478676466827296) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10256777044238822162438) (lf 1035937875659374664) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136901614297241) (lf 1080962875072053300) (lf 136901614297241) (lf 136901614297241)) (node (lf 794653) (lf 8412697199984778100822) (lf 794653) (lf 794653)) (node (lf 3227943) (lf 1130534359763107882) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 819740899725983772) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571876035) (lf 1035927976967716918) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449927751) (lf 9150666050922397696102) (lf 7449927751) (lf 7449927751)) (node (lf 3244383) (lf 7969714090555602108424) (lf 3244383) (lf 3244383))) (node (node (lf 10847144912193109417990) (lf 1035913684658733084) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175256455500754599946) (lf 1080990361923141690) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7583965233) (lf 1103512759985618956) (lf 7583965233) (lf 7583965233)) (node (lf 1116978477548142603) (lf 909828290939273254) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1204357) (lf 100064014286859) (lf 972888582535184458) (lf 1204357)) (node (lf 101166882275464) (lf 1116987273641410604) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465223) (lf 1035933474257272896) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 1103496267847827476) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 864790094702706740) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 900818887158333492) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 1026930674659786824) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 1103489671851704356) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462601) (lf 117657945751638) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362559543) (lf 864791191127326774) (lf 4362559543) (lf 4362559543)) (node (lf 53332690018385) (lf 1117010363788755030) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 134704134553680) (lf 3424565) (lf 3424565))) (node (node (lf 10805813401) (lf 7379562406379015110684) (lf 10805813401) (lf 10805813401)) (node (lf 126457260597442) (lf 109956800512058) (lf 126457260597442) (lf 126457260597442)) (node (lf 8121016393) (lf 1103475376321282056) (lf 8121016393) (lf 8121016393)) (node (lf 3408241) (lf 7453151215494289850380) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630683653) (lf 1116998268757737483) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1035922479140995116) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078722576) (lf 8412724209487914467392) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523800663) (lf 1130511268676403222) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 1026920780799967286) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 8043744285419708792884) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043081) (lf 1117010363385823316) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293455) (lf 138001058676774) (lf 3293455) (lf 3293455))) (node (node (lf 7969822186296669536392) (lf 125354527146084) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288670369) (lf 1035927976699134006) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976446263456) (lf 1117012562812010586) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227973) (lf 1130534361507938372) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 9150485866255372320796) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 131948912214074) (lf 5436416069) (lf 5436416069)) (node (lf 1974509) (lf 1130525561388253192) (lf 1974509) (lf 1974509)) (node (lf 3408255) (lf 828753600833699860) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122313) (lf 1026943867054456839) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 1026915280154820652) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973385237) (lf 1116998268758081600) (lf 5973385237) (lf 5973385237)) (node (lf 1121531563521802424) (lf 1130511268944838682) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99516339626117) (lf 136349643374650) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 1026919678201331764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107521051) (lf 1117018059967332436) (lf 6107521051) (lf 6107521051)) (node (lf 3277083) (lf 134702523826218) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 7084360458003596869660) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 981884782781349942) (lf 14161600707) (lf 14161600707)) (node (lf 6778806309) (lf 8855473108646722584676) (lf 6778806309) (lf 6778806309)) (node (lf 3211601) (lf 1130522267685158992) (lf 3211601) (lf 3211601))) (node (node (lf 11611185285) (lf 981870489130188828) (lf 11611185285) (lf 11611185285)) (node (lf 114912455598217) (lf 1026943867054456890) (lf 114912455598217) (lf 114912455598217)) (node (lf 110620845065368920025317422) (lf 1130500272888872972) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 774704900767711243) (lf 7969885240535582031904) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 9887580933094851559428) (lf 864776900563173404) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 909359) (lf 8855256909476329340980) (lf 909359) (lf 909359)) (node (lf 122610110881943) (lf 8855401035659521736776) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249018081) (lf 1103489671583268896) (lf 17249018081) (lf 17249018081))) (node (node (lf 100615582834835) (lf 109961364357192) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 100061195747382) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 981902374967394390) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 1130511270421233712) (lf 3162411) (lf 3162411))) (node (node (lf 846764701413228692) (lf 8486322014807327686684) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 125907571875973) (lf 1116992771199942710) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 131949851967594) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 1071957875511640072) (lf 3514795) (lf 3514795))) (node (node (lf 15503646887) (lf 1080949680932519964) (lf 15503646887) (lf 15503646887)) (node (lf 14631395522) (lf 136347495776314) (lf 14631395522) (lf 14631395522)) (node (lf 1153054011731837104) (lf 1130488178797658132) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 1035922479140667403) (lf 1071957877524906022) (lf 1035922479140667403) (lf 1035922479140667403)))))) (node (node (node (node (node (lf 286725) (lf 98961684070411) (lf 1071957877793341482) (lf 286725)) (node (lf 11208532105) (lf 7379517379178834346028) (lf 11208532105) (lf 11208532105)) (node (lf 13624713357) (lf 8043681241621995257920) (lf 13624713357) (lf 13624713357)) (node (lf 811059) (lf 1103473178103300116) (lf 811059) (lf 811059))) (node (node (lf 94568470126724) (lf 1008892088639291420) (lf 94568470126724) (lf 94568470126724)) (node (lf 11216124835161333678124) (lf 1008905279020417076) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122609976533143) (lf 9150566955237920948296) (lf 122609976533143) (lf 122609976533143)) (node (lf 1157561459784024256) (lf 1103500666699710496) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12282159251) (lf 126454038577236) (lf 12282159251) (lf 12282159251)) (node (lf 16711622809) (lf 1035927976698921014) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418639) (lf 1008923972731666518) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391789) (lf 1103496269726875696) (lf 3391789) (lf 3391789))) (node (node (lf 1319063) (lf 864776894657544220) (lf 1319063) (lf 1319063)) (node (lf 56630687883331) (lf 900825483422728250) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846534) (lf 1103463281693196296) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3228009) (lf 7969930263337716285448) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1597603) (lf 7114014731) (lf 1071975470918910040) (lf 1597603)) (node (lf 58827831877675) (lf 8265006130714777223212) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 8043744292016778559552) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 1130534358286712852) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 1008905282778824756) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 900818888634728500) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 1080973869248757832) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 1130514568150859812) (lf 3326217) (lf 3326217))) (node (node (lf 119307817394325) (lf 1117012564556841050) (lf 119307817394325) (lf 119307817394325)) (node (lf 8523358255) (lf 7896107283534492270646) (lf 8523358255) (lf 8523358255)) (node (lf 123710025179345) (lf 1008926171754922074) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473723) (lf 134706147819630) (lf 3473723) (lf 3473723))) (node (node (lf 15101075617) (lf 8486367050803601473564) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453701) (lf 1035937872303685690) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621357445350457416) (lf 138001058430984) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3252619) (lf 7969732107153134878732) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 119852807913483) (lf 13221568645) (lf 13221568645)) (node (lf 11068262641749675245580) (lf 9150548925446248644652) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131956429430984) (lf 1008911878103760960) (lf 131956429430984) (lf 131956429430984)) (node (lf 16712130775) (lf 1103500666028621846) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 100065759707190) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 981883681927544884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930329) (lf 1080983764853276756) (lf 136904298930329) (lf 136904298930329)) (node (lf 3277077) (lf 1103492970520854566) (lf 3277077) (lf 3277077))) (node (node (lf 50031738707987) (lf 131951596798058) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027619828400288) (lf 8265105215404137693238) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7181475939) (lf 1026943868799320160) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 1103503967784779846) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 1026906483659014172) (lf 15235113123) (lf 15235113123)) (node (lf 5973352521) (lf 1026938369496236090) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 1103464381473275916) (lf 1957999) (lf 1957999)) (node (lf 94568200896523) (lf 999900282278887444) (lf 94568200896523) (lf 94568200896523)))) (node (node (node (lf 1188989885118226438) (lf 1080989262411497483) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8707709976289488486540) (lf 9150620983040286703660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775721031) (lf 963880277192114248) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056381) (lf 1130525562596212762) (lf 2056381) (lf 2056381))) (node (node (lf 810733704834072708) (lf 1026926278358106176) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107974297) (lf 8855473082258443518004) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967331803290) (lf 126452293746772) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244321) (lf 1130512369530224682) (lf 3244321) (lf 3244321))) (node (node (lf 1946329101) (lf 810733701947621404) (lf 1946329101) (lf 1946329101)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 125352782151780) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359063) (lf 1130525566756962392) (lf 3359063) (lf 3359063))) (node (node (lf 125906229502117) (lf 1008892086894460956) (lf 125906229502117) (lf 125906229502117)) (node (lf 936859236700815496) (lf 123153758814266) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1966319) (lf 1103490769752735756) (lf 1966319) (lf 1966319)) (node (lf 85767544340491) (lf 7969786163542802956324) (lf 85767544340491) (lf 85767544340491))))) (node (node (node (node (lf 155659) (lf 98963160465419) (lf 972878686393663536) (lf 155659)) (node (lf 12416589989) (lf 819749698637578284) (lf 12416589989) (lf 12416589989)) (node (lf 15906513037) (lf 8855337980866691924032) (lf 15906513037) (lf 15906513037)) (node (lf 2056437) (lf 1130500273425743892) (lf 2056437) (lf 2056437))) (node (node (lf 647179) (lf 1080949682677350428) (lf 647179) (lf 647179)) (node (lf 12953460909) (lf 7379562419573154644020) (lf 12953460909) (lf 12953460909)) (node (lf 8191327264458147414166) (lf 8855446071655795523656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 1130494776941264932) (lf 3227907) (lf 3227907))) (node (node (lf 963870386017198226) (lf 10201579604) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953559221) (lf 100064014319670) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195735) (lf 9150611998930776129622) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178801) (lf 1103512762401538096) (lf 3178801) (lf 3178801))) (node (node (lf 1826967) (lf 1008892084880883740) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768226848774) (lf 1008911876090232890) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720617126) (lf 1130488177992351752) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391851) (lf 6051198665889813790732) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 1008911876090232843) (lf 7969930297422576746566) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 8412616112101741101100) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 8265123235300205346880) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 1130494776001740822) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 1080962876816883764) (lf 1812111379) (lf 1812111379)) (node (lf 819754100241744018) (lf 981883680853753908) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12691792317210438565960) (lf 1080973870188331080) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260685) (lf 1130525563267301412) (lf 3260685) (lf 3260685))) (node (node (lf 101715631349897) (lf 1080987066072694880) (lf 101715631349897) (lf 101715631349897)) (node (lf 1432179869768663086) (lf 8486403093894271664182) (lf 1432179869768663086) (lf 1432179869768663086)) (node (lf 123710025113761) (lf 9150621008329054142554) (lf 123710025113761) (lf 123710025113761)) (node (lf 3350935) (lf 1103492972534120516) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454617) (lf 900805693018800156) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933703852103) (lf 109959619084346) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 1130512367248523272) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 7969786150348663422988) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 136347495596039) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510409228) (lf 981879285223211052) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134467) (lf 9150611986836148224064) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 1130493676758532122) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046450943836164) (lf 117657945423930) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7986405399) (lf 8412724202890844700724) (lf 7986405399) (lf 7986405399)) (node (lf 1117015867454570648) (lf 1035951066443415636) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227927) (lf 1103500667102363686) (lf 3227927) (lf 3227927))) (node (node (lf 10404369013426299748362) (lf 131951596912752) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5033730115) (lf 963870384271835190) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 1035951068054077536) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 1103496271471706186) (lf 3162443) (lf 3162443))) (node (node (lf 10773348923200854310916) (lf 85770363371548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455614661) (lf 117656200593466) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929839) (lf 1103472078054785036) (lf 62129856929839) (lf 62129856929839)) (node (lf 10201235467) (lf 8191327228716233981974) (lf 10201235467) (lf 10201235467)))) (node (node (node (lf 109961364447364) (lf 1117019159478976523) (lf 109961364447364) (lf 109961364447364)) (node (lf 3288719399) (lf 9150666019036560490540) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 1035937872303784008) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007277) (lf 1103473178908606496) (lf 2007277) (lf 2007277))) (node (node (lf 1252030384766599174) (lf 963880281621315656) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 136902151184567) (lf 1116991671688314932) (lf 136902151184567) (lf 136902151184567)) (node (lf 745557) (lf 1117024657037197396) (lf 745557) (lf 745557)) (node (lf 3195173) (lf 1130522265135022122) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 819740897981153308) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 8855464076158700388406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820014244) (lf 1080990361923174502) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277145) (lf 5460866824533992112136) (lf 3277145) (lf 3277145))) (node (node (lf 10846928735012479320070) (lf 1026906485403975708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 1117018059967332410) (lf 1663051) (lf 1663051)) (node (lf 7584211025) (lf 1103496267310956556) (lf 7584211025) (lf 7584211025)) (node (lf 85769020735499) (lf 828759099599880230) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 548883) (lf 100059450884107) (lf 1071964475802632260) (lf 548883)) (node (lf 101166882275492) (lf 981879282807029804) (lf 101166882275492) (lf 101166882275492)) (node (lf 129755929673868) (lf 981890277923520576) (lf 129755929673868) (lf 129755929673868)) (node (lf 2056439) (lf 1130511268542185492) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 900814493675225132) (lf 1140957193) (lf 1140957193)) (node (lf 131954281685164) (lf 864790091615698996) (lf 131954281685164) (lf 131954281685164)) (node (lf 9076798001593970114710) (lf 1026930673317609544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 1130500274499485732) (lf 3318163) (lf 3318163))) (node (node (lf 119307280507029) (lf 1035945572240769110) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 8265006136212335362102) (lf 12685058205) (lf 12685058205)) (node (lf 123160269373654) (lf 1080981565830152278) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309873) (lf 138001998348358) (lf 3309873) (lf 3309873))) (node (node (lf 1297071879269613584) (lf 1080949679992553500) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 127008023060679) (lf 1080969471201902650) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040457) (lf 1130493675550572552) (lf 6913040457) (lf 6913040457)) (node (lf 3285391) (lf 828743704692031500) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 1080969471201902599) (lf 8781650087062056714310) (lf 2483134469)) (node (lf 1409195) (lf 981879282807242796) (lf 1409195) (lf 1409195)) (node (lf 12396716465226540187664) (lf 8855419045659984740416) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147479) (lf 134702523662358) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 864791194214334518) (lf 12013707411) (lf 12013707411)) (node (lf 169328347742228) (lf 1080962874132299828) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709622509769) (lf 1026938369496236116) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211535) (lf 1103478676869480486) (lf 3211535) (lf 3211535))) (node (node (lf 6789122479188201341064) (lf 125354526982244) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581121) (lf 900819989488533558) (lf 1581121) (lf 1581121)) (node (lf 141302345441441) (lf 119855224012890) (lf 141302345441441) (lf 141302345441441)) (node (lf 3547567) (lf 1103500669115629636) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 8412616103305648078876) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 125351037141050) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 1130517864806744072) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3416479) (lf 828747003763834900) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 1035945568885194763) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 9150593961442522431532) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973385299) (lf 9150620994035402981440) (lf 5973385299) (lf 5973385299)) (node (lf 1153058410315284696) (lf 134702523695130) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86321931657349) (lf 126454038577210) (lf 86321931657349) (lf 86321931657349)) (node (lf 828762948696850582) (lf 9150593965840568942644) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1794139) (lf 1035953265466703956) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 1130534359494672422) (lf 3162395) (lf 3162395))) (node (node (lf 14698111123) (lf 8486276978811053899804) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 981884781439172662) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 9150666047623862812768) (lf 15504007331) (lf 15504007331)) (node (lf 3293515) (lf 1130525565817438282) (lf 3293515) (lf 3293515))) (node (node (lf 125905692565667) (lf 963856090620674076) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614601) (lf 119853881704506) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324327) (lf 1103475376589717516) (lf 69826438324327) (lf 69826438324327)) (node (lf 131951596797963) (lf 828753601639006240) (lf 131951596797963) (lf 131951596797963)))) (node (node (node (lf 614411) (lf 810733705034629148) (lf 614411) (lf 614411)) (node (lf 385067) (lf 8264961099116549947444) (lf 385067) (lf 385067)) (node (lf 119311441748119) (lf 8043744296414825070664) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523735135) (lf 1130500274231050272) (lf 8523735135) (lf 8523735135))) (node (node (lf 1252047979033059334) (lf 109961364193352) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 12953526453) (lf 1116991672091082804) (lf 12953526453) (lf 12953526453)) (node (lf 696349) (lf 8486484176279750525014) (lf 696349) (lf 696349)) (node (lf 3260711) (lf 134702523875376) (lf 3260711) (lf 3260711))) (node (node (lf 103914654638221) (lf 8043600157037493141532) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369543875) (lf 8855473083357955145782) (lf 15369543875) (lf 15369543875)) (node (lf 7449927719) (lf 1080990362862747750) (lf 7449927719) (lf 7449927719)) (node (lf 3277151) (lf 7674584199774221926408) (lf 3277151) (lf 3277151))) (node (node (lf 88859811120685952352403462) (lf 1080949679992946716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328513094792527882) (lf 1117019159478976570) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792661942320) (lf 1130534357749841932) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 85770362912779) (lf 936849888703545382) (lf 85770362912779) (lf 85770362912779))))) (node (node (node (node (lf 1335429) (lf 105557411708939) (lf 1071967774337515594) (lf 1335429)) (node (lf 101166882259080) (lf 94566456180780) (lf 101166882259080) (lf 101166882259080)) (node (lf 6376005711) (lf 105560230494272) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 1130517865612050452) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 900818891721736244) (lf 2214731785) (lf 2214731785)) (node (lf 3557187619) (lf 7896107282434980642868) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882133) (lf 1035937872572366920) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 1130511269615927332) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507017) (lf 1008926173499752538) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362559535) (lf 8855301946572114755638) (lf 4362559535) (lf 4362559535)) (node (lf 53332690018337) (lf 8412724223781565628506) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473717) (lf 134704671424600) (lf 3473717) (lf 3473717))) (node (node (lf 12953329821) (lf 864776895999770652) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575462789314) (lf 963880277192015930) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8121098341) (lf 1130496974085505032) (lf 8121098341) (lf 8121098341)) (node (lf 3482023) (lf 7674512144379207122956) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 105561572507659) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 1080958476085788716) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206729) (lf 8486511185782886891584) (lf 15101206729) (lf 15101206729)) (node (lf 8523800631) (lf 1103490770423824406) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 1035927980054724662) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 8412679166894570913844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441666201) (lf 117656200593492) (lf 119311441666201) (lf 119311441666201)) (node (lf 3326223) (lf 1103489671985922086) (lf 3326223) (lf 3326223))) (node (node (lf 7969822190145161576584) (lf 126454038610022) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 869298094524989600) (lf 1080963973643927606) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1153045214564909216) (lf 8486529217773582450784) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260741) (lf 1130514570432561222) (lf 3260741) (lf 3260741))) (node (node (lf 12013838499) (lf 900805695837372444) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 136347495596090) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177901) (lf 1103512759717183496) (lf 16175177901) (lf 16175177901)) (node (lf 3473791) (lf 828755799856988180) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1188959098322862084) (lf 1026943867054456843) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739076749) (lf 8855464070661142249516) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 105561572851776) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410180837560) (lf 1130512368456482842) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 6641530511650192507012) (lf 10201579578) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107986675685179542) (lf 8855464075059188760628) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232909840411) (lf 125352782102612) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 138001058709546) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 7379508363183486566428) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 8412724203990356328502) (lf 15235342531) (lf 15235342531)) (node (lf 6778560549) (lf 9150621013826612281444) (lf 6778560549) (lf 6778560549)) (node (lf 3244369) (lf 1130525566220091472) (lf 3244369) (lf 3244369))) (node (node (lf 15369347237) (lf 8412724189696705167388) (lf 15369347237) (lf 15369347237)) (node (lf 119310502109321) (lf 1035951066443415610) (lf 119310502109321) (lf 119310502109321)) (node (lf 110621361578709332299202606) (lf 134702523580428) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 810733698323546123) (lf 7969930276531855818784) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 9887652990688889487364) (lf 900805697582202908) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 9150404814656219037748) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 9150548940839411433544) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018049) (lf 1130511269347491872) (lf 17249018049) (lf 17249018049))) (node (node (lf 118207768879251) (lf 117657945423956) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622837) (lf 963870381587251254) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 8412724221582542372950) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 1103490772168654896) (lf 3195179) (lf 3195179))) (node (node (lf 846764701413228684) (lf 819740901202378780) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15369543813) (lf 100064014712886) (lf 15369543813) (lf 15369543813)) (node (lf 127008828350631) (lf 136347898544234) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 7674728314962298044424) (lf 3391845) (lf 3391845))) (node (node (lf 127005875298467) (lf 1116978477951549468) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027415749) (lf 8456585274) (lf 14027415749) (lf 14027415749)) (node (lf 1085498367919390896) (lf 1103469879568367636) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 1116987273641295883) (lf 8191327237512327004198) (lf 1116987273641295883) (lf 1116987273641295883)))))) (node (node (node (node (node (lf 548869) (lf 1008905279020367883) (lf 8191327239711350259754) (lf 548869)) (node (lf 12416589991) (lf 8043600165833586163756) (lf 12416589991) (lf 12416589991)) (node (lf 15906463885) (lf 8265042170506912530496) (lf 15906463885) (lf 15906463885)) (node (lf 679987) (lf 1130494775867523092) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 1026906487148806172) (lf 385041) (lf 385041)) (node (lf 11216124826914795126800) (lf 1035926877187293236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804653068439) (lf 981894678385999944) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162371) (lf 1130525562998865952) (lf 3162371) (lf 3162371))) (node (node (lf 14429642899) (lf 10201415764) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405433594008) (lf 100062672142390) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12913153249393756520526) (lf 8486529212276024311894) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3440941) (lf 1103500667773452336) (lf 3440941) (lf 3440941))) (node (node (lf 1826977) (lf 900805692213379100) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 105558753935418) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 1130484879457419272) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309929) (lf 5534689831825006821388) (lf 3309929) (lf 3309929)))) (node (node (node (lf 106663500726404) (lf 131948912001035) (lf 1071978769453793374) (lf 106663500726404)) (node (lf 32438747488291) (lf 864785693569187884) (lf 32438747488291) (lf 32438747488291)) (node (lf 6375989319) (lf 8412679173491640680512) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 1130488178931875862) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1026919681288339508) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 8855337974269622157364) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 1117002666804592712) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 1103496268921569316) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 119856969007194) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959873583) (lf 8043681236124437119030) (lf 3959873583) (lf 3959873583)) (node (lf 141302345490649) (lf 9150612001129799385178) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522875) (lf 138004682702958) (lf 3522875) (lf 3522875))) (node (node (lf 106113677893785) (lf 8855301932278463594524) (lf 106113677893785) (lf 106113677893785)) (node (lf 48933166964805) (lf 109958276907066) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361843396968520) (lf 1103489669972656136) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3375481) (lf 828753600296828940) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000375941) (lf 125351037141003) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458404) (lf 963864886713696300) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 8486529200181396406336) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 1130525562327777302) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801122323) (lf 105563317338170) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 8855419039062914973748) (lf 1499191) (lf 1499191)) (node (lf 136903761928345) (lf 1117012562409111636) (lf 136903761928345) (lf 136903761928345)) (node (lf 3326229) (lf 1130514568285077542) (lf 3326229) (lf 3326229))) (node (node (lf 10404224881745549475850) (lf 136349643374698) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9445602263833815416992) (lf 8412679167994082541622) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181492323) (lf 1035951066711900256) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 1130525565549002822) (lf 3260743) (lf 3260743))) (node (node (lf 8338730055520019054755) (lf 1035913683047972892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 117654858416186) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 1130485979237498892) (lf 62129856929895) (lf 62129856929895)) (node (lf 10201022475) (lf 1071957876316946452) (lf 10201022475) (lf 10201022475)))) (node (node (node (lf 10268778629) (lf 1117018059967332363) (lf 10268778629) (lf 10268778629)) (node (lf 8707709974640019669132) (lf 1080958476085968940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775720983) (lf 981894675970031688) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105589) (lf 1130534358689366042) (lf 2105589) (lf 2105589))) (node (node (lf 810733705035423876) (lf 1116998270905679936) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 136901614297269) (lf 9150620987438333214772) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126020317460381850) (lf 131948912394324) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277089) (lf 1130514568553513002) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397525) (lf 8855247889082935050268) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042054213) (lf 1008906380545622070) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260004) (lf 9150666049822886068324) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490135) (lf 1103512765085892696) (lf 3490135) (lf 3490135))) (node (node (lf 125906229436549) (lf 8486529180390187106332) (lf 125906229436549) (lf 125906229436549)) (node (lf 972888033719779464) (lf 1035953265466703930) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16108085478) (lf 1130512367516958732) (lf 16108085478) (lf 16108085478)) (node (lf 981870486713761803) (lf 909828290805055524) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 286731) (lf 1080962874132037643) (lf 1071957878195994672) (lf 286731)) (node (lf 11879620745) (lf 864785690750566444) (lf 11879620745) (lf 11879620745)) (node (lf 129756332376260) (lf 9150485886046581620800) (lf 129756332376260) (lf 129756332376260)) (node (lf 2007267) (lf 134702523645972) (lf 2007267) (lf 2007267))) (node (node (lf 385031) (lf 1116978479696379932) (lf 385031) (lf 385031)) (node (lf 16174686381) (lf 864790090139303988) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571222) (lf 9150593976835685220424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3252619) (lf 1103475378200330276) (lf 3252619) (lf 3252619))) (node (node (lf 88520954929301) (lf 981902376712224854) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953559213) (lf 7379562420672666271798) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 1026938371241181270) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 1130534360165761072) (lf 3211569) (lf 3211569))) (node (node (lf 122056529363094) (lf 1026906483658801180) (lf 122056529363094) (lf 122056529363094)) (node (lf 98531217821735768159698950) (lf 1026926274868150330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 1103469878763061256) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441003) (lf 6124985642184786214924) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 1035933474257109003) (lf 8191291226307494019142) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 8486403088396713525292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412361) (lf 8412697187890150195264) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007221) (lf 1130496975025029142) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 1116991673835913268) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 1026919677798547508) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900403601495457864) (lf 1117002667207360584) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293453) (lf 1103512761596231716) (lf 3293453) (lf 3293453))) (node (node (lf 119307817394313) (lf 1117015863091724384) (lf 119307817394313) (lf 119307817394313)) (node (lf 1432213955031810094) (lf 900819988146356278) (lf 1432213955031810094) (lf 1432213955031810094)) (node (lf 141302345490593) (lf 1035947769519194202) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408193) (lf 1130514570298343492) (lf 3408193) (lf 3408193))) (node (node (lf 1008911880453062808) (lf 7896107269240841109532) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 5436416071) (lf 117653516222522) (lf 5436416071) (lf 5436416071)) (node (lf 1630363545429098570) (lf 1103492968507588616) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539321) (lf 972878683977744396) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221666949) (lf 136347495596043) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 8412724198492798189612) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 1026926276613275712) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 1130494776270176282) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 86321931657363) (lf 119856968712250) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957911) (lf 8486511179185817124916) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117012018962432152) (lf 1080987063388209236) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3277079) (lf 1130522264866586662) (lf 3277079) (lf 3277079))) (node (node (lf 10537361555) (lf 136349643423864) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 8265123229802647207990) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1080987063388291168) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 1130517869235929162) (lf 3195211) (lf 3195211))) (node (node (lf 11611185315) (lf 8265105201110486532124) (lf 11611185315) (lf 11611185315)) (node (lf 119310502125765) (lf 1008926169741606970) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826572574823) (lf 1130493675819008012) (lf 69826572574823) (lf 69826572574823)) (node (lf 125354526933003) (lf 828753601236353050) (lf 125354526933003) (lf 125354526933003)))) (node (node (node (lf 106507) (lf 126452293746699) (lf 106507) (lf 106507)) (node (lf 401455) (lf 1116987274044571692) (lf 401455) (lf 401455)) (node (lf 103367511405016791359471638) (lf 1080973869248577608) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007229) (lf 1130494776672829472) (lf 2007229) (lf 2007229))) (node (node (lf 1252047976952643590) (lf 1008916277895102536) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12416639129) (lf 98964503085108) (lf 12416639129) (lf 12416639129)) (node (lf 745501) (lf 131949851967572) (lf 745501) (lf 745501)) (node (lf 3162407) (lf 1130525563669954602) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186389) (lf 7084369465202851627036) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940565910847266820) (lf 9150611981338590085174) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892455) (lf 1117019159479009382) (lf 1892455) (lf 1892455)) (node (lf 3342681) (lf 828743704423596040) (lf 3342681) (lf 3342681))) (node (node (lf 10847144907794593103878) (lf 8855473069064303984668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 125352782102586) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210993) (lf 1130517865075179532) (lf 7584210993) (lf 7584210993)) (node (lf 1080949679992307723) (lf 882806693175001126) (lf 1080949679992307723) (lf 1080949679992307723))))) (node (node (node (node (lf 548899) (lf 864791188308672523) (lf 972886383511928902) (lf 548899)) (node (lf 96768164659336) (lf 1008900880973905964) (lf 96768164659336) (lf 96768164659336)) (node (lf 129756332327052) (lf 1008911876090396736) (lf 129756332327052) (lf 129756332327052)) (node (lf 2023651) (lf 1103490770289606676) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 1116987275789402156) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 8855301945472603127860) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8855464086054305038408) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 134702523777060) (lf 3350935) (lf 3350935))) (node (node (lf 88520954929289) (lf 1080981568514555990) (lf 88520954929289) (lf 88520954929289)) (node (lf 12684992669) (lf 8412580088802280210486) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 9150666042126304673878) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 134703731900490) (lf 3375413) (lf 3375413))) (node (node (lf 1297089471455658000) (lf 1116978477548388380) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 127008023044291) (lf 1116998268757737530) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121098343) (lf 1103473177297993736) (lf 8121098343) (lf 8121098343)) (node (lf 3309935) (lf 7231790286609372577804) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630618117) (lf 1080969471201902603) (lf 8191327257303536304202) (lf 4630618117)) (node (lf 11544125602) (lf 1008900880974118956) (lf 11544125602) (lf 11544125602)) (node (lf 12396716473473078771728) (lf 9150566950839874437184) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147447) (lf 138001058545686) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 900819991233364022) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 1116991671688134708) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 1035945568885194836) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244303) (lf 1130500274633703462) (lf 3244303) (lf 3244303))) (node (node (lf 7969714099905612644488) (lf 1080989265095950436) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362477601) (lf 1008906378532257846) (lf 4362477601) (lf 4362477601)) (node (lf 141302345375905) (lf 9150666044325327929434) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178821) (lf 1130525565414785092) (lf 3178821) (lf 3178821))) (node (node (lf 2886000675) (lf 8486403079600620503068) (lf 2886000675) (lf 2886000675)) (node (lf 4899528713) (lf 126450682986554) (lf 4899528713) (lf 4899528713)) (node (lf 13355938164155175485482) (lf 1103500665089097736) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359103) (lf 828750302298767380) (lf 3359103) (lf 3359103)))) (node (node (node (lf 319495) (lf 1035947767908483083) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 1008900882987483180) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933397) (lf 1035933475868033088) (lf 5704933397) (lf 5704933397)) (node (lf 1153058410315284664) (lf 138001058578458) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339658901) (lf 10201415738) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107986675685277862) (lf 1008905281033994292) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6376087627) (lf 125351439925332) (lf 6376087627) (lf 6376087627)) (node (lf 3195163) (lf 1103478677137915946) (lf 3195163) (lf 3195163))) (node (node (lf 119857237680274) (lf 9150359765465805717532) (lf 119857237680274) (lf 119857237680274)) (node (lf 15235326147) (lf 8855419040162426601526) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 1080987064327864416) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342667) (lf 1130534361910591562) (lf 3342667) (lf 3342667))) (node (node (lf 125906229436579) (lf 8265123215508996046876) (lf 125906229436579) (lf 125906229436579)) (node (lf 119310502125705) (lf 1117012562409111610) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076833871) (lf 1130496974353940492) (lf 61030076833871) (lf 61030076833871)) (node (lf 136349643374599) (lf 972878685319921696) (lf 136349643374599) (lf 136349643374599)))) (node (node (node (lf 1155085) (lf 819740904289386524) (lf 1155085) (lf 1155085)) (node (lf 385063) (lf 8486322028001467220020) (lf 385063) (lf 385063)) (node (lf 122610110881991) (lf 8265105225299742343240) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884563640414) (lf 134702523744288) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256777044238822162438) (lf 1080973871933161544) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288703129) (lf 864791188308705334) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 8855419057754612645974) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 138001058758704) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 8264961085922410414108) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369576645) (lf 9150620988537844842550) (lf 15369576645) (lf 15369576645)) (node (lf 6912794663) (lf 1117019159881777254) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 828753600028393480) (lf 3318163) (lf 3318163))) (node (node (lf 12282290339) (lf 1116978477548781596) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 126452293746746) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507191877809) (lf 1103464382010146836) (lf 132507191877809) (lf 132507191877809)) (node (lf 810742494416699403) (lf 972878685722574886) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 1597573) (lf 5637619723) (lf 972891881070067792) (lf 1597573)) (node (lf 1400875) (lf 7379562415175108132908) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1080969471202066496) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 1103500665894404116) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 98966247735348) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 8043681235024925491252) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348809) (lf 8855473093253559795784) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227913) (lf 1103490771363348516) (lf 3227913) (lf 3227913))) (node (node (lf 119309428007063) (lf 1026940572009267290) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523358267) (lf 9150449851752004452406) (lf 8523358267) (lf 8523358267)) (node (lf 53332689952801) (lf 8486511200076538052698) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 138003206307928) (lf 3522869) (lf 3522869))) (node (node (lf 15100813469) (lf 8043645193033766928412) (lf 15100813469) (lf 15100813469)) (node (lf 126458200129735) (lf 981894675969933370) (lf 126458200129735) (lf 126458200129735)) (node (lf 7584129097) (lf 1103478674856214536) (lf 7584129097) (lf 7584129097)) (node (lf 3359091) (lf 7969660049559096819724) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9463472261) (lf 109956800512007) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1116987273641623596) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948553) (lf 1008911876761583680) (lf 16174948553) (lf 16174948553)) (node (lf 7986798679) (lf 1130512368188047382) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 100065759543350) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 8855401024664405458996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043033) (lf 1008926169741606996) (lf 136903762043033) (lf 136903762043033)) (node (lf 3178773) (lf 1130511269750145062) (lf 3178773) (lf 3178773))) (node (node (lf 7969822190145161560200) (lf 1080990364607578214) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1153027620096901296) (lf 1116992771199762486) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564843680) (lf 1026943867457142880) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342661) (lf 1103496271203270726) (lf 3342661) (lf 3342661))) (node (node (lf 15235063971) (lf 963856087936303132) (lf 15235063971) (lf 15235063971)) (node (lf 5973286981) (lf 8456405050) (lf 5973286981) (lf 5973286981)) (node (lf 1941733) (lf 1130534357481406472) (lf 1941733) (lf 1941733)) (node (lf 3506559) (lf 882806691967041556) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9740205138888510980100) (lf 1035951066443415563) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 9150611975841031946284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704818709) (lf 9150666030031676768320) (lf 5704818709) (lf 5704818709)) (node (lf 2056411) (lf 1130514567479771162) (lf 2056411) (lf 2056411))) (node (node (lf 702645114753925252) (lf 900825488791502912) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1107986125593821334) (lf 9150611980239078457396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245001371) (lf 126450951569492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 1103489672254357546) (lf 3326235) (lf 3326235))) (node (node (lf 15944730714125) (lf 8264952078723155656732) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 8486511180285328752694) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 1035953267077333092) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260753) (lf 1103512764549021776) (lf 3260753) (lf 3260753))) (node (node (lf 12148056197) (lf 8486511165991677591580) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013001) (lf 123152416636986) (lf 119311039013001) (lf 119311039013001)) (node (lf 16108085478) (lf 138001058463756) (lf 16108085478) (lf 16108085478)) (node (lf 819740897712504843) (lf 828753601907441700) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 10537246853) (lf 85772108202012) (lf 10537246853) (lf 10537246853)) (node (lf 62126769446957) (lf 864790088797077556) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 963880279876485192) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248952545) (lf 1130512368859136032) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282175639) (lf 119856968712276) (lf 12282175639) (lf 12282175639)) (node (lf 136901614280857) (lf 981884780365168694) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232909938767) (lf 8486511197877514797142) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244331) (lf 1130512369932877872) (lf 3244331) (lf 3244331))) (node (node (lf 846763051944411276) (lf 8855256896282189807644) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026930679425286276) (lf 9150666024534118629430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726941383) (lf 1117024657439916144) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457381) (lf 7969876220142187741192) (lf 3457381) (lf 3457381))) (node (node (lf 126456052375714) (lf 9150395803058917769260) (lf 126456052375714) (lf 126456052375714)) (node (lf 15906513099) (lf 1117024657037197370) (lf 15906513099) (lf 15906513099)) (node (lf 9445818464107209818288) (lf 1130491477332590612) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 98959939239947) (lf 828759099868315690) (lf 98959939239947) (lf 98959939239947)))))))
set_option maxRecDepth 524288 in
private def p36859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72c62451af8c1a18743318b7d233e46cc72691b505c646ba8dac6650c1a188430e8663057a46ba8d9ce57041a0ba47298c5d066e46c60c28e4a929322fc194831b18ba395c1808948a35f2bbc8d6c1cb0ace359245fc6650c1a18743308663117e0ca418d8c5d235246841818d7d03060d0c1498d7b0ace46ae2ce8d64a343199433091a0a353199433091a10cca198410691a6917f062433286210c2a19848cf831f117e4694101820d05be2c6c8d3c183068546960c486650c42185433091a4917f062433286210c2a198445f91a585b22c6c8d0c183068122fe0c491a116360c0445f51a38396159c5b551a18c1a188430e86150cc60b7c17482f103f6316c2b38c510b2631228cfc60d0c42187430a866316fa0b6416f82f1040607ec6be85671ae2164c6b2519d84260844729823d1c99466e32f80b302da055a8ccc2e905ea29e2360c6c10f661a728cbce510b5a397a830d0611b19465630185e4a327187430a91918b1617a28c7c26b04da3aca8c6d1371d663b942bb81f2a31701546ce8ee5076e01928bac427084645d26fdd18b1bf6370c0ad8dc89bf705840ae8dfaa31737fc725815f1b9546260518dcaa2ff03b405780ab1bf5458e8bf91631bad461e8ac9185805601728c1c65f1dce421c77251818f4a1bca8bfc243047e3a428bec6e522f71e9434f517982b606528bbc65f084a10a48bacec7210e3b0a8b9c0550126444c07b51718f721c828b7c65f047200941fd516d846a3b9a8b5c353082d45a6037824300f9456632f908722b1459e051809f1b21459662891170b9e31728b1c23d1b9d41fe020907ea2c300b402e515f9d8e15e479e515d8f661aa285ed0bd050d456e2b98ec2a2b33d042008de6a2af197c7278e5f0af2421c72e51558146061c737515380920212115c07300ae06dc898822b0de21ecc37e5111a2221bca8a8c1ab068d453e02b9130a29b05748a5c09300f6452635987b10d4d451e01f808492ab25544b181cb13cd45165fb85c917e1450e332914300da045c088817aa287199401f804102fd450621284291e7944fe3a5869781261a5c35e468f8d6e024a344c0930d661adc344868f0d361d1437dc6fb00c144f604983890d6e44ee3d28744a2731bdc3bb8748a26f015c02c8ec2a26b07bc899c1b1047144c60db81ee871f0d3c235838ea25f15d40f7512d8cbe10942148f03210e3bfa895c5ad069e0fd2894d0871e8d449e36680eca24b10ac0c38eeea24739748438e5ea243017400180eca21b4434049511f8b5a3c6288ec6a90f661c3a88dd1130125443e8878092a2331e94366511798c231642ea8c52a22b198c33085faa2271b34888c7a50d6d443e35c907b01d9443635d82890d2b1a5438a46fb800e0e22005c2710cbe0a0c85f870d0016015402c86891c5e38fc37d90870456442e2d68e40a21301c40398e50a20b441474c510782e642ca882c23d1db9440e3d886c89c0705640ad8085008e380a880c055005e027487fc05d2173024c85c869a8db71e5436d4e9d9d3a36541d58ea0a1fb098487dc1c1047143e60da80730816100479d8f57007a0d3400c50d7a1ae1bba861d0bf2162430a87bc7b10ddd43d63d986d6a1e7199433190f184ca43be13490ed837608e2875c7b10e8143a620d805901261acc35b86890d1e1d643a2843309f20e1a873c09321cb1b5c3d986b48ea71b6c3ca8752a1c71b840cb50e18d121a6c02e50df83da437636787950de9436e076805d21b31b2486bc7b10d35435637190d38f661b02868cf61080237d2867c6950ded43360d5853ea197421c24a50c98f761e363da878ca18f1bdc862c0930d2a1aea861c1871ed543060db81eca17f0a0c85ec09321771c3485cc7b10d6542de32f80a705061c3434486b30126106420d90aea16b05640ad815d1c4a37d4859c047010942c632f8427084642be7a590871ead42b630e861503f6161a855c1e11fb9425e21e85f8949f17a42fd4a39a12e1c823dbca39149d1a6634c87b6a153040c16d50a78536429632982b321471ea438cc7b50e31428631790a08ecb1d9434cc6990f4e194a850c2a3057d427e31586790cad427631586790ca9426e3188652837f06fc01350998f6e425e3dc8716a12b0a64159509380d60fa251cc4f114711e8e3d18608a12318ac32a508f83561502846c7b90ec91c6e3d6871aa11700840118556a1131874307904ca10f0d641fd4fdd8c5e0bd418682bc9fb33f647ed83af1fb93f661e283b31fb13e067c08f85075e3e0a32ec67b0cb93e061e283b31f01421637787b10e19420e1878672a1030e6c3248398a0ff0484036507d8e8e41ee3ca86ce837f06f40df8628891b19241cd848ca0f304bc1ef806ca0ef185c311848ea0eb19f432e50738c86196a838c419086d41be09783dd00d941b60c39060a0d7043c834c0b101bd419e260865ca0cb18ac32e50638f621d625e3c615091e2f1a249c4930c321232295c52b0ce541866d884dd1b75417e31781e10ad941761e6905b86a20e6a82cc3d50735415e1ed806ca0ab0f541cc505387aa11120ebc1e703ae009a828c3170ce5413e30f8611209b0c44339504b838208c23bec7b50ef941262c0903ea08f1ee43db5045a08a333c24e8d00a08b12842538cb8a08718dc32950418b961734049503f838207fa81ec4a109462ca281dc27f048d) (ReplayFast.packedGroup 6 0x39c25a2d1610312188430a81eb05be060c0c5861d0cc219d428084fb1d1217a42f285f70b163a0c29f83c9168a0e5459451d38dce1b3c8b081890c4218540f582df0306197c5ad91d10cea2c4c8dd82930bca3a228e8c65f16b60c7c57f51cf9d02421c73f51cd8dce1b3c029865f01da03d405484f902ae472e0ac8196a393024c19886b9238f1e5439551c59ce2093c73551bb80a6197c0768195015246ea8b0c2cb028208840c1818900a619943308e29013a09dc8b08343236a0cdc411881d065220f2411c189030638a419b818b1c8e46f404990bf0d6608ec3d882350e1a38bc14582250bd6208c5cc51c39c861eac7245161831245846e3802b0316391c8de8277030638a404e8053238243fa870d0e10d6545860c4818b1c8e46f413b81831c52027402991c101261acc3d8869b233645846fc51c180e601bc71791bfa34a371a8dec65f0846109c72090871c7d46ee0ac8156a36b0b2c71951b3815e01cc18482cb028e31248d8d1190db146be4128b92a35b1aec11487018eee1c028d5ce9521da3b628d4d1a91ccd093e0dd824ea3530c2477951a787f63c0a39dc7a50e751d2e396874aa34b094411a5149a292024a8d1c6b501254396184809321ca051a831c0930872418c35951a1813a060c737519f815a02ac72781891c5945fe32f917f01da02a40ab519d86123b623bdc77b0671093e1278236a33345f40ca4fdd96ea0ca46ba4d7b8c3a18544a44d718612051a6b2c053012a01e402f8c51a2f61aaa624c0af01d92fa6184822896fb01cc1144a9583060602544ca89063e2a52391c7b50e452d86029809d032a03b458dd1190dc929e63b0872d0d6129ae3808a678eee1aba530c25722a51dee3bd87308d2f1a5c3b04a278756396a504c70100321ddc34948238312062c2f287bf9c8e19d47244113803600fc0c08156821f19943308113021e0d023d5c5f70bc91dee3d687aa8ecf1d9c3bd87be8ec71ed43b1450385360aca110c2211046140c0c486650cc2282451391a714d1289e33286210c2a198c16f82d921f6080c1748261144d282633286210c2a198c19a8a27104a0b7c16c90fb1411209619a8b1b104a2ff2513ca1914d60c7c513450390460884332866114ce393c281833f06860ba45304a678cca198487d8a6714f22864535831f144e2d56174833e94f319943318a7894cf19943318a6714f309841018e5694d32c6c5c94a679fba2862530c65f030a061c0d28e271cca0b2c5be8b5509f62d82419c057218207b48998e508a0720cc28191b09067393c31086151c4e0b7c1658b1b160d140e72780571046394c13782210cbe188430a833701462e4c4198c3318ba2c6c85f82df0a0606347324a5b8de607b2504c20304c1208e11088230c1a188430e86150cc62824147828d1636296c18f8d7b14c20b5c10081fb0ace35c42c88d6494c3183430e8663041a0bc42b391ab1af9296e4118a7914120a3458d828f0c42185452d81fb14d20b5a52dc5e122ca399a504c8230c1a188430e86150cc629ac18f8329144e282414982e914ce0b5c10081fb0ace29842c88a5a94f3208c3108615031229e410382df23322c6e58d831b17d12c6e5be831f163529a630e860d041a198c2b38a69040e18545138c49051e31642c8894918a129a614683030526299c52d859d14d129e60c488230c42185416c8a7923330a347eeca6b0652282253cc6210c2a0b644118a7916362fa61948c5c94f3188430a82d910460c7c18d8b7c9047188430a8bfd14320a3c1468bf91726208c0c48a7905b2209253ccbf90c1a187430a8663040e08342b38be90b222fc44a4c5e50b0d208e5fe860d0c3a198c1918b071cae0834178856717f616745f44221904608845fe860d0c4218743318a791cae0834726856717d2072c5448fdd05c6252253ccbfd0c4218540c48a7905b22c1c8d08323172529e60c48bfd0c1a188430e86150cc6081c10682df0ace2c1c5f4832317260c0c1498bfb0b3a2fe2411c22117fa1834310861d0c2a198c411818914f246648ce8b9306462c1c16f82e304062a2474a856703962fa28cec6650cc2469a8ccc6650cc246648d38b92a147428c158519983122ff431086150cc2198c13f8bf906462c1c16f81fb149d29e60c48bfd0cca188430a8661067e0b644a4cb93104b0c8c58348239cae394c1378221104a208c5fe823b046a394411e919d1c9a3634101809f1c9e06dc11786ff0dfa1e943d986f30e1e430489883230ade15d41458e670bd6178245fc29b05611c860dd8236844308ec110872106520c6c62e88bf047618848d48fdd15de08d4306861d0cc646b474847218442469439087b90e2e08ec53c8949063e466411a8edc929308848cf818912914666306861d0cc6466417482e3152a0ac40e4856723654666306861d0cc62c6c8cc82b10392468a53cc2210c42185453c51a58c421854110830b054229e614d89490312467c18f8a79234a080c8cc82df163529e63108615235e46647ee82d914f146be332860d0c422a5458d82e30579252611d88bf846a3942110c221117e25248d7831f236a395c8ce8203041a36347278e5300a6027c860823f0dee1bbc6e487770f621a8c386828b0be639842058e5b23730f0c8dbc03100c146d67268e570c1a1874331856723662c6c5b581cb233146ce17482e3152a)) (q (ReplayFast.packedGroup 6 0x6cc8eb912104f21ddc73386f7178507ae37d81eb013a014c62486c90f621a6c35491851bb51bee04e826d23ad1aa60298c490d9e1e5437a86c90f621a6c04e86a923ae017413c8005005e1bec5e1c1f1143f15bc2f4485382ba01e237dcef3049e3ac2354c09d065709cc8eb42238bd23c3a075c0eb0cca0644046817d03d7014c0f58c490d921ec434d86cf0f2a1bd404e805323ae0174136827304f2001401791ab03e246942b785e91de507ae04e808d23ae09b41398e53234a3942075c665032202340be8159013a03a4029865f1c9e01c40578c490d921b3c36687b10f2a1e9434d86b90db2051c0a480eb1d8e421c20084051d863b2c75f83b1236d03ae03886210c2a0b7c412831d07de024a046c65f0c4218540c4818b030607ac37d808d01d60b7c8d08ed11cde46e48f78eb3046a08e411d8021004a055c1fd81591d8e01d4111833723a23adc8e691a50f2a374c3568078844746e48d0819516c21b9c8cf87951c0e1ab48cd80791ba503ae37d81830316062433286610cc643ec075832b0446108c215841d084e42c48c185e90bca160473f8f411e7a17dc8ac840107fa0d0c1328eff087e3cac19b823f0786287a195c65f0c2a198430f807300de01d47388dd71dce460c843840108d6125429f8ee90a3e214a111c0eb21f6023437d81830316062402982231ce2027419580930d6e1aa43d28003224d0cae87d8e710c2a198430f827b04de3bcc76c85e90bca17dc2c0853f1dd21254772851f08d634141958bc28d53060c87d8e71013a3592111c6a9011a1bec0298223000603b413a911a84471aa404686fb00a6197c11181570152436a354c18300b602748b380950d5239d2111c18300b6088c8f0827521c3014c87f422380a6088c35491ec9acb014c87047419b96466c6ff46a9828208840c1809d01423a0c6e5840123e23a02111c1590282088402980950d52088c87f46a9812a014c03c86a90f661ad413a809281d743ec04686fb0306062c0298e871dde0274039827501d6024c35986b70f621e9437086cd23760cdc79182071e1503ae87d818b1dde01cc32f91fb1eaa421c1fd8f4700460d4c20d842902ae3cdc7ae8f6b02b200c41d584010bca37c42fb8d65047e3c2a046c6fb03d6060c0c580530cbe0b1c0468ed11d0e43ec04e8eef1e4601cc13a82031d5a00bc0da910100ba1a6c3d887410d0e47ec7aa908707f63d1c012834906a607fc00c8f370ade03ac1d5838aa3f710842128f471ed647e62c085e8a3ef3dac8fac5ad1ea902360f5818300a6197c04691a11cde0e3c8dc91ef1d6608d411c823b004200940ab83fb02b23b1c03a91f50f661aa403c8dd3234a3adc19b826f217d47d635a86e301260c840ca51ef83d646e41c791a100a601cc8f6c27521fd46e6015802d1ba6466c703517580a646e21c7c65f22e9023632f90fb071e0234211842b083a109c85891830bd217942c08f3d1e820fec8ac83fd0bee008c0158f2b1dfe055c1e1823f02b235921c7d1ed005e0e3c3a087b10d3643ec0c1805323de39c404e805ca3e709ec77951ef871e1d143d286b70306014c02d807304ea47bc049809d22ce081c73a51f18b5a1eac74451ed871e1d143d286b70306014c8f8820323d639ac039827523d947c61c787450f4a1adc87d81831dba01cc8f7c05304ea39e48f6c09d012547a619b828a871f0b1c37d80530cbe0e3c8f48e9d0372080c0ff8f190ade421c1fd8f1506920edc1c44e9d80a6016c32f8ea5210e0fec750834906a611ac74e8386a3d743ec76e82031d2147a637d8053071e43ec32f91eb1dce460c8f483faa3d701cc1c786fb0306014c32f827522023a0484383fb1cfe47a61a4846b076e0e1a8f3c46b17990e3e87d86fb028208840c18075071e16b4738827b1dba080c8b0d1011d210e3e16386fb00a645848f1856f071e47942c08ea104063c528f2ceb104063c9a8f1c1ff0bd206e4758516180ea43ec37d818323c617a403a90fb00a615bc1c785811cfe458477251e39d123bcc8b0c27522011bee0f581410442060c0c5818900a638b47148e4721f602748de8e2f00e609d404986b30d6e1ec43d2869b0e8a458416391df1c8216b437d8e48a3bf014c32f908707f638fc012834906a607fc71d856f23830eac1c451618312062c72391bd03d638b487d8e2f04ea060c714809d00a601cc04986b90f2a1cac35b87a50e8a1acc3d8869b0df6392433a8331066e38dc1038e328df7014c2f485810ade38fc1db86fa968b147c21c41eb8306062c0c4805322c22d147148e47013a09dc8de81eb2382024c35b87a50de6205e86081ed226638ba0f5c189168a09dc0c18e29013a4584310861503d60b7c0a0822100a6199433083431c660cdc40b8822968b060c02d8b4523be478604e91671ce9477e8b091dd84ee475a8edd0c103da44cc73851d780a644843bb86f703da004c00290da968b45840c5805304ee475c5a291210eee1bdc86081ed23b344cc777512180a61a8c3689120a3af09dc8b0818300a6027404a8dcb233646946ff8e71015643048ead0dd01d92d1613b916100a62d143ca86b90dea07b40f9800f0ade024c2f491d3885642c25a2c27722c20624310861503d60b7c0a082210306014c8e991cd168a206c8ea828f0bca2e0474485c72082444688881f2a3ab2c3411a8a0d044a) (q (ReplayFast.packedGroup 6 0x1bdc37787770f621aec38686af236a0d0c1458a690bd641042f28e488d5f063407581871c5202740468e2700e238b413b80530dee1ddc35d80930de61e9439486ff0d5e197c30e86150e2638bc0db8309065e08bc2ec8e490bd217942fb858b1c86421c20c8e408e2702340c68e2700e2061c714809d046a469411d86a91b8d0cb603882770cbe205c37b86ef0de61ddc3d887a50d761c343948093065a0c247178239046a009411d83fb0506390471984250832470a075c6210c2a03a4075871310360b2c16f88332186467c04a9177059603a4046818f14ce02bc165827700a6436c184833103e607b42b781b1036617a411c91ab1d223bcc6eb867514c2067459043318cbe1bdc37987770f4a1b4439480f7066213f428090cb034a2d3a8cfc2cb23b9440632f84250852473a533c08d031e3c8c785833b2196299c57b50c381d61c4c40d82cb01d2188430a82df106609dc029809f210a430c8bb91011ed545de16591771065440603882770cbe4404777830915fe2c348cf8b06a203197c11c8235004a08ec1fd90bf084a3d52861c05304ee0b2c04f9085106601c4046910121b6430c33a842b2391430e86191a9237708ec11a50858bd217942b785eb210a07ca419c277011a296c41986f70dde1bcc3bb87b10f4a1aec351870d0e520cc433a8e670bca17ac8dd8e53013e0a2a8ddc5e5011a014c2fb8e61014210741e480930002018286dc65f21b62bfa8dcc27900a6027c04986b30d6e1ec43d2870d0de60a2c0f785eb0b8e15bc8b251b784da17a42f2856f0bd607bc842d0850515468611c8e70a31f0e6c1d180608f431ed43d08608a203014c88051858dee1ddc8c2481b8e2603ac074808d0c42185413b82cb05be4744412881b14b645dc8c78f0b013e475a8cfc65f233e07cc37b87770d76024c1f785d91eaa3dac8439192a31f0b2c13b805314ce2c348c787770dee07cc8cfc56f0baa17a47b5518f80a646163688c4894cf01c413b80530612050c7778239046a46940d8823b1be207b404a802b00f2299c37b5177859609dc0298187220344046245127847608a2880c6cf0f2a1bd48ed4a5b9cca061c725481b904a0b2c8e8827701d2023430a861f09ee063c880881b0cea0c7c27d85011cce2c0457e85e9091e12541ca853315f20f24730481b811a014c40d8a5b08ce11ac27f8e631cba449c04986b70f4a1bcc4194a5b903613dc074808d00a6197c30a861f169a123c24a90871cbe108c893809322e61adc00987a514b5449e32f9087011a027c04a80a11ca6372473091a50a660f4c8cb84450bee399a880c0e9011a13dc0c791d121b60c7c0a189830336231286dcb0d09f62c040d188b28e2703ac074808d0cbe188430a861f1c9e39bc0c382df1da21c4c3e084dd1d8e421c1fd8ec3092a009423582391d660c2457e832317991f0632f91d106360c8c5ec471381d639bc0c38ed1071e03a4310861505be0234727807100a6197c3898ed50bca17ac3e08eb3047208d4012823b07f63b1c26e90cb05223adc04f826f2219432e32f8b1318720ca45c547c181d639bc0c38ed101d20234727865f0c2a187c18487c117322e2c26e85011d8e432c5c447c181d639bc13a87131daa17942f581871da20e3c0ce87c11d6e0cec75d47c1811a393c0388053013e443411d823f047a374c8a98e8c8e2703ac73781871da2023472786750e263acc1848b9903422372389c0eb1cde061c768867504f60e3c0468e4f00e2014c32f8239046a009411d83fb1d8e137461c8ebb06763adc04f90be8567014c42940eb856603ac04e91dc81d70acc0c880e9011a063c075809d00a6393c0578c4922022d843668dd302b2056c3d28e070e5242cc8938eb3059b09d4164c30906590ace0c880e9011a063c27b80eb013a014c1658e4f00e202bc16682c91d7644046e9871302b2056c70390b30476449c759827506120acc86d8a61118e3a34095802f036a3b3c11486ff0dfa1e943d9869f0d9a1b8c02f80ef093e0662159c08d1c9e3acc18482750476381c75d807100a6199433086631d6e0d0c13082b914fe0acc38f87350f822e6485f91770ced449e11d8053234a094c75b8e8d04de00bc141805d224345ec3884713a202374c0468e4f01d60274029819503d61b9c19383090f2a3acc3898235234a08ec1418eb6a2030234727807101d60274029815d032a07ac37383090f2a3acc3568235047600ac03c50db80e246945308eb31d1a09d418481b503d6056c70390b304760a4411485e50dfa3b543d99177234507ae05780710d92051a075c0eb059607aa6b2c3cf073134161a883989787027437dc05300c91b2632f86d90dae1e943d986cd0dc603bc0cb832b88c6145c28a41eb81d602740c8808d00a619947278071015e0c6c1918ebb11ba07ac0ac817b028e04ac36c86d7177e3b3c3d287b30d9a1b8c0778499032d07ae0468e4f032219844cc815b02ba064c7038dd317ca04ac7678541081610f475f83c1175903ae04e80e9011a014c07581eb1c9e01c462486c90d9e1ec43ca869b0d720cac04986fb1d1a214e017805c8df70274029805d005200ac6e98a61010a3adc129918e8d5300ac429432b8cbe188430e861522ee3b542f482df23a220941f78ec7210e162a0f5c09d011a1bec0f58e530d523934127832b1ca11aa604e808d00a6) (ReplayFast.packedGroup 6 0x197c1a18337061244341448b8b17261c4438783ef0f4a1ecc79e869f0dfa0edc114800500c1136607585e9032219943308343066e283c515832903f6280a1c7c3370612283a196c19101d643ec04686650cc2198c196841d0856108c21391232162460c2f485810c063cf420083fd22b210fc0be82651e56057411f83c312a50cb62f5808d01d643ec884805304de42ea075c08d00a60cb4075818509b217942f590e92252393c7378ed1071e01c404e80930d661ec4386918723d23ada8c3c0eb030a44a4737809d011a393c03890e900a60cb4768838f01261acc3d8875909b217942f585f71d9645de28f83c9087144a687484d90bd215bc0758185065a023402991291cca3a1c038809d230e463c7858337236e06c40db9176a31f17942f4865f0c3a18542fb858b1eba421c20c8f54a30f024c35b87a50de6206c89891d8a2ef08e47775129a1d213642f4856f01d6061404680530cbe44a4725809d2246455c11c802503620fec40d80751cbd455e8848e51036e206a891c65f0846109c8915129a1d213642f4856f0bca03ac0c280530cbe01c4894912f226a206c2118427239d44d604f80a11cea17dc741512f836206dc8d0512980e243a426c85e90ade1794029865f0c3a185404e858b0702421c89481b1000a06dc11c9183084643fa894c5eb103607bc20e84230dde3d3c3d885f70e1a47a478150bb81260cdc85d828aa1d309dc26c85e504ea09bc7598eb70d5f0a3c11a44d989b21aa613d82771da9136635780eb030a0cb4046805309b23b547338e891ed642c403880930d661ec434d86eb0d523bcc11c8235036206ec11d8eb1005e206c03085950399299e14983428d530234733807100a642c404986b50f661bf436b865f061206dc114823b216a051c0a58015000613747ab908707f63d2c1a9914d1e7637d41d5840121d23d8226cc6af065a023432f84d91da239943548eef0612299c2128429218744a47aa4a678d523bbc0db808d1cca01c4029865f01261ad435b87b30f4a1bf43a2822f0b5a3d5484383fb1e8e0d241a98579107b470479b46a9811a399403880530cbe08e401281b103760fec7568f55005e109440d80930ade15e43598f470f62430a26cc6af01d6061402986650cbe198421586a90686136441e807101261adc3d2874514ce44bc7378ec71d6e19d489a512fa25e198433281850686197c0d881b3047246ac33a8e711dce44d619b84dd187144be215805300e2024c35b87a50de619843328185068607b41638675226a44bc74084dd0f8144d633a912f066e431c3e0512f80e210ac32f8c392372431e26e8f02907b198433280eb030a0d0c215808d1c9e392c7298e510cea0cdc11c883d036246e226cc6610cca03ac0c286a9068610ac046807309b2393c7258e53036e0cdc8dc46a988561abc04680530cbe1aa41108e4f218e44247289197012616b484383fb0d6e455c72e834906a61e9472d87452381431e04680530472469401281b11b9201bc015809310361acc2b785790f623974861c69b231d1aa621586af01d60614029807101261acc3d8869b09b21aa415991c48d5310ac357805300e2024c35b87a50e8a136453386b90f2a1dd435987b10d361a9c8618675218e13747738235234a08ec3548deaa18f1abc07581850c3a1854285850908c6147428f90c71dca3bb477483d321b7161c1cf50c7811a199432f91a5049e05f44ed815d0566373a861c42b0d5e014c03880930d6e1e943a284d914ce1ae43ca87750c3a18541c0858f21863b1c28cc67509ba146428450c38856014c03880930d6e1e943798579226a410632f8ee70cea13746974a6780a6197c1f683fb004a0d241a982391dc23acc8c18579238120ce1d8843289b3197c33a830909b22f622ebc65f0bad1c4e2d68bd48d5f03ac0c2832d011a197c04e809f012a02847258e871d1239d46e58e83234a100473885d78e263a02075c32d01d602340298e271c5a391c03886af237a175c71788331c9209e42ba881b013e02548df8e32906703ac0468e27065a391c2eb8e2f1c5a08d48de86af00e2014c2f485e50ade205c40d826d051e38ca40dd0c703dd175e075832d1c8e46f471686af011a389c038805304e6175c72485e90bca15bc0f786f70eee1aec0498817813e028471985f71c85175e0758e2d04e60cb472391bd011a389c32f85d71c821c4e26e85ad0cea34d22ebc6af011a389c03880530cbe421c1fd8e3f0046007c1a483530af238ec01883ab07121d0c3a287b30f4a1a2c35b8019012602b404e80951bf238a46e38e37024605cc06f432d81d6063471686af011a389c0388277030e38a404e86210c2a0b7c029865f0c3a0cb419b88250f8238cc2eb8e490bd217942b785f703de162c72186f7210e1ddc72086bb0832024a2ebc6af011a389c0388277013a014c2eb86f70eee1aec351809307de107c21491871c81175e13b912e865b03ac0c68e2d0d5e0234713807104ee061c714809d0c42185416f80530cbe0cb40f7856f0bae17a47198e490af238fc8438e41084a024c35986b50f621ecc35386fd0e2638bc18485ad045d175e357808d1c4e01c4714809d00a61994330827d068629a48db8e490bae46e2357c1b1036e08e4717432d80a603ac0c6808d1c4e38b40c38e29013a0cb403882770c42185416f86650cc2)))) (q (q (ReplayFast.packedGroup 6 0x2340298429084e106c26c8e671de63dac7b08401030e06346fa83091d1239240ae81ea86670e0400580eb21f60234029805b0c1a197c30e86630bca17dc19984270842106c7ae8ee91cc23d3c0c3818d076e0fec7418e4306a60c241f285651e66105c0f58ba302b215745308ea88667002c2f285f70bd617a42b7808d01d643ec88480530cbe0edc5b08333107a31641c6838908d60d241a783fb1c8206147404c59a2121d143d286b7012609d421a8ee8907b014c07590fb011a44242f4856f076e2d8400585e50bee17ac62c81871dde20f47ae4c598666014c07590fb011a44242f4856f076e2d8400585e50bee17ac7388e83107b09d421c80930a2e1af43a5883c8667014c07590fb011a44242f4856f076e2d842f285eb0cbe316419984390a2e20f43a287470f4a1e5435b86cf012609d47288eef031a1454717846318c302bc077483d80a6197c1c6838908c60d3c28a883c86670edc00585e50bee17a42b7808d01d643ec884833298b3014c07590fb011a44242f4856f076e2d8400585e50bee17ac5a283339dd209d41994b618cbe1d743b087a50e5a1d1435e838901260d241a7827507f63b9a513c51f20c528463d887590869088e8bd875c801703ac87d800b1db2023472986650cc2198c1848223225a3c3c2f291f90c063bfc1db842708423c2c7818187080239d421f817d1bb605744c3422381d643ec0058ed9011a394c184865f04463bfc8438f0323f23c3c429c5ad05111a2613a8309002a005c0a683f1045d088e04680eb21f644240058ed904ea014c04986b70f4a1d1432f83b704460e241a4834f234d088e2b785730445051623586751799002e04680eb21f644243308663028a002c2f485e50ade16042f58603085a09bc4298185030e1a2450883b70665284604680eb21f64424137805301261ad43d986d71cba3d1c7728e3f061202bc0a690bd09ba08fc8ac8f3c8d1319843318603085a03ac87d808d0cca1a2472e8f471dca108c1848f3d22b210041fe843f047e099479583c314211a2633086630c0603ac87d808d0cca109c2108a5b1dde3d5418483b7080210fc6f882650d11214e13786610016179433180eb0c0617a42c0856f028a023487d91090cca392c7388e7f06120edc19984211d02100421f82651b961a2611f8a108667014c344400b866603ac87d826f028a023488480530cca198451385cb0126002c35b8e4b1ce20d0c3d2830917322e4c3a285ad18c1172e2128b608017061c0a280eb21f609bc1998a27011a442402980930d661ec4386800b0cea3bbc79182030b963ab2005c08d01d643ec884826f00a6024c35c87950e560ccc19786b30f621a6c0c28145144e002c42991ea8017023407590fb22120c2411082250015289e04680eb21f644240298e891de6061c7b590b101261acc3d8870d23ca172e11e8282866703ac87d826f028a023488480530cbe0ccc7338e89235206140c38e491ed602bc85880930d6a1adc3d987a50dae1d140a684dd1eae421c1fd8f4b06920d4c235838707563cea199c053011a03ac0a290fb04de442432f85cb18b216b45b080930d6e1e943a28c610666392c52d8e5f030a421c1fd8e271cba0d241a9846b144e0e1a630cb6100a6197c33a85d5107a061c740908707f639fc1a4835307120eac73e483d80a6197c7aa908707f63d1c1a4835310792d8632f910108562d82199c3090cbe2f640a2808d01d643ec884805301261ad435b86b90f661e943ca86d70e8a1cac19982c7216e061463090e9815e13bc0a350b7a1f619943318e79040639ac130823d1439318607591df1c813166884865f0c2a187c7388e51224a06140c380931c5e3bbc35a86b70d7202bc33a87b30f4a1e5436b86cd0eea174c7739183210e11ac24a80f706362f322e9c675015e13740a484f30a11172e884865f0442209416385cb1ce244940c281871c5e3bbc05791730cea11ac69a84dd2305172e32f830917fa19d42e585d30dfa1ecc35a809322022d8621481872185254e8438f548ba71984331822d04fe17ec5fc45cb8cbe0a2626d8bd4828b0cdc14480eb0bca19843328191068605144a990fb04de023488480530cbe198c2e58e671de646a41c78b8b1726099485f90b707de3d842008f568b97023407590fb2212014c85f85cb0ba631724a9c27f0bca03ac87d808d12a62e4c53491a903f645924a9c27f0bca03ac87d895317321724779823d23c9254e2f2808d01d643ec2f791a8828b1984332819101d60a242f2834321f6023432f8953066e318461a8b9518b208947798e510cea05140a183291dde06345b08e2e92a703ac87d82890bca09bc330866503220d0c0468053066e44248868c61172a31642ec91a88513198433182890bf513668a08f4b08423d5a196c6b301250a26144832d047e198433180eb0c0617a42c084d9065a09ac2f5869f0f4a1c448f444d980a601948ba83b71e56102c6f3432d81d617a42c0832d0bd643ec02d8eef031a09bc71791e92242462a144c6610cc603ac30185e90b0217ac04690fb2212014c33284d904ca10041448ee51dce108413790bc8513198433180eb0c06199487d84d904ca10042f485810bd60234884805304d60a2419b8e5d1cbe1084886428984d6198433180eb0c06199487d84d904ca10042f485810bd60644046910900a6) (ReplayFast.packedGroup 6 0xec423583fb06920e1a3dfd1090cbe31645ec814d015e1efa62cd1a9061238bc777867508d6142a5b0c159011a03ac87d9109107a014c1998f2b0126377c4298187030a146435b87a50e8a1ad43d986fd0dae002c0a18dfb18b2378c1008b611c2a08ec1148e9d036a38aa70ac65f0cc6021400f804b07f6103a5b0c61f0c2a0e0424a8b611bea05146e34de38c3e18541c0849500ee057c5b08e25028a37e262cc0eb011a43ec884800b107a0ccc79580530126377c4298185030e37ec75485190d6e1e943a286b50f661bf432f8663040238548938e9d047642cc6f18c5908253a7604680eb21f64424114822d036a3ac475685ad1d393856075800b0666023487d9109107a014c79580931bbe214c10085190cca1984331807704ce38540d285f90529385607583810666023487d9109107a014c79580931bbe214c0c2802b030e187c30a84950a3238541d183b507623d6c09284ca9c2b023407590fb221220f402983331e56380e04986b30f621a6c0304dfb8c3e18541c084951de638bc0a28eee9bbf0ccc046865f225a0fec6ef83531cb5214e6fd8853011a03ac87d9109107a014c1998f2b01261ad43d986fd0dae0c240a38013045208ec7014dfb90a6146404680eb21f6442441e805306663cac04986b70f4a1b3435987b10eb21b847748e71076242c4777851f0865214e04680eb21f6442441e805306663cac04986b50f661bf436b815909de214c6fd8dcf06123aa40a68013015a08a470a823b1c77012c0424dcf9ce2056c704485389de056428c808d01d643ec884883d00a60ccc79580930d6a1ecc37e86d7001644ac1848853029a3cec0098e3b045208ec0428dcf076237ba895c1590a32023407590fb221220f402983331e56024c35987b10d36002c7748e71076205746eb8a611d2200bc02f51279c5e371c71590b3224b06d4893510180a603ba79dc15d1ce239ac0da8241045138ee07590fb06663cac41e808d2212013c0238ea91bc531661a983fa90a708040754519811a03ac87d9109107a014c1998f2b01261ae43ca87750d6e1e9436686b30f621b8471d912d10a63bcc7738f331ce242dc28c86b30f621a6c00580eb21f6014c0ac8a611d2200bc2058c591dc1214e1998e3b225a023407590fb221220f40298f2b01261ad43d986fd06123cec114823b10a53cee199808d01d643ec884883d00a63cac04986b30f621a6c00283b700c1214e42983331c7644b41848e03876e373e04680eb21f6442441e805306663cac04986b50f661b5c35987b10d36002c1008061000600ac01781471cd6380c6e74ea980a63aa2429c3331c7644b4184808d01d643ec884883d00a63cac04986b70f4a1d1435a87b30e9e06140c388531e763cdc7b58f55069a461a79dc053228219d479d8f571c920eac1a6846b070d214e0c38185066638ec8968309011a03ac87d9109107a014c79580930d6a1ecc36b868b10a600a4027805100962d848a086751eae3924758834f015e06d400c4b619c8e38846f880af02be051a429c187030a0ccc71d912d0612023407590fb221220f40298f2b01261ad43d9874f0dfa1b5c42981b1045e47dc184912522820d3c8804853830e06141998e3b225a0c24429808d01d643ec884883d00a63cac04986b50f661b5c01380a9029a2d848a084dd220319d47ab4b61866638ec896808d01d643ec884883d00a63cac04986b50f661d3c8b2912b1ea9214e1998e3b225a023407590fb221220f40298f2b01261ad43d9874f0dae0e0430e861f06920d8c8808309224a45944298185030e391c057814709de0532429c3090cbe2d840c688531ea92d86184808d0cbe063c5b088531c812d8604680eb21f6442402980930d6a1ecc3a7840b16c23a048c3c5ad07e92d8600580eb00a62d828b2c00b01d6014c7b58187031a3a24724840b16c1449618483810cbe185430f84f7224a061424a91410cea39247ab846b09ba2f028a0c61f09ee18541c084950cbe2f645e684dd08d63902896c0eb21f60234894c221232e399a892d125081644a40ae85d71d1144a66f58df509ba0fde2d683f6a24b0c24332814b09ba3d5c33a8999081605f2880c61d070238ec30f8363011a03ac87d9109107a014c1998f2b01261ae43ca87750d6e1e9436686b30f621b847798e511dce3ccc20590b68a3342c428c8eeea163023407590fb1ca2014c85850b781d643ec738808d1ca2014c3328dd702fa05744ed8eef216306347178c4903d60c6c0ca49db8cbe19d426e89da9e6706140c38e2f1dde11ac33a84dd0a153cae13a91f29c7720f4199808d01d643ec884805307fa100471d8ef31dc209ec754cddf012538ee41e8333011a03ac87d910900a609d40498ea91bbe3cec72d8de30cea0c240158e3b229a061473e4e3b89ee0e0430a861f092a479c71d4ddf8d661ec434d80531bbd3aa604680eb21f6442441e805304ea024c35987b10d363aa40c38ddf1e6d3aa604680eb21f6442441e805304ea024c35987b10d363aa46ef8e7c9d5309d441e808d01d643ec88480531d5206347328f371e5637c2754c275107a023407590fb2212014c0c78ea91c76371c7138f2b80624532754c08d01d643ec884883d00a609d404986b30f621a6c0058b611cb6377e0188c598756017a5b0c30903d605741038dde907b0ccc1c080eb21f6)) (q (ReplayFast.packedGroup 6 0x31640a58f550cea14242478f5308ce2f32284c10f00ca061c075800b013e0254050814518b245640a58f550cea37ac7a78f3d21f6146418483d3175a102c1e18f2e8297043c032818701d6002c04f80950142051462c90fb0a320c240c286210c2a187c26e85ad1e8e052c7b28bc711ae06840d18b9317be209425082d905e62fea0a5c00b0142061c7ae80951be20f4c5d3840b07863cda0a2c5e523f20cbc7a0410f80ca061c0c2800b0142025407590fb0cbe185430f8381092a052c08785d306122f545e08bd90bae16b433a8509028a391a2ebcf6b08d639222e9c61f0c2a0e0424a865f1c5e3bbc779846b0cea33ea087c14b0c3e01940c38615030a0e0424a800b0142025404f80eb21f608b41998309028a142426e810f1e15051686881451be210047ae45099eae3d5433a9140821f03ac87d800b012a02840328187045a0c240c28333015e052c043808d22120d3c26e8f6b0b5a043c1008eac8667377c6e384011c8508b67778dd71dd213742008ee68297187c03281870c2a06141c084950016028404f80eb21f6197c2f28817029608b428485f7233a0ccc78545098cbe3d741fbc309066711ac5e0422d81d643ec005809f014217940a58065030e0254197830904590cbe2fb8ddb1e161004863422d80ca061400585e5102e187c0c3861507021254050809500b63d746f784dd08d60edc7a78b9d080a0f920a5ced90bee3ba2032c00b013a02546e580a11d0610047408065069a102c73e40658016027404a8dcb01423a0c2008e8101d643ec73880651d1216b404f8e75010e023488485d706123a1c0c68e29015e043c1008e6a821f014c01781b5141208ba032c00b013a44d42f2400b81d6023432f83330016397484391f92259002e199800b011a03ac87d910900a608b40328185030e35c442980930d6a1ae43d987950dae1bf43a78775021e47e432f810f210e052c1fb81eb8d1239220a5d1831c5e3bbc2e98ef2821f38fc3448ee480cb08b4199808d01d643ec88480530cbe043c0c68d7100ca0cbc36490870a12052c36b87b30d6a024c4a9830917b22f540f585d91d11052e184814a8a1303ac1998d71011a43ec88480530d3e2d84049432f80ca043c0c6822d0666023407590fb2212014c32f8159065e14242ee908712a602bc1848bd917aa05342ec86d91d1220f43d2815d08321a346fa8f6121f247922eecf4b1cfe136420f815d22b114260ac832f00ca03ac199810f1ae20634116800b011a43ec88480530cbe024c35a87b30dae1bf43a785090bba421c1fbc3f70d1302bc184814c87ef390434483f68bbb0c242ee432f80ca03ac199810f1ae2063487d869f065d01960758333021e35c487d91f91dca1b241848064821f03ac08783331ae1043e35e80eb00160ccc429822d011a43ec884805301261ae43ca87750d6a1ecc37e86d72212063c087814b0292005418486b50f661d3c1f99182821f043c284865f061217745ec8bd5210e19d48fa45099d1242d4184823b029a004c114410f8cbe39c46e78eef1de619d428481931872043c49346bd81d6002c1998853011a43ec88480530f7e1d843968d710b971af4049422d8666002c04680eb21f64424029865f045a06140c38d710a32214c18480930d6a1ecc36b85cb210e43a46efce4709ba390262ccf6b09ba20f22e5c2071e2908b619980eb0cbe08b40c684ef1ae231646ef86c9210e47e4184895303d6172a4a9ce49084a39020f5c05303d51b260c68333011a03ac87d910900a639fc71f8953015e1b226efd0fb1dca47e434f4d7184ea43ec77291f91e553166277822d031a0ccc04680eb21f64424029865f01261ad43d986d70dfa254c84391f916c231640a38013015e08bc8858e4898b308b4277830916c31adc3d286cd0d661ec437080eb21f642c473849539c7e3b940578d708b97172c744472b8f4a1a3234fd183084a3bca032c3330016023407590fb2212014c2f291f90bee3b947a083c90bba1bfc3d280648bbb056473f815b02ba38646f38a6121664494750432f811a03ac87d910900a6024c35b87a50d9a1acc3d886e10666002c8c18e711c5e3bcc85b8a6122c108b6046822d031d019634f8064845b03ac005833310a643ec28c808d2212014c32f830904ea024c11686b30d6a1ec43d987590dae1bf43df81470006004c114822f04760cbc7a38f6b210e47d2197c08d01d643ec884805301261aec3bb87970d721e5439586b30f621a6c199800b0c1a187433184dd107a19d41978335052a08042f580610ace17742ca8bee90a7197c42991d31e8e47ec4a948538bca47e42fb8f47083a3d02116c15901d643ec199851904ea0c24046910900a6197c04986b30d6a1ae43d887b30f2a1d6437e872b0f7e214c7a38f6b1d0e421c0ad815d1eaa38846f885ad216608ec116485384ea0c2432f84dd107a19d419788531cfe421c2eb48538cc2056c0c98be511ba14f408f81151c2120f632f90ae8f7f0ccc00580eb0bca47e42f585f71e8e39fc8bb8f408a33460c26e8eee866720f4199800b011a03ac87d910900a63cac04986b50d6e1ae43d987a50f2a1b5c37e87450eea14646ef8853030a061c3df8b6118b2051c6fd8013015a02bc1148df9047608048838e2b0482371a62cc187030a03ac87d808d00a6197c8d483091e663ba47178eef1dce) (q (ReplayFast.packedGroup 6 0x197c18481b715fe2c340fa850101ee1bda3bacf4f070206140c68e811e563d545d380930d661ec43ac8b4507460eec1e28f2f1ea60d44284c47f073107ae2f286af0c4218540f582df0bd215bc2f287ab028a01c47128509030e42bc39583090eea38b47658e6f00aa02bc20c80a501261ad43d986d7028e05645a7c28f1c291dd60c3800b0eea0b2c7b48d8a9687150428a4775836e015c2f4856f0f56183432f861d0cc62c1c57f81f5081e0fbc37b835100961ddc35d80931dfe0f44107856706fd1cae0c380711dd239c47598e2f083202942ebc05705962fc22c7c4c30a811426310861503d60b7c3d581450016198c30f818f215e14246f79061007e103c1e8835120de123c1cc45098bca1eac0ce82911c2907ae2f286af031a1eac0c28145070201c471281eb06660c2410f858f1da206dc284458f830a199433084dd1bde146610983408a13015c0c681850bd215bc3d5918f1d0e3ccc7ae43338cc214fc32f8ee91ce21464777851f169e34941948bce843f198429f800b0cbe41846dd8db51b22147c5e741eb831a1eac33081850a7e188430a810b05ae084c00590611b7636741848bc0828b18548c9861d0b1e18840f58ec71eae457c5b991931eae457c30a861d0b1e199432f8185031a3d5433a81451a5e0c240a18ee713e646940be41eba3261aa430a861d0b1e136489b80710cca18845e382df0666061c2eb81eb043e093c8d28235047205f411d81b10a121dd47618e2d1cde2d84746834f015e057401a809700321cac03c4775859638fc7148dc70af2025c40d45098a12456c2ba85098cbe2c145a9814312f507ae30a861d0b1e1dd40f58ec31d660c242d685088baf185430e858f0cca197c76a8e491e960b2c2bb8b0516a646a40a191a502fa25ea199c6210c2a2f1c16f919306662d0c2eb8234978f18548c986650c4219840c2818d19f6084c16b83411dc237ba5b9c2df1c820b2c5828b7316f20c2418f85c91dce2c645e38b7483d70b2c0f583091c5d1dd672383090ee91efe0058d9d06121efa5a1ceed1ddd175e2eb8ddf2161175e30a861d0b1e197c2eb8ed51d863b4426e857316a5175e30f8615092a197c26d8b53168615d42eb8f4a99f7185430e858f0016197c6cc8dbf1b5a418467d8dbaa1630a346f7472b8e561aaa857c663082541068a4807c81ef1ddc36880f69ed3084c71b433b9bbe1c4c6f78bd906763c9a6efc4dd1bbe0b2c7684f6192da2616191898483d70b2c71f8e491cba07aa3dfc00b1b32362c3df8dbe9d233a440d981ec9eb7197c77785191e7719d45ad4e478cbe187430a8ee50b1e391c26d8b529a63188430a82df0016197c6cc8d8b20c234c270cc15d1be92ff67b586611e750cce1848e190b5a2ff433a83329c33185430e858f1e963dac26e8e189e7714fc79d8f60907b16b441e4f4189b61c4a79dc65f06122f645e7851f1d11386632f830917b238645e94f3784260b5a799c0a510353cae7a780a51d013bfe0058d91014a36d2776cef30c3a1854772858f1c8e4102712c2751c493b8626e8f229d5308a400981b7029a3b1c26e8ed09af735ec2f046c58f2a1b12750c3370329397672e8e489d3b3c0c76c85ad1e1d3a0e13a826f1db139fe37a90c09c87185430e83810b1e3bbc7238e429cbb16b47174e479de615e47594e439de63acc717867505962de2712c2771d6528460498a110d653886875869a9c3315dc76a4dfb866e2e2a6fcc23f142937be3e090ca9bcf0cdc8654de385de0b5a6e7c6750bf617bc69c4d718b0e34ba698c30905962bfa67dc6750af234ba643c6610cc646525fcc65f1a7234c42ea8d2a97b3197c184867517b11c4e32f8f471dde3dac84383090e263d5258dcb1b03312f0632f8bd9179e13f45e04bf1a222024a5eac27321812f1e148823493b705744ed474f8f661d3a5d3c65f083a1064861406180a6024c35987b10d360184002881a96c33acc8d28dd29413469420949538126444c07748538bd62ff42e78816907b205c5fe85cf17f1205e8a28bf28f7f0b2c3bac5ad160d1dce1de84328d9319943308eff030e39fc1a186bd866e2e4a34fc4410c05142e038850a8d1b0cdc4cd46898362206a2eec2cb23ad01962ee80651dc917761c0842100ca3b9a2e9c26f04ee3ada285c0af059645ca284c57317e10cce7688f6b0c3a18547a3858f03d715e45f8414b805601f20a2cf570c3a18542c7915f17ed043e6f5826501d708fc1c7408d8cbe0fea032c61d0c2a43ec8c8400b811a002c04f8095014201947298dc91cc210043d5912c80cb002c0508095013e03ac32f8065030e043c8ac814502960ccc0f58f551ed60c2438941eb828a197c2848bd90cea051432f850917b203ac005809f0142043c0a58065030a39247b081eb1782119c27e8f690a662f3a0f5c08d01d643ec884814500ca0614199800b013e0284087814b03d61b643d286cd1c9202bc029846301dd1426184833381d6002c04f80a1021e052c0a28065030e061487d865f1dca38bc7778ef31dd219d41998cfb08ce3bb41e98c8707320d441e18ee0866703ac005809f0142043c0a590fb1de601940c38eef0cea061471780af028a022402984630a161dcc3d286cd01dd052e2f291f91dfe17dc7a0414580160254050810f22b201940c38185013e03ac87d86150c3e14641998309028a) (ReplayFast.packedGroup 6 0x185433086631b423adc71991b500ae02bc0fa86030b161bdc82a877708c61b4407840f78cc219941a18025003a174c038861d0c2a198c0c7822d01ee180c2c583d520aa040403640f7801636ec21180f6845b0094005861d0c2a19843318da11e161374301858b1bde042c82a40f7801636646c8916700ae0cdc85f40eb828a188430a85e90ade03ac7638ee7045a06140c382df1c8203dc7aa422d9dce06dc114c0571e063a0419b80a3236d03ae2f285e9028a188430e86150cc2198c30f80eb030a061c16f8229045a0c24698803f0c06162c83c83d5213a123c03681a1034637bc26e8ddf1eca2c2c81e8afc845b061c0c2856f0ba63acc7778e2f00ae137405782cb0f820cc40f94229828a08a428c86d7215d08a6332866304ca188430a82df0016197c6ce8ed91d663bbc71784dd05960cec503821122c503ae2f285eb0bd215bc0a285d300e2199431086150cc20d0c116818d05be37bc075871306121efc41282291cde4554716833723d201545c9871507de4312114c30900e2015c0db91310dee1bcc3bb87a50d761bfc117822907de08ec0499147014605648d98e28904b174c75b8e33236a015c8c291308f7f002c6cc8da11b22362c19b82cb15ed1c4e0c6871281d7198433281450686188430a85e90bca08b40c682df1bde15bc2e980710cc609940be871306121efc4128e6f01d6374a412c057226206dc02b86f70de61ddc3d286bb0dfe08bc11483ef047e462404947bf8c42185416f8eb71cea46d441e8dda8e27174c76c8eb31ce238bc02b833701460b2c84246b98cca198c132800b1b3a1ae46d0422d8cc219940a283430cc61c4c3ba89930612180c11688251da213743df49938cc219940a283431d6608b40f547f9814e107404946fd8cbe2e2c5cc800b1b6219847aa850109f62e245c683330a79043e7738f030cca198c0874519861205142e980710cca197c33182650dfa146411f8099142a1fe450c84dd07de3b4404981b723591bf6005865f20c237e46c146d78612197c0c3800b0cca198c6d08f0b09ba0cec096821104c23a5450a82411bb600fc883905720f2383477d8f0908ba2ec235cc00b1b2203ac6c146b58d72024a116c0570cc219940a283430ba601c43898775045a0c2441287bf09ba3a1c19b80a317260fbc04986b50f661b5c37e8ea9047a3ab41088f228f7f00fc33086650686183432f86210c3a1854331833b1bde2e2c16f83370236415c108856b1cfa1efc7354825807e183432f86210c3a18543318f0b09ba0cec6f782df0236415c1088efb0ad63a543dfc55d17a108b601f80770cc219941a1842d0ba601c431086151db239c4777822d0146379c211833b01260b1c16f86b702361e9403686f307aa46323bac6650cc609940be877506121efc41284dd1d0e03ac6f848258cbe2e2c50a8337047e372a3dfc65f1cea376c785815d09ba262a3bac65f1db2375c7388eef02ba0cdc26e899e8e27002c32f8d9d1b42364483083091bf51466332866304ca197c6ed8df109ba28548b182110677199431086150cc20b5c19f8dee866712e425a806c83d7198429f865f1db239c47778ee9066e137428f8c2c828b002c31086150c3e051472f8d8d1c9e01d402b827703d644a4733824f234a08d411c84251c9a372411d801d006a410404d80971cc2296c72584f70cea061483c82df1c4e398c24782cb08ce2d320f5ce4f04ee015c72f80750f5617a4730856f08320ccc8d282391b9206c40f543339cbe1eac73084190bd215bc8c98e4f00163634310861d0c3e146404d80a51b92392c01f8333030a0cea28cc27700ae455a19dc19b02e601b410780c30726071c01343338bca1eac5a741eb8136206a0a2c145001636c41098f18828b07ac35481450c3a185419d81870666093c8d28239004a14643ba8071001636646df8d911b2a360c02b8425006a025c8a645198666469485743338676061c310861506660b7c0f586a9028a1994306861d0cc21efc38983d50a3200fc107806d0b0e084c82c839f057a0d040118477027203940ac8edd061220944bac5ad235d209676a8e490e57015c8d945198c42185416f87bf0cca19840be872b061225d42d688250a322e4a4baced51d1237d472482cb107b05744b6472b8cbe3acc6eb8e2f1ce20b2c0ae84db12e91c4e3df861d0c2a198433185f90b0e1c4c184883d0c3a18542c386610cc617e476a8e4905962c14584840f0b320f4457c47139de63acc2ba872a8677188430a833305be07ac0a283810c3a063c19d91a50472009485787130eeb161c82c47138016197c6cc8d8b1b7e41846dd82cb1e750cee38983090676276a389cef31d6638bc1658f5a866707ac0a28381030a063419986af07aa450c3ba801d007e08e438947758c3a1854036810121b51c4e32f87750612264c3898bd913163864744499389ba31647438df10b5a05744c949db8cbe2c1c57f85ad18b11dd67798dd71ce2276c77746af801619946df90611b7636445ec8d9d234a05f44ed8d82866706340c281eb028a0e0433186af0eea28241998f41161b13745ec8bfc8eeb188430a8f368d5f198429f800b0cbe36fc8308dbb1b6a364433a851f1a4907ae0a280710f5617a42f2856f0bd607ac763805704ee1dd472080af05961abc0db91d503e91abe3578ee681ef0b2c057827700ae))))) (q (q (q (ReplayFast.packedGroup 6 0x43ec741860d0cbe188430a86630c3e136410f820b040a051415e8261228e05ec35783df00d610f419880e28d5f199407580f721f63a0c330834301e2019414484d9043e198c1028261228e082c30e86150b0a18848a182d9045a0cec8f18e89071f08f41c7421f861243ec884861d0c2a082c10285850d5e087c2f0c6650cc609947878e8922c60e3a144c6610cca0d0c87d8e832212198c76c8ef31ce2109405183370bf617bc41a90ba83d7019407580f70cc219941a180f121f6183430e866303d60cbc10582050ace0a24331840f07a214661a8837e85131884332860d057a198c130832f215e199432f86150cc2198c30f9147081e05ec144806b07ba038c2a0833181621462144c66502f6197c30a86610c3e01b48a1812909222d0a10fc5e10b5a214a0f5c1eb161a0c247858e87066e0cc2032c0eb01ee1984332834301e243ec74191090cc647e410f85e50bd217ac144806506120cbc0fd820b040a37bc13086af0d721a242f0c5e10d7a39d404c8dca8d7b028c04b8dda8d1310fc344806c8d7310841f786c88d5f016478a46898cca197c30a861f228e05ec8a18441025214622f0c0930d661ec435385e11cea3a546ed815d006a090403c45e1a2c642f2197c663007e011420a40659db239c40328ee50146016485d42898bca17ac2f491f90cc219941a190fb1d0644243ba8077031e07ec6f784dd065e3a1c7a391fb066e028c02c910d0476451c21f9142843f03dc64340f1a1f6002c6ce8da11b221ae418480f1066e47e464385e51b5a10fc2058b85075236a207bc0eb0016087c07b80eb04120a2228cc4910a290cae1ca8490851343ec005865f1b7e36742d68309051103de07580f70bd215bc2f285eb23f21eac87d91090cbe14647738f4f1e563cf413a805908360ebc04986b30d6e1ec43d287590e8a10e4195838c8a3303ac2f4856f23f21eac87d91090412002c6ce8eff1b6a36b413a841900b20d3c1d7913c81ef03ac00580f7043f08246d840f781d603dc10486ae828b3c8c26e8edd17b23c9a07bc0eb21f61eac104800b1b3a0c2410f40eb8a32061c28c80eb1c9e015c72f8075028a174c73280f71cce19d42f08e571cce394c0058d8d0c1a18743308663025a084426d8e4d0bf6159c72d85ef0aba35a22f0ce671cbe01d4729800b1b1a198c73080a70ff217c435987b10826103c3ac803f20de41c428d8e6281ef178472b8e4f1ca63994891800b1b1a174c09682111c9a03dc04c8dc9007e01b41ea919281ef06cc07b45e19cca448c72780570ba6394c0058d8d0cc2198c73080a71cae084472686030366206c2ecc56f0bc114660758e4f00ae397c03a81450ba6394c11086650cc20d0c7258337014614648948e67084a024c35987b10e1a42fc8f4823b0b8e1a2411b451981460cdc7278057044214641f78de7058e421228cc0750a3217ac2f245198146015c85d40f780ae03da26dc04520ad03de50f881a81d703dc0c380ea86770c244ba42859ad2164c6ba40eb81d605141428f571eaa19d47ab8f031d8e187430a86610cc61462142c33b01ee03ac0a285d9050a136c768861d0c2a198433185fb0b0e17bc2ba9117102e0c7c6ba44db8c3a1854330866309b5176631086151ed613746f7818505bd0cee07581450c3a1854330866306763b1c7818f571eaa19d428cc5fb0b0e17bc2ba8d74867719840a28665067e03dc075861d0c2a198c19d85191da2136e2fd858709b5146619d82850c3a1854330866305d217ec2c385ef0aea3f7440b44db8cbe137433a8bf91a6a171c697433b8016183432f861d0c2a19843318dbf1daa3dac10884dd05d217ec2c3856706760b2c0c28e4886772d4c5ab859116a10a167878f0b09ba19d47878eb70cbe187430a85751ae1050e11e8a1481ef03ac0a285d300e2199431086150cc20d0c07b8ec71e063d5c7408057066e028c0a18f55031a0b7c7208a6905962bdc59083090bb2172477391bb221903de0a280f7031a188430a82df0cc219941a18284845b3a748ce91ae81ef19843328145068603ac005822d1b423c3c07b8f0a8663197c5c58b9309ba16b47b541439d023d5c038865f23a619d40498c3917321acc0a187b10dc20652142c4db1bdd08b63308665028a0d0c075822d06620a1476a80f71da10cc6330865f0cc63a2474384dd1b9d0a1633086650686197c19b828509b630cc61c85c9222a30d2142c0a300ae174c0388f6b23a61374049833b1bce1adc16387a50de608440f681b31d6108b6005865f1b7e36448308dbb066e19d461c41ef80ae07ba114c6650cc643bc11a40f78cbe188430a84dd0cea0cec6f782df0236249a078c00b1b7e36746c885ad06121af2075c663028a03ac11c80f10362009400e85d30c42187430a86610c3e06140c385e90bca0b7c2b780f70c06162c83c848f20a903de0c38185001636648308dbb1b16015c3e081ef015e0b2c19840f181d608e40d8814501e208a476340f18cc219940a283430cc603ac11a8239037609a40d88025003a08ec2e9861d0c2a17a42f2856f0bd603dc0c680f1045a180c2c583d520aa01b42318477042a049c2058083050a39bc7678e071d7e0cdc0ad83bf13350a1602b81ef0dee1bbc3bb87b10da21c34142833718c238a2116c00b1b3236448b38057066e46da078c56f036200942e9800b0c3a) (ReplayFast.packedGroup 6 0x7c20fac05703e907ce02b81f281df015407740f380aa03ca07ac05501e90fce03a83f280f701bc03d422f80e608ba110c62b04411bf63d687a28def1ed438246f38f4a1e12361c7a50d850cb63d8832c8cc71ec433146ef8f621d32376c7350e651b9e39a87268daf1cd438f46d58e6a1c2a367c79d0f211b363ce877e8c131ee430446c98f721e2a35ec72d0f311aee39687888d731cb43bc46b78e5a1dba359c72d0ec11abe396873e8d531ddc3cb46938eee1e1a348c7950ed91a2e3ca86e68d0b1ecc34246898f661ce2343c7b30dd918263cf860880331a4400c46858d160062331c68700310cee04e80530675197602b8bd48cb702bc076c05501d91966315865c8caf18ac83946558c5641d22b3c62d0acd0b0631782c0858718bc16144e38cbe138a272c65f09c9139e32f84e689c3197c27045658c5a15922b6c62d0ad915a631685688ad718b42b542bf8c5e0afa162c62f05890af631782bc8bc318ac32b45d38c56196a274c62b0cb1136632f84e889af0d641cc43f1808a41ba005c00b1b710fbe0058db0871f002c6ce4345881a19ca19ec5bf0ce50cee8cc805c866301c4056815b028d0cbe34286728593092c144c71d045b1e7438442298cfe180a110c4bb0c8a195210fc26f01460cdc14141eb8b86103a0a2c057059631220a1c02301c9043e13b80570592430437987a50e5103de1a2866b067903c627e8a4281d71cb43ab40938f621b52032c1431e32024c0c18064812701940758143022601d40a086210c2a062416c82210cc2199419f8def07de024c87d82051d0603c47418ef71cf201540518337220a42fa078c075031238a47198289066e08b2049c0650282188430a818902860b64110866101d6199419f8def07de044c03a80f7021e174c078818b043e3bdc0f58e7921da028c19b90bf01262bdc35b82250f4a3824366814483d7188430a80650312050c16c80eb0cbe198c30f919b016608a4209841502ae136c06b812903d6123c8c9835120a9087e0c48e291c66028c411414380ca060c03280eb0286002c6d8820b1d8e084475281b30ba606247208055059607b437787b10e1a188430a82df1e06050411086650cc20d0c74080a3066e2bdc1418225047645b20a1c21f041608440c180f18cc219941a1818901ee188430a82df043e01d40a082210ba637bc1f783f1051203c473a8e6f1cd60b2c89791db0dee1ddc35d8693012602643a080ab028503c62e9818901ee03c48cd832f01460cdc04990bf0d6608ec3d891470dc205640ca40f18d7a08a4078833722c642fa078cddb1d2a3b6412080f0865f03dc75b8e0d1d2a46d40d990df02890a260c48e291c6638ac0518337217e08ec11e82351c5d087e03a81410442062400586650c4218543308da11b16060c13780550686459c6c8821f066e08d487d823b05be42fc1f78de6845b43ec02c88311c7e47e472e421f80ea06240058da122ce362c6c88055066e087c6c380ab031636ec21180930d661adc3d887a50dc21b340cc80ed01de0b1c27c8dee843f002c6ce8da10cca197c331919b1b06099411f8a230316135c6dd4145815603b2075c00b01d6081c1048da4828700e400c40eb80ca060c075410f821e38da089c00b1b4903ae03286210cca183432f866101d6044c109820f057a050c11a91a504720a3c01081570316060485780e300d604a429e84448287183433080650312188430a82df01d6084c32b81450cca083c15e83410d52050c11681eb043e01ac09c8f19031203dc0a082211cba043c75d84410992118c07a86cf0f2a1bd48608e9083d7185430e85870226050411081890c3e02cc0c580e300d604a4247839f03d6447c793422d8c3a18540758587041e084c78c822d0312050411086651cba043c75d82890302020c14a4289831203dc32f815722fe062c01186cf20b21e5473f81ea843f044c0a082210312185430f806d07aa0f7c2488f190cbe10f428a821f03d508b633286632336099c14a421f8b5a3c9a089c0410cca197c08941eb9c863b920a2c06501d61eac1098d7b051e08d40a1c6650cc20d0403281890c42185416f8e251e3237bc0c480f702820884331807507de3b7471b810f0826466c75d90c10dee1ddc35d86d1012603b40558dff014a3872087c2cb1d7503de02a80571c5903ae0a082210312002c6cc8db11b22362c02b827700ea0b2c0758dbf084a16b46ce8235049e469411d8d951b06025c078c035208103ae03a805700161eac6da8eff0832024c35b87a50de6287c0fa81b1036e08e46ce4065801603ac0328d8d0416395a032c06501d643ec332866301e203dc087820b040a098478c81870612197c77b8f2309ba285411e8e98821f03dc18480f100ca03ac87d800b021e050c1018da48287002c6d086650cbe198c6ca82610285043e005906c81ef03ac87d800b1b3a082c76e40f181d6082400582071b490196330866501ee0d0c07590fb0016198c0328db11e063a04773810f066e0c2401f8b9917261bf40788f570b9217ec5ca40f1807e43ec332866323f2321c2f28689040a0982032c6610cca03dc1a180eb21f6188430a866301e201940f58289028a0f54105820504c2087c8a3914305b208b419d8e89071e3ac210fd0fb0cc6178420a833b03f641720a2c0eb01ee1984332834301e201940f58289065e)) (q (ReplayFast.packedGroup 6 0x1b2438b4e5d914e221c06489029cb719fc22085409caf19343144e538d06420a727c3a107cd393632382f109d1392e172885e9c9315342b24e4786e60dec0134e4385f601ac09d4e41a02a3dec1d590189c7f3ddc7f783ab1fe138de3218e28903320643c04e3383b20b124bac97500bd38be18682bc9c5b090c7d44e2b8c861782714c67d0bc137c625b8df09c4f06b41a34e2580d604f270ec5b90ce5386614986029c2b07842b34e0d897a123a704c6cd0e39381e38d88be9bff1ea438c88be9bf7089418585b10d9e1c926fcc02b168b10845a24d8d8c5e36326fac43d0a8137c632284e8838b45d486c80ec8387070c0e286289bdf15e41c64de781ce0fea6efc2770d1d376e06c82c49ba7010c0364dcf8b42167464f4c978b2e166c2c98c969b9715142af4b958c8a2e526e4cafd070d371e25886b70d492df626e83f294d708fc03c8a6b16f936fe36d8dbb8d5a01ea6dcc0af028d2e5625b8b9490d300d44344db598a201e26d8c5bf0ac91dde01d87769b5b117425646c187821174360805e9a6b02ac0578f888d831b040664bf18d0a1a724a9c05512a52fa60a391b101dd2e9e0288026972b19ec848486f825e01b2436c5530c9618a2435c4290ae60e22434c24300fa4474143486188ee0e7a07ad11b01e9217e1518315057d215e041818085ff0bfc15f482f898a1962410c3030ca9202e06b82be8ff7076415e47eb8cfa19ca073c44b09c50386073801b01c11f463f588570fa221b4315865f10421fec5f486728ff721a4435882100de01cc334880b10c2170443787fb0f261b5412487d110da09f413f882f06060cfa405c5c30ff62e9c334886910d620843e8886d00de01cc3c986d50496092469a8b95039609f4417885f101606ac17c834690d3208432f87d110da1efe31586790f7d2086038807500de01cc3388317062a1fec405882105360c2c392822d0d9e092c0e481cb10c2159c43485430b692fa633d8bf097ab0d641cd48498cf219ca302c6050abd210e2dc860290331b5c158456b8c4a15aa3e8c8690fa221842ce886b0b761684421884917321e4c36a806f00e613c442f867f0ec209f41478be88fa31f443d48723172a217c40c87eb97aa1faa69ac06f00e62f42437c86f00ea01cc2dc8d3510d536a617b82c49b4b12ac3294da18c9a12526cec64d05b1366634082930bf51f463e8885f10de18c432984a71091365618681e1058936460c385389b1719fc3394c5980d604fa42ac67f088615023e8cc590fa2210c25488488fa3316424b85bf087a0ddc2078849093a21546c587d09b1b0c343394d8b87d60f842b2856d00860e442a883fb004e143407e90769b0f0a8c1604d838d921c0a40cc819104135ee0d4853a9ae3193408182d89acb13dc2714d3590d216ce2e485b2903321bc038807306160ca414d8819063e202c41782e1062a1a0c698c1ab068133ee2a88026990f19c433585f898c301ac1f54c59a13621ba624c68105260d1a61cc377082d30d63d48652986718b419e4bfd8d0219ca5fcc5510a9e009a5f8cb9510bd2fa612487fa97b3067c29f4bd589ea21225e8c27f0491215e42b84ed10912f1e36a824a97830a6c1854ba78b7e21a44308b9980ea01cc5c54b9589e221225c9c28d067d2e2e2a285b49713015c3a4913b219e1a3c00781ee96e701d4212832c96c319c42074b5386a235925a8d16b07f52d3e8ae8742968b0d3c1db8afd07112d0e88186a69643058403c4b0d8062027c1e1805e95fb388402f4a698bee178a52dc44b09c1290e2e184149447130c29d4a1f859603b250cc44b0a1a138250ac351090a0e62504c46701e50b4e23f83d3021a0b4c1cc4a07810605f237fc02f00bd197601180b5016e0e842bfc57b0afe18a2117c1b704e60c2411786ff23020b2c32e42d3859e0b4c4edc35d06b618a24cdc07304ea43924c9c315057925d686b81ee828b0b2c0a290dd03d9214e16580ab0cba437407642cda38e0b3241ec0b10222037a41ac6170bc120c615182bc904b0f5c036482380560ef440dc72700bd205e35984388ff30254015805c8f830c240a347bf8b7619ca3dcc0df01ce02d415e47b58a4610ca3d9c34b070d1ec601480628f5b065c3d2c07b22ba1b8a3d1c73906fd1e7e0f7801707111e7636186aa8f33088c219473fa2f61b0c88c873f00bd1e5e393805c8f2b0dfc2df84128f23148c0cb478b81de41ec00c425d84ba096c3394789a2061afa3c3c46b01e51e1619690e28eff00840f4477981a60744013477788ba03323bac35107411dce8bd805e8edf18bc31583068edb182438b42638aee0d2c1c44229887a08a212fc2630ce2097a3b0c43f0c051d5e024825b02ea02123a6c02101760afc0f4474586ee16fc84485648e8345ec37d473f819a126c077473986ae0d54314473580ba436432d47338cf24192396c2b90e53013407147278d3a1c7e8ae807a85bb193416b42d585aa186c16e471583e644e41c44143803e050a389c05710351236246848e8e1b01cc5f4470b81421dca384c26f23d1142e13b850a829701bc0a5422b84e608aa382c62b20cd0176029805c80c7014c031405f80a6017a0a3c071028d07b602b81ec80fb01bc03e414980e205220a6c07102990e2e02c838a871301641c4407980de01e21fac07507e90e1e02c8386871b01641c641f180ae) (q (ReplayFast.packedGroup 6 0x42928a1c209050145062808cfca27315440e985669c1338246e5506d8b7241b2863c5b9218d38663408e189383270427584ef1385270665f84f3138143262d790c91cfd43a613e90e8a0ef41dc60a5137998e13ac668512f998213ac66550c1a1824324897513589ea27aa4ebc4f509da13c44eb513180a20dfa897c5d50c7219da61ac2990f4230d2896c4f109da348a561c4ed09e22b0a692c4ed09e23492895c4ed159544a6305860f0b09449e2248608a24b13f433b5123841a180a4bbc4f112ed447e2538acea23b13cc6684cfb8ada159c1be8cfaa2370a4c19f4e099c120ad288bc4f319a5445625484a71365279627889e4a22712fc3229090a22313c46214d5189e23542886c4f113c5442e3be8719056a0ac422f8604a213072c851d0a32085268627889a0a20f194c3d4877d0e32372c22f82b492bf13c44af51058cf2436a87cc64d0206123a877c4410a7d43a60c88338a1cb110429c50e3888217e286fc649072a122a86ec43f0bf1436e32382f10bc14276260909ca1af162410483e4a1a306b429e50cb839617f614c82b086bf0d7c2fe50c78cf217e2862c49d094e33f2861c1cb056943062a385d50b5d42fe0c88f68a16f0a3c85b4d0d9a86126468650bd8c92161285dc3e1008a0fa285bc1dd04c142d624e89cea1470a64851458d8b1a194a858c59d0b422a9a857c59d0b4226e2679c4fd19e5329e2ce859f194d421617482d4a1070c3c3f550798046007c071507789d6305a83ac62b0cf619ca839c44d004d1dee3bd8652a0e30a3c134506f86c20fea836c36106a61592833c44f004d418e25384a9191939261bb8e48a0c318e42e78676a083410467350578c861612820c5cf19bd40f638d82b4993f17242ea8c9ea05b17242ea8d48a05317242ea8ce09fbb13ec27e8cb09f8f03244484fc5894212ac632458d8b1a1ea27d4c44f0c5133fe2808cfe9f0734ec6bb8caf1a360e0c27c90329f03029c5084f6b89da3472424c62b10913da633f853e9783182c33947eb8c561faa51ccbc1147222fa7b2c5c719c916de2a385d50b6d2f2618f8bc89df73bec6524e899d12410a7aec43f06ee0f927adcfc70cea3f127abc37d082d3d562cd8d3c81eb015407a4f5383ba15b27a7c06b026d3d2e05980e49e8f1294253849918f93d06252849911d93cf625088fc828f10940a3422b84d608aa03cc26f00f11de60ef877885a7047c169474d81621d32754c0971d51001e05080069bbf015c6ef4f3b813a065a0a2c27702893c2e31a8f0a9d6302b47584035806a45a2342c0570d093a661db8e989bdf10a46f74dcf8b26373a75fc09b00f52fa60578be8964300cc59047618b761d82411c09b10451c26051870890170c544054e5f80663afa6cac2f51b29052e04a814a8e0b19ec3824e5180e201d472f807322de3942725c65f02ae008c1fd80649be319ec6f84bc781ae392a406c07100e62f02403c47716a520160e5824a90072e640e58bc70f251fde3fb88030b76203c2df859f10111fde334880d0b76203c2e187f704fe200440288110b7e1674404480586061c1440384f11009203603780731e76203c2de85b90fee20344048b990f261b541244f3b80ea01cc4068f3b0b66204a79dc7930daa01bc03982490b861fda79bc01b00460dfa799c6250b153cbe31382da9e57436402f4f2786960e2a791c23d043d3c6602680e49e1f16742cb8be69e171274224846e9e1321fc43e84a9111d18fe31f86350c7635da47fc8ff09de21fa781c59f0b32168c6ae4eff9df6328c2e38ca89df7173c2e48c9c9d0f23e42cb88f299433e041db8e86992f16442cf859d1941324e64c8c9719253bde08e83df0d513bce0d9827703d920f6020883c9ddf15540134eed807a0eec2ae836a9d230c5c33f8e909dd306e40ff4ee784de029c2f990629dcb007c1cc475387e61d4c0a44ee18c22182c24a4ed989c60fea34cc6990ced3aa60198ea89dab1bc40f74ed182c6065a4a9c0a312a514c629886729d9f11ac0774ecb84fe0ce2763c20d0acd05d60ba86728ecb18d43b2846c9d870f0c7944ebf82c23afa342c073036e1a1275fc09700f53ade2dd85669d67193416f4eb18066057c0664ead8d861b62754c1610f591e7601980970f390d1629883448ec716e472446b98a0e1ae436944618ec6118234bc697086d3a960d981ec9d3b18d43294e9987860f2c8144e9584e6453a387c6870e1d3a462de86729d1b3e0c1d48f7e9d131ea438c90949d0f0f241e5902c9d0715342b34e818c46185c248458d8e320ad22c4c58d0c2e16223cec1610f3939fe31886769cfb170c04184169cf30d3c1f9479d80f61e740664e758b721592738c03100be0dac344869c969f2d3c03d42ed8c8e0bb47144e6f8eda0ac2735d121050d399e34483689ccb07d486e80f29b7f36fc0a44e638aee15d481a4857862e215a2b5c56b057929ae2a6858a800f1a843a383b1070e001c02f477384da1c4a3aac0bf016a05ea386c34b074e0e1a380c1b304f207ba36ec4330ee61d72354c03f00d9176e056815f0291051e1fa85db0d521d5203cc309047e01e40a38003002629aa03cc6dd0db61c04356870d000a01e2535c26b14d51af605780f28c0311342fec3610c5115e6128904a850317f43348600845715e403a85ad036e1c4c0f7822b0df20a0435e85da9cc3) (ReplayFast.packedGroup 6 0x426491c4e2d9ffe38b47f04faba0da0fea57bc65f15ed3e967d290011f5a09047f24fa59f4a08f41218faa9f4b3e9411f8fe294030c8c18f8a0095ef490472b4a25944213c45124a7f94fe428c57b4c25984a301a933c5b90ada33ec1fe8153190e05f290dc1532435395e2258e569f9b01442b24ebf806e3afa395cfcd1ffa3f4c39590069f8b05f40c08fc50166013c032919786a6009a5d0d197174212a45d95197894e465a932c0ab01dd2d6e5ad84ed1681498e1cd84909f8b0094046c08d00c92e7e7e284ab173d498622487a083af0c540eb524fa49e29ba92fcc0106362e0a84cd099117d49761fc840e96272c4c27d8b148ceb408c33a9024a4b305442714f838a2a3e0a5cfcb231652129c59941d783ae491c92c4abb8d32426c55d8dff173d3f769128fdca4b72aac8518b34a4b3034c15f525782d204da92ac31f15f144468888c2094b718c432986990f4e13dc8238a5b15fd398e016805e984b30946058e631ff9051e2d68146a47748ec18f8b9ea4a71b242d8525186a2491a895d12b1571465e2558b9a9a4b465c692524f9afa0894600524d8c9a3ea2925c5670c4a153c2a882c32493034c0135247854a0a9c013524185524902922c18d02791206080813488eb120423a862897d30c245f4524381fa04d2526c5111ed1291e52b8a4d09f2291a920c2ab004d48fe2f48280a47b23ac25388ee95772aec550523b984a301a91cc6770c722fd491bc31f18a91a6631886989fbb2e5c1948b1e99f313f467c491d9fba247291ac0270336053c0bd523382a2066c0bd516d829e033c0cd81789e83193422782ab0c512bfe57f8676997f3d0465f916c9d6706347594f839f06356257fc323063e2c0427d8afea15319348545231977e22fc55c522f980228e457a522d8106104a915c10305a948a606b82c4a2d7189c16b4b9f973e14045ce5165a2d62cfa621c4a715f512968b28c0f184212946215165a2ca12a42538c069e8332bc67884a51ab132fe25484a7192132ce18d88dc923b32cc2808cbe921f243c48e85011221127e7a0849ea44f2e1c1948b10a44b0c8c18f8b0a9b43042c6d05223986e13ec6215221816a02dc314463d8c6218f290fc2ab05ad487614d82991601486e22984e28c6718cc6894ad5956e13c456a4e258352040c1778e24a427484c485521996a2104a90bc4a911f932c665884a9093a31d2658ccb10946319a1ffc3ff0ce548563248586a42723e424d8918891712440c6848aa42318c431a8d18a41f18c431b8b80a41b06240bd4fe98b2616745724fe79fc23fa42d68fe6a4170d441ce4aa995e2167c55452098a8a16ba903c21b1ba60852902c5951ae5480e1088136a4030bd462451ff8c96161a8fed1df057947ee04e805ea3ef130c42a4df5896a37d28faca6d03962bc28f9c43d169701ac26183ea8c7b18ec31e8b4aa3e30be41a051ef8c8647b633d84c1212147ae21e858ea3d3128465a51e7880a05fa8f2c6490c523bbe2a98eeea31f15548c751e3839638228f0d14f004d330e2788cc29c3316ec21f8e18a2371a0488d48199032372a3b6c1cb05321db28efc1d103be009a8eec64b03f6154c1c9858aa3b70c0462451d9872a0f828ebc5bb082d4756226886ca3a7350c2788cdaa3a329e421951cf80d60f9a883c6ef0d4d30d631b8c349c13441c22c845b1c11473624e8910a39334742768ccaa38f46ec6a351959a4213b46674e6f853239ba692cd2519a5292652484ed146d1db6320876d0bf940b681691951aad335e2788cd6a38b432c51e51c389e233728e0c2990c821bf28dfc4f119d546f62788ab88eff01343bf51bb860638da8dcc4bb0ba546de17e85d2a36b0d942af4cf789f613f467b4a3589d613c451a40f189f603c2487c4fb09fa243a612c4fb184946ce2a285b080ff035403f817e998313c46604d0389e2340a8d8c4f115652ab62788aac998313ac66051af8c06083c1f251ad82f605f402380e2893f127c47551a1a34223ba8d5c2fb101546a617b880aa34f07842b451a5889a18a28d0c49b1221127e24f88fca33b036c0f382c2a337391c2b2519985e2174a8cbc4eb09e233221bdc37b0ad146562e38d4ca32713dc8af5191872a0fa28c7c1f90b1546362a68568a3170e5485e51858c9646128c4c5b91d05461e2dc856ca30b0e542c55183860204fa8bfc1e30ad908ae80d9025084a08aa8bbc4a7095223ba89bc4ab199944b689691369eaf16fc03f8f56a2db334c2558c72a2d72d942528b32a2cb305c2558c029f8b2cdc2548b28985b13c42768c2c9e8f24bc47c84a512152ab62758aac991f323c7a38fc522d5340e2758cc499a3323c7a391651215323e6688d03191d33466598cd1094631a2681c49d095231da647cc8f0936340a115d025202e3fdc80690030456406a8b5ccbb093e31c2565c6310c6e18cc5bc4925924a13b44854ac18a8e171c2d84abb95762b2c27c8ac0957713f427d8abaa2d30d0410683429547168c5514aa595d6168c55251679542168c5695165894212ac476516387f610528b0c1e30ad1457e2e48e7ea2b7192c0fd854d0b0d309627e8c24a2b30e642c54e498b7e39228abc4bf0cad35868a383e4992b35842ce85a3192935866b085a1194933ce27d8cf2a2ab08242c4514f8c961554314514d9a4e13ac6a151498a0213ec68151458532)))) (q (q (ReplayFast.packedGroup 6 0x16e403c831701060774838407980f202ec2dc867f088217e43b185e8817716e403c84410232422489c8375004e03e405d84ce81f316e433f8603023217e406784b9029e03e491785e91d0615341009158823319fc0cf85408177067c52640798232134c7d990890b7244e40ac855900f21d8c2b685650c4a185c2a78237073602ec0a38c8f004e486c0a9818d0bd20fdc18390132006405c1d48fd1061208bc5d28bad0baa40920a3c4d31d02009c0588109017202a4183822b2026400c80b8fd11f860d2c1d487c10076158205dc5b900f21d8c2b2854f073644e411b856d023242242f5855922c6009c05d814f090e134c3548c8f091214540548159028e404c7bc90172046406c7e88031069613740a4856186d61abc36f44899d323a320a3c2030a2a323c26985e902d6051a243c5b920de15920b5c90f1a4902ee89c85650a9e009c1cd84d3020e3a0203cc1191f6642242dc913906ea009c05d86230a9a158403c921b02a6139c20281870bd2499a078c1091d0101e60b582370c2e1894311802709a6121c1ce814f20de145464780a909a6056403c90172046406c7e88427069e13743a94079820a145464784d302b20b7c103923f08163e9403c8a4701e22922243c16b0212498a0b5c1ff24bd02ee2dc9139023202ec11b85b9227242247d98375004e114c0a984e707fa10140548159090e122462484d702d51226289921a890f16e42b380a9073605ac08285e915960a020b5c4d3060e05ac115c4a5197e0c8c5cf416ba03e3f448018faf202e106c03887c104ea026c02c90e681e7192c0fd80bd82120b6a05dc1191f662d6c2dc9139046e08ac2b390891f6604641ba80270152134c0ac862d017a15bc05d851518920c1c7e8900320461f0436c91811d2a3fdc10082051f5640347bc901b00a6027c42940bb889e1924079810901760c1c55d40f3889e118c1fd80650c5249041838fd120062fa47e540bd8b7244e48448fb302320dd401384d30c5a03cc0b580bd01760414327416b86ea03cc1ce822b1f6604640b543f785b2080c16f416b8b72159c69284d30b7244e411b85151f5605ac7e890031f96408c80b901b09ba0fda0b5c5e90406145426985eb028e48ec48e8cf902d6166c276831f17a503ce2dc9139046e08ac8448fb302320dd401380a909a60564316844f01e6042405d83fb060e019480d8fd1200618a43e0848709121b7c811901701d6108c26e8e7881e7113c23180a901e6193493140f38b7244e411b83071fa2400c7e587c10db2446407982cb03fe3fda612d241249908be18381ff1fa2400c7e5822f1fed2d6e2528cbf1e8e0c7c5d04acb841a49b2327c3070c9e2aee78f8628845716e489c908906ea053c01341198b7204642b2854f0c4a188c89c9089004e033c0a78aba823342242dc913906ea046431186250456009c0678153157703e4061422b823215841ba85b919f608ac06786250c46323c07e814f018508ae2dc81190ac20dd467d8b5b0455296e07d82da845716e408c856106ea33ec067854d0c4a188c7d98a5b018603ec07e8abb190e1714692822b1596426c34c87a7123a48ec2cd904709da2bfc6184abb8b7233ec0679089227248d252dc5b9023215841ba814f19f5051e0a38275200d1cae08190f90c4e3672115d2252221051e803903320723ff481b8577069e051a0b5cc250b3630c42758c3c823342242dc913906ea009c2b3811902d6114c0a98fd309cd05ae33580a902b20fec11584c9191e14540b5872b2046406c7e8842309ba052436f80eb07e60d3c1cc90168e5708345ad860282d7033c05c816b240508ae33580cf22da102c3ab8603041e08349214119a11216e489c8375004e033c08c845302a6479c2734119a11216e489c8375004e033c2b3823714b613246478fab02320bbc07d8c4902760e74102820f0bd208aa08cc515019e02a40ac8fad02fe05ec205872b0232045c7bc90032046406c7e8901f00a60284429c42313351cae917872b0276400c7e58fc3040a214c7fb472b8a2a0724106820304220a0439585c5073232848ac8abb24b63e0a55dcabb19f148be30c861b01853eb606780b91f5a04e40b4922e9f5b084492b922e94b742242dc913906ea009c2b38fb30c5a03f47d58a5b05de49046ce4a5b804e296c5adc40b22d9296e7d6819b01fa033c0e4817b248604e40a0820f092e0a042e28b5b14b63f727d6c0cf03920834108922f08160a042e2819b00ca03f422780cf02f61d5409b81410c52125c3248b5b14b648947d6522f833606025adcb5b245d42262dc837d22fd3f4e202916d232d3ece2dc862d06221a0414990890ce6180c2b283fd00c9312632581fb22b129fe18881ab189101e67d9900720223f4c04c807894b71a6452d8b13065229fa936c2d5040249ae2b392698c4a185c16c525f860e493e0368218a407480c09c5239a1ea1a72917d24f245d469618881ab030145260958129043544ae18f88b2a1331384836c18b09cd4006325858a96b744ac8518b5a973f2e7c8b241d58aa207542b34729830205f405987289a47013c0714cf9a29233e46914fe5a4be318a31fc44d06c518ce32691a483cf18fc31941d783ce075a436c2a310d9091e11282469fc714347f0816b0a793f8628680e69cc339842d84fa98c923ea252ac4f114a93eb654c9223172e) (q (ReplayFast.packedGroup 6 0x14f294cc26d03dd4a4e8ae8e5ea51f00d46f64f21883610ca72ad0eb0e6d2d3e04d8b4f1d313646316862b0c5e2b7c06489ea8f8302843e04baf8cce07060d19292826f2ebc09b8d91092e031430586110202123c2898f2110a504de5d781c1026e39546c8923ca51b13d44db4d91892e364491dc667244714e48d6c1870a8136460e084411b21395631684a91ca904de6c8862b235a0ecc1e283cb077e48ec09b84411e8d04de24b9223026d48ee3168f311b663cfc8b2c0450a3104de24b80c50c5604dc033923b250e4a3c94681391c720bbc105916505963af2947c12d1e214a3608d8f10a50f18b428c523b892e182c308849102363c4a911c6670882144429c51ad8c56116c6384f218336062c91d4d919b22116c609c62d0c56304a6c8c62d08b636442d085a319b139562d089029b2318b465acc6b0b3a31ba609ccdb19da167c63841c1975e304c0e04a678c5a18ac94741c1892e4a3494a860b0cde18ac3178611038232d4943848b1b224a6401081b11caa123c085818914ce46b407383071cee3c8449892252445395624b8d910c16184c315862f090a062c16f8a67060e38d475c81451ca9299e337866714cd4a6624b8d910c1618442458391018a184c3378667253612140c580c305be4a6294dc4971b22182c308848b072219bc333848f0216041c94cc0272532117494d83cd14ce4a7294dc06906f20faa6c8c60b0c22061c0c2848e996b125c6c88cb5033e199c949c5110a79070624b928d252a4a4c0e0929aa52b125c316929f2546364494a8933254b165c49b52a3894e4a5c2c98928a53f18b4482859312050706315890b08ba06e40e081f70c5a199c315866d0c5e4a1c94f83cd0c060a3c10388971d2e4a8645781cb12714a7e337862b0cda3b7c74d929d0526098477c823d112d4a76315862f060e3c4294dc497251a031430586130cde199c30881ff0216123c0c5818702f6367465a82070ec14a66315890aa52f129c4954cb58c5a18ac3178e5d252a32d444752958b3a164c49f52938c22182c24b848aa523129c496528f99b633b42c88ce2a50f18b431592871296164449c528d8c1618441ca848aa517069c8c140f985de03e2944c62d2512165c2ce8cd4a51318b465dccd90b26338209bc60b0c22040409b848e98272ebc24b860b0c22304c080848e9827304c03580c5090a04de0c38136996b18ac3178cb50b2233b40648af0996b18ac3178ce301922b9a609c6110c16122a5d7c62b175e116c65d4baf88b618b4333866d196a16742d08cb918ca32f421f86030526304c18f8bae9b23199c2218d9110a94a1e3158940a50b228444080c911f930c601d8c309e8b11a42338f44a507192c16f430b85360894185528185ea446a93fc303172549f623b84d6a4f748840135279831613820f2c5c103ca3a0a93bc1dd0b82159a612cc25004d49d62dc85f8a4e7085410b806b060d3dc604f80a3014e3dc2890d121056549c62ce89e6a4df197c339526789f639fa931c08d06a6019292fc6f122ba00d292dc5bf0ad9495e05980b709c549361718830a4871104207523b8cde05ea91ac62f057e1994314522f84ee07ca914c3f906c52e4630c916a8e2b15dc13b87149633315c5c883291631480e2349264a403025402f45cb814a172a5e4cc29179234628f3c0af01dd476e057814886770cd419d41c3838608c2890d121050546e61e68d04a33b0d3c21083888d0b09cc3424b1b963603b28ccc6af0d6145f632391988f2302943c8516d830a05ea8b0c04101c5443e086801b00d9440669e8cd5094e35725c4c35907411c062ba87010df21aec2d2401797120e2400880170e2524c64748931032622423dac3ad0f693b562dc8d988d0b1a1476a50f98ce2180a873c103027939ae04f8e6b00bd43360d3831123b541c680d9241215141be20c8434a0cb19148dc483585fa078483282bd0ce219ac41a8566a0cb186c31285e10cd2159a1abc2fb06ad40de923802701a20afa2b0c06b0ac140ce0f0854d057a19c42b3501b8aa60e5c2c543578b72078489c905f0ace0b041ab804f01a2009a424c65f109121b6313861b091d1dc6317886c8a0f141c0a490f50ee1405e0d080f69f670c347d95013861a07847d94a4f85261a048c48a4ea01b113c248500783f60b540c280f69ffb16041f34fd3898635ea7d9c2e110613ebe26e8fce9f5b30ec7d5c4f11831380e0298e029f4b1964832867908893e0e01680ad02b602740a4923900bd3cee23392648e1b109c3864f1f883611a43864e9988420d3c1c34e8d879a285270ac0ad0291372628e8f3a8d8300b43604c3186960e9c5f8c45d06d12fa61658ff697a7027c02f4b5b8c6a429a590c44908d92b2e04e819522fa017a55dc29b0c1129365f8805e948f070c11c40078836001a521c0831485275e18a922893830c34900491d8b7245fa487c6832199214e4eb89c0806b026401a42f3812e2c820eac5c103a9053e323867b05e6053a3fdc055221d1f061de803100bd1d4e00383b120f6440400a80031b91193e02181be8ac30e5425e83e889d30a3c0ec821c89130104036448786261fea184c5652272391a117c3130ce5053e26284e8828f17a42fc41198a9a385207cc06b020612f409d40bb85560aa42a691dd1c8e458492040798b7201e418a81e10ace18948ce924a80f3) (ReplayFast.packedGroup 6 0x3e62139c1f11f1e3e340d9827d042a02247b681f51f16028c1368f970e1e00f41d483bf1f223e647cf813300da007400f90590ade07bc3788687039a08ec11841459de63e32044c1f11f1e022404e8f8b030a060c7c38f8905960b440a286d120f6001486786a10cb615bc91741bb8bee1112044c08903e23e3c0dd8f990aee0edc13b8016837706ec7cd807503e23e3c044827922ea0acc02e8f971f1a001482e856f0e261dcc1398f93049e3e4213cc07503e23e3c8bd8dde837707c47c7808909fe0e8c1e68f970df600c434e86a30d121a4c13c8fa306de09cc1368f911f2606ec534436f83e23e3c02b90ff00e23e240c485dc84f309e44ba41bb872a15bc1e68f9707a63e7c1d1843d1c9208e40dd92b70b4e43141b744ff86b207c47c78dc31b822f5426b90810ade0ff47cb80310786017c34d90f71d2a3e44843844b148d022604481f31f42108c7cd84ff078632ca27fc08903e63e842138f9909fe1a6c2118f9b00be00c465941f383e21c547c74091812207c47c78577084e07cc7d0818d05963e1a27fd0f7012207c47c784ff0ade3a540f791331f2113fe04481f11f1e13fc7d08715831a467c7c344ff811202440f88f8f09ee108c7cd8359171217740c48de683e31d240f880a3013e0a0e7c581f51ed907c67ca820b04063db47c687350d461a540f88f87030a3e2c791821f1f2208ec82541f19f2a082c1378f6d0e6a1a8c34a8a091f4245ec02981f104063e3458c809322061c543c38fa31f16060c27f8d3505063b3c11e8f9920923e4227fc18503060b447c38f891a6a0c8418d80ef00e2053427f868e96331a6c75287358e9207c404f8b0d0df60acc7cb83cb076e3e347cf8f991dd216045a98fa308fe1c547c341f1963207c232dc05d00c602841e183b71f3a3e5c82e8f9883e33e340f8874885a306140c1865a83e307c47b6802f058e027c7ca82d11f0e1cd4732465b8cb63e1a772c3c9014210747014a09830e2822752c1f11ed91c560f8871500e239967c4818314131e1c7c547159eda09ec3c38f8b0306061c7c48fa1085628240178f8d04021c5404f8f929413061c7d0842b04f6015487f809f0e931d247c947878e921e1a32dc65b1f111e1e7c98f6d066e09bc04e8b191f1a448411d823d20963e423a4c2071f291c56038871521c11d1e2c083a08e2b00bc97943f588320d341fa41f5802207c61058f9480233e3c0fa80112479004e2f9906e80233e3c2bb80111f3e0fc47cb83a90696061c7d0842707121d24867874720f60b2c0f880130f0d00467c780111f2e0efc5048f990696061c0c28fa11f0e109c165871483eb07d47cc470f836e09cc7cb8f8d256e00f411e82870e1e0732504c1f51f1d00467a283f11f3e011403684db07a23e740088f988d7b0d3477641f5830a09dc0c381831f0e3e847c482cb1a6a07d436890cf1d4a4bc20fac6bd1412118c7cf83d71dca21ba007c0550596003c34791732302004c0fa400f801a003c73252f58be23e02513c41d144d4bce7ca82031f194bc65c78f8ca5a70d6482a4ba78e722e9a7a3c02f1e8d4ab600981ec9e8f028402f4f45825a3e52008cf45083601647a38011030e3e8428d8ee722ed3d1e7a2841b1e8e0e1c234923d830a3e1a7a3cf45083644ec3ae8fe51f263d1c21c51779f263f961098f948873029c2f984389e8f146c0c38fa09e8b0ec41d683a51eda3e7c1f88f96850f08f41434cb387fa3e5a4bac57512ea3d125c7c2111f2925d6000800f12e917762ee8f869633080c7ca4b179e8e12ae91e917709562402442c87f110a129c4474b05857a428402680de960716f414792ac945713b44414a1d96322fdc18d8b78941f2dc4627831b17dd283623e85931407280c58b8329171d280e191831f160511f658c8323160911ce23e84730c5128065008a03141e0ca45154a019402283418d8a1c91d322d465988e8918b3ba410e48b5916a23127eecfdd1fc9310e978831f25a60c8c62152f1a44e129c58a832917194bbe6118c45094e318a976c3371b3d4bae96c890ca5d3042c973c64d091d4b961a5886aa5c705cc970c04701c94b7e02780e49e8b09e40304ed39c7a3d0c70b8f45026d3b0676085750aee3d22760ced30ae63b0296eca7908694a1e0259286a5b70ebc1e48daaa25700541c348b5a25622d296ccfc711614b5e2788d44a5ab0c7c4c452d3863e0c8c58052d188ba0e9c47552cf8aba31aa966c32324a930ae5a08bbf0636308a5e6cbcd169a0c6c61552cb9b1a0c440704b05863e2c12737c6371cdd4b26149821ca3ef06a48fb52c783f6086a08cc5bf02314b160f09188a58716ec86e50518b864142960c61b0c4a1612929c247044a494c38152bf8cd61782527c5b9149d4af63128568a57716fc74152b98416162a799c61b1e654ade7c6855d1f2d4ad63408d8ca56705740cb52b18e9e0fca5c9c30f172533ee0fd858b0c4a0b5a4c6c5bf19f52626958898d09e22622958c4f309ea2eca957c4512131305e60b84f31339443688689ca938b13cc27889c49317262c27784ed1311262e4c584f517614ab618981d904c1316625e8c58a55709448a3414b98a2052a954c3ed241122e6315894a90ef226445c80c910ed4a9e333866d0c054a8e7f48ad90b2e2b7294fc0a1013e3c1294ed0eb0ed138867108e988ec30a3c3b0529b8356))) (q (ReplayFast.packedGroup 6 0x125c34c8aee958b19fc8d64a898b762bbc55984ed09ea2b144b2865f20ea0c445444d73a00a3ec411f900e9adf35bc6b985d51af135be2e485cf1add171e6bb8d7f0b8e35f2779c51324b13ba611c825e9d4b133422184ce9d2b0c3c88d48ed86ee39d2418c8310946485a418c8eb093a23b224fc49f23422402342c04f06fd0b9e1738830836f06dc3424c5981ae3162150c2a10f4110d620d84349ccb00dc1b4919900f508868898221119137fe6ff909a9bdf381c3c748ef80b223ba6efc2830b0d373e2508e9c9b87167c2ce8cae977f2efc2788be497c72ef42788be29b8333b46dfc4f11aa936a66ab84f119dd1d4e20d87529a6b189415582a91c8e39d2698c67d061a47c2690c37724b533d693c81569967276c1cc4c97803a008406f4c93804200944c6837e8f47013c3d14bfd9112241406488a8971f17248d94b7d884e14742328387253a12b258dc31b0652304258cc79121aa1dda360c0ad0d812bf61d58ac095c7108c5be4ac195fa3a62534c2251581291e05b907293630bbc4d84a278aca153c8b1477185461dc48f04a098c5e491c0468628936307ec915432b897a0caa497ccf91ab102460488f03125e16842cd8d5a925f3c0c4978d6692eb143c92c492f8ab23c0c9024919804a08c2477d2e5085244fa45ac037012e05746df448982521222419c2fb13ad15a65fc8568904b12f48e747fb8b76362a184c30922722fe4723917e8f6b4af4855479f861a36a21bdc54d06f50b9615182e501b20b023c3c2a305ca35c23b9c3950e9307ec2c441c18cd6070239ac553072e161238ac28f0b7a1a7a389c2e305461c3e0fd82d68df3170c11746f18626076492646d189ea26c2343d2971209196e3348671067d177621e84168baf13e468c45a799ea13f468f450b9a4233dc69c44ff89fe24bc4858499123113fe27f91cd120113fe2538f3c89d3186431382d888731a0c1888d30885f2b8c2cb8aea848b0914144c289056108be317822e871b0bec274438b8d8603321b7d20d02690d0e88684f522390b46334808508290ace2e1922c850f33e433b42838c4a185c16b42798b8e151c92942738b82077474141f5883a0cb20f9c31117f907c645a88e906460ca4463414586220d0a07ac041104903062fb82948123324c6e78c9719550226135828680c309b420d83af0aee10e43ae913b23021e7a02bc3b710d5005e05f80c1002315f42c18628801f1a94359870a801b106c3da400183e23e3c00b8f9d028a00040088f6d03ea3e2c0078fa1031a062c7c38f891a6a09dc16580710ff610bc006400f802e3e740088f6d03ea3e2c28f841d028a07c47c78057001e3e1c0c48f8904ee01c435a868b04e5003e00b8f9d083a00447b68001074605140448f9903e23e3c13b82cb001e15bc1cf8bd508c63e6c03a80f48023000400b83c91f39000600b8f9d028a000420e8fa1002207cc7b64011802e3e7400084191f3610747d080891f3200447cf83d724f900460f88f8f002e3e74000841d1f4206347c382cb030e3e2c0c58d35028a148c006c0611635000600b8f9d028a02440008f6d001a00447c581f11f1e015c13b86b50d16003c7c3818d1f42147c139c061033107be1cc808b803e01b2030c33722ed003e0f88f8f002e3e740a2800d04ee175a006c0171f3a05140448f9903e23e3c03a807101163e6c7c483590312062c7c38fa1001e118c233839907ae3e7a000c0171f3a05140f88f8f00c201c4000800d1f1206247c38f2b143d018600b8f9d028a02440f880611f1d004600b8f9d028a02440f88f8f0022060c7b68f8900e2018613b8060828b02840528282812315bc0f88f8f0aea17a47d14089802e3e740448f87030a3e2c052841b03123e2403881f11f1e015c13b832d0eb206347d0851f012220cc7b6409183e23e3c02b80171f3a02247c381851f16029420d81891f1201c413b868f230244ec04881ef023a051403682c7008a443c7cb846304c70e943d941ef802e3e740448f87030a3e2c0c68fa10a3e3e7c29d83ad08ca23bc0808c768123005c7ce841b01123e1c0c48f8900e207c47c78057030a3e2c05282770d1e44ec0c68fa10746289c2f581ef1f3e11941c68def0ade179c7d14089802e3e7420d81f11f1e02247c580a5012211ac7d0818b1f1234d413b82cb00e21fea0f7c3a307ba098c7cb414583e23e3c6e981448123005c7ce80891f16106c05281f11f1e09dc2bb800e8113005c7ce841b03e23e3c0088183030e3db47c48fa1014211ac2854017802e3e4c0448fe51ed9005e0448f6d03ea3e2c0f88f8f04da028c0f783a307be0f541ed8f9f1f323e5c2bb834b002e024421386f91f421d2c0c6838b08d23e1a0f7c0891eda09cc2228517056609e42f78fa305a207c47c7826d1f2a07c47c782111f1a06cc2ec81ee85a307d47c580a30dea1a2c19b8198856707c47c7826d01123db426d806d1ba64adc00e801f00523e340d982b303de1bc434381cd047608f41198f90856715bc2bb82b284e702247b685eb171e09cc13c84db256e461c47842b3a0b23e6213cc1f11f1e02247b68b8f1f1a06cc13e821503ea3e2c08d8f8704f21c44384427983e23e3c136918103db0b2c0f642738bd609f40448f6d03e2085413984db04f204cc8c48f9f20ba0ecc7cc4273a56e09ca13cc4db008a04cc7cf83b30a32) (q (ReplayFast.packedGroup 6 0xfea8e6c4f51371420e2e190828da313b436851b1851a29728d0cba30b3a2ea28cdc5c30106099a8cccb310b3a2cca8c6c4f7121d31d626e8c74a30f19c496551778b7e105a8abc17301c1454606d9248a12f19fc84b41fd83fa47fa8a1c61b0bc1402617b830d0d0606b41a04fe78d02210a75bc68306224542716c5bb256935ce20d8386994f0a6440c4be984fa297618b80830b8609a2519c09d013e1dea3aacbe91f9508be33f85bd045d15f61bb8db084bf0724690418f85361c6445f87a10392150c75b4017830219c420b40118afa160c2c08011002e08240fc808d223a040633686670bf5005e12f8017025e045c2c1806703f2461a00bc20b04be005c08084770271005e008858104be082404681f900ce009c08085bb0bf6199c00b818e84bf1604008905522850046008839881cf07ac8a3401180ce07e412f80270412082c2be858322ee03f4227808d01ce297451980110eaa11140d184b902711d56653819b081e19c43aa4ca7840a451c5b085c321f9297688e8a338cda2ebc829840e81cf019c0fc80e7004d28b65ff859f1755097e0fc80670732009c12f80e781ce421a12fd0fb0b0615f41058067040a1604104839922ae07e4013844f233245dc8c6825f192a28cc5168aa90b4216746538a30945b097c5168a5d1fce35cc716823d201128b612f85a3233628b2519c20522ee4634105839922ae16041048c9504be28cc6b38a5f233735cc71685ef201316b48044a33840a45dc8c6820b0732455c2c0857d0b06019c10481f9192a097c013844f23322aa48cd859f194e28ca8cdc25f14da329e0e58fe6992b32546b18ca71af1466606892472469461e013844f030e123a8bfc6670cde0d1a8bbc3d106a20e6c1e8804506a20814740d2bb06fd347e68f84ed1999187e32684911d02187c3138632969b18d45a64c258b7a08a2319c633184945ce1c992c0a27b1d0c344836c88530164214913ca29f11745be506788ba00ec1b6445388a6453a195c32b089a419a8a7c451004d3c662e185dc9aab02dc78c4d1797d6312c18f8d68943f41146aa8d17093233b210fc2cb043e09bc50f8710a283385491c90f89c67017c7c7802d00010c4e1898e32a27f40b46a75133893a2422892c4530185004e05383bb00253d86038832c9357119c8f349999ec226ac4cc5121a282351288ec04124f5039e0aa851301cd445e225848ea227114c06f510f883e4bd2886cd771afe16446b54a6594ca29b42c88a5ea1ff41f48f350f9805a027402e4d6f80e609ac34745c79ade171a71dc4411c75217e171885e94ff0bd453f50ef8c3618942c34e3b882638ec20750dd834647aa5d6c1c9117d26f6147866b0ce207744de8f52891b4b345d641c18382123418b88529dd343744b54cc983ba0a3c8c389bd83aa210c2058ee8912331cc27a89bc90f719ac87c41c18382123418b887b199222424c5cbfd0b26397243dc98b063e21ea43ac89f09ea21d2617c90b182b13d444749d989da2762602cc050b4230ba4cfc39b1d0121ee187848d062e21ec4cf84f5182921ee18b830f09de21ea4c5c48d062e262a7b0c9ab1ec1070625c81c0a15f073c0ed8026935742bc4d5832912dd43962c0839b0886179a85bc9bd0b4227b2664c4f509de3322858c4ef198d21ee276899c891b0c5c18790b7091a21ec27a88e0891b42c433584b9091926a661084f5135142de85890b709720c5c8728891063e21e2872c4f5121a0c7c46550dd89ea2ae286ac1fb05a9433e485888f019222ba85bc66b091a42c6858830f062e41d2858c31720e526164fe84f519e125b64b6898517ca311418d8b66930b262418f8329162925b6279896d130a266418d89aa930b13cc194898492db25b44c1831f12dd2aa68588aa8a15f0c7c18d898292bf13d44af5075a5aa2682839d07313ca2732839c4f5222d412627a8904982f2b3c27989629343305c27a89a0a03713c46ab4fe58c4a0aac8cd448d9f36143429c843d09193f8e2e2827d0bf509de055879c84eb09dc13a8fea891b112c073818909193f160c1853e9f6311ec0c480e69f47337427a89ec9407280c5074fa1a15e27a25a6c6370c622d327cfccf91a750cae324832a8f6b07843da41ed84ee07b27cec63b22493e6e1fc92ae9f330c3c93f4f97813e1bea61cc5bf187139e62108e789e8f0f247a34f958d064a6a455c5c31155098e20d82628e6b192439a4f938b02178a07ac12901e93e462dd924294cf4a245334baf89722eba7c7c02b24013e36324901a8e1b11943864e1582b638527c5c2eb202d079e32881e69e0716ec7814f8987be12227c3c31524951cfe055873e90d302644344f6d8cca3f127a2c66b1fc53cf604f8b448e9b006c3a64e578cbe395a0f3c63103cd20c641892129e5f129c8e64f2b8b8242da791c2a9229d3c0e33c90dc8d731ae493248c5918a086a0dfc04d037d387604b92b2943f44648c092ad143d2bbe18b823089bf137c1fd4aed87524b92575c6191e5d2b6e2df843d15a30ddc2074ac58cfe4392559c62d1c3929ae3218e83040629aa3bac3eb0eea0fa2217c42f23622b42552c2e9087122ae1bb8f528bf307ec842442f915617e4575896515da2a94217859d1c922b6a4b2c4c5060a19622fccab30bf213d44b2819f151319fc87745f9888219fc2dd85f915122bb427b85c5158a) (ReplayFast.packedGroup 6 0x1ec492040178ca2005c024877301222f242c9859d19c2164c2ce86070b3a164c56e893e9793005c3b985930b3a2f223b9c049002e16844d8859d0ee623da5f7cccf09e6272255dc4f512cd278627884f513c12aa64f7886389ea3382024c0170b3a01242c9893f002e1674024859319c2012400b859d0b262fcc00b85930b3a0124688921101aa3fa45e3860789ea27ba06ac449093a3a745f787a88093012400b859d0b1a0352024cdff002e03542d0859d0092163627a89088093012492140d58b1a035400b859d10c62a94446458d9bfe035643180170b3a168455489d118f6035448b44618ca6163485287a90aba181c2304aa995522aec00b80670b3a22b255dc0170b3a44cc55d4bef8e320a6c45f855b0f412aee2ce89091d3a1ea438c87a70c6a16742248abb11b12aa643180170b42194463c80d5196a019c24e8bef155131e600b859d00923e825f7c86301aa3a743d487190f4e005c2d086510c6a32d422491a1157722fc2ad8aba975b2eb46a44863802e164c2ce8863179335242ce8593175b13c4670476789ea2ad2236c44909fa128414186310c9640042c383810b8a11b43b38e7e90c7218c00b859d170b23c44844b5b89e22b4a478c4f11259218e00b859d1bfe218c3288a1f11e2307c18f8bba91e3426c3d3908d05de07ec3258cfb05aa0e040748f0b1791218e00b859d1b510a7660f84f11881005e4318ad9053a005c32888f10122218c49b8add896a3892478c863170a2b62431c59715ba218c4784add96b623c42d1924891e323c42cb8017053a194456e893291e3194400b829d0b46165c56e88f116b71dcc14e4add8972040c4d8809113ce0bbc03581a902790aae4ed83e6853b0aac14e8ad993d213d466c42ab8b2e0aac14e89e70b2e218e27a8cd485570a7443182aa94b7127448148639bfe0a7443185a3136928ce32584470c46189c80082df070203a42374863853a0124155c2ab12050e1627a8960855713d44434049a3ba07ec32582ef00d64b1c10c8049053f0aac52d429d970a1944048801703ce2b646858d5b154a005c6258d69126e218c43283a3178e06a417784c300d62b7409f813d19b20314074849d213616348528f790f4e0a7c14e8a33005e293484683851e152b662cb8d070b2e24cc2cb8bc703520bbc261806b15b204fc66a80c5093a2d6c7874b85802e2a9468b8017154a168c00b8b85181203544724b85970a24ec18f88d2970b168c00b865101aa2e1418f8ba281ab0bbc0d481fb0c964774261806b027e03549208de2802f005c6a085971a7a4a243b980171996005c6a085971a7a019c5668cfd2512431474e87a90e3224a40fd82ef00d608645d68bda8e27054c89240678c961c4a00bc01709e2336200bc9dd002e2f1c18a85970b46217c9268779255a4774478401780ce165c49980670b46005c47887738bca1dca00bc1fb002e0ba403385a30ca22fbc5c28dcf18f12fbe48992a917de487a6e7c64b1bbe4a025f7c1fb0c960ba46e78bef09fa1a646efc5c51bbd373e31a91dd03f6192c17486530f521c6445f81c9043201a4175d24105ad019e00b859713ba19440338dff2201019e2cb92ad034e0bac0338dce9bff0bac07f4dcf8b46373c90f406783f6192c081907101aa019c09a4dcf83f6192c3288dcf039208640358b85255e31e26e7cdcf1a1e37fc5e24dcf83f6192c6e787a90e3222fc5f792afa50217148778de2802f005c2cb92ad89e2335290fc4f1155d076e2788902802f005c17791c311ca0c7c2788bb4802f168c00b88f103f6192c16b921f23ba490403492c7043201268578294802f07ec3258de30b462774328801723422e1418f8c08802f07ec87791dd00d64904963821901aa076c02480510182066c00b52a9894e240a94ec1fb0c964a6e15182d6a30b07ec8c240ff83f603fc16a529783ee074410c42e583be0b92944cc890b463502940c4fd09421a6293fd1df1f6549e693c8cd493bb27144ee84f5199549ee4e284f513b949e627a89e6a4ab32342788c6e889b11348f2520d8166037a4d9c9b32419494e13e90e8a4970c0421c524989ea32d2921c4f518dd48e658789ba97d316ec6cc498785261a7e2dd869e9123224491c832917d248e4448898709ea2e6a4c3c329130d48f61869280a22f143488b523997d24782448cbe9112147864b884f5164536362dd8d8c96532c8c2788b2897d312345f49239247a0ca48f04f958a223e5291ed0cd11f548e62468be9219a22da91ac317140d46661128b8ea1d31a0c0d5814486270bd41894e278d06389a868ccaf16660ca45d549b5936a31aa6e1c50d21a12fa68d08b8506522fa2633c439173d1b463688c6697d346645954b859936370c6564b1b835205ec0c48138961f13d463849af935e26b2246cb0f091a2c6c5c24b0f966a4954587448d891a0c6c9668b34971708945c54a95952a05fa3bdd0a30c6e07245f4877aa12b17f484a81c9018a215c8748a5ca45b066c09f519b862e466a915c04500d945b60c4916ca34346845d5521788161502909d21310f90b0e64b82c2935f26ec24e89aea35b11048d68ac4a427032444e520da41a31a24d9c4f509e226ca906c4f3135948162e292a8a40313c464451ff89ea261a8f8c3110f7d2e865d08baaa3c3433446449b589ea26d2633c9ad09de319a8e7c085003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84410280bd17110a7e2dc8d2106120a7c69a84cd123a222a3a3c5b9082d0a7e476854f0c2e10fc690837700d60bbc6308f5d053e12f410087470501247626688ed0a9e185c30e86230c5a042423f864f1eb9246e1db8f72922722240c9892a910312a489b46339102339209dc0170ca201e409d863310fa166c824888890fb21f427a88ea922317a476a4907804e2fe41ba8e74920315b41ba898c911719341fb413b8ca2005c2dc888b099224041ba837d248244e4177802701f62444483813b027208140c18aeb0185241e00b890106fa16e41ba9139004e03ec1778633120e48fc2dc926c920f005c488865112020df41ba807924820d5c7a58d55120d244600b890106fa0dd42dc9139004e03ec177926a921b495c429490787fa139c4294901802e16e42b286250c2e24741778bf901f60b62468c54f133d222e00b888b06ea0df492082ef1ae1222e081864d002e16e492d85650c4a0fda319c6331142005a319c651002e1d8c8c4805106ea49044d884d3162e222c028854d0c5a074c31948a18ec615341ba8c489117374c0054385870a2aba443d08b24411c5633f871483b7296c4894043910e241200bc01703b6010c2744887893a2452440c4f513e521ee24b80fe89fb311c2cd8c0889d317a423644ab8b423d52167c4eb1985079e8458f4083b7079c0ed8d45059e30ec18f8bda83b7079c25581db10f6470c18f8bb5178a129c27e844909d24a0243dc1e711011cae954892883b712ac2cd81e703b63224395892883b7079c43d81da91030b3c7d5487b8956166c0f3872b240231aa255c1e7008612aa0f3c593059e010c0f38bdd187a0c7c6a641e783ce164c02184f112091ec66a684f119c9181e27989c683cf181c2c980430e561ec40f38d131a9a2fdc27989f3178e2ba406a8ce48f63010c2c987b110f60c7c5ee487b8b260c7c2788bb690ab2b3c2788ab08f630b3c2c980430ecb30f42788c1a8e5701ac17784bd21ce061c39546078086164c2d08ca3008616842c98607174918d62788c6c8c0f16842c98043059e0c7c60544e98ae61d92167c0170d02261c31a8607002e010c91e82e90526446c07b82cf030e061484284e923f2368418886650d0219448c38ea509fe262c7e1463591a2005a303cbe9002d12ae9568d3c88e3448468e444b88963bca175c19d06810b7e217920915790b3e340887b067d0abe2dd91cf1c75042e8f48cca80cf42ec777404989da13c45e740438c96005c0fd80491f1a019c1748293042a4b1c02182ea81ff19fc8d640678092019c2888049055e125c0fd810b01fe21b2033c2af00ce01244d884aa855f005c15782cf05be11b633f85bb21c50b7e15782cf002e0124033846d0b8a1a6427b82df180a13b460185a118310b7e33f8fe108823f12167c06708da01244d8865109a6192c0fd8049059e43bc2c482df08e10b3e03387b1009226c484d87a7208e19442e2869924ce13dc60284d308964ba207fc2cf01fd0abe15786070c9607ec024801721de162416f928308fe2b12303c017055e19fc02480670b8a181c84d86990f5e13dc37686350d3d1d2633f869e8c6b09f414780c1217e0ce2303c5110cfe181c27a90b708822f62157c04900ce192c0fd82af21de162431a82df890a0b7a31ac0491362194426981fb08e3485431192e8855f01240fd82af08e2042e085928288e301244d880670b8a1a6427b86510c4e03fc16784d325cd0abe033874909e2181a07fc1fb02160b52033c04903f60e547998eb300cd023661184f11889019e8c28623072a3682024c0670ca2012407f88308093019c02480ff08e20abc2e2808c855f005c34c84f70ca2133c562408d83f6192c85690ef0b0e16243078cb280cf019c07f808d055e227c24e88a0855f023400b804908c2019c07f82af1dd2227c00b842f0cfe426c27a87a912c21e342dd8854855f005c024806701fe023431a88b0811b0abc0464461851e3092157c0170092110c24b867f244502360468631002e012407f909b0f521e3431a82af110e244c44080c908c10abe00b804901fe023431a909b0f521e3415788878cfe240c48385bb0ec2215696192051c750abe27a844921361ea4318888b110e151423087a1055e382231ac4430cfe2f6427b86990b8a16ec84b408d81fe023448d849d1219184e0cf8854811b03fc0468613197a13d44ea46138c6a3e8c4868fc708c1023607f891b002e01240fd86351d3a1e9c8468a33088607ec0cf88550cfe2f648ee808d0c9606344ba82df0b760fec3098f331b16201c5b048d185263e2a3d8cc3b0b42301a3a4cd450b423242303cc730b423372238c93b0b4223ea024c0ff0ca213fc07f8607009223f484d87a7211a411c318890103f63e7427e85c50e9243bc1c0928301d211c2303c0ff00922432236cc110b42313a024c0ff0f62012417188a4809301240fd864b253611b42d086068f6303fc46887728093012407f87b105c62344452446d95422aac2368a9c91a313c4488863501aa2342452c4f111491ec632880ff099a3cbc0fd8ff723ba0e8c325856f058e0b5c16a922f248243dc0148069030a1a6c7bc91fb1fad03fe17780fe809301243b9c4f1125101262b780170bd60e8c2d286bb0d4a1e0c87b80488c0f2b84566846d1579012603582ef23ba0e8c0fd864b0ade0b1c9178de31eee) (ReplayFast.packedGroup 6 0x13c45af49af8b36168466a84ab89e212aa4d2c59b03a6305c0e989290b36168c00b895d175a25ec4c789919d1203244c8831b1349263e0e98c1b06362eda4bdd0a30392293a4aecb3b128713d44bd49298b36168493c40bda14e194c06287a902f61c8c05e476383c220ca36bcd2909f2343a34fc94313d9158e3408986845727b4194898e83a7074c2b180171646275463941d3925204642b1822b0b46005c59e81d30947307c1918cee83a708ac2b185a3156a005c59e86371252074c95d81c90bfa1b5c3d784a31b4a333a251c439060224220e9c22b0ac6168c55a8017167a24a44e492bb0392074c0f184f3199e15348518497094613bc65c8909198a192450c91171b6203f48cb45638ac624a40f087628ac7158c34f801709191a7e2b1869f002e08ac2b185a314f62a5c1918af28d3f12a42d1822b0d3e24a2368cc4116c60c6c5f0469f8da21a7c85146d1802e2e0458e831f16111a7e0e492ba8ac7158c25489290a9a1a7c36884a9092e2574341908f035618b42df8db108163db4478495d8ca232fc1948ba08da3005c32888b70602319a34fc5630952125c32889fb0d0613d44d78f091b861b422b1c763045624a42a6862d0d3e25745538db10ac613b454f865f11e213c48b34aa7839218b400b90a31b62158c2768b270cbe23c4594495d802e07244ae469f8456168c00b8763039224a4316869f155613b4563865f09e22a9c5694aab8c5a428c2768b570cbe13c45b18aa78b7e23c234fc22b0b46072400b869f15751d8e95d89288d3f428c27a897e845724a41398763092e1a7c00b80ff0ca208aa3b1c929231207843b14aa39572428c5a04a9d966e13cc4b949e593ca48c452dca7306522a0a3b1c69f125246243b181c9002e279455c8a8f063e2a0a4f2d0a312e32c4457d831f16811d8e49492c50ec5257627a8971214625724afc4f513c91d8e494865100f21d8c33f895f13f712a44d9495f92521d8c33f865100f246240e4801712ee428c4af47638ca224a403c869f06321d8c9318ab293ab0ca45cd469f8d020a4c34f89290ec61a04149884307fa194403c885323121d8c02885b922722534483497789ea25da4d1c853129b114c0aa84e69253005c3288929112216842d1894d1ad1250e19189a2925327ec4ea89fb1286240c149868109e21a7c49447358bca1cd2524c4571869253600b86511122168c4a64a3586522ed2518ccd909e235024fdc0170ca2168444849d5802e280a4e3c6511121250e1808942929b2db41948bea92870a4c80b4125824a04ac1a0493d97e6166c5d447138a9e1c4a495c59b0b2e28c247bce8711ed24164de8f2a920328d4524471386ea36c2237c6870b2e040a1b6c5bf120103e607c8597154503e6553859b15c902f60a0830a802f1c4c237859713aa168c6368ce519be172407c80bd0bbe005c1bb8597120a168c636806b05de32dc00b8559202a4a047bd8031199a018c261869d1c9e1a241a4836c8e2711bc2d18597002e27543898943194613c46a6892186ee47ca389c46f13aa005c389892b06ee165c00b91f3127a172427684f5124222242df8adb1b620c241f68543243613dc864492b88de2754389801712560ddc23789d50e26005c17785bf1b620c2407d92688e27165c2d1801711e613b427a8c81136e16fc4a6913906fa0dd49208713004d253600b925b1b62078c31284ed09ea2fe464089b70e2703ec2eac0cf0e2511be05e89d501f2005c2ea846f19c2166c52d8c6e88df02f42ef9211138e34644a68d75093a1124177859b195a01ac2618e9d09ea40943d389fb0ae642340d4846f01d204f24f9c6710611271e4e3801713e6296e6908adb06ee10f45c48db107ca0814108828293e7166c05e80170c5a16fc27684f5190626e432f88f1181a0c7c5d449c7802e16fc05e862d09da13d469589ef0cbe23c4629831f17e523c6341904c8bab275405e80f90baa333c6778ce72052271a2eac0bd203623c407c89d513e6175400b85bf1a420ddc89c8fe5061236c407d861707ed28ce1f28b89081d17562cd80bd191a31ec65285d5250127ce05e8bac93ab02f44e18016938f4a0465c461f83c2493207cc017017a270c4e385a30c3e03e43288e87096a27524e3c61f002e03e405e89c3127e166c4e349d58c9a16fc08283090212445a4e3c90911ee13b427a8923111a16fc286921b0611187e00b80bd01f2270c30f892b8b2e18d648284f11255187e05e80f91709040e948890881f3040c177864d002e271c0f181d30c3e01ac07c84bd027a291c0c38e0c8c3f005c4e381d303c6040c05e89c30c5a18d425c88d10c3e416c6d84635817a005c4e189d50b2e168c31a8c8a93ab2eb42cd9254938f005c2df82ef020649ac00b49c38bca456a4cfc1e303a6009a09dce832272078c013410586ee10f456d908707c102f600b85b9017a04ec1148d35020a110c33f85b9028d04162dc83090c9646240fd820d0209263618a8d8a931712d48c849618a1e14fa09dc017017a19fc6648017017a194403c813b09d1041608282da8277192c3b1854d03f60dd48ac91890b7219fc220860314c21d8c028854d0c5a2bdc5a88e3a817b04ec00b86510179247603582ef0439222e542831f152105ae0b59022853f42d44e140bd9a6a16e41bb8e4911da348421f86170612103c14f83eb07c2)) (q (ReplayFast.packedGroup 6 0x2f4217855b0586005c507859318ae0c6c5fb455b88860a4c91f442f80fe105c05e8e19002e283c2c987b0882f03fc217855b082d10be217807f0c6a164c255c773120511b634385930e5510be07f90cd082f01fc1bec017141903fe03f84e901fd0b0e00b8b710b262de20f9c4171712358207fc07f017a07cc07f86330b2627146a241f9a23e2ac20f9c59b06f903fe21f8d2106ee454c3a3407f817a392403f40f98b7218b40f9407f81f202f403f84970c2603fa0e9c0d7245903fe05e807f002e194470c8c4325de0b0c255407f817a03e403f91f70886156c33f846d0b8a2f6427b8699002e23a203fc0f9017a005c2cd807f01fe07c20e3c22903be07440e9407f802e166c07c80bd0abe01fc5a686530f521c645008a0318562f340e384f10892151456b921d0f4101fe00b80bd01f2166c2af8b4d0ca61e9c82387a90f1a1c6403f85c50d32280450184f70c0e071c2a285af07da054427241c7885e072c85188bf160d01fe00b80bd01f2166c2af8b4d0ca61ea438c86f7046a2804501807f038e072c45f804913c9071e556888a80ff10fc140827d190e17ac32881c722aa0fa41f284cd06e201fa0e3c27d0ca2005c1c9807f060e133433a90252006407c0c6818704f601cc20f8fcb1fae015429080a50d2d01fe0a8819b246601fc0be80cf00ee009c777824d03f2072487781c68abf10fc00b855f089634922afd09b0f4e411c2af85c50d322804501844b0c0f18c457f922716264424561455f872a0a0485e91550a860f941b2909b0f521df45008a030abe072c44584f114b5166e70c80bc8ab70a4c87444fd85f63162255cb67094e2d02254cb6709e22d02157c235038d08a618a8993058a036c92341d3862a454492382be81ff10fc03591ab10660a9415381df004e0dc41c983e481f302f472480f9017a005c2dd843f095211b471d80ff096a08a42e283ed092e2d3413e86530f5e1bb40e9833903223da428782af16a1074e32987a90f1a12ac0e98c4f241231720e9c1d309ea2662255c96f09ea2c42254c0f9002e25b21bec9a1002e0c8c1abc97715390b0e18d8c2b094e2f920e9c329170d03e691e80f883270a9416140f9817a392405e80171c32064c07c8a7315720c8c54740f9802e02f470c819301f225cc4e68323133903e600b80bd1c32064c27981d301f2428c24b80ff13420c8c66940f989e60d5c1be849701f203fc0e58a3686fb0c8c66e910914810d5e51081cb1831074e70c8970832702f470c801709ea064c0e9895912d60c8c4ad41d3802e074c1ab90a2832710fc328849703250d5e14c863709ea451432984570f521e842ad869e83a713d44bc897d1306254431891e28327064c07f85611109064e24b849d094e03fc4e7418f892e0faa07cc0ff13b902f60e980f9017a194404881e1032603e40c781d31321063e0e980f9017a194404881e1031e064e2df925b06fa3e1a0c7c5a301f2166c0e989ef0b46166c43140f9802e03e44fd81d309d226cc07cc0bd03a603e42cd85a1002e194403c8b69247a13f207cc59b0b4202f40e986510b7603e4429865f256a26840c7908920be44e4483837507360a9c1ab8b1709a606bc4898fd91fb6136c48d418fa4f6335207cc1d309d102f60e980170ca202f40c781931122263c54b81dd09ea03e452e828d0952165c6068323195912a60e9897b131d064e0c78a4f017a1c544d7418f817a074c00b85a10b46166c0c78d5b16ea338431685c124ee18745d684f513de23c462983231ae9063e05e8715017a074c0c781930b36168466a828f03ba29720c9c65100f2074c255418f817a16f42cd81d3002e1944494818f12c62b3c93b89bd051e3d4c0ee8f2b0a9e09a481f839b0816085410b8fe7060e04cc0968a9303263f620c7c1d30b3612940e9859b002e12a40c78942894b181c666418f8c6e451406484f113bd02f62528881017a074c328887b131e24f454b84f511ee03e4925895d0b2e0c6c60640f9936e165c4dc40bd9102005c25281d3017a03e45388a81063619fc4c38a8c817b220425281d3031e269454b81d3131e18dc49e80bd12f6451422b8597186a151c65240bd83a6263c31b81ab062227b42cb892b017a32924f6cc9d017a28ba4d2c18f1102293a0c7c88103a6063c4c8ca9703a64a342cb91cc927b24f42cb8ba4931f005c59685971661063e44084a50cfe26940c78b9b0636261c601418f9102269431b80170ca222448ff91450ca61ea422b818e92f72e944aec31b1815220625281d30b46166c4408497095203fc67048819102166c25281d3002e03e45438a770cfe0c6c4c38a929103166c2d184a503a622044ae863712f624f45318d6d0636314c0d58311017925ee4ae86510ac601e427ec59b0b42074c5f3831b09f925762cd85a30b42074c00b865116d201e45ba48818b36168c0e98aa903a622042cd85a112ba33544bd898e92bb3a244c880c912f6279a440c59b002e2572252c1d3002e194444089ed173e2e8458b89b3063612948668a9720c6129c2cb8c8a93db22044f68a9b09e22a824f6c881135e27b400b86511122074c74490a30392293c2df85670a8630d422b8a9798da165c6374a4f802e27ee3288079112127b600b8b28935f22044d949a5802e4782440c1d30b3622040e989a5135e166c2d181d3175a194403c49d59676) (q (ReplayFast.packedGroup 6 0x215206ac0bd1c9202f449080bd0b1a063c1bb8adb0b7e36c4184854f01aa054c1fd40d58b1a063c31685bf017a0ddc6d8861d11e234840e480c30b2e010c8518a9306462ba2061c07f002e030c06a8b6309e22cf2061c0bd00fe040c06a80c30542073c03f8373094602f408180d503a6030c15086370ca611f43d487a703220cac38c844f09e22ad460f8cd90ef64712251c10303a6069c05e807f01aa030c150847d039f0cac0e7447d817a01fc08180d503a6030c1b982a10c6e194c3d487a706561c6422784f1156a33648a290cb018a215c51e444f9a9e35046678ad31a02151414c912686e7035403f8017017a040c0e980c305f60a8416081c7072646ac31286270da2340c1b89228858320cc8d582fb038e0e4c7998201034e03da150c4fb09e232ea061c0bd0206074c06a807f0542125c82283770b7e36c418486230c4a033c07e8f4f0baa030c0b48a2685430b0405e80d500fe34840e4847d21462d6a0e9c0d506f105d681b802123f90356081807f017a005c0ba85a7094a2cf406a832b1691035600b807f02ea074c2d38b6d14f6483c06a8b0883a705d405e8103098601fc16084a500d60bec0e9837a82eb02f4081807f02ea0dcc0c785a7089e10f41958fd3197612f427682a0889f040c1b9924b031d0dce0ba8103017a0dcc0d484fc86e701fc081837b058206b427a8cba82eb169c0818373031e005c03f920f017a130c227843d21263f4c1c084f7094601fc0ba849d18520c8c68c417580fe194c3d3908d164234546858abf0a8a05d22d3c103124202f2227d24b02050dce05e810309860dcc1f0c0d703520c540bd81891c850dce08180bd098601ac1bd843d0ee90b0605e810303c2166c17d82c1057a03444f942a18a1a0c8c69c410380fe2424227807f020613b4225892284bf12d47ca417585322924852410585ea10e2081c07f0ab6005c90781031182251449b89170a8a112482187a905422362081c25f00fe0414081844f017a005c0ba8d210392230485188ac84bf01fc0828103017a005c59e858d156a097c851417580fe02f400b837309e21b42082c0bd1c92113c05e83e1096a05d43348309020a054e0a98fe082eb02f422783e10c5a10f41bb8db10b7e30e46fa861d02e90f86316844f017a10f41bb8db115b616fc7ab8c390c461874312854f17f22e241f085a70a4e486c1fd45a78ce605d40b881770a7e0634061459b8c4a0a941538e47234d0dce6ca90ab0f6a036c1b9458d817a15fe0f08d20897b312c2c98c5288fb2eec1948cee889f01fc2af437b831e02f41bd8017031e0de403f9009089e16742bf84f50b4d113e1bc818f201201fc00b844f09ea128c140444f92fe269c18d899486f7153417d837b234e40cc1b9c373248d0e160ef80d90f3d063e0c78385089e165c4b184f515610e1605e8e49031e113c2ce8384889f063c03f876712cd06b625e859724e1063e1bc847d017a005c0d6844f0b2e16742c68cd516760ddc69088ab22ee07248a3818f2145163627a89e706ee2d2c444444f86f211f403f80bd089e2724670859315b20ddc5a5858c889f01fc1bc847d017a13d425e8377169622320d6c1ad085f392405e437b83c60dea0d6c07f002e10bc2ce81ad1cba113c744897909ea0a02227c42f0b3a06b41bc847d017a125c0ed91d9131619241ca8371008a463c013844f0a22437a0d6c42f06f201fc05e81ad0b3a005c2cd85a78d3e25e22cdc59d09ea15fe140856198320c8c66e442f86f211f403f80bd002e10bc2afc58d111910be2b081ad0afe157c217457fa41e194c3d4855f139225fc4fa89e913a20a642a292608abf13d42518b3c835b1a0c0d691ea8ab744cc48b44fb9a82164c6a444bd93de164c4f4447d817a10f41bcc07f017a11f41be8e4906f1129600b8b6d0b262dd223ec37d0b2e11b625284f109ea277a217c9c9093a27421c6c1ad23050cae324832a86f316744ee432b872a20948c7837106f2009c07e832a86fb27845f742df967212745a3429799b212746854281802e2cf42ce8b38839f41142ce810a81031574380407f810201fc041831709f506be6798470832713748a0408180fe02f445580bd00fe11843288081087e064c24b846d09fe4764324839506e20de48c78027020e40320c9c07f017a02043b0866b035e2c0c0ec8193047106be03f80bd1c3202043b0866b01c2005c328830700fe0a3c05e8461035e16f414081c920ea073a140d0fd24e5073e551893125b23eda040c4bd00fe02f4035838d1c32118414785bd002e1d8421f866b0ab607240408775092e0df4217408180fe02f400b84bd08c238640408c4308f9020605e807f08c2214c03f80bd0ec219ac147843f050213ec04085bd00d6156c0e781c90b8a199c3308017169a0e347cd8453215e25340aa83ed080a3b641f284f7070215fc14b86530d321ea43d387190f1a423455182b116420b7a2add0fd042d13ee14785bd21e112f603f80bd097a0a3c21f923e897b10fc2b0447d979a1274615442f92be2a8a161c47d143903fe07f8bb48217431408540ff96720c6c60c407f858616e403f80bd01fe110c33f8146882f169c27d8cfe81ff0b0c07f807f017a16e421f837715a2105c21783e11712112c843442f91da153c21f85b915a21944266844b07f5105e630806b097a28ca161c07f082e) (ReplayFast.packedGroup 6 0x111420842bd888a18c4092864905ea0c3431781191122127c15e87a303a2077c239844c893f049408c88910c620e5c17a830d02ea491c1c2849e8c6348f431886372156024231bc1250c36189c22b8385061a03fe07f80bc8c670bd43034631a47a049417a830d0c6207440ef86330c260afa319c6490c5e0adc52391e501a2115a318c2f51c5e184e2f292c088e718bc269847306ba40da303ce2f04320a940ff45d785ea08720bac17524a1002e58b800a8bab17541bf449f89a6113617b83cb077e0f147be4375a1b2499217ccfa9089a009a16dcdd30c25049616d812505f2035c06d806c85f30bd416d8125061a0b1410782f901ed0d5609c86a885f3069c6e942db824a0b6c1aa867d0c0e0be421c84ca86ab0b6c09284c90d06181c26742db8bae049431882f505b60dd40eb42db824a18c417a863708723344005865300a2127c1bf802306aa18cc16d80908c6718c43298051024a0bd43194653824a0c3417a82c501a60db4186863105ea05d40928fb30c6710e424f837f11220d442228ca08c631ed43198683191e18c231bc0d7251518d659f84f116c918ce0928105024a181c4188631893e18c417b889101220b8494e4631893e111217bc2f707760f0c7c2449f893e1a04092860714fe132a24fc68105ea04943038439093e002c6c64607834e181a311c6231eed16be2d7894a8abf135c20844e78abe139a30cc2091e650d8e30c83628aeb18c42ba8577203118c67f885731ff5188e7f883b11fe9184e83f82c485ef40ac1e48f7e824b48f409241a185ee1a04186820f03420d1a303c2f7061a0d0217fc2f7061a195471481290c360bfa2ebc2f90ca917561a88ca08b4f008c00f80de8ad716fc1ba856a824b00e4092458d805a00ac000455f9dfe16322aac1ff0435140604e81988957080c8ac41b38366497c94c41f98aaa1402092c1250b4e07e424b883105f219620fcc4ab24720bd42af84ab099e0f8418681f90b5f167c49c455f929612ae43e855f237620d42cf84aa8b4f0bd41a184cb0ca9163664f8cac824b40240924561844a28fa285c50b09ea2762285d0b1139504961a182f7024a1952280cd011aae1404285455599ee175c28541258cfa0bdc186812522860afa2a5c2bd057e013483443e18b8e0f822a4cd4f09e2339a27ec02301bd13ee4fb84f519d1139e77d8ca8897b190c17e85e089571664499444388863182253c3651e31129661690768947029421944a1a25e33047b5449d950613c4542448b97120f8a23ec4f1151d08be32f822e88df0fe4273445789a6122a22acb1509e22c42227cbb909e22f7a217c88701bd0f862ef902486f718bc4c643798a9a23421b9c2e3252d0036052800c86df02743a941fd8aaa07f2195c44123ad0bee33e8f9885bf014c52642db8c5e1dc2160c2a316090a86138910e853f00b439f428180622bf2133c01d1925010e021894083af075c114425f808e458a115c29f094e12844df41f985ea15340f091a71b2a013c3dc41db987e13c460e41cf8472099a0e6c18715890426151864b05c607ec16d862f021247548ef41ada37e354a0c7d2d719b905d60ef804f0589054e24b854109fd031e03580d7018d05265d884eb176503fe7cd885281ab1bec20c879881874ae41f240bd85f6491c0ba407f852a085201cc0bd00fe00e449080fe8073030c2cb8039002e035445e4103817a15fc03f40ff8186165c01c801713aa0356217807f8072030c2cb859d017a005c5b58b6901aa01fc261837b06562d1c16f8e9d0f4e411c21e8b71232635ea06ac0c3002e00e42ce88ba80ff005c061859d007201fc5ae84f1050100e606a80c30b2e167403f80bd0ca200e407f8153220103fe081818f01aa030c2ce80ff0292492c2b0414981aa030c2ce80ff0206063c01c80bd03b6097c2b040ff8072040c0c780d50186167405e849d01fe07e4925832b184e0c8c68740ff83b6112c0d640398206063c0ac80d50186167405e8017039e08ac0358039155e3a2406280ff018f0c4418081a706dd00e631b84ed09e22b3442d885d1a7e428c74486530072115c06387a9186a1c8c2a585490032198c36d86eb039a2f6c0a4830a8457073c06a80c30b3a12aa0e7c103031e035431b80c30b3a073c0fc924b0ca61e9c823908d0ac202f426186370b3a08ac21e832b1af6424c68484f707022c82115c0bd098618dc2ce843d065635ec84984f70702457c5908d0e83f3063c06a80c30b2e16749258c470646357a0e7c1030186167406a818f017a24d421e893b0b920c8c34c918d11c9054e0e7872a8207054c08180d50186167405e81f906f20bec16081c71f5a0c6c5da81d3009107e60a9810301aa030c2ce83791206167405e84ed09e234740e981c705ea30ec1918d4483a7154c1c9837108a248a20d6c4ed123d054e08180bd02a6130c1f0837a82a7030c06a81530b3a02f403f81ad11ca0c8c49d41ad85ea071c75b843d07260dc42f290d682a70354061859d02a628d466e415389ea08aa081c0d50186165c2ce8cd5020613c469e41038186035403f85970b3a02f427a81ad1266130c1f040d5817a392405e815300d6030c2cb80d50b1a0de408183771a4216fc6d8849703f2072418485430c4a153c7378e4f08aa03f466685d5059d054e2c680bd00fe030c2cb80d508de040e69081c92146)))) (q (q (ReplayFast.packedGroup 6 0x104a084c0390a15035e06b8069062a0bd206bc069023218bc06b80390ff6185484f8fdc81ff114c27140d780d200e408c80d70e0a3f7206bc229023203fc08480d7098a2c6a084c06902d6042415e848705010af608c82290cf6450a0b5c069023207fc33d84bc823303fc0e38119057e0af478182bf06e2046415f80390b7610fc0b542bf80d203fc08c81ff0e66427c17f81a082d7497489641198232049403480ff057a046401c8fdd0e2605ac2469065058a034e0698515204d049615f84f1227e40b409281ac858733a42b08bbc857f0afc814904082330af407f855302320dc41c982f720ae0b6a08cc2bd023203fc01c82c3112237042cf91d28587154c82b84bd05860d443348445081d0bfe30d880a85ef154c1b1858485b70d4c1b0858922e642f42c2899310161334102820105b50b0e1ac81c6857b01a415e80650bca1efc0ff42bd8bca0af407f81c700720fe489642bf99de3d9467541d3898e46da07fc1d301fe0afc41782c285eb266427a82c0858700e405ec0bd0a150b066159227063e0c8c57d40ff83a60afc07f40bd9f3602f215fc1df1bb50416082910c857b427c30a87be856f16444a541af835e34a42758d44855716b464a42858cf61be2140c295118908a603481ff80723f720e9c06903e1068626584d30c8a427a0b5c2c30b2a280a063d13519b501a60349009018d04962e78d46818f01a41c2830d017a3e6c0348853018e002a082c2850b2e16746af40d3857a07e2034c2f5061a0d0403440b791fe13d451540698016386417a830d016e0afc30d8e2900d2077c92380d3020a13340b54105861a0bd405b82bf001601a40ef92470502186c71481e1007207fc6e040d385ea002c186806903be02dc15f9247024a189417b820f152a0e441b8863f08020f9205bc00b1c32041417680b7099a13fc00b82f5253a0bb41f040b7820a193405b80d300d20adc18682f505ae0804102833f0cc2074c18682f500d2041432682b705ae080419f8661016e07ec16c81e103a218bc23a85570e720bfa05bc069020a0c3417a82b70a960b0405980b704520bb427f84cd05ea4a7403482d5040203dc0c385e709c6005c0d085c72071074e0e8800b0c5e49fc5d382aa820b002c70c806903a204148a882c503a50bfe19f82ff0cc20d7a17fc65b01ee05cc20a41d380d2074c0f0831305fe12842c882ce85ff0bfc8e443139a0624b217fc5911a3d07662788d4a83a701a408287790016074c08282f51c6e01a43bc873509fe13340ec8515007237040d090110bde179481c42f7833a03da16dc21b0b060f9a0ffc1ff054b27c427a8ce283ff16446a184f313d504160ec82f5061a0cfc33e810483b301a40ec877905ea07fc152882102d713fc0b582c588a20a9e0a8846e854b07640ff84cd033a34c20ffc06903b208043bc800b05ea41947c683910bce00e42ba894083b308a415281ff05ea076471b83a083b301a411481ff23be0bd40ec830d03c21d3410084cd09fe00e43aa88c2845308a415342a580d207fc8ef81d103be083c00582a507ce0fa41fe89a2854b01a418682a5099a19f4153818722d10af615e82c50b2233cc36b42c5882e34bc27c8d12857b0af42c88470857b105c6a642a5854a11e4153c06903fe24348ef42a580d20bd40ec830d03c207fc8ef874d016e1254114c51310a507fe03481df09f901a691e8068834333e44978f9f09f2346a034c2f500d208547178fb303420a940ff82f50c5e0c341628e2f0c42186c31282a5223a0a04005406980160bd471781a10c5e0c3416286210c361894152911d045238a403484cd09fe00e41f04069801601a417a8e2f034218bc18682c50c42186c31282a5223a08a4714859b089600e46e0914d0b22352c2758d2c80d30bd418682c50342002c03487b884530e4c30c41a185ea4b2400582f51c5e3ecc0d082290502181a0b5c51502d50a061c9861283430bd471781258c3638a4082c0390685002e082800b024a0c3417a81091c4e12e41078439058a38bc41e851110d904266e9806d00820b12082c2f502120414084800b024a071c0d082ff13ae1d8c10285ae8343071c00f806d001504264e0800b061a41fc16d81a105890416082800b051a0c4c83f80f6820b002c082820f202e374c005410580160c34162907f01ee38bc005830d058a0104923861b0c4e451c092820900da3e34094811109221114239400b85ea0a9c21c8105054e2f1c08482ed001504267168105202604140928fb302120bb4048417589ce403c80c8f7b202a407404f8280820b0a9c082812505ea0a9c0ba862123520af4005c4d3001505d615382f502ea075c18681e10ad505d671682a7061a0bd40ba82bf01b646a409282bd09a6224422285d5089905d615382f5024a05d40d380d7090105d630d862705ea049418682bd11222c5c2698457088a05d417b45af9f1a02422aac0390b5d127e52f859f14d90a9e17a830d054e0d0634181a5068111ce5ea817508210a9e17a811305ea049415382bd8c8a38a2153c2bd054e049417a830d0c5e187c0f3878705810af61538fb302120492153ce2d08e60a9c17a85d703a21552153c63105ea04941868397057a0b1415f82a723bd11ce31882f5061a111423982c5057e2984153817508220d648ef44738c620af45ea828d216618cc0f081df0a32) (ReplayFast.packedGroup 6 0x433a21ac34d15c6441c03d442f8b2222b2154c2a915bd109e23e8a90882f0e0420b82090ae9105e2b98f7a882b00e45bf43ff89aa14521fcc0ad07d3137428342d785ae27fa1d0c3a1007232aa1f0c65f143214347a283ff0a710e8665683a116620ca45d443a185ca49521b9c54d0c8612aa1b8cc7f06e60dc45924385844a3984281437b86063a521b9c01718fa0bc42258c7709e231921b8c329173908ae6578c0f063e2eaa05ec22b01790d8e53a84f114e501762c6805c86bf016403a84210d1d0d1e0c0817d016645820a2c67d02890c561d083e485fb08941238d8323650abe5c18b3f055e2dfc2dd8681209e13b42788b5912ea2d92157c2af14150b361bb8078855f2dec31a8b3f0b9208ec27a84ed13022d641669225055e2c7a166ca0b17060b343dd865f16161e34112831f23662c7c5b7831105ef1a0c61942cd89ee143431e8676855f197c18886830356243c544843d16fe2ccc619859f16dd097e0e5829b103108a644b822511b5078e20c870a834b0e9421a410fa20643ac235842722563b3a05dc10f03c622ac00b82e9017606920f1c01705d2043c17681e3099e20c421c80e1219e3f0a0f1c2ed09a233440f182ed05d2270c1f041a5834a1a0c3a281f2834b0bb417484ff099a078c1f0410f85d2069434182af05d2097c0d2868305da0cd421c8b9304520a4c16682d503122e44707810f04623c8c0c681050bce3d6a087c2c71f763ed40878fbc84bf069434182e904be0abe15780e084bf005c34182e9172610e417690cf045208041738fb884530ba412f41a5834a0bb427f84cd045106960d28e1905da005c17484ff099a0f82173d2a1112d0b8e1958090834b0b9c34182ed05d20b8c0d280f7052614f40c685f9012106960d282e685d73fc42138ff885cf0bb42688cd105ce0c44174822922360242173c2ed05d2134466880e11f860b3600b90ce84530ba40fd8ff70c9608a42b78335058e17e4803922f03120a3411886f51fa20b3480142e58cf6436a0f9ce4903e50b8e17684ce83e710f456d85bf06ee07ca0f1ce1903c50a1e2e4854714d237ec3c786cf02821bf43de844720c2359414340bb8c9602ec38741e391422442079c1e303f63e3492080f3133d0b6e2a6871318910b666a88ce885af28fc064895685a30c5c42442838c8e07ec141894885870b0c6788ced171e33a215dcd5909e233c2157c31105d503c60fd90d503120e14323916a80cf12d48c2839501e2019a154caf10b222b9a153c4d71a0a1052026c04d03d10a8e52b84f1148109e68de8ad684bf069407b422985520d8a0fbc1a90b1d079e11186fa83c3067c0e8c083062e215c0e8817c83bf025c3d641d398a23e3a0e8c0b31a45071e30a8bc0834f285c2788a1281b30c4418080d882eb09f43a4416b8d3a018a0a5c4c3088504961d488ee82070aa47f240db862249ba06cc1a7068d035e0a587f881a719fc93740d19a1a336a05ec9e3139612644e9407f8bde091a034c35f00d24a7416d406980fe0b6c8be807f05fa02f4322909f01a237c416d86f100d220d418a82e710be071c5e382a3003e118c31784bb00da034c86d83f90cc2080430089db0bbe05d42ef81251c81034e3d186610bc1034605e82db0f0e034416d80d900fe02f441a862f03be037c86d866103cd034603f82db054602f417e8df1249a10fc42940bd80fe0bf441a80bd062a0b6c882885f05ce036c0e8844b038e177c0f0812501a502f603f82fd106a18bc16d86f10546191c06c80bd05ca074c06890db0ba6198409487a306e605aa05ec2db017a01fc17e80d70205036603f80d905b5040e265917c81b3191c17e92bf214102f616d807f0c8e0bf416c407f80fe0c54081806905b61bc4171885f0c3e493406d81c903a2036405e81c7225a078622982a6817b16ec18a924d05460b8c1bd80bd0c2a0b5a06cc0d91afe317c18f8bfe81b30bdc06c84570b220c7c6bb40d997da357452f8d6304fe09e203fc07f020613a41a140bd84021d2203fc2db0546040c317807f017a07440f083710a1502f61f482db00fe1934317924d0ce2199405e85a701b210bc20b804f04bd036603f83e905b60b8c1518d9d01620db205ec78705b501fe08183e900fe07840ef82bb0a1602f415280c7055e261203fc3e905b60b8c378810300d2493433881f705a23e6c11480d101b201fc0134229818e02444c28343054a0abc0278228855f11c423741f785b60fa408186f105460b8c2bf82d11f3611cc06880d9004e07dc2a882ae88e720c426783e088e3037c8899257213213dc1f682a509ea43044fb43e985b60b8c0818d8703c20a9423884f507d227e2238ccdb08df1644676445797ea2fb42c88bfe85a3040c285416b82d60b42228d22b042d113600e80848897191c16cc67b0bc1035e06b82a30c8e436c0e9866b0a960b6221fc66b1c9a3ec46ce4417854618bc64b837087f30a5410d43e993e216444f54393808e037a1c2c18d09c50dc67cd85571cad01fe0fb807e86c707dc16b43618916103a1afc2e305b50d062788bda867f2f842788bba86272e342788b86859f0b3c68f430d9a06465217fc03913510bde62a859118990bd604183711e310b6e034803901ae0bf47ee42c594a613c451e42bf8ab6252a15ec95709ea28fa140c49b139508a602385dc82d70d7c0134119a32e)) (q (ReplayFast.packedGroup 6 0x145c1ed82fb20fe3f247ea81970dca44640018ff106a20ef41be82d8800700dc7f782fb1f9205640248517033a0f6c83f8fd5032e1b8c8ae86e52232111c7fb846901de000c03d419d8136025c7fa8fd50352136a01bc049006e026c04a80971fea3ddc7ea843d20fd00de0ac80490a2e121c7fb80371f1203d42448ff51fe20e8c20d819c806f00dc0ac85171eee208c7fa85330901121e0ac84871f9212540718f76892b00dc1e0847c890f121c2338ff9006e0564024851700f61ab434581970917061c7ea4487806e05646dd81590092145c83d868b23ce065c7e781671fa912063d68fd488fb3e3c04a872688f302c403492e0863b00c402a809d159645d434d8093065a0c740c58db91f9d11d60318f7688e743ac8818387002a03ba06ac40501aa3fca238c0a50056206a0f3c0a503cd11b65a191e681c702c4020811101c511563a08f7688a743fc131444f8a3a371c8fd41478b7219e47158146888f04a40ed42c59eee102c7d383fd1fe60edc162442780d24b7a1dec04f0a3202cc1a885bf02760e6a1bec46307310db629183638a360d5e0d78fd48683479c7e4433f81ce104219ec46508d23fe40c68fc886270d2c3a1913b0d121d747768fdf041e3fb405385f303490ade15b92a512710ade2c982b6861b0e941de8ff101ea3dda17ec34d06d10bee08884da85bb0ed416242d9a3ce3f3a162ce211f1d0b0e1ef85330342111215dc2751dc90abe0c28fd48547026c96e807a853b057c13c4287830a3f22141c1831fa909e60c18fce846f10740d7c1871ff10436086801b00da0f5c7f8805907be3fd420d80a5074600840ed8fef1f9e3eec056815b1ff2147c0ce8fa700e23b9c4cd8fed02f3070c7f5410d83b63fbc7e78fbb015a056c03881911d7606347fc817907460f7c1eb8ff51fe20bac052851f00b206747d3803f00d208dc08680bb17223b9c4cd8fed1fd6083c12892ab1fbe15a414a92590aba3da40d74237866601220bcc18d1ff23eec0ed8fef00763f3c0ad81911ba61aa403680691f4e05e400f8097086a3fcc7ef818d1fde157411b810d17223b6211bc03b08c611fc7f882eb06960ea43d992132279076e1ee8045249e083c90341d980d203820e3c1891f9d038e03480e28387094411941ad80a610746b7917b178506768e88ebe81ef3fb47ea80f70d19066e7c18fce831f01a4072417f83123f220a8c4191fe50516129872081e704747e440f188f63f22046c3fd1fe5012602480f1011a0c4c1918bbe811b012418d804901e205fc046404981e60124078845481e70124254831f038d0126078814500920a7419f831f1b5101260a880f10092023413f80f281f308d480240f382a208ec5df81ad044a03c407982f1046a0a547ff40f3802e0aea024c0f1033a0124079819b002e4442079c0f10ec901260788151047601240ce831300d203cc14d818f0b92089432f856f0c72151c53485970bbe03e43c7862b0c8e0bc437e9005088e070a0cec151047603c413f831f089e00e42e48be305e2066c2ef8295201d066e1788282809303c4024418f81e2076a0a2d10501e2005c1be40f981e22f8c18f911081e7109c078c03901e20a8c17680f100d20d8c07980f1065209e2079c46d01e3066c32f80f10622051431680f3031e2f8a079c0f10336197c0a280f9033a370416c8151044a05140ce82bb053603c4188823b0b920ca431a82e901e607642298639046e412c48c8287003a0b720cec0f10336197c3168311031f19f419e4145828a474c18180f10336054411d82fb033a089432f91f11462063c2e48235200a46ec2ef419d99ae34fa0a2c19b0cbe03c418881450fd606745f18151039637bc15d82d917c6054411d91991b7e0b0a0cec14502a2072c07883110336197c3f5868105763664078815117c60b6418885c506520bf431a827d16a9051615785bb06820b14078830d04fa06740a242c58a9216441624341867e16448dd8bb709e22f72186c29b02a2072c1448246855f05440e58be305b20abc167c2471c0e1c1a157c15101e208ec5f1827d0cb60ba4157832905750b1616284f1238d0b168dd8cde838f2bec2788b008337066c2dd85bf061a128401c912d23761644167419b81e20c4401c912d0cfa0c0c0e38e2882a30d041628151002e44b20a8c0f10292066c188819d02a2281a1a0c2c5068200e415d4341858a00e431a832917c50bee1a08bb48337066c162c2fb029203c431583110cfa0db4162847106ae240432f833d0b221eda238d1bb02910bee17d814888db01a424e437da2222f8c18f82ba854701a456a41a79c9201e20cdc03914aa28fa0a4c149144a0a8c18f81a682930524024417f86520c8c189414981e2020c034831702a2281c0bf8187033641e490d90af01c6466c00e823880933494252831f009205221b6c9010b7649ba1abca5109e228ea078c0f106ae41cc194898886871c4c4cf836c81e3214c32f847101e21efc1a140f181e20d0e00b834281e716fc7248e8301e60b6a078c47313ba0df417888530b2203c4236447390a6197c23885bf20e61fac83a44718cd6005c86d834288df484c47542dda4820b7222bc61d24ed075604183170b8207740ea81ce854b2fd46bb81d9a46e2fd46bb81d906522dda0eccce303b22a94152445385d2446c2ef9004888743b47d9443f8072) (q (ReplayFast.packedGroup 6 0x3547f88049009e000c059802307323f84843833e80370124020800303b2048405a80230036008406a8ff11d723aec1ea905520b237c485482f90a9a2242090c04f1fde00dc074c3bf1fed01060278fef006e3fdc0018041078204f2020c0e9000605747e78041024204f60ab8f7682433f540278fef006e000c024851700b6054409e86a10d1638741c98fa68083000c0248ebb02ce3fe4297852d1fea01047bb80a91f4e42cc37c92e280830104090806901b9059e0ae8fcf006e3fdc00189ab20f61a840b38f77024207620b3c04f1fde000c0248ebb0f823e3c7fa8fa70a6e42cc37c92e082bb060c0c58ff9006e3fdc233804f1fde000c7ea81571eee00c401c844e82af01040c74151806247ea06ac00301aa3e9c0a884791f9105460018049006e3fdc0278fef074e0e04234815106e210f47fa83e308a607647e781210316288a0a8c03701d20e040ab804881ab00dc7fb804f1fde0e9c1c0804901aa3fd421e815d006e3fdc0278fef074e000c41e8f771f1e1a6c875870d028706347fc40d5806e3fdc0278fef074e012428b841b013602bc2198f770eba038c89d8f1f1f91013e01b8ff7009e3fc406a8ff508163e9c0a18ff302a23ddc19e82dc82a305440278ff101aa3fd401b8ff700920f6c17d815d9f9211a41b881578a22124a0a8c04f1fe200dc1d98ff68287035408ac3fd1fe903560278ff1006e3fdc20d83ad022a1d743ac917b01aa3fcc2028fa71f1e3ddc0718fc908d211ca08ac04f1fe200dc7fb83ad0836012428b8143022a3dda0a1c04f1fe200dc7fb800303b204840068fd4825301a40a14115814210ca06ac0371fee0eb489d833d1d3102a601b8ff7078e3e3c35286b30d421a2c04a80490a2e10cc20e8ff903163f3c70e82371fa9013e001842706a2013c00180490a2e02a47d390b308163fd4067837f04e60e6a067c3a307a23ddc05080d4815302c47e480b31f9e0d4401b8ff701520e8c1e883cd1eee3fd47c7819d0d3605748818fd5135606ba054c0b11f9202cc7e780a9006e3fdc024851706fa03bc88c907b0dca1a8470e8fd520fe3ddc1e58f8e806f000c75c8ebb022a04a406780371fde013c1a884270a3202d42df82a7073615347d440378092000c01b8f7702523e9c015809502a23fd429985251faa3fe40b38ff308460d340b78fcf02ae05dc3a8415781663fcc00183f309aa055a0bbd17b0ff105be0ae843482cf012408a80cf0006135c25c81d882a3033c08a8003006e3ddc057841d08323fe493e8ff28253012400180371eee3ae475d90b30b8604a47ef802f02a23fd42998525080214c47ea8ff91fe6096412a809d084601d47f68feb04d643820a8c42d0092000c8598115006e3ddc75d81511fde07ac057841d1ff2149c93e86f9098603820a8c129008e04541a883cf1d02416a094c049000642cc2e180371eee3ae475d8a6104a6096c094825d1fda3fac2988ff90a6a3dc47fa8fd5079206b208ac049000600dc7bb85171fe204547fa86230836028421984550eb904a6293825c822b3fc40248003006e14947fc81291fde054408a8fc908d60b120a8c00308163e9c02780490a4a3fe42998fd5241a037c1fe8fcf24ae3fcc0ae84dd110504a602485331faa14947fc8003006e3ddc04e82eb019e3fc402c8517075600c402f869b0d4245ec087868b1f92140408a87cb0d1e0c9447d40cf8092000c26181d8815f0124007c517001e1f0201bc12903b1000e01b8fef015e3fd40018fa702e63f54024851702b202940cb86e90d6605dc75c8ebb0ff6033c7fb83b90866107c088c5e51ff503d626a9086819f00dc7f780af1fea000c7d381731faa012428b8159014a065c372917b0f823ddc37486b301ea0c347908ff0815f00dc7f780031f4e05cc7ea81770092056428b8eb91d7602bc7bb8031013a065c372917b00be0f041a28ff6815f000c7d3816d1f9e05dc023815900923e247fb80cf07aa01b40888fc9015e145c75c8ebb080210347f9852b1ff2137423384230a0d033e7c48ff7006e3fbc0018fa702da3f3c0bb804700923ae475d8ff1074e100421e840d1fe601b429581111ff21394249846518e900de0018fa70816000c7d381731faa056402485171fea02940cb86e522f600dc0678f770c462f0a067cff5006e3fc420d80031f4e05cc7ea80490a2e056405284471fee0eb4240403780063e9c0b9804700920d4401b8f77088e0f442a0806d0cd20e6c067813b0a3100de0018fa702e63f54024851702b23fd405281970dca45ec01b8bc2811b10140a88432806f0f247fa40038092056401b8fef00063ddc0468fd502ce3f3c059816f1fea11c41d18623078e0d447fb868503ae348c25c8d0482df059c7e7816f011a3f540018f77006e3fbc0248eb91d7612547fb84090a6112560ac802b012a3ae475d840900f614ac3568ff90d1637220b3c08d1faa000c7bb802b012a01240ac85170f4a3872046c003006e3fbc0ac804902ce3f3c0468286890f3fd47bb83c70c4611fc7fb408d85b214b42998ff91fee26ac36590f523b6137404642d99eee3fd40cec02b079211f2001c0490006067c7ea400380063fd402480371fde06742238ff700ee056428b81910a8219ac0be82d91fe20eb420d8481877a038c7e443bd832e11a423986e085b30f441de4003809200dc7f7819d02b2) (ReplayFast.packedGroup 6 0x78e7f88ff703d6088c7e483a703c5088e7fb80031f76045c036804525a23fba0f5cff11fee000c7dd83a303b20ff47f7845d03c63f240c38ff90e1a1d0c8698eb1038d078e7f8834b00063eec22e846903c63c9c93286cb0da61a2435b90670b2612ba0f1c45d0066399c3a141d980063eec0b2800c83af000c7dd80331fee025c0b0851d0f5906767bb809502fd048627b83d309ae04f4365915d033a060c0908fd4833b0d641e98de709ad05fe7fb8ff300063eec7bb802d02fe3fd41e3851b083a1b720cdc0031f7606140c4819b1fa905fe7fb8f7700063eec016840107fa3e9c7f783c100be11f434d815f22063f3c07ecf3b02fd01ee08e8176801b000c7dd819d0019005605681c6801b075c7fa80031f7600cc0ec8ff703c603f4006847d1eed00367fa81d703b23fdc0f180fd002a011400683d117aa0e8420185191d06083c2f98fec801b3fd47f8841b03ae07647fb81e301fa026c0018fbb006601ec35886b3086600341b140fd875a03f47f841e383b23fdc7fa809b00063eec019807b0d561b0c06683c503ae000c7dd80331fea3fdc7f981e31eee011404d807b0d621acc20c8077086612645a78ff106a20f443ca41e3878e11f20eccff50136000c7dd803303b21e5c7bb41d983ae3fd40018fbb07e23f542908ea883af3fd40018fbb00663fbc75f86ab0d8606b422f80cc835b000c7dd819d815602b40e38fc8802b3fd404d80031f7600cc0d68ff7033a3fbc1dc845d1d7e39943558015071506760d68ff70bd63fd40018fbb006606747f98419078a0a8a0cec1d70bd63fd40018fbb006603f40ce8ff9083a0a8a0cec1d701fa06b47fa8003030e3f542388f77008a0f44036819d0271075e0d68ff70bd63fd40018fbb00663fc41d6841b054506b62f58ff50136000c7dd803305b206b423181e31fe2075c7f781db023a3f240ec926483af106c0eb41e38136000c7dd8033027a076638f86ca835b0b642f58ff50136000c7dd803300ee06b47f883d709ae3fcc20c807b0d621acc21b81d907e2201c7ea851f1ff107661eb855e83af0e9415141ad9fea106c2f580031f7600cc1d782a283470f3c26b413d80063eec231847f02cd0456299813d1fa9001e231811507460f3c1ee83d91fe23ddc7fa8f8f08361a6c8758387002a001c7e481e3055d045623180031f76045407e847f1f924994365907b22ba1a847c78f7707e206b208ac1150346075c7bb41a38346078c0ec8fd483c7000c7dd816108e107662318ff10346026c0018fbb0066017c20d869b21d60e1c00a8287000f001c83d836f1d9e0d5a0ebc4051f4e068c7f8841b08c6000c7dd804500da075c7fb81d9022e3f5472f8a79001907660018493030e04e20ebc0031f760fc408e8fd51f92397c23986a6834710b42318ff100063eec1d686231fee10141f881db1f4e3f5408e8e5f1f921aac88c926481fb0e8c26b846317aa0d4c0018fbb03ae3f3c0d183fd080610140228ff51f4e01b4019815f013601ec1bf86ab0276446407e834083af0e8c26b846317aa0d4c1fe8403080a3e9c0df8fc9090e02e4022813b06fd06fe0018fbb24ca1b2c0c1915d035b397c7ea41a39eee0e8c26b846300063eec0168fcf07fa10147fa84871f4e026c7e4815f08da01ea0cec48509ad05de0018fbb02c200cc7e480ab02de118c0bb86c3019a397c75486a70a2e12643778ff707be13242758e791fe2414c1cf818f8cf238aa0bbc0031f761aac72f416f80063eec93292930d9505760018fbb07fa10040908fef1f4e1aac35691190d1605bc7e7815d03124b4c7e4846324c905be0018fbb015a387427588b482bb062c0ae4167a4ca3f220aecff100063eec7fc80d502af49940bf413d8a2e065a094c00321f23eea090c0031f761004088ce5f1f4d03ce0018fbb01e63ddc04e86c107fa3fba079c1910006125c09c8fc91f7602b426d8fef0eee1afc881920323ce3fc423192d281bf028c75040d588d605fa058c4dd0bb502be232846b01e63fda054c0450a2e3fd41bf8559015210c43ae86f3007216aa054c0451fea17b42f98ffb1fda083c74085e8801f003c1a880a907a20e62054c00f06a20e647fa8f770142000c7dd802d07460f3c02f869b0d42440c3458ff70a2e000c7dd801b1ff214ec79d82868037000c7dd8187015d003e28b8ff500063eec7f7801b01523ddc3e080a10d421a2c007841d1ff214a4057c18b1faa3f3c0ad8196801f3fd40078f7681533fbc28b8ff500063eec1eb84d707323fcc00f8075083221bc0368fd5023a02947548fc91f4e01540738159032e1e1437186e90e9e1acc1fa84370b9a17ac08840378f82088c0f1401b80063eec7f78ff51fee006c7e480ab006e3f5429d8b19009f056c020c18b1f9d00de00d8fc900063eec7f78ff708ba061c0d18ff908ce23f200dc185031a14ea001c003006e013c7f7801b1f9202c40208ff5107a3ddc05480af1f4e10740238ff920d6491406f404181aa3fc400d8fc90162000c75c8ebb016a04841cc9081090620f40204121800604a205ac43d009101060df8218803703547f8804f1fde0124020802301663f3c090801b1eee00c405a8ff508ea1a6c88191e7087a0df205ac01b1eee01040598fcf01aa3fc40278fef1d723aec05787c1083e1a6c7fd91030cba118c8f3401b8082000c0ec801b00d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3faa07ec141000605ec18882d5091900360018fbb02c2003207ac0f103b60474079c0071fe6102c0bb8fa681e302f40038ff3001e3fc41a7842101ea0e2407e812101e202740518fed0376105a078c0071fe6003c7f88421069e03c407e80f30dc61b2c0018fbb00b201d48d1818d1f9202ac076818b1f9e0c848bc4121800e3fcc0078ff108420d3c07880fd01e61d6c07a838900b201d47fa80a520de468c2f5856f0ba2179c7fd40fd9fde001c7f9800f1fe210840018fbb0a2e14947fa80a5006e10cc7bb875b0ebe45743458e5f1f4e039e8e580e681eb03c40038ff3001e3fc41a784210e8644ec3ae80f30a2e14942518ff481e71d3c0038ff307fe0fca078c00f1fe2001c7f9800301e63eea05ec0f1017903ce231847b1d3205347e440f18746000c7dd83d907ba3fd47bb80a5005a017c22a869b0db2440c0c5818d1f9e3f24056815b06622b2c18d80ec817b0e8c0038ff3001e3fc4210807500063eec7f780bd07be3ddc0c5818d1f9e3f240ad831c817b003c7f78ff107ca01040038ff31fea02940018fbb00760d3c210805900ea02b40ad800d1f4e03c400980bd1fda3f7c35e87371336198c7f581b1038503c60ad80a50ebe1a2c2908196817b001c7f98013041e3fb2007c0071fe601d40018fbb100e3fbc01d834d00423fd40528419001e0e8c1eb8f770f8239c434d86a50aba024c3598fdf0316004c7e78fed049e02b419890e105be089c7f5400f804211dc007847707320d6c003906d0a2900fe23b84c8804311dc29283d3088a21840c784c8800f000c7dd802101e23f5401f8fa702c2003400383d3017a49f47fc4007807e3e9c0788fd500063eec0b0800d000e3fbc01d815d02423dda05ec0f11faa00fc7d380031f76058405e800c807f10047fa80f11faa03d47fc851f083a04ec0528407000e3fbc0108eb91d7606740ac8199066a03f4079869b0eb21f0421984371eee0e8c2f5803f228e1aa419981c1097e0cba07ec4011fea03c47ea80f51ff2147c20e817f1fe2029401080fd09ae10cc1eb81e71eed03d60bf8ff101e23f5401080031f7649f40c583a307ae3f3c7bb80f51f0506760788fd5014a3fe409d851f032d05fe0788fd508023fd40018fbb02fe3f3c038815b033a068c13a826f1fda094422682328347000c7dd80f11faa05fc7e7815b00e210047fa80071cfa067411a8274833b106c02c80a50a421e120bfc18b08023fd40038fef074a106c0788fd5014a000c7dd8ff90276147c0cb843302b61d747e7913b01aa098a0a6d07d24c904ee0038fef00421b94370917b01e61f047bb813b1fe20f5c26b413b8dc203cc07e80071fde1b948bd87c11eee44ec7fc80f11faa0084001826301aa02bc087810d821a3f2207ec0071fde0e8c1d284d71fe103c60788fa70802001c7f78ff501fa3ddc02980a10f821a6c049813b02fe3fc41ac81851f92061c0c18ff91f9e071420e8f61064e053426a83fa82ff0a1c09d80071fde03f47bb87c10d36440c76781ae8277000c7dd80ab050d03f60788fa7000e3fbc010803f025e01b41d183d71fe20d2c20d8313035a0e2407e9103030a061c7e48ecf1ff103f61a580031f7600ec39b87591dda0dac7ef8591041e06940538fec81e7118c0038fef004243ac8818263027a3fc2078c02100063eec07880f3053a0032078c0fd00ee001c7f780211eee0254078813d20f61a848ba40f19eee118c0038fef0042000c7dd8ff11c7e38cc34d90eb22061ecc175926501e1048671f847c81fb001c01080031f76060c7e7815f001a03cc07e83a309ae38fa07ec0030042001c7dd81831f9e057c00680f31eee3fbc01d847c81e704bc16140bf9d9e11ac369874b07521eca05ec1210041001e01080031f7610147d3800703463fc41fe8ff5001a026c0b08fd507e23ddc3118e330d3606147e4810f035d00860108fa703ae02f40ac80f31f9e02fc7fc80031f7602b40108fa71fee1ddc35f91031e763f242008ff516320aba05ec0fd00423e9c05f8ff901e63f3c7fb80031f7610042028ff51fde0ee428d845d027612b4259846308ce19440078fc9017a06140ad8fd48277000c7dd80ad0ed61da486991030eee3cec0ad82af1f9103f60108fa7017e3fe47fb80031f763fc42328401080a3fd47f782631caa30c205fc0031f7603cc7e780bf02b6122a05fc0211f4e10147f7848b00063eec7fb80f31f9e02b458c80bf1fe903ce09d80f31fea00847d38ff700063eec28d819d02fe05a47ea80a5032e03f437241d7880a3fba0bfc19d00423e9c1f680f31fea05fc7fb80031f7610147f7845d077226b4035887e833b00847d380f31fea3fdc28d841d00063eec2028fef07720674219875d01fb446407e419d81e63fd47fb80031f76146c20e80a51faa06147e4846709de1ae20bfcf77014205fa079c02108023e9a010cff700063eec0108fd502c200340798fcf07fa3fbc22e818904ee3f22079c0211faa075c7fc80031f7605840068ff7017f0634079402187da00840ce81ae80433fdc0018fbb03b20d640108fef08ba02fc82a818508c63f240c18fcf1d621e248f340bf9fee000c7dd800d02be3f3c0c28fc9017e04ee0c58ff8817f119c0df402186b2000c7dd8eb91d760ff41e88045001a135c5ea840302be14647e7813b0a9a008405f82f883b3078c7f783fd03b1) (ReplayFast.packedGroup 6 0xc7dd801508c6006c7bb8033009e3fc41cc839f06b6021c7fb80410cae11740c48fcf09b213746588cc6810f006c7bb8009002a00cc231804f1fe20e6400f806d004a001c7f98eb91d7604740bb8fa704de09d413d8fed25562bbc7fd83450375013e00484f70006119406a846b015e04347fb403387aa0f7c7f884651fed006e04380031f76003c7f7803b0012006c02783a300be1a6c0498ff1021e00ca049c3a300063eec1e98ff71e7600ce0198fc8809f003c7f783c3001e016c049801508c6021c0018fbb1fde00ec004819100be1a843458033026a132c08a815900d211ba019c0071fe606247d7819a802b021c0018fbb001e3fbc01d80071fe600cc7e480151eee013c04980a31fe238fc56040a388fe0f0c1b840939eee3fbc0c880031f763fdc09f845d078223aa027c0031f76003c7f7803b000e3fcc00484230746017c34d86a121d61a443d98ff107a63fdc28e8dac802b001c7f9800f1fde0d3400480031f7600541d183d507be3fc48a78ff6802b00cc7e480031f760054027408f823a3fda027c0331f9209bc7f6804f00f709ec7fd404f800e3fcc004842300063eec0dd81890a2e3f3c0ad83e88067023c0038ff3001e3fbc1a680031f7600ec03a80ab24ca1e2c00d8f7702de3e9c0138fed04d63fac0a28214804f06c41078fdf036a05e200dd07b0d4204a2007c00f1f92002400d816f0179006e231846b0065003e00781c71eee000c7dd80071fe6064c004400f801e001c7f980090846000c7dd84db023a3fdc28e804f00360fe47e7401b808a006c1d18eb91d7602e403d8ff106a246e484080270906193c133407b89b604747fb83b30035013e2318465006746e47f8401b80363f3c0c4800900063eec7e480f31eee00b404e805f0d36440c08780328037006c7fb8009000e3fcc0018fbb015a13747c18e151eee1b6426d9119023a3f247678033a4ca3fc423191b88037003c004851d0036065c04b80bc80371b8c8ae840b000604447dd400f80063eec0b080bc801306440038ff300063eec7fc800f0012108420c8ff11fea00cc00d8f77005a47ec34d9103009e3fbc1e68a1506a23f241be9264809f06447fc800f000e3fcc00484211fe210647fa80331fee000c7dd801b1eee00b48fd869d0d12117417e401b83223fe400780071fe600242108ff108323fd400183d500363fbc0c6804180063eec7fb845d03223f2409c80ab0d521e747d340339fee000c1d183cb1eee006c1df8fee8037010426d4009801e3fdc7fc819100120f2c7bb801b1fea003403d8fa68037003c7fb800907963ddc1d18ff90322000c00d80fd1fdd006e0078ff7077e00260198ffb001e3fdc7fc80031f7600247bb802d013a47ec34e86a122ba1a2c049801b03163e9c2918fcf1fea056c360840b1fdd00260078ff71ff206440038ff300063eec0518009009e09bc7f6820f031606347ef8fcf027202b40ad80c109b63fbc2ae834d0eee419c35786c68183000c7dd8ff90146062c7e7815b015a06347e4800f1fee06447fa800d0a462c647d383bd1fde03c47f84009801e3fdc7fc819100063eec02a800900b23f247f880c1001a3e9c0788fef08ba0332060c0591fe201547e48ff700063eec74683d51fde117441f40a39ff2003c7fb819100063eec052809701463fd47d38fed081a0634107813908163f7c2b68fef0aba1174481404f9ff200cc7fd800f1fee000c7dd804f000e3fcc03a832d0dc21a3c39d878501be1e4428b8fed1fea06ec1ed80f51fdd024e0018fbb02c2003417980df032a08ec7f68335018100ce0078ff90322001c7f9807500063eec2e2827b01d23fbc0498fa70066025c0b0800d027604847bb84db02723a347f88059069e10a45b984170dc2037c7f6412180a6048209dc0031f76024c7d38161012e03a47f7827b001e3fdc7fc80071fe601d41d1813b1eee014c1da868f1fe20a7c50a8fc882770e8c0498fa7001a000c0748fef001e3fdc7fc819101fb011403681391d1a0ecc7f8409381d23fbc0078ff71ff20644049813b1eee01ec07e413b878e03f2049c27b000e3fcc03a80031f76024c7bb8053005a0274090d0b923f5024e0748fef04f6003c7fb8ff90322000c0788ff100b2024c07ec40b1fe9024e0038ff300ea029429180930b9503c61e88a1506a903a60078ff700063eec22e80f100aa00247e480e9019b001c7f9834d00063eec01d83690e7a1b1406680f782b6071a074c00f01d103c60078ff7077e001c7f98075001e3fdc13d80ed1eee000c7dd845d06ca03c4052809701463fd47d38fed081a03d439b90eb15da3fc41ea820f1fbe15b496740f5800e3fcc1a680031f76117401d836881e3001c7f9807504f60d340018fbb08ba00ec347873b06d103b602983c1013a42e40a840bd88163e9a049c6b3011901ee7fb800307460ee41d686a91fde3fc4020ca150271003e7fc800f1fe2010403d83af1fe901ee0208ff9001e3fc403d83a91fdd01ee7fc8041000e3fcc0078ff108163e9c049807b03b5024e1db8f768083000c7dd8ff900823ddc016809d00be1a6c0499103000e3fcc0078ff10842016403a81431f9202ac076832d03163f3c19383308083000c7dd804f01ea00347d38ff5014a02f4078800f1fe2064402081db023a000c7dd8fc90156001c7f9842100b203f407b899b2556)) (q (ReplayFast.packedGroup 6 0x22b2023d1ef087a13044548047114e16fc690837706c208443824047803610ba020c0410c56227c43a804909da12dc33d83e1114500de01b88ae80370124023801b115d014e2608820809f003c024404b913e229438985bf1d0619ec1b98e2a808f1944020c039115d00de2d185970b3a22744548e49114d00ce2378bfd07064a1200acfcd0acd003e01b8e5b088216e40078b95218e051c00a85e8801f110401b867f006601e416681a71bea003c6904033806600dc22085b90cfe01044b09218808311042dc867f14c2180a01bc67f0b72073429986030066093c01b8069041a0a4c482820f02262acc3ab8319059a0caa01bc4410b7200dc33f8603218e3b1c71585e8806f00cc2dc867f0c2e42442f08533224500ce220867f24ea46242f4402788820122012c6a9068d008602380b302da037200dc01b220a226200dc8b10e920c8c149889a803347bc02440158a9a15945a98a6a8027145c024400f9086083c2dc8e75235e0d7418a400d804a007c0f44009a5460aa2003c5bd05a1000e0078f77002a0e8c0018fbb005a003400c8fef079a3fd4050805f0d4a1acc0038ff30832004c7fb80091faa10cc28d81ae803300541d180031f76003c7bb802d02d6000c7dd80131fee11740078f77000e3fcc1a68015005a0e8c7334013802a0e8c0018fbb001e3ddc016800d00123f540038ff300ea0f4c1e78ff51fde02843e0834d1ce21a942ae86b31fbe004c7f6824f030e0aec7fc401580123f5400a8019035d005600a8fef001e0f0c7bb401980063eec0078f77005a018c0038ff3002a3fbc1a680091faa1a6c3778ae304f10056006835106fa003c7bb800d000e3fcc0018fbb002a3fd48dc80191f92102c7d3801b07963fdc0108ff9027a06fc3658fcf21ea02c200dc0031f7602ac0078f771f1e1a6c88180ee802b00247ea8287001e3ddc1e480031f7600b4050837500bd003e00d8ff5004e3fdc1e2800d00660f441a880071fe6006c7fa84190152003c006803307a2009c7fb835100123f54022806d022e3f241be8069000e3fcc00d8ff50832000c7dd851b1e762a8435c86d309ba1acc35b8c691f9e10cc25880c90136005488a4033804e3fdc00d8ff5000e3fcc0018fbb1fde00ec1a683b908ba0da439e869100720db42594027803600340048fd5000e0f5c09783f10d52104200dc00d00123f541ea801b0a6604bc0d09052803700341ea80091faa3ae475d801b2372417402284db022e1464204837922720be40c3886c8037000c7dd8ff71fde117400683d51f4a0efc01c8c7080330024157400d80123f540c2800c802b05a47d3400d9fe200247ea8fc9001a11ac0d7400d800e3fcc7f880150d961d3c73c800d1ff213747e78009050500567e4800324ca3eea007cff9001b122c004c00f001a3e9c00a80091fea147c27b8191003201540298fc91eee1aa408e8ff70a760f1442040198012003c7fa851f014a001c7f9842300ea000c7dd801902c61e1200cc00f001a3e9c00c8fef0096005400484f71d723aec00d8fc9004e00dc019807a806f0054007800d1f4e3fd47f880370c460eb404786a8806f001c7f9834f22f644ec0078ff5014a000c7dd8d73009e398c7bb403386a2416c1cc86490af611fc2418a090c524ba40838e81037a0ab2013c00f00123fd428f80a500063eec37280f7032d006e00780091fea147c05280031f76006c88c86e51da1006e0018fbb015600647f780150012499476784631a0a3fc200cc00f001a3e9c0048ff50a3e001c7f98423006e3ddc1dd8365014a10cc3af868b01cd0056004800f1fea147c05280071fe6108c0018fbb074600547f880191fde00ec1a6803708663ddc3ae83d70e762fc47fb4019802a3fc4007800d1f4e00247fa851f019d00561d1800f001a3e9c0048ff50a3e02940038ff3069e006c7f780191fee11946b9913b0029006e0038ff3069e00240078ff50a3e0294211803708663ddc3ae804f227635ca00cc3a3001e00347d380091fea147c05283dd08aa00563ae808c801f001c7f980031f76003c7f7803b002a006c00c83a307be0f4c7bb8ff1013a017c8bd835e803300240018fbb010e016400c8fa71cbe3aa435584f92232055a00cc087003600540078009000e3fcc0018fbb00323fc4019835f012e44640208e3e8033021c00d8015000e3fcc0078fef069a000c7dd803b0012108c03a8eb91d76024c231847f027a3f2483d805501561ad400c8953013a3fb40138f76812f00540018fbb001e3fbc01d80071fe600cc1af913b22f602ba02cc0870036001c7f9800f1fde0d340018fbb0012108c04b8fa701463fc49588058815f017c74c804f1eed028e0038ff308463ae475d8093027a4ac43654097869a397c88383f281270e641ad8023081a024c0b88cf4812714c433984450cf2132202cc015000e3fcc004842300ea016401991a2810f001c7f9800f1fde0d3400480031f763f3c26e8e150dbe03ac57140419dee03540b340338036003c7f780071fe6002421180031f76025c04e8fa71eee3bdc7e480ab017d006e00a80071fe6003c7f78009084601d40018fbb1fee03b47bb801b1f9e00cc0038ff300ea003c7f78009084600540768f7700063eec22e834d07460f545be8ff080670624020401b815a056c26e87771d5a385200ac00f1fde002427b80071fe6) (q (ReplayFast.packedGroup 6 0x37c91c8049154a434206fc31f181d03765f681cb151502fe1748439009102f648a804912ca010200cc2c10032021c6104019817a307c00c85a31805006601c8c21003201248f686170af9006605f80dd0032306a06ec0bd183e164460c40bd8092003c05e8c2112ca238205ecc19017a164c60d40bd817a02fe01c8c20817b01240c7864300d23074547910516220a6484e8c03001e306438a87490882288405f8213039602f206dc33903be0932005c00b1f010366005812481ab002c0fa40cf80160a82066c00b1c05032600589528183002c508407980f23c7205fc20d213d02f640c83c307763dd205cc289207502ce01c8d3b124e02c64b280488117022c215841d2061022e817841f206901fe03f824104863b5a03fce8f047e3a4a03cc1371c1d01ce08f83d308fe01cc01182d30c56133a03ac72d05721dfa039c3d30a1101c6038900f0be64082038c5ed0bde402a037c08b0735006e024800b00de01c4473894700d2006c3eb8c2f2362225c03c893900ea01ca03cc07111ce30bc18886830c5a16fc937892480e701a400d807111ce01bc61791b1112e251c17382b5000e1c741169253048d01be03888e700e601a44858c15061e06ac037407380e2239c0398563129501ce034801b112e01cc4a389390a8a072405882b50e3a08b403c807f070902c60348073112e24e44a3801b0fae02c203dc00b00f502c6005807580f6001a039c1c9016201d438e8717045a45c403c806900e601a400d894700e2239c44b8229048e0c2c125827d02be43a44474075839201a403a801a81630724034801b207a01c447380b1061e115c17b40b180f2225c3838947039201c4473824704fa43a46174075917e001a039c1d5219d01c64a7831f00f101be0418728801700e4024800b017213d44b287cc801702cc00587df010e02e2005c0b300d21f7400587e300e21f6c037807300ea02c416485fc816309fc3f781cb009e1fa203ac0b300e21f6c03487dd053202e403a806f00e609140e481cb0fd21fb412487030d9216d43e185430a8e0c142b387d10cd238aa038c071016602c43f384ed0fc902c627784f5108901c603880b30fea02c4038c0c9017a02fc064800b00e2033427980c0819b209c18f88368183030418f882d045e2002060c7ff045e0122038c071017e20344138715009101c605f80c900ea01cc39286cf173216dc3e880cd018213d4038881e819b079443284f3045e2172060c80f009e2022038c4f5108e01c403985c11d06072451c40bf817e13cc06440bf818202fa064c0b300161f8418f87e2818301d403985b30f261b9c06480b901660304005881d105a20341428800819302e418f8323009220540a78006817f02cc3f680bd89ea212a05cc84f017a02ce00580b3107621cc18f882a81670124315867b0166414403a806f00e6020c6eb916f1bd502ce005806912ca02cc40087ff063e204a059c06f00e61f243e287c7101a1c94116880517a21f3c00787d48017012434180b910421304262800b016602fc18881ab004a1f1403a807301920e3c8b783ee819318ac82840bf809202e405f80c10166420c27a87da8183392c72840bf809202e441084c50f9902ce41084c50f9a08ec41084c10016131431584f501661fdc3ee88f1062206ac01280be8167208426284c1001613d411d86830f860c440d58025017e30cc3e980b30f9d02fe0398235071d02e605c87f309ea213a05ec4f50fe502e64388069102202e44338b990f261b9c406882a817307543fe887100921a0c037807300d2204405c8703049209f406c87d8817301c48b8830b105502ce0378073100502c627a8850815f386c70585f11c4502a6070843f0139028e2aa8012813b383c708867281370adc49f8933013316741524007800e234c46580790c56012427684f50cf6233c43c85bf01b6231c46e832305ca22ca003c079000e026446c400791ae232c03c8679000e23542ca801304422334465844900f244144598069003615143b6889308c20122003c069003601e488288b3053219e42a291bb118e13d443c809b119a08841b3881909da072c46780071125026e14c84490c8247043b686090e62224c38b90948133167c2c8801300322352046c069060d01e601c88da802723d447d807911be004c2ac8323011901e604c82ed116e026c47d40138132004c03c809d23760dec47985910741027647d88df00f208ec04c8323116e0bc4225814880f32254034801b002623ec04e83a100f2232204ec8fb0132441445b809b8652232204cc03911f1025e72482da812700e4578408d811a004c0438049002e2c3c4dd8c710c5a16fc2768c850cbe23c4115408d8026023402783a0811b004c04691e103aa281459a8b2f0b9217ac57c8225091a46ec18185df01f1023601c8b328027023460480131656024c1768c988127004c00b8b2a802726d40098c89011a302416389c71932023e1818438811b2e8c18f8c9a810f0b94024407b8396151414d8225117e28e440c871d007608b43678805048e16c42da809902be09ec212914a80f346640e58dee80c714cc22240599afe0c7c62f404b802e0adc1524047812a36d4719404180720a9201bc1c903963484693401b803622b401b801b115a01040248047113a012c2cf88a6809701040248047113a012c454801b0b32) (ReplayFast.packedGroup 6 0x214075802301d20f341d1801f0c5a18ac21e840b00e600d477e8e93005e2b045a28463143e1644068403580e600d474f8dcd084200ac0668f3d04e215bc2f38eae806b00bc5e9869d22ba00d46f28f3d0ade15cc2f18df2810b03ac07483a30046007c1fe840b1d463c040428de881d703ac1fe8dae81d703a41e68dab069e008c6c9801f1b3e0e8c2058d81006a1aac89d886b233a17646de40e98096008c00f8013042e03cc075840b01d103ce1df83c31b6d03ae6d383cb1e6903a6336801f0cde09a4316862b0072412c074404b8046007c316862b0096004c10e82170aaa0c0407240e980fe127a072c62d0c5602440fd862b03fd035e6c9855d1b4d012e2f2804a80ff007c03f8dd91b9a08f46ea404b87a602b4011801f0c5a183c305866f0c5619b42c280d704c240fc48e804a81af008c1e980ad0c16183c2c2801f0c5a18ac01c904b14ca02d62e38f0d1d5e08f477840ad8046016a04ac62b09a6133c2928ee0810b074c01a4073803e027c04a8dd880b7007c10b404d83962a6201ec1211b4e00f46c94023809a01440238023040618ac305860f0b1600e415285df1d81013605a8013023201340118013003e18b4306862b078602441df82030ade36dc6cb80731b12016c8a481311b0a363c0558445007618b4317851709720e641a4800d036e3aa46cd82531b01016e009862d0c561552026c0231b4e004c30683cb1e6a080c0398e39003e3be475e809f233d008e0118da31e2201440238f13009a15bc2b985e31e4901367888051008e3c4c00f8ef5013e3c441fe80f91bf23c5a023c62d079a1462011c023003e18b433786670c5619b43178ef51b463c941388031043606e42f78b0d078639ac34d8013047643ac0268aed013a3c4c1e98f1d08ba00a601c8cec8047007c10d80230052100404285e2805306e40118365003e18b433786670cda18bc05681e90e4201340148ef51b46377476d809d00b608fc0b28046815b007c337866d04720992042c56f003e3bd46d18f131e2e00c479e4023803e3e4c10d401f8c5a19b431780e901e60214056839901ae0a9c00f821904ae003200fc0f30c5603a400f80d7002602b40118d051b4e0efc6db84cf0cda04342fb82a7010a365c1cc8349073e15bc306820d02560c040398d931b0a0a546c4803d04a202ac0db8d9a81af02b408882131e3603cc07480ad042634140758012815b0214011801f01e618b4307860b0c56162c04885f7015a36ac79f820f01fa041a056c02301e618b431580910bee007c00983af021e36ca042c01f0109008e00f8023010b08241038da28047008c07980e9073e008c07b80f3002618b431580911d820a3c15285a114b1008e307860b0b0e44a433680e901e6007c10482011b7a364c1538039003e03a407984d71b5e18b431592870af2369c6cd855d0b5a358a00fc0f300260f0c06b80f301d219b426b82a7250e0e640118611010a290c1288cf504ae048400f862f01ca0d241cf856f022a3b7c7098e590b0202b40db8ebc810b035c07980e90cda135c1539287081e0e6403b862d0c5e0034042411581ae03cc074866d054e4a1c26b8f2d081e01dc316862b1e7204541008579010a3b7c14782aa822b035c07980e9073e183c305858681f33c442058ddc81af03cc009805b01e603dc00983c9076e3cfc20580d71bc9016e02d811881ef03cc00980e90c5a183c305862f047603dc006820f226208048ac839d023103de11d80e901ee03e408a8117237202146d380f3002603a431583bf1b6e13242678441052a0c046d1408581e603a408b8399003e46e40098121078603a4079862b00260f2c09284c90a66378473d80850882056419d8294824b0f0c79a4121806200bc74d4117822a03cc00981170816046608c8ec31b5504661d483b71b4d045e6f283b71b01045610481110c16183c2c580f30c5a18ac04885f71d820102088c20901e603a4307860b073e1eac2c340f9822203e4087c2131e3503e608880f701f203cc009810f1b66044e1db8f3e822303dc07c80f3002603f496d810f81e603a4336810e81fb03cc074866d01fa043e26b9287081d03f61098f1301e60ebc00940f981e6004c074862d0cda37b407c8de1054e104c6f2835307620dfc0228d8081f303cc1dd801281ef03dc03b823b01fa03e2086c3c302170eec6d94107802618b43368f3f07760f2479481071b5503e6079801301d218b4307860b0c56042c07c8f2907860efc6d58f43041213242c582e2821703cc074866d054d03f60798013076e01dc07980130c5a19b41d483af01fa3cc46d981079e6e099c022811881fb03cc00983b307520e0403b80e90c5a183c305866f0c5618bc07c8da71d363cd410484c9091214cc2c58ebd1c26060473d857702c2255207cc0f304ce08c207bc07701e6004c074862d0c1e182c315866d01ee3cdc15380f9076e099c07e8209008a162c8cb80910072104c15285f71d8103f66cd82411b2503de03b80f3002603a433680f7054e0ea407cce9f04823b8a07bce9b04823b7a068c10b01a103d631580f081e718ac07680f18072006a077cc0117fe17245fd40ed8092199c86e40eb87763c42054c66f0cce18ac336862f015103a601c80e9175e0122074c62b0035039e2ef85c71e49037e337916c817701a405d4013802602c401c8bab195e)))) (q (q (ReplayFast.packedGroup 6 0x18400182051d2e157401c8d66805748ec006c43d0cda001400480130a2e19bc333800d1e2203e402280471e260ecc78e8f8900c602747548e76801b18ac004862d012215bc0028013003e19bc333866d0c5e0ea41df8f131e3a16047c48003042a481c04e84b9023a00ec82a82a71c6a0d240068253015606dc76d400988820022013c40b254d008e315803e802f3aac0118e00800b00140138016804718ac6478463026d008624d8136802f0014004c01f254d00160248039006a00140048051009a017407a8017024604c428b85f3003e4a7c37d86a10d22386c7ac845b0965005e0048051002603d402486670b1d001600f802304360014317801f0012013494f8051006a008c316802104da005c19a830105161c448bd86ff00be00b40188bc31cd237f473d80e103a201d200bc017006a00240118051009a0014010826d0c56007c94f82ef0df61a8c34a828b005e00ac1918d7e805f18ac20a402b803e0024026929f006a008c0288005004209b437d86a30d2a0a2c009862d064635a42c9804a8043007c94f8ec91cda00bc0168031005600847028ebd1ba204ac20286fb1d9a3b1435285230832205a017c05f0d461a5438440218c5a18bc016802b005e38146e88e8b01c2008491a8074800b007c004804d253e014401a80230c56017403e833505d20c0420a800504de0a2c388917b1f1e017c0168088800b09b4145871122f646047c7805f000a00b404682cb030a37da046c62f01c206140b981ed1b8902263178dd122ae381203ec01f0046085c02e807d002e00240118ec900ba007c026929f00a218ac09181310df6381476686a5026e1acc2318a1f0a2e10ea00bc76f002e22e203ec05d0c5600e403e8b7f05de22e203ec62d0c56002401a80510026013402e80391ace18bc04981c9058e17f4046804b0e3a04c42b886cd236a0faa02ec01f0046086a02dc5870135013602e805b009a022403e404d809a0144009800907d502260988da280fb014402e80090046365c6c7804d0026007c10d83eb05de0c0408f8d8925da0b2c58e405d806a00242f98db2809b017402681c906ca00246d980350046007c316862b0c5e086c2f9803905de024c6bc8d67194e2dfa02ec0091b6600d42f9805b807222e2028c023003e085c1d1862d00a2016c6d380091b6644c41a883af1b55016e004810b00a300241e48051021a3cc2028c00907920e8c089862d0012008c764803506a24a1c898839b1bda3a9c2b781b2809b008c02d40358012007c7828d9f0792002400f8f051b3e4a7c01a86a10d16013402881591dea03d400f812b02463c1c3c88e7280a30134004862f01c2007c3338ef50256048c2a08048809b007c70580091e0a367c0118eb5253e00d435086910c56013401c805100fa272c2798013003e0124259805c80fb004c00f804908b601762618f0680af18b43158d9119b5014600480130cce07dc024404d803e382c315862f087e007c06f919f1c6100d637d801f0f823be431683a307623bf41a892870d0a0172011c023006a014402b803900e60bbc02640738c5a18ac04d405780a2008c316862b00ae40fc177809a80af00d400f80230cde19b4130862d0c5600e45324051806a007c10e404da07e007c31585df016900f6316862b0c5e013462640358046080c01c862b01cd008e01a801f0046080c77a4035806a007c0118d9f00123c141e4856f1d263d1c351869300e500d600f80231b3e002478283c9002602842b7866f0cda17b478685811dfa0f9401a82031d263d1c017869d168a457478084051bb209a4825807f00f900d600f8ef5004715bc0048023006a17bc2f98f5f0b02002479f83b700260f9400f929f007a00bc37f8b450d3a3d348ae8405251d00d62b78023001200d4025c3a300e61aec3528f96807b3a9c1018f1a806b18b4009810d076e0f2479f8f310a32160494380511ebe37b401a8ea6804700243168db30be6008c009810d075e369c6d592870a3216046c080511b7a364c01ac27110d1008e0048db30be615bc01180391b6e0e8c0048db30be6007c316866f0c5619b431785a91ace1e0c8758da30406364c06b91f5079e09a46d58405233a36ba011c0090cce18ac24b91912446287a004c01f0c5a18ac011804b01d200d41f380091b3e36dc06b8217007a3ff41ca8dbd0bde0a5c6b3403d8046007c01a80091b3e035c316862b0072359c2f785e71b79002602580e9006a0f9c011801f0c5a18ac0048f071d263be42ae8217007a00e46b38057072201243158039054a007c316810521ca173c7864057803e3a4c2ae862d0c56026201ec3e70c5a18ac1ca80988013008c00f821700ae03a41d18023006a00f404f805f0d461a4c02583e70c5a18ac0048ffd072a02242f78eaf1e72157404cc43d01a102262b783a300e700e42d4400980ae03a41d18023006a00f4316862b0c5e0024533803900e617bc1388d671cd6072c22c8e9a810b164404c407394ce015c02580e9006a0f9c22c8f931e71015e07483a3004600d401e809f00be1a8c349869500960f9c7558f350aba02b402b80730bde3e4c7b340738c5a18ac6b38089002e40fc7754057874615bc7fe85a50bde3d9a01ac04b006a0ff47a880e90746012c01a8db7003e3c1c0118eab005e2f4c34d90eb079a3d0c1a78f3d00ae15bc2f38f66806b) (q (ReplayFast.packedGroup 6 0x960638d6b17da009418f8c4c804b474c19a80251ad62dbc1948bec804b2a94626401b8b86006a011cb7b17f60ca46be40018002034a010c00111e1007e0008e90803b00047a0401b8002394a008c07b0709002e287815501fd002600880090036238a004c0490016023c00440118022006e058800a802f1664009401181660c7c003400b8072002c69b8011009e349a008c0b317ae005c000800b1a6e16ec004801106221a04339801b1496020c14890f2803700040048011001634dc1888d330d0216ec3398bd710b2089400d8ac908860b8476e401b8a8a1a040e5807b059e3f8c1c2401197ae02cc18f8c36801702cc0058d2700220ddc5eb80130bd6000c4e1801786522d62008c0011a6600240058d2703aa292c2df80110c3a153c2a69163054a01dc5eb8a69044a1e4c36a804917a223c461b4011801636c4693400d8b3e004a005c0b30b3e01a40098ac90016292c01b8bd71a6637bc8cc400b8166002418b80830b86002c132828d186e0c7c5eb400b8b3e004c04285eb0012179487d8589210e0acc1e68a42801300e4285804912ca02da002c3670025000e2cc85a305490006308862b0c160014000800b092e0024035800307aa44a40088009000a000c00083d52252007c33686670bf601ac005862b057e010c760820b1e4a17bc77a400380120014035800b0002183c333862b0c5e003407080172316000c0a9401780120014000801f0cce19b42ff806b00e50036002800900d618ac333800b001a118c24b922309fd00360028009001a0e8c00584970002007c09b80791c46384c0578211041638040408e04801b0014004800107a244a400584970c1618ac308806b001a00462318491026e038c7118e17252a0042006c005001201ac00083d12252007c33686670bf60f6c005862b057e010c760820b00e1002600b800900020014316860f0c1618ac048820b0b0d0026009800b00120ecc78940098026002c00483bf1e21002e000801f0cce19b42fd800b00020014316860f0c1618ac006801b00d63c74105805a8037000400283d722520474039400d80160004002862d0c56003408e84cf08fe44a4048400d80020014316860f0c1618ac00d400b80020014316860f0c1618ac005800d002e006e048858704163c7200bc001003e0402006c00100163d9c00f8f070746391402a8005001a0f540678f58801b00047b3862b1e8644a42b980408017000400f862d0cce18ac336800b0bf644a400680ed013500462b982a4801b0004894801f0cda199c2fd862d0c560242005c00b000a19b41eb8023100e49f4292840e80170004002860f0c56002c008800d002e0f7c04a84cf041648540374017801a0014005860b0c2239142478f63002e0f540f7401780023d9c7a19129003900360088001003e19b433385fb00160014099812d024e00347b38f071c8a3d8c742853d015609c42159053019211ac7694011800a005c0358017000a004400f917f0002007c33686670bf618b4307860b0c5602440728586802f000400f866d0cce17ec00580050c5a18ac78e83df014500460978f1c8017006c0108001000a183c30586670c56002c00b8ee1004a0e5c2c3801109a614fc105819f01510096004866d17aa103a005c001003e00141d183d71dfa3d2471e8f3f011617bc13880550015008600d8001003e199c33685ff0c1618447b38f071c8a123c29c8f631eb23d0c138842b00aa17c405381f909c2135c1d180c0803700041c08ee12252006c7b38e451ec6007623585730179006e1c08ee1000a18ac00b83dd003a1334099801a803b00141c08ee1002e0f74333853f005e006e000801f1e4a3c6c7888ef504e2029c06c4017800a199c31584cf099204bc29f400d800a04cc0154003833e13fa000c62b0072006c0768003000a004c0068133024e000470f83b3077e385c0048e12800300340018301007218ac000801919e20c7c5de4001801a000c0028017003e0004105823b023604cc00e801300423a147838e45043e3b3200bc211000900060028003001a049c099801d002600e400f862d0c56000400b8a5f147e0d9c01280211e6a009c24f40258cce384c90b8048802f00740028003001a049c1808039003e005c7008e0b1bfa0cdc01e4017803a0014001800d024e0c0409980130072005c01e802d004a012200bc0131d56005c012c1371cb6126c6094001800a000c0068127023604cc00e8013007219bc3158181004a00040188e691b9a3aac0b08281026d00c6337800500060034093801d030200e402b813302360094009862b0c5e072c1808ab7153200840164001803e380470582430001009600980050c5a182c315862f0c22297c51f82d706ce387c709849b008a14642488a44801b007401c8003000a007c337862b0c5e08443548025219e003410584510061007601c8003000a007c337862b0cda04b4108806d0d5200741348897046601fa018c66d003e19bc134862d0c5638047058e13000215741218a5e805f00141f88005025a007c316860f0c16199c315866d07be0f5c30180c3013500b600f8f07066e3a12015c1271c3d0036002862f024e0382001c00300910026002862d22c9000e002862d001a3c6c001801307760ebc78891651e25000e00f8ef5001a3c6c0048517000a18b431585f300560f5c1ee8f131e22) (ReplayFast.packedGroup 5 0xc7c0314005801e009400c800500421c74366801f000200b402581cb1b96008a00fc00109da002400f831f001e009402b825f004500860078025004200bc27a88bf0076072c0168056805f006418f80218032003c0128005000200b402581cb00420ac43c0860480431b54376800f02b2009428b81cb2186032c0ba80da803301a4035806f053600640028049001e009400084ed0012007c02d81cb1032008a002c001000a008402d802f00310086002806900d60d9403780210e3a1b3c0248f91001e0fb40128b8b0045008601088be800b0014018c04f063e0112017c049005b007c2768008800b012400280f0804307240e5925b004900161b2800f0296001200ac1c903964aec01240138602001c0784005800a0092003c3030872208425b805323760c0c034800701c200547df920b1f82004c9158f6e802b00541cf8fc0800f00bc0148007004201a401780290606208425b91bb005a0e7c019803110ee3c5405d403180d20ca4975402f80420002016c06900420314029802f087d00a62628820804303148d28683035600a429f802108020192010c0c5234a1a0c0d580290a7e10340104029818a06ac188818b02f5009e1d1843280270edc00940158752004a004c65f0011002e0058093004e197c00a4027804e0002005c00b0091006e0fe808480170004005801301063c6401581e08017002c2cf8024802b00dc004400b83aa0002001c063007e0ca40308049063e01ac17484390003000c01680490212197c000801b063e0bfa001c04509ea00f2000c0690092042400180290b7600042b183188007008c03c8003004a002c01685450b92005427a80310022011200ac003004a151403c800b00ea004401e400b80d200e401a4003821216fc024800f0052000c89c854d002a002c1a1403989ea017a016c04f09ea00ea014c02909ea01b2001c0490212000c21e802d1a4207740f940038006004a01bc4ed00bd008e01b802300ba0c7c02640258072009203ec03901dd01ee01c80dc80b300e402c407980720af203bc039145901d601c87f080e700e441c407180722f2a037c039172d01b601c89f880d700e454c406380722a2a030c03914f9017e01c8ab680bb00e462d405b807228a202bc03914dd015601c8c6280a300e4600404f807233c2026c03917f5012e01c8a1a808f00e45ff404580722ef2021c039105100fe01c8af4807b00e44cb403b807227f201bc0391af900d601c8968806300e44264023807213ec01c80bf0045007604b801d068500be03584c3071900b62868fe1096a060c29d402b8352020c18b817d0b8610f451182f509be104a013c01f0091))) (q (ReplayFast.packedGroup 3 0x1a4004800f00320894001829b002e004402a8015017100460ff8005002215144e18024802307fc004800f0b920c7c0398011004a03c44d88096802f008c0208a690b221e3c012871b117e072469080168033002402b831f00b50026034804500a2010c0378005001e07fc0318019009609fc03e801f0012009403d910b09e21cbc3cd87bb00ee012476585f5087a0c94052801d00ce01c200ec63b0cee141406a8759004d00262a684ed0012007200fc0410b2200942df8041002e040c1848d210afa185c1fb80fb01e100660ea8025000a012403b802b01e1003e0028059008d00160248019006200640348005007e) (q (ReplayFast.packedGroup 2 0x12400580090005002e00580488003112c0004003800607c2005c659000100262628000800f0c140004005810e0002001c049000200a400340018002000c02480130871000e00080690012001400781ff0046000c00583170b860754041829b004a01242f2800d0392006c0e7400d9032129c00640038046) (ReplayFast.packedGroup 0 0x200140014001800e002400080488013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36859 : (runProg 6 (evenMask 217) (s36859,get4 s36859 0) p36859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h52 h64 h79 h84 h93 h102 h106 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s36859 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4263,Z7639,(R u1 Z4 1)⟩,⟨(R u84 Z997 84),(R Z5208 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1954 102),(R (R Z5586 u93 93) u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2929 u116 116),Z6114,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4742 u12 12),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1198,(R Z5328 u93 93),Z1198,Z1198⟩,⟨Z2225,Z5682,Z2225,Z2225⟩,⟨(R u126 Z3305 126),Z6328,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4861 u12 12) u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u84 Z1437 84),(R Z5424 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2413,Z5799,Z2413,Z2413⟩,⟨Z3524,Z6510,Z3524,Z3524⟩⟩,⟨⟨(R Z704 u110 110),Z4964,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1765,(R Z5507 u127 127),Z1765,Z1765⟩,⟨Z2658,Z5954,Z2658,Z2658⟩,⟨Z3783,Z6864,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4403 u93 93),(R Z7762 u28 28),(R u65 Z31 65)⟩,⟨Z1025,(R Z5237 u106 106),Z1025,Z1025⟩,⟨(R u7 Z1990 7),(R Z5615 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),Z6160,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4790 u12 12),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),Z5356,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z5700,Z2248,Z2248⟩,⟨Z3355,Z6376,Z3355,Z3355⟩⟩,⟨⟨Z583,(R Z4878 u12 12),Z583,Z583⟩,⟨(R u31 Z1558 31),(R Z5442 u127 127),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u46 Z2469 46),Z5820,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3589,(R Z6558 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z790 79),Z4984,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5525 u93 93),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u52 Z2680 52),Z5988,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3835,Z6898,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4485,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5276 u106 106) u127 127),Z1082,Z1082⟩,⟨(R u102 Z2070 102),Z5635,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z3034 57),Z6212,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4810 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R Z5389 u127 127),Z1338,Z1338⟩,⟨Z2285,(R Z5762 u106 106),Z2285,Z2285⟩,⟨Z3413,Z6422,Z3413,Z3413⟩⟩,⟨⟨Z599,(R Z4896 u12 12),Z599,Z599⟩,⟨(R Z1655 u95 95),(R (R Z5472 u106 106) u127 127),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R Z2506 u110 110),Z5840,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3642,Z6636,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z849 65),(R Z5013 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R Z5551 u93 93),Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z6030,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3886,(R Z7130 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4675,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1124,(R Z5303 u117 117),Z1124,Z1124⟩,⟨(R Z2160 u58 58),(R Z5651 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3195 126),Z6276,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4828 u12 12) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1421,(R Z5407 u127 127),Z1421,Z1421⟩,⟨(R Z2342 u110 110),(R Z5780 u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3469,Z6464,Z3469,Z3469⟩⟩,⟨⟨Z663,Z4946,Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z5490 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z5857 u117 117),Z2596,Z2596⟩,⟨Z3696,Z6688,Z3696,Z3696⟩⟩,⟨⟨(R u84 Z905 84),Z5039,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1865 u116 116),(R Z5569 u93 93),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6070,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4067 u93 93),(R Z7502 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4291,(R Z7691 u28 28),(R u1 Z9 1)⟩,⟨(R u84 Z1002 84),(R Z5218 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1962 102),Z5592,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6124,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4746 u12 12),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1206,(R (R Z5336 u93 93) u117 117),Z1206,Z1206⟩,⟨Z2235,Z5687,Z2235,Z2235⟩,⟨Z3318,Z6348,Z3318,Z3318⟩⟩,⟨⟨Z535,(R (R Z4865 u12 12) u106 106),Z535,Z535⟩,⟨(R u31 Z1461 31),(R Z5428 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2425 u15 15),(R Z5803 u117 117),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3531,Z6520,Z3531,Z3531⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z4969 u93 93) u106 106),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1788,(R Z5512 u93 93),Z1788,Z1788⟩,⟨(R Z2662 u116 116),Z5962,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3800,Z6885,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z35,(R Z4413 u93 93),Z7799,Z35⟩,⟨Z1044,Z5245,Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5622,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),Z6176,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,(R Z4794 u12 12),Z387,Z387⟩,⟨(R u121 Z1276 121),Z5361,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R (R Z5704 u117 117) u127 127),Z2256,Z2256⟩,⟨Z3373,Z6384,Z3373,Z3373⟩⟩,⟨⟨Z587,(R Z4883 u12 12),Z587,Z587⟩,⟨(R u31 Z1566 31),Z5447,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2487,(R Z5827 u127 127),Z2487,Z2487⟩,⟨Z3609,Z6602,Z3609,Z3609⟩⟩,⟨⟨Z797,Z4989,Z797,Z797⟩,⟨(R u52 Z1821 52),(R Z5529 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6000,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3859,(R Z6972 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4571 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5285,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z5639 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),Z6232,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z459,(R (R Z4814 u12 12) u93 93),Z459,Z459⟩,⟨(R u31 Z1353 31),Z5395,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R Z2289 u106 106),(R (R Z5767 u106 106) u127 127),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3422,Z6430,Z3422,Z3422⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4900 u12 12) u117 117) u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1659,Z5478,Z1659,Z1659⟩,⟨(R u57 Z2524 57),Z5844,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3649,Z6650,Z3649,Z3649⟩⟩,⟨⟨Z864,(R Z5018 u106 106),Z864,Z864⟩,⟨(R u52 Z1837 52),(R Z5556 u93 93),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2827,Z6040,Z2827,Z2827⟩,⟨(R Z3999 u12 12),(R Z7217 u28 28),(R Z3999 u12 12),(R Z3999 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4695 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1128,(R Z5308 u117 117),Z1128,Z1128⟩,⟨Z2198,(R Z5665 u106 106),Z2198,Z2198⟩,⟨(R u126 Z3201 126),Z6294,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,(R (R Z4837 u12 12) u127 127),Z493,Z493⟩,⟨(R u84 Z1425 84),(R Z5411 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2347,(R (R Z5784 u106 106) u117 117),Z2347,Z2347⟩,⟨Z3475,Z6476,Z3475,Z3475⟩⟩,⟨⟨Z680,Z4950,Z680,Z680⟩,⟨(R Z1734 u38 38),Z5494,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2610 u116 116),(R Z5861 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3725,Z6700,Z3725,Z3725⟩⟩,⟨⟨Z915,Z5044,Z915,Z915⟩,⟨(R Z1869 u116 116),(R (R Z5573 u93 93) u117 117),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6078,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z4099,(R Z7530 u28 28),Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4307,Z7727,(R u1 Z14 1)⟩,⟨(R u84 Z1010 84),(R Z5223 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5597 u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2952 121),(R Z6132 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4750 u12 12) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1223,Z5345,Z1223,Z1223⟩,⟨Z2239,(R Z5692 u127 127),Z2239,Z2239⟩,⟨Z3323,Z6356,Z3323,Z3323⟩⟩,⟨⟨Z574,(R Z4869 u12 12),Z574,Z574⟩,⟨(R u126 Z1542 126),(R Z5433 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u79 Z2434 79),Z5808,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3547,(R Z6538 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z758,(R Z4974 u93 93),Z758,Z758⟩,⟨Z1793,(R Z5516 u93 93),Z1793,Z1793⟩,⟨(R u52 Z2667 52),Z5972,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3806,Z6889,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4453 u117 117),Z7826,(R u1 Z39 1)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5255,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R Z2051 u38 38),Z5627,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u57 Z3019 57),Z6190,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4798 u12 12) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5377 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2267 u12 12),(R Z5753 u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3380,Z6400,Z3380,Z3380⟩⟩,⟨⟨Z591,(R (R Z4888 u12 12) u127 127),Z591,Z591⟩,⟨(R u31 (R Z1578 u15 15) 31),Z5451,(R u31 (R Z1578 u15 15) 31),(R u31 (R Z1578 u15 15) 31)⟩,⟨Z2497,(R Z5832 u117 117),Z2497,Z2497⟩,⟨Z3616,Z6610,Z3616,Z3616⟩⟩,⟨⟨Z811,Z4994,Z811,Z811⟩,⟨Z1825,(R (R Z5543 u93 93) u106 106),Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),Z6008,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3866,(R Z7000 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4587 u106 106) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z5293,Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z5643 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6248,Z3071,Z3071⟩⟩,⟨⟨Z469,(R (R Z4819 u12 12) u93 93),Z469,Z469⟩,⟨Z1375,(R Z5399 u117 117),Z1375,Z1375⟩,⟨Z2293,(R Z5772 u106 106),Z2293,Z2293⟩,⟨Z3428,Z6440,Z3428,Z3428⟩⟩,⟨⟨(R u79 Z629 79),Z4922,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1689 65),Z5482,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z5848 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z6658,Z3665,Z3665⟩⟩,⟨⟨(R u84 Z892 84),Z5026,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1848,(R Z5560 u93 93),Z1848,Z1848⟩,⟨Z2832,Z6050,Z2832,Z2832⟩,⟨(R Z4031 u12 12),(R Z7358 u28 28),(R Z4031 u12 12),(R Z4031 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4715 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5315,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2214,(R Z5670 u106 106),Z2214,Z2214⟩,⟨(R u126 Z3208 126),Z6304,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z516 u12 12) u15 15),(R Z4843 u12 12),(R (R Z516 u12 12) u15 15),(R (R Z516 u12 12) u15 15)⟩,⟨(R u84 Z1429 84),Z5415,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5788 u106 106) u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3500,Z6490,Z3500,Z3500⟩⟩,⟨⟨Z686,Z4954,Z686,Z686⟩,⟨(R u102 Z1739 102),(R Z5498 u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2617 52),(R (R Z5865 u117 117) u127 127),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3752,Z6788,Z3752,Z3752⟩⟩,⟨⟨(R Z941 u20 20),Z5049,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1888,(R (R Z5577 u93 93) u117 117),Z1888,Z1888⟩,⟨Z2888,Z6092,Z2888,Z2888⟩,⟨Z4113,(R Z7590 u28 28),Z4113,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4351,(R Z7753 u28 28),(R u1 Z18 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5231 u93 93) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z5611 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6144,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4784 u12 12),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),Z5350,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z5696,Z2243,Z2243⟩,⟨Z3341,(R Z6364 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z578,(R Z4874 u12 12),Z578,Z578⟩,⟨(R Z1547 u93 93),Z5438,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u46 Z2458 46),(R Z5815 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3564,(R Z6548 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R Z4978 u93 93) u127 127),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5520 u93 93) u127 127),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u52 Z2672 52),Z5980,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3825,Z6894,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4461,Z7850,(R u1 Z43 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5271 u106 106),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2055,(R Z5631 u127 127),Z2055,Z2055⟩,⟨(R u57 Z3029 57),Z6202,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4803 u12 12) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R (R Z5381 u106 106) u127 127),Z1328,Z1328⟩,⟨Z2275,(R Z5758 u106 106),Z2275,Z2275⟩,⟨Z3386,(R Z6410 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z595,(R Z4892 u12 12),Z595,Z595⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5467 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u110 110),(R Z5836 u127 127),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3633,Z6626,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),Z4999,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,(R (R (R Z5547 u93 93) u106 106) u117 117),Z1829,Z1829⟩,⟨(R u126 Z2809 126),Z6016,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3881,(R Z7085 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4641,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1116,Z5298,Z1116,Z1116⟩,⟨(R u46 Z2147 46),(R Z5647 u117 117),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3120,Z6262,Z3120,Z3120⟩⟩,⟨⟨Z480,(R (R Z4823 u12 12) u93 93),Z480,Z480⟩,⟨(R Z1390 u95 95),Z5403,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u46 Z2299 46),(R Z5776 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3445,Z6452,Z3445,Z3445⟩⟩,⟨⟨Z652,Z4937,Z652,Z652⟩,⟨(R u65 Z1698 65),Z5486,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z5852 u127 127),Z2560,Z2560⟩,⟨Z3689,Z6674,Z3689,Z3689⟩⟩,⟨⟨(R u84 Z901 84),Z5034,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1855,(R (R Z5565 u93 93) u127 127),Z1855,Z1855⟩,⟨Z2839,Z6058,Z2839,Z2839⟩,⟨(R Z4043 u12 12),Z7469,(R Z4043 u12 12),(R Z4043 u12 12)⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4737 u12 12) u93 93),Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5323 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2221,Z5674,Z2221,Z2221⟩,⟨(R u126 Z3301 126),(R Z6312 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4847 u12 12),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1433,(R Z5419 u93 93),Z1433,Z1433⟩,⟨Z2402,Z5794,Z2402,Z2402⟩,⟨Z3506,Z6502,Z3506,Z3506⟩⟩,⟨⟨(R Z700 u110 110),Z4960,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u102 Z1751 102),(R Z5502 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2632,(R Z5869 u117 117),Z2632,Z2632⟩,⟨Z3757,(R Z6844 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u84 Z947 84),Z5054,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1902 102),(R (R Z5581 u93 93) u117 117),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2925 u116 116),Z6104,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨(R Z4197 u93 93),(R Z7594 u28 28),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4267,(R Z7648 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z998 84),Z5209,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1956 102),(R Z5588 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2930 u116 116),Z6116,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4743 u12 12),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1203 u20 20),(R (R Z5330 u93 93) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2230,Z5684,Z2230,Z2230⟩,⟨(R u126 Z3306 126),Z6332,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z529,(R (R Z4862 u12 12) u106 106),Z529,Z529⟩,⟨(R u84 Z1438 84),(R Z5425 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2415,Z5800,Z2415,Z2415⟩,⟨Z3527,Z6512,Z3527,Z3527⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4965 u127 127),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1773,(R Z5508 u127 127),Z1773,Z1773⟩,⟨Z2659,Z5956,Z2659,Z2659⟩,⟨Z3793,Z6865,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4405 u93 93) u117 117),(R Z7763 u28 28),(R u65 Z32 65)⟩,⟨Z1027,Z5239,Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R (R Z5616 u106 106) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6166,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4791 u12 12),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),Z5358,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2250,(R Z5701 u127 127),Z2250,Z2250⟩,⟨Z3357,Z6378,Z3357,Z3357⟩⟩,⟨⟨Z584,(R Z4880 u12 12),Z584,Z584⟩,⟨(R u31 Z1560 31),(R Z5444 u106 106),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2472,Z5821,Z2472,Z2472⟩,⟨Z3591,(R Z6560 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z791 79),Z4985,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1818,(R Z5526 u93 93),Z1818,Z1818⟩,⟨(R u52 Z2683 52),(R Z5990 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3837,Z6900,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z5277,Z1088,Z1088⟩,⟨Z2073,Z5636,Z2073,Z2073⟩,⟨(R u121 Z3046 121),Z6216,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R Z4811 u12 12),Z436,Z436⟩,⟨Z1339,Z5390,Z1339,Z1339⟩,⟨Z2286,(R Z5763 u106 106),Z2286,Z2286⟩,⟨Z3415,Z6424,Z3415,Z3415⟩⟩,⟨⟨Z609,(R (R Z4897 u12 12) u127 127),Z609,Z609⟩,⟨(R Z1656 u95 95),Z5473,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,⟨Z3644,Z6638,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R Z5014 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1834 52),(R Z5552 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6032,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨(R Z3975 u12 12),(R Z7133 u28 28),(R Z3975 u12 12),(R Z3975 u12 12)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4681,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1125,Z5304,Z1125,Z1125⟩,⟨Z2189,(R Z5652 u127 127),Z2189,Z2189⟩,⟨(R u126 Z3197 126),Z6280,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4830 u12 12),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1422 84),(R Z5408 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2344 u110 110),(R Z5781 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3470,Z6466,Z3470,Z3470⟩⟩,⟨⟨(R u46 Z665 46),Z4947,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1706,Z5491,Z1706,Z1706⟩,⟨Z2605,(R Z5858 u117 117),Z2605,Z2605⟩,⟨Z3708,Z6690,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z906 84),Z5040,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1866,(R Z5570 u93 93),Z1866,Z1866⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6072,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨Z4071,Z7508,Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4295,(R Z7692 u28 28),(R u1 Z10 1)⟩,⟨(R u84 Z1004 84),Z5220,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1963 102),Z5593,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2949 121),Z6126,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4747 u12 12) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1207 u20 20),(R Z5338 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2236,Z5688,Z2236,Z2236⟩,⟨Z3319,Z6350,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4866 u12 12) u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5429 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2427 u15 15),Z5804,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3534,Z6524,Z3534,Z3534⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4971 u93 93),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1789,(R Z5513 u93 93),Z1789,Z1789⟩,⟨(R Z2663 u116 116),Z5964,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3801,Z6886,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4415 u93 93),Z7808,(R u1 Z36 1)⟩,⟨Z1046,(R Z5246 u127 127),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z5624 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6180,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4795 u12 12) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5362 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z5705,Z2259,Z2259⟩,⟨Z3375,Z6386,Z3375,Z3375⟩⟩,⟨⟨Z588,(R Z4884 u12 12),Z588,Z588⟩,⟨(R u31 Z1568 31),Z5448,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2488,Z5829,Z2488,Z2488⟩,⟨Z3610,Z6604,Z3610,Z3610⟩⟩,⟨⟨Z800,(R Z4990 u127 127),Z800,Z800⟩,⟨Z1822,(R Z5530 u93 93),Z1822,Z1822⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6002,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z3860,Z6978,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4575 u106 106) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5290,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z5640,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),Z6236,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z460,(R (R (R Z4816 u12 12) u93 93) u106 106),Z460,Z460⟩,⟨(R u31 Z1358 31),(R Z5396 u127 127),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2290 u106 106),(R Z5768 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3424,Z6432,Z3424,Z3424⟩⟩,⟨⟨(R Z623 u15 15),(R Z4901 u12 12),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1663 1),Z5479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2525 57),Z5845,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3651,Z6652,Z3651,Z3651⟩⟩,⟨⟨Z882,(R Z5019 u106 106),Z882,Z882⟩,⟨(R u52 Z1838 52),(R Z5557 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2828,Z6044,Z2828,Z2828⟩,⟨(R Z4003 u12 12),(R Z7253 u28 28),(R Z4003 u12 12),(R Z4003 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4699,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1132 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,(R Z5666 u106 106),Z2207,Z2207⟩,⟨(R u126 Z3203 126),Z6296,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z509,(R (R Z4839 u12 12) u106 106),Z509,Z509⟩,⟨Z1426,(R Z5412 u117 117),Z1426,Z1426⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3488,Z6478,Z3488,Z3488⟩⟩,⟨⟨Z681,(R Z4951 u127 127),Z681,Z681⟩,⟨(R Z1735 u38 38),(R Z5495 u117 117),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2611,(R Z5862 u127 127),Z2611,Z2611⟩,⟨Z3726,Z6708,Z3726,Z3726⟩⟩,⟨⟨Z917,Z5045,Z917,Z917⟩,⟨(R Z1870 u116 116),(R Z5574 u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2878,Z6080,Z2878,Z2878⟩,⟨Z4103,(R Z7568 u28 28),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4311 u127 127),(R Z7744 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z1013 84),(R (R Z5225 u93 93) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5608 u106 106),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2953 121),Z6138,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4770 u12 12) u93 93),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u84 Z1226 84),Z5347,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2240,Z5693,Z2240,Z2240⟩,⟨Z3325,Z6358,Z3325,Z3325⟩⟩,⟨⟨Z575,(R Z4870 u12 12),Z575,Z575⟩,⟨(R u126 Z1544 126),Z5435,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u79 Z2440 79),(R Z5810 u127 127),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3548,(R Z6542 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z774,(R (R Z4975 u93 93) u117 117),Z774,Z774⟩,⟨Z1794,(R (R Z5517 u93 93) u117 117),Z1794,Z1794⟩,⟨(R u52 Z2668 52),Z5974,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3809,Z6890,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4455 u117 117),Z7827,(R u1 Z40 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5256,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z2052 u38 38),(R Z5628 u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3020 57),Z6192,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4799 u12 12) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5378 u106 106) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2268 u12 12),(R Z5754 u106 106),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3382,Z6404,Z3382,Z3382⟩⟩,⟨⟨Z592,(R Z4889 u12 12),Z592,Z592⟩,⟨(R u31 (R Z1579 u15 15) 31),Z5452,(R u31 (R Z1579 u15 15) 31),(R u31 (R Z1579 u15 15) 31)⟩,⟨Z2498,(R Z5833 u117 117),Z2498,Z2498⟩,⟨Z3619,Z6612,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),Z4995,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1826 52),(R (R Z5544 u93 93) u106 106),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6010,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3868,Z7031,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4595,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,Z5295,Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z5644,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6252,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4820 u12 12) u93 93),Z472,Z472⟩,⟨Z1377,Z5400,Z1377,Z1377⟩,⟨(R Z2294 u106 106),(R (R Z5773 u106 106) u127 127),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3430,Z6446,Z3430,Z3430⟩⟩,⟨⟨Z632,Z4925,Z632,Z632⟩,⟨(R u65 Z1692 65),Z5483,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,Z6660,Z3666,Z3666⟩⟩,⟨⟨(R u84 Z894 84),Z5027,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1849,(R Z5561 u93 93),Z1849,Z1849⟩,⟨Z2833,Z6052,Z2833,Z2833⟩,⟨(R (R Z4035 u12 12) u117 117),Z7392,(R (R Z4035 u12 12) u117 117),(R (R Z4035 u12 12) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4731 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5317 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2217,(R (R Z5671 u106 106) u127 127),Z2217,Z2217⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6306,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4844 u12 12),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1430,(R Z5416 u127 127),Z1430,Z1430⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5790,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3501,Z6492,Z3501,Z3501⟩⟩,⟨⟨Z689,(R Z4956 u106 106),Z689,Z689⟩,⟨Z1741,(R Z5499 u117 117),Z1741,Z1741⟩,⟨(R u52 Z2619 52),Z5866,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3753,Z6789,Z3753,Z3753⟩⟩,⟨⟨(R Z942 u20 20),(R Z5050 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1893 u38 38),(R Z5578 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u52 Z2897 52),Z6098,(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨Z4115,(R Z7591 u28 28),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4367 u127 127),(R Z7755 u28 28),(R u65 Z21 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5233 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z5612 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6150,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4786 u12 12),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R Z5353 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,(R Z5697 u127 127),Z2244,Z2244⟩,⟨Z3351,Z6370,Z3351,Z3351⟩⟩,⟨⟨Z580,(R (R Z4875 u12 12) u127 127),Z580,Z580⟩,⟨(R u31 Z1554 31),(R Z5439 u117 117),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2459,(R Z5816 u127 127),Z2459,Z2459⟩,⟨Z3566,(R Z6550 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z785 79),Z4979,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5522 u93 93) u106 106),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u52 Z2674 52),Z5982,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3827,Z6895,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4463,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R Z5272 u106 106),Z1076,Z1076⟩,⟨(R Z2056 u38 38),Z5632,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z3030 57),Z6204,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4807 u12 12),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,Z5382,Z1331,Z1331⟩,⟨Z2276,(R Z5759 u106 106),Z2276,Z2276⟩,⟨Z3388,(R Z6412 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z596,(R (R Z4893 u12 12) u127 127),Z596,Z596⟩,⟨Z1649,(R Z5468 u106 106),Z1649,Z1649⟩,⟨(R Z2502 u110 110),(R Z5837 u127 127),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3635,Z6628,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),Z5000,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1830 52),(R (R Z5548 u93 93) u106 106),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6020,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3882,(R Z7097 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z141,Z4649,Z141,Z141⟩,⟨Z1119,(R Z5299 u117 117),Z1119,Z1119⟩,⟨(R u46 Z2149 46),(R Z5648 u117 117),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z3121 u116 116),Z6264,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z483,(R (R Z4824 u12 12) u93 93),Z483,Z483⟩,⟨Z1391,(R Z5404 u117 117),Z1391,Z1391⟩,⟨(R u46 Z2304 46),(R Z5777 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3446,(R Z6454 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z653,Z4939,Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z5487 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2564 52),Z5854,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3690,Z6676,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z902 84),(R Z5035 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1857,(R Z5566 u93 93),Z1857,Z1857⟩,⟨Z2848,Z6060,Z2848,Z2848⟩,⟨Z4055,Z7470,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4738 u12 12),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5324,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2222,Z5677,Z2222,Z2222⟩,⟨(R u126 Z3302 126),Z6318,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z522,(R (R Z4848 u12 12) u127 127),Z522,Z522⟩,⟨(R u84 Z1434 84),(R (R Z5421 u93 93) u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2404,(R Z5795 u127 127),Z2404,Z2404⟩,⟨Z3517,Z6504,Z3517,Z3517⟩⟩,⟨⟨(R Z701 u110 110),Z4961,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1754,(R Z5504 u117 117),Z1754,Z1754⟩,⟨Z2651,(R (R Z5870 u117 117) u127 127),Z2651,Z2651⟩,⟨Z3763,(R Z6847 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u84 Z952 84),(R Z5055 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5582 u93 93) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R Z2926 u116 116),Z6108,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨Z4235,(R Z7596 u28 28),Z4235,Z4235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4275 u106 106),(R Z7651 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z999 84),Z5210,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1957 102),Z5590,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2946 57),Z6118,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4744 u12 12),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1204 u20 20),(R Z5333 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2233,Z5685,Z2233,Z2233⟩,⟨(R Z3315 u127 127),Z6334,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4863 u12 12) u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u84 Z1440 84),(R Z5426 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2418,(R Z5801 u127 127),Z2418,Z2418⟩,⟨Z3528,Z6514,Z3528,Z3528⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z4966 u93 93),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1779,(R Z5509 u93 93),Z1779,Z1779⟩,⟨(R Z2660 u116 116),Z5958,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3795,Z6874,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4407 u93 93) u117 117),(R Z7765 u28 28),(R u65 Z33 65)⟩,⟨Z1032,Z5240,Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5617,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6168,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4792 u12 12),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R Z5359 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,(R Z5702 u117 117),Z2253,Z2253⟩,⟨Z3359,Z6380,Z3359,Z3359⟩⟩,⟨⟨Z585,(R Z4881 u12 12),Z585,Z585⟩,⟨(R u31 Z1562 31),Z5445,(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2485,(R Z5822 u127 127),Z2485,Z2485⟩,⟨Z3594,(R Z6566 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z794 79),Z4986,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1819,(R Z5527 u93 93),Z1819,Z1819⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z5992 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3854,Z6955,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4559 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1097 u30 30),Z5283,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5637 u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u121 Z3047 121),Z6218,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z440,(R (R Z4812 u12 12) u127 127),Z440,Z440⟩,⟨Z1340,(R Z5393 u117 117),Z1340,Z1340⟩,⟨Z2287,(R Z5765 u106 106),Z2287,Z2287⟩,⟨Z3417,Z6426,Z3417,Z3417⟩⟩,⟨⟨Z618,(R (R Z4898 u12 12) u117 117),Z618,Z618⟩,⟨(R Z1657 u95 95),Z5474,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u57 Z2512 57),(R Z5842 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z6642,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R Z5015 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1835 52),(R Z5553 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2825,Z6034,Z2825,Z2825⟩,⟨(R Z3983 u12 12),(R Z7134 u28 28),(R Z3983 u12 12),(R Z3983 u12 12)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4683,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1126,Z5305,Z1126,Z1126⟩,⟨Z2194,(R Z5663 u106 106),Z2194,Z2194⟩,⟨(R u126 Z3199 126),Z6284,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4832 u12 12),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1423,Z5409,Z1423,Z1423⟩,⟨(R Z2345 u110 110),(R (R Z5782 u106 106) u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3471,Z6468,Z3471,Z3471⟩⟩,⟨⟨(R u46 Z670 46),(R Z4948 u117 117),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R Z2607 u116 116),(R (R Z5859 u117 117) u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3716,Z6692,Z3716,Z3716⟩⟩,⟨⟨Z908,(R Z5041 u127 127),Z908,Z908⟩,⟨(R Z1867 u116 116),(R (R Z5571 u93 93) u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6074,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R Z4083 u106 106),Z7518,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4299 u117 117),(R Z7693 u28 28),(R u1 Z12 1)⟩,⟨(R u84 Z1007 84),(R Z5221 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1966 102),Z5595,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2950 121),Z6128,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4748 u12 12),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1219 84),Z5340,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2237,Z5690,Z2237,Z2237⟩,⟨Z3321,Z6352,Z3321,Z3321⟩⟩,⟨⟨(R Z543 u67 67),(R (R (R Z4867 u12 12) u106 106) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u126 Z1539 126),(R (R Z5430 u93 93) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2428,Z5805,Z2428,Z2428⟩,⟨Z3545,Z6530,Z3545,Z3545⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4972 u93 93),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1790,(R Z5514 u93 93),Z1790,Z1790⟩,⟨(R Z2664 u116 116),Z5968,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3803,Z6887,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4443,Z7823,(R u1 Z37 1)⟩,⟨Z1047,Z5252,Z1047,Z1047⟩,⟨Z2030,Z5625,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6184,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4796 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u93 93),(R Z5374 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2264 u12 12),(R Z5706 u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3376,Z6392,Z3376,Z3376⟩⟩,⟨⟨Z589,(R Z4886 u12 12),Z589,Z589⟩,⟨(R u31 (R Z1574 u15 15) 31),Z5449,(R u31 (R Z1574 u15 15) 31),(R u31 (R Z1574 u15 15) 31)⟩,⟨Z2489,Z5830,Z2489,Z2489⟩,⟨Z3613,Z6606,Z3613,Z3613⟩⟩,⟨⟨Z803,(R Z4992 u106 106),Z803,Z803⟩,⟨Z1823,(R (R Z5531 u93 93) u127 127),Z1823,Z1823⟩,⟨Z2735,Z6004,Z2735,Z2735⟩,⟨Z3861,Z6988,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4581 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5291 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z5641,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z6240,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4817 u12 12) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u31 Z1360 31),Z5397,(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R Z2291 u106 106),(R Z5769 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3425,Z6434,Z3425,Z3425⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4902 u12 12) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1666 1),(R Z5480 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z5846 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,Z6654,Z3661,Z3661⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5020 u106 106) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1845,(R (R Z5558 u93 93) u127 127),Z1845,Z1845⟩,⟨Z2829,Z6046,Z2829,Z2829⟩,⟨(R (R Z4011 u12 12) u106 106),Z7287,(R (R Z4011 u12 12) u106 106),(R (R Z4011 u12 12) u106 106)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4703,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u7 Z1135 7),Z5310,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,(R Z5667 u106 106),Z2210,Z2210⟩,⟨(R u126 Z3204 126),Z6298,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z4840 u12 12),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1427,(R Z5413 u117 117),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5786 u106 106),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3489,Z6480,Z3489,Z3489⟩⟩,⟨⟨Z683,(R Z4952 u93 93),Z683,Z683⟩,⟨Z1736,Z5496,Z1736,Z1736⟩,⟨(R Z2612 u116 116),(R Z5863 u117 117),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3729,Z6713,Z3729,Z3729⟩⟩,⟨⟨(R Z938 u20 20),(R Z5046 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R Z5575 u93 93),Z1871,Z1871⟩,⟨(R u52 Z2884 52),Z6082,(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨(R Z4107 u117 117),(R Z7578 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4315 u93 93),(R Z7747 u28 28),(R u1 Z16 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5227 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5609 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2954 121),Z6140,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4772 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5348 u117 117),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2241,(R Z5694 u117 117),Z2241,Z2241⟩,⟨Z3326,Z6360,Z3326,Z3326⟩⟩,⟨⟨Z576,(R Z4871 u12 12),Z576,Z576⟩,⟨(R u126 Z1545 126),Z5436,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z5811 u117 117),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3550,(R Z6544 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z4976 u93 93),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1799,(R Z5518 u93 93),Z1799,Z1799⟩,⟨(R u52 Z2669 52),Z5976,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3823,(R Z6891 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4457,Z7831,(R u1 Z41 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5269 u106 106),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R Z2053 u38 38),Z5629,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3021 57),(R Z6194 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4800 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5379 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2273,(R Z5755 u106 106),Z2273,Z2273⟩,⟨Z3384,Z6406,Z3384,Z3384⟩⟩,⟨⟨Z593,(R (R Z4890 u12 12) u117 117),Z593,Z593⟩,⟨Z1606,(R Z5453 u127 127),Z1606,Z1606⟩,⟨Z2499,(R (R Z5834 u117 117) u127 127),Z2499,Z2499⟩,⟨Z3620,Z6614,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),Z4996,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R (R Z5545 u93 93) u106 106),Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),Z6012,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3875,(R Z7058 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4603,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,Z5296,Z1110,Z1110⟩,⟨(R u46 Z2137 46),Z5645,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R Z3118 u116 116),(R Z6254 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z477,(R (R Z4821 u12 12) u93 93),Z477,Z477⟩,⟨(R Z1388 u95 95),Z5401,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2295,(R Z5774 u106 106),Z2295,Z2295⟩,⟨Z3441,Z6448,Z3441,Z3441⟩⟩,⟨⟨(R u79 Z638 79),Z4932,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1694 65),(R Z5484 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z5850,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3668,Z6664,Z3668,Z3668⟩⟩,⟨⟨Z897,(R Z5028 u127 127),Z897,Z897⟩,⟨Z1851,(R (R Z5562 u93 93) u117 117),Z1851,Z1851⟩,⟨Z2836,Z6054,Z2836,Z2836⟩,⟨(R Z4039 u12 12),(R Z7413 u28 28),(R Z4039 u12 12),(R Z4039 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4735 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5320,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2219,Z5672,Z2219,Z2219⟩,⟨(R u31 Z3231 31),Z6308,(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z4845 u12 12) u117 117),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R u84 Z1431 84),(R Z5417 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5791,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3503,(R Z6494 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z692,Z4958,Z692,Z692⟩,⟨(R u102 Z1744 102),Z5500,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2620 52),(R Z5867 u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3754,Z6801,Z3754,Z3754⟩⟩,⟨⟨Z943,(R Z5051 u117 117),Z943,Z943⟩,⟨(R Z1894 u38 38),(R Z5579 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6100,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4119 u127 127),(R Z7592 u28 28),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4371 u93 93),(R Z7758 u28 28),(R u65 Z22 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5234 u93 93) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1986 7),(R (R Z5613 u106 106) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z6152,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4787 u12 12),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1244 57),Z5354,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2245,(R Z5698 u117 117),Z2245,Z2245⟩,⟨Z3352,Z6372,Z3352,Z3352⟩⟩,⟨⟨Z581,(R Z4876 u12 12),Z581,Z581⟩,⟨(R u31 Z1555 31),Z5440,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2461,Z5817,Z2461,Z2461⟩,⟨Z3568,(R Z6554 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u79 Z787 79),(R Z4981 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1815 u67 67),(R Z5523 u93 93),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u52 Z2677 52),Z5984,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3830,Z6896,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4467 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R Z5274 u106 106),Z1077,Z1077⟩,⟨(R u102 Z2067 102),Z5633,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z3031 57),Z6206,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4808 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,Z5384,Z1336,Z1336⟩,⟨Z2277,(R (R Z5760 u106 106) u127 127),Z2277,Z2277⟩,⟨Z3390,Z6418,Z3390,Z3390⟩⟩,⟨⟨Z597,(R (R Z4894 u12 12) u117 117),Z597,Z597⟩,⟨(R Z1653 u95 95),(R Z5470 u106 106),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R Z2503 u110 110),Z5838,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3637,Z6632,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z845 65),(R Z5001 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,(R (R Z5549 u93 93) u106 106),Z1831,Z1831⟩,⟨(R u126 Z2813 126),Z6026,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3884,(R Z7108 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4651,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1121,Z5300,Z1121,Z1121⟩,⟨Z2151,(R (R Z5649 u117 117) u127 127),Z2151,Z2151⟩,⟨(R Z3123 u116 116),Z6268,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z487,(R (R (R Z4825 u12 12) u93 93) u127 127),Z487,Z487⟩,⟨(R Z1392 u95 95),Z5405,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2310,(R (R Z5778 u106 106) u127 127),Z2310,Z2310⟩,⟨Z3447,(R Z6456 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z654,Z4940,Z654,Z654⟩,⟨(R u65 Z1701 65),Z5488,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2576 52),Z5855,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3691,Z6680,Z3691,Z3691⟩⟩,⟨⟨(R u84 Z903 84),Z5036,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1859,(R Z5567 u93 93),Z1859,Z1859⟩,⟨Z2850,(R Z6062 u28 28),Z2850,Z2850⟩,⟨Z4059,Z7479,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4739 u12 12),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1182,Z5325,Z1182,Z1182⟩,⟨Z2223,Z5678,Z2223,Z2223⟩,⟨(R u126 Z3303 126),Z6320,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z523,(R (R Z4859 u12 12) u106 106),Z523,Z523⟩,⟨(R u84 Z1435 84),(R Z5422 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2407,Z5796,Z2407,Z2407⟩,⟨Z3519,Z6506,Z3519,Z3519⟩⟩,⟨⟨(R Z702 u110 110),(R Z4962 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u102 Z1757 102),(R (R Z5505 u117 117) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2655,(R (R Z5871 u117 117) u127 127),Z2655,Z2655⟩,⟨Z3776,Z6858,Z3776,Z3776⟩⟩,⟨⟨Z958,(R Z5056 u127 127),Z958,Z958⟩,⟨(R u102 Z1951 102),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2927 u116 116),Z6110,(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨Z4247,Z7627,Z4247,Z4247⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4287,Z7682,(R u1 Z7 1)⟩,⟨(R u84 Z1001 84),Z5214,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1960 102),Z5591,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z2947 57),Z6120,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4745 u12 12),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1205 u20 20),(R Z5335 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2234,(R Z5686 u127 127),Z2234,Z2234⟩,⟨Z3317,Z6340,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4864 u12 12) u106 106) u117 117),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1443,(R (R Z5427 u93 93) u117 117),Z1443,Z1443⟩,⟨(R Z2423 u15 15),Z5802,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3530,Z6518,Z3530,Z3530⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4967 u93 93),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1787,(R (R Z5511 u93 93) u106 106),Z1787,Z1787⟩,⟨(R Z2661 u116 116),Z5960,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3799,Z6884,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4411 u93 93),(R Z7767 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1034,(R Z5243 u117 117),Z1034,Z1034⟩,⟨(R u7 Z1995 7),Z5619,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6172,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4793 u12 12),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),Z5360,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R Z5703 u117 117),Z2254,Z2254⟩,⟨Z3372,Z6382,Z3372,Z3372⟩⟩,⟨⟨Z586,(R (R Z4882 u12 12) u127 127),Z586,Z586⟩,⟨(R u31 Z1564 31),Z5446,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2486,Z5826,Z2486,Z2486⟩,⟨Z3596,(R Z6568 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z796,Z4988,Z796,Z796⟩,⟨Z1820,(R (R Z5528 u93 93) u117 117),Z1820,Z1820⟩,⟨(R u52 (R Z2690 u20 20) 52),Z5998,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,⟨Z3858,(R Z6961 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4567 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5284 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z6224,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z450,(R (R Z4813 u12 12) u93 93),Z450,Z450⟩,⟨Z1341,Z5394,Z1341,Z1341⟩,⟨Z2288,(R Z5766 u106 106),Z2288,Z2288⟩,⟨Z3420,Z6428,Z3420,Z3420⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4899 u12 12) u117 117),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1658,Z5475,Z1658,Z1658⟩,⟨(R u57 Z2518 57),(R Z5843 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,Z6644,Z3647,Z3647⟩⟩,⟨⟨Z859,(R Z5016 u106 106),Z859,Z859⟩,⟨Z1836,(R (R Z5555 u93 93) u117 117),Z1836,Z1836⟩,⟨Z2826,Z6036,Z2826,Z2826⟩,⟨(R (R Z3995 u12 12) u93 93),(R Z7136 u28 28),(R (R Z3995 u12 12) u93 93),(R (R Z3995 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4687,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1127,(R Z5307 u117 117),Z1127,Z1127⟩,⟨Z2196,(R Z5664 u106 106),Z2196,Z2196⟩,⟨(R u126 Z3200 126),Z6292,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4836 u12 12),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1424,Z5410,Z1424,Z1424⟩,⟨(R Z2346 u110 110),(R (R Z5783 u106 106) u117 117),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3472,Z6472,Z3472,Z3472⟩⟩,⟨⟨Z679,Z4949,Z679,Z679⟩,⟨Z1726,(R Z5493 u127 127),Z1726,Z1726⟩,⟨(R Z2608 u116 116),Z5860,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3722,Z6698,Z3722,Z3722⟩⟩,⟨⟨Z910,Z5042,Z910,Z910⟩,⟨(R Z1868 u116 116),(R Z5572 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6076,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z4091,(R Z7525 u28 28),Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4303,(R Z7696 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z1008 84),(R Z5222 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5596,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2951 121),(R Z6130 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4749 u12 12),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1221 84),(R Z5342 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2238,Z5691,Z2238,Z2238⟩,⟨Z3322,Z6354,Z3322,Z3322⟩⟩,⟨⟨Z573,(R Z4868 u12 12),Z573,Z573⟩,⟨(R u126 Z1541 126),Z5431,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u79 Z2431 79),(R Z5806 u127 127),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3546,Z6532,Z3546,Z3546⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4973 u93 93),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1791,(R Z5515 u93 93),Z1791,Z1791⟩,⟨Z2665,Z5970,Z2665,Z2665⟩,⟨Z3805,Z6888,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4451,Z7824,(R u1 Z38 1)⟩,⟨Z1049,Z5253,Z1049,Z1049⟩,⟨Z2035,Z5626,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6188,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4797 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,(R Z5376 u106 106),Z1296,Z1296⟩,⟨(R Z2266 u12 12),(R Z5707 u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3378,Z6398,Z3378,Z3378⟩⟩,⟨⟨Z590,(R Z4887 u12 12),Z590,Z590⟩,⟨(R u31 (R Z1577 u15 15) 31),(R Z5450 u117 117),(R u31 (R Z1577 u15 15) 31),(R u31 (R Z1577 u15 15) 31)⟩,⟨Z2490,(R Z5831 u127 127),Z2490,Z2490⟩,⟨Z3615,Z6608,Z3615,Z3615⟩⟩,⟨⟨(R Z810 u72 72),Z4993,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u52 Z1824 52),(R (R Z5542 u93 93) u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6006,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3864,(R Z6997 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4583 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,Z5292,Z1103,Z1103⟩,⟨(R u121 Z2125 121),(R Z5642 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),Z6244,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z467,(R (R Z4818 u12 12) u93 93),Z467,Z467⟩,⟨Z1370,Z5398,Z1370,Z1370⟩,⟨(R Z2292 u106 106),(R Z5771 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3427,Z6436,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z4903 u12 12) u127 127),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u1 Z1672 1),Z5481,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z5847 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,Z6656,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z891 84),Z5022,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1846,(R Z5559 u93 93),Z1846,Z1846⟩,⟨Z2830,Z6048,Z2830,Z2830⟩,⟨(R Z4027 u12 12),(R Z7322 u28 28),(R Z4027 u12 12),(R Z4027 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4707 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5312 u127 127),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2213,(R Z5669 u106 106),Z2213,Z2213⟩,⟨(R u126 Z3206 126),Z6300,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z4842 u12 12),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u84 Z1428 84),(R (R Z5414 u117 117) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5787 u106 106) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3498,Z6484,Z3498,Z3498⟩⟩,⟨⟨Z684,Z4953,Z684,Z684⟩,⟨(R Z1738 u38 38),Z5497,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2613,(R Z5864 u117 117),Z2613,Z2613⟩,⟨Z3732,(R Z6738 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R Z940 u20 20),Z5048,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R (R Z5576 u93 93) u127 127),Z1885,Z1885⟩,⟨(R u52 Z2885 52),Z6084,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨Z4111,(R Z7589 u28 28),Z4111,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4319,(R Z7750 u28 28),(R u1 Z17 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5228 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5610 u106 106),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2955 121),Z6142,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4782 u12 12),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,Z5349,Z1235,Z1235⟩,⟨Z2242,Z5695,Z2242,Z2242⟩,⟨Z3328,(R Z6362 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z577,(R Z4873 u12 12),Z577,Z577⟩,⟨(R u126 Z1546 126),Z5437,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,Z5814,Z2454,Z2454⟩,⟨Z3563,(R Z6546 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z4977 u93 93),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1805,(R Z5519 u93 93),Z1805,Z1805⟩,⟨(R u52 Z2671 52),Z5978,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3824,Z6893,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4459,Z7837,(R u1 Z42 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5270 u106 106),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R Z2054 u38 38),Z5630,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z3022 57),(R Z6196 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4801 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5380 u106 106),Z1322,Z1322⟩,⟨Z2274,(R Z5756 u106 106),Z2274,Z2274⟩,⟨Z3385,Z6408,Z3385,Z3385⟩⟩,⟨⟨Z594,(R Z4891 u12 12),Z594,Z594⟩,⟨(R u31 Z1614 31),(R Z5466 u106 106),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2500,Z5835,Z2500,Z2500⟩,⟨Z3632,Z6620,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z823 1),Z4997,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1828 52),(R (R Z5546 u93 93) u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2745 u61 61),Z6014,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3880,(R Z7072 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4631,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5297 u127 127),Z1114,Z1114⟩,⟨(R u46 Z2143 46),(R Z5646 u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R Z3119 u116 116),(R Z6256 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z478,(R (R (R Z4822 u12 12) u93 93) u117 117),Z478,Z478⟩,⟨(R Z1389 u95 95),(R Z5402 u127 127),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u46 Z2297 46),(R (R Z5775 u106 106) u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3443,Z6450,Z3443,Z3443⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4935,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1695 65),Z5485,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),(R Z5851 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3670,Z6672,Z3670,Z3670⟩⟩,⟨⟨Z899,Z5029,Z899,Z899⟩,⟨Z1853,(R Z5564 u93 93),Z1853,Z1853⟩,⟨Z2837,Z6056,Z2837,Z2837⟩,⟨(R Z4041 u12 12),(R Z7449 u28 28),(R Z4041 u12 12),(R Z4041 u12 12)⟩⟩⟩,⟨⟨⟨Z247,(R Z4736 u12 12),Z247,Z247⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5322,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2220,Z5673,Z2220,Z2220⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6310 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4846 u12 12),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1432,(R Z5418 u93 93),Z1432,Z1432⟩,⟨Z2401,Z5793,Z2401,Z2401⟩,⟨Z3505,(R Z6496 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z695,Z4959,Z695,Z695⟩,⟨(R u102 Z1750 102),Z5501,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2623 52),(R Z5868 u127 127),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3756,(R Z6808 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u84 Z945 84),(R Z5052 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1897,(R (R Z5580 u93 93) u127 127),Z1897,Z1897⟩,⟨Z2914,Z6102,Z2914,Z2914⟩,⟨Z4191,(R Z7593 u28 28),Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4383 u93 93) u106 106),(R Z7759 u28 28),(R u65 Z23 65)⟩,⟨Z1023,Z5235,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z5614 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6154,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4789 u12 12) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),Z5355,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2247,Z5699,Z2247,Z2247⟩,⟨Z3353,Z6374,Z3353,Z3353⟩⟩,⟨⟨Z582,(R Z4877 u12 12),Z582,Z582⟩,⟨(R u31 Z1557 31),Z5441,(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2463,Z5818,Z2463,Z2463⟩,⟨Z3570,(R Z6556 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u79 Z788 79),Z4983,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5524 u93 93),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u52 Z2678 52),Z5986,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3833,Z6897,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4473 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5275 u106 106),Z1079,Z1079⟩,⟨(R u102 Z2068 102),(R Z5634 u117 117),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z3032 57),Z6208,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4809 u12 12) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,Z5387,Z1337,Z1337⟩,⟨Z2278,(R Z5761 u106 106),Z2278,Z2278⟩,⟨Z3412,Z6420,Z3412,Z3412⟩⟩,⟨⟨Z598,(R Z4895 u12 12),Z598,Z598⟩,⟨(R Z1654 u95 95),(R Z5471 u106 106),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R Z2504 u110 110),(R Z5839 u117 117),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3641,Z6634,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z847 65),(R Z5012 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1832 52),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6028,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3885,(R Z7129 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4655,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1123,Z5301,Z1123,Z1123⟩,⟨(R u46 Z2154 46),Z5650,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6272,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4826 u12 12),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1393 u95 95),Z5406,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2336,(R (R Z5779 u106 106) u117 117),Z2336,Z2336⟩,⟨Z3449,Z6462,Z3449,Z3449⟩⟩,⟨⟨Z657,Z4945,Z657,Z657⟩,⟨(R u65 Z1703 65),Z5489,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5856 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3692,Z6686,Z3692,Z3692⟩⟩,⟨⟨(R u84 Z904 84),Z5037,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1862,(R (R Z5568 u93 93) u117 117),Z1862,Z1862⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6064 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z4063,(R Z7491 u28 28),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z4741 u12 12) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1197,(R Z5327 u93 93),Z1197,Z1197⟩,⟨Z2224,(R Z5679 u127 127),Z2224,Z2224⟩,⟨(R u126 Z3304 126),Z6324,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4860 u12 12) u106 106),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1436,(R Z5423 u93 93),Z1436,Z1436⟩,⟨Z2412,Z5797,Z2412,Z2412⟩,⟨Z3521,Z6508,Z3521,Z3521⟩⟩,⟨⟨(R Z703 u110 110),Z4963,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1762 u106 106),Z5506,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2656,(R Z5872 u127 127),Z2656,Z2656⟩,⟨Z3780,Z6859,Z3780,Z3780⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5206,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u102 Z1953 102),(R Z5584 u93 93),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2928,Z6112,Z2928,Z2928⟩,⟨(R Z4259 u93 93),(R Z7633 u28 28),(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36859 ok36859)
