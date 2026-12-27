import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34589 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918828891312324652) (lf 90117) (lf 90117)) (node (lf 58827831877675) (lf 864791188308705334) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 1130496975964553252) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584177088541540430) (lf 765703199876530214) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1269899) (lf 1117019160754192486) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 128650377510970) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 5460866824533992112136) (lf 14698569923) (lf 14698569923)) (node (lf 1126034063100707004) (lf 8560289157077627813956) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 117108525670533) (lf 14228111444) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956087) (lf 1008922873220038740) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701903) (lf 6051225687487578062860) (lf 69825498701903) (lf 69825498701903)) (lf 3277089)) (node (node (lf 158336117096476) (lf 864785690750566444) (lf 158336117096476) (lf 158336117096476)) (node (lf 5302198339) (lf 1130480481410842632) (lf 5302198339) (lf 5302198339)) (node (lf 1108016365787996386) (lf 7674728321559367811092) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3490133))) (node (node (node (lf 1335431) (lf 126452897726522) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 8633995060882726027318) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1130517866820010022) (lf 6375989323) (lf 6375989323)) (node (lf 7584161873) (lf 909820588183715882) (lf 7584161873) (lf 7584161873))) (node (node (lf 7526974222789667537028) (lf 126455380754476) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1098977826827436180) (lf 8634112159970596012096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967038163) (lf 7231862342004387381256) (lf 14967038163) (lf 14967038163)) (lf 3187075)) (node (node (lf 117657878806662) (lf 15301738596) (lf 117657878806662) (lf 117657878806662)) (node (lf 35738356228145) (lf 1026938370301657174) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843297) (lf 7453277316283856453644) (lf 1843297) (lf 1843297)) (lf 3244331)) (node (node (lf 8338730055520019054755) (lf 8265096202707324796972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 1130484879725854732) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 7453277321781414592534) (lf 66528037642313) (lf 66528037642313)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 1008918476045942860) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 105560632983610) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 1130511270421233712) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056371) (lf 936845484885475376) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 128655075131446) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 8634058121173113978952) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950537) (lf 999873890375630856) (lf 16711950537) (lf 16711950537)) (lf 3178765)) (node (node (lf 85772310036618) (lf 7527091322972686172188) (lf 85772310036618) (lf 85772310036618)) (node (lf 1597507) (lf 1053962168028708954) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 8191029990041315360788) (lf 15504007363) (lf 15504007363)) (lf 3211577)) (node (node (lf 15369412773) (lf 8634112148975479734316) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1130500273425743892) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 765696602806763546) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3187075))) (node (node (node (lf 1122313) (lf 1035947770123173978) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 963886874261880890) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 1130534361105285182) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130743) (lf 936859778536783928) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 112163608428616) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 109959619412040) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224362949183415074970) (lf 6051198665889813790732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293461)) (node (node (lf 990895282651873428) (lf 1008892085954936860) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747289283) (lf 1035953267077333092) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 7453232284685629177876) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211591)) (node (node (lf 11208532105) (lf 918833288486420532) (lf 11208532105) (lf 11208532105)) (node (lf 129207314800843) (lf 1130534358420930582) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676941) (lf 8781559990880253329434) (lf 15906676941) (lf 15906676941)) (lf 15436144742)))) (node (node (node (node (lf 155659) (lf 1053936880133685292) (lf 155659) (lf 155659)) (node (lf 10994736881380184383498) (lf 1053942375476838454) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8707854109071898132676) (lf 1130514568150859812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877774) (lf 909818389160460326) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 42334217674757) (lf 128652189499498) (lf 42334217674757) (lf 42334217674757)) (node (lf 12148170915) (lf 8456634426) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 7453151213295266594824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 8781695136252470034526) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954848892909928580) (lf 136353804124246) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732417495893935570974) (lf 1053958868554301524) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 105784551419033653416149022) (lf 7010456379322219577356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195173)) (node (node (lf 1335331) (lf 94566456180780) (lf 1335331) (lf 1335331)) (node (lf 6912925769) (lf 1130493675550572552) (lf 6912925769) (lf 6912925769)) (node (lf 1108016365787996326) (lf 8191291198819703324692) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3318163))) (node (node (node (lf 1597579) (lf 1053947873035026443) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 8486484158687564480566) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1130500274902138922) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7453340383171314171946) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 109963242962996) (lf 647199) (lf 647199)) (node (lf 34638441930791) (lf 9150639008433912496192) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 7231871349203642138632) (lf 122609976631447) (lf 122609976631447)) (lf 3252619)) (node (node (lf 32437673631771) (lf 15436071014) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592305) (lf 1053959969005453398) (lf 4362592305) (lf 4362592305)) (node (lf 794705) (lf 1044912086343680012) (lf 794705) (lf 794705)) (lf 3178801)) (node (node (lf 55528894275589) (lf 8634040091381441675308) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874249) (lf 1130494775330652172) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 7453340372176197894166) (lf 136904835915977) (lf 136904835915977)) (lf 3244399))) (node (node (node (lf 11074084997) (lf 1008922874092453972) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 981894675969933370) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 1130534360165761072) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056518695862450) (lf 7453367408067613327408) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940553) (lf 12885426234) (lf 14026940553) (lf 14026940553)) (node (lf 1107986125593821334) (lf 8486529204579442917448) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354475983048) (lf 7674701293364533772296) (lf 136354475983048) (lf 136354475983048)) (lf 3293453)) (node (node (lf 1286173) (lf 981870486714007580) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1026943867859796064) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 6272586620770541846548) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359035)) (node (node (lf 8412526040113556504708) (lf 9150638997438796218412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 1130534358286712852) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962059) (lf 8781415875692177211418) (lf 131407411962059) (lf 131407411962059)) (lf 10470121500))) (node (node (node (lf 145140366778372) (lf 1117012563684425818) (lf 145140366778372) (lf 145140366778372)) (node (lf 167133284016172) (lf 117656200593466) (lf 167133284016172) (lf 167133284016172)) (node (lf 1008921229322158224) (lf 1130534361507938372) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 1071978764487606328) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 125357748158536) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629402) (lf 981896877409255500) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853197) (lf 666609714423037964) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 253979) (lf 1035913684658733084) (lf 253979) (lf 253979)) (node (lf 125907840344261) (lf 125352782200932) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616103) (lf 792714902036152340) (lf 61029942616103) (lf 61029942616103)) (lf 3342663)) (node (node (lf 15637733513) (lf 8265105214304626065460) (lf 15637733513) (lf 15637733513)) (node (lf 8634004080183119200394) (lf 1130496975293464602) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 765702100364902436) (lf 1957999) (lf 1957999)) (lf 1106046)))) (node (node (node (node (lf 548883) (lf 94567329153068) (lf 548883) (lf 548883)) (node (lf 8633859947400709554314) (lf 8043645207327418089526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 1130534359360454692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407076245678) (lf 7453367402570055188518) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9887797121270128132100) (lf 136348770959472) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 8265123235300205346880) (lf 1482805) (lf 1482805)) (node (lf 14832803989) (lf 6124994647185017716744) (lf 14832803989) (lf 14832803989)) (lf 1040449)) (node (node (lf 954862087519248516) (lf 126458467762266) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11732696719070832541726) (lf 1117009264277127252) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123710025195727) (lf 747674507715854348) (lf 123710025195727) (lf 123710025195727)) (lf 3162407)) (node (node (lf 11208532131) (lf 8633941012189639344172) (lf 11208532131) (lf 11208532131)) (node (lf 1468229558850879554) (lf 137997836550152) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 66527500755045) (lf 693636809745448982) (lf 66527500755045) (lf 66527500755045)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 1026930675532202056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1053942375879884854) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1103492970789290026) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 7674755355251759988778) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 12080513076) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 1116998269160849472) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150857) (lf 8560036922513145774088) (lf 14430150857) (lf 14430150857)) (lf 3449251)) (node (node (lf 50031738740763) (lf 1032304) (lf 50031738740763) (lf 50031738740763)) (node (lf 532537) (lf 8486511200076538052698) (lf 532537) (lf 532537)) (node (lf 1859683) (lf 8560172032700990390284) (lf 1859683) (lf 1859683)) (lf 3309873)) (node (node (lf 11611185315) (lf 981879285223211052) (lf 11611185315) (lf 11611185315)) (node (lf 15638012101) (lf 1130514566540247052) (lf 15638012101) (lf 15638012101)) (node (lf 15638241481) (lf 738675005042491418) (lf 15638241481) (lf 15638241481)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 1117009265149542484) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 1117002666804314170) (lf 16040468655) (lf 16040468655)) (node (lf 12396716473473078771784) (lf 138002668585016) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007221) (lf 8191291214212866113584) (lf 2007221) (lf 2007221))) (node (node (lf 1543675923) (lf 109964048269376) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 8634112164368642523208) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909840411) (lf 7674755336560062316552) (lf 52232909840411) (lf 52232909840411)) (lf 3260687)) (node (node (lf 1946329101) (lf 8633941003393546321948) (lf 1946329101) (lf 1946329101)) (node (lf 1613893) (lf 1053965465624068192) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339044) (lf 7453178241490100633620) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3162431)) (node (node (lf 161635054829607) (lf 1116987274044571692) (lf 161635054829607) (lf 161635054829607)) (node (lf 113813212455107) (lf 1130496975025029142) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224444023324234498250) (lf 1044919782925074458) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 12214951990))) (node (node (node (lf 13490069641) (lf 1053965467436007520) (lf 13490069641) (lf 13490069641)) (node (lf 12953460911) (lf 119854284357690) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 1130531063375659082) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 8560172060188781084734) (lf 2056411) (lf 2056411))) (node (node (lf 46732801122309) (lf 116561923440716) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559213) (lf 9150611993433217990732) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 7674512144379207122956) (lf 15101304989) (lf 15101304989)) (lf 3195163)) (node (node (lf 2080595991) (lf 85770363600924) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 1053968765098475622) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986864231) (lf 882786895388934164) (lf 7986864231) (lf 7986864231)) (lf 3293515)) (node (node (lf 15637815433) (lf 1008905280094470196) (lf 15637815433) (lf 15637815433)) (node (lf 1679437) (lf 1130511268944838682) (lf 1679437) (lf 1679437)) (node (lf 62129856897103) (lf 936838887815708708) (lf 62129856897103) (lf 62129856897103)) (lf 954848892238331932)))) (node (node (node (node (lf 1204357) (lf 864791193341919286) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 864791192469504054) (lf 1417261) (lf 1417261)) (node (lf 663631) (lf 1130507971215212582) (lf 663631) (lf 663631)) (node (lf 62129856913457) (lf 8781559997477323096102) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552868493) (lf 10469900316) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387137825643986964) (lf 9150593972437638709312) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 7674521149379438624776) (lf 1761367) (lf 1761367)) (lf 925793)) (node (node (lf 1252047979033116695) (lf 15033303136) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12886466734) (lf 8486511197877514797142) (lf 12886466734) (lf 12886466734)) (node (lf 123160269373654) (lf 7010528436916257636364) (lf 123160269373654) (lf 123160269373654)) (lf 3309863)) (node (node (lf 11476983971) (lf 900814491930394668) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1130525561388253192) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 8191093041535610290198) (lf 66527500755017) (lf 66527500755017)) (lf 3359079))) (node (node (node (lf 2483101701) (lf 109960491941960) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 963875879145439290) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1130531061228175402) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 8191291210914331230250) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 105565330604086) (lf 1433735) (lf 1433735)) (node (lf 100617327796375) (lf 8043744296414825070664) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711868617) (lf 7453277314084833198088) (lf 16711868617) (lf 16711868617)) (lf 3227913)) (node (node (lf 85232590957989897477251082) (lf 8412490002516081475612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953567420) (lf 8634112174264247173210) (lf 12953567420) (lf 12953567420)) (node (lf 15772459235) (lf 8781559983183671934988) (lf 15772459235) (lf 15772459235)) (lf 3506485)) (node (node (lf 125906229436579) (lf 1008900882987483180) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399305) (lf 1130485979774369812) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 6272640667264605274138) (lf 61030076604459) (lf 61030076604459)) (lf 3506547))) (node (node (node (lf 7231862348606289805445) (lf 1035945568885194763) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226791) (lf 1008918473160097850) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556937) (lf 1130514569895690302) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800679) (lf 1044939574134423608) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 126456722931776) (lf 10134659219) (lf 10134659219)) (node (lf 11511308769138242404404) (lf 1053952271484534856) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 122610245001371) (lf 8560289124092278980616) (lf 122610245001371) (lf 122610245001371)) (lf 3178773)) (node (node (lf 103914386137229) (lf 8633995046589074866204) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042054213) (lf 1117015861346893920) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 738671706507608084) (lf 128108474179749) (lf 128108474179749)) (lf 3309887)) (node (node (lf 15503581351) (lf 8633941016587685855284) (lf 15503581351) (lf 15503581351)) (node (lf 129206375243971) (lf 1103492969447112726) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444022773874507946) (lf 8560172040397571784730) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 14228217940))) (node (node (node (lf 221195) (lf 1117018061242564708) (lf 221195) (lf 221195)) (node (lf 12953460881) (lf 1053967664244621370) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 1130534362313244752) (lf 14295916691) (lf 14295916691)) (node (lf 2007229) (lf 8781560010671462629438) (lf 2007229) (lf 2007229))) (node (node (lf 99516339626131) (lf 119860995244116) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992669) (lf 1117004865827897420) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 5682272791614206427148) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 6375596055) (lf 8043600165833586163756) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 1117021358502314090) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608643239) (lf 1044916484390191124) (lf 128108608643239) (lf 128108608643239)) (lf 3244369)) (node (node (lf 127555161342088) (lf 1053941276368257076) (lf 127555161342088) (lf 127555161342088)) (node (lf 130306155323595) (lf 1130525562596212762) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438291535) (lf 7674728330355460833316) (lf 69826438291535) (lf 69826438291535)) (lf 1053928084040663068))))) (node (node (node (node (node (lf 155653) (lf 963864887586111532) (lf 155653) (lf 155653)) (node (lf 58827831861283) (lf 918834384642457654) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510062301325) (lf 1130500274499485732) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503584176538450182222) (lf 7453250308979743342630) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1400971) (lf 126452897923174) (lf 1400971) (lf 1400971)) (node (lf 3959840803) (lf 1117021358502264890) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 7453115184498247565320) (lf 14698569875) (lf 14698569875)) (node (lf 8523800671) (lf 8560289160376162697290) (lf 8523800671) (lf 8523800671))) (node (node (lf 117110136348821) (lf 119861129461846) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823350956063) (lf 8634112170965712289876) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451415) (lf 6125012663782550487052) (lf 69825364451415) (lf 69825364451415)) (lf 3293473)) (node (node (lf 1297089473536049180) (lf 963864884029112364) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 5839069251) (lf 1130484879457419272) (lf 5839069251) (lf 5839069251)) (node (lf 9076870068535266394278) (lf 7674755343157132083220) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359067))) (node (node (node (lf 1597575) (lf 128649974464523) (lf 1597575) (lf 1597575)) (node (lf 11068262641749675245580) (lf 918834387998048310) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 1130525563401519142) (lf 7449731147) (lf 7449731147)) (node (lf 7584161841) (lf 936842186350592042) (lf 7584161841) (lf 7584161841))) (node (node (lf 7527046280383705464964) (lf 128654404042796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857884217955877012) (lf 1035933474928508992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134423) (lf 7453223270889304653832) (lf 14430134423) (lf 14430134423)) (lf 3195139)) (node (node (lf 963870385950048390) (lf 15301853284) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592313) (lf 1026938371241181270) (lf 4362592313) (lf 4362592313)) (node (lf 6510338129) (lf 882782497342423052) (lf 6510338129) (lf 6510338129)) (lf 3260715)) (node (node (lf 1351717) (lf 954857686519414828) (lf 1351717) (lf 1351717)) (node (lf 5436416009) (lf 1130485979237498892) (lf 5436416009) (lf 5436416009)) (node (lf 13282160193960349040712) (lf 909809593067438102) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3441003))) (node (node (node (lf 2483200005) (lf 112159515082828) (lf 2483200005) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 105561572507706) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 1130514568956166192) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 999895880608186416) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 12214730806) (lf 11879456909) (lf 11879456909)) (node (lf 855784546461073558) (lf 981894678385999944) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123159665344712) (lf 1044909887320424456) (lf 123159665344712) (lf 123159665344712)) (lf 3195149)) (node (node (lf 119857237680266) (lf 864776894657544220) (lf 119857237680266) (lf 119857237680266)) (node (lf 565315) (lf 1117012562409291866) (lf 565315) (lf 565315)) (node (lf 15504007331) (lf 8781325800401094754324) (lf 15504007331) (lf 15504007331)) (lf 3227961)) (node (node (lf 15369281669) (lf 1035922479812231212) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 1130507970007253012) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407546245347) (lf 7010528444612839030810) (lf 131407546245347) (lf 131407546245347)) (lf 3219847))) (node (node (node (lf 17716813828) (lf 1035947767908483083) (lf 17716813828) (lf 17716813828)) (node (lf 62126769446957) (lf 1008922871206674490) (lf 62126769446957) (lf 62126769446957)) (node (lf 8265082710607389065360) (lf 1130514570298343492) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781975) (lf 999910174259494968) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 116561655005256) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 1117002667207360584) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 6124985642184786214924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162391)) (node (node (lf 990895282651873420) (lf 1008892086894460956) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125907840311491) (lf 1053967664647323748) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041038983332) (lf 7231889370199221420052) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227975)) (node (node (lf 15637733541) (lf 954862084565925940) (lf 15637733541) (lf 15637733541)) (node (lf 129207314768067) (lf 1130493676758532122) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676909) (lf 8191291202118238208026) (lf 15906676909) (lf 15906676909)) (lf 15704612970)))) (node (node (node (node (lf 286731) (lf 94567329038380) (lf 286731) (lf 286731)) (node (lf 10994736881380117200906) (lf 100063074795574) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8117504253868195217548) (lf 1130517866685792292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 1044926379994841126) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 42334217805837) (lf 1117021359777448042) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 136347898544186) (lf 12148170899) (lf 12148170899)) (node (lf 186922681532436) (lf 7674512142180183867400) (lf 186922681532436) (lf 186922681532436)) (lf 1040505)) (node (node (lf 954862087519248530) (lf 14362329174) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 96114251527134608856891422) (lf 1053958869493825620) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 105785658228184424664121374) (lf 7231817308207136849932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227941)) (node (node (lf 2617548835) (lf 7379562415175108132908) (lf 2617548835) (lf 2617548835)) (node (lf 6912860227) (lf 1130494775062216712) (lf 6912860227) (lf 6912860227)) (node (lf 1108016365720846502) (lf 8781650059574266019860) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3514795))) (node (node (node (lf 1335443) (lf 954873081494143048) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 981884782781349942) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 138000118251562) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 8781505956480817807402) (lf 679987) (lf 679987))) (node (node (lf 148439304486922) (lf 117659824472116) (lf 148439304486922) (lf 148439304486922)) (node (lf 34638441930775) (lf 1053947874377547840) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068439) (lf 7453232278088559411208) (lf 135804653068439) (lf 135804653068439)) (lf 3285391)) (node (node (lf 50029725442067) (lf 15704391786) (lf 50029725442067) (lf 50029725442067)) (node (lf 532543) (lf 1117010363386036310) (lf 532543) (lf 532543)) (node (lf 15101321425) (lf 7231979437793722482700) (lf 15101321425) (lf 15101321425)) (lf 3211569)) (node (node (lf 10773132750418740527108) (lf 963864886713696300) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101532530700077006856) (lf 1130496974353940492) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16712016103) (lf 8191210135125922136086) (lf 16712016103) (lf 16712016103)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 1026937272601968724) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 1008916274136809530) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292552) (lf 138001460478008) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2040053) (lf 7674755358550294872112) (lf 2040053) (lf 2040053))) (node (node (lf 14027202705) (lf 13422362682) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974220062870) (lf 1026930673720262728) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136354475966664) (lf 8560145008904202862600) (lf 136354475966664) (lf 136354475966664)) (lf 3162383)) (node (node (lf 1946378261) (lf 1053928081825677340) (lf 1946378261) (lf 1946378261)) (node (lf 14161584323) (lf 1026943868799320160) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 693635710233821204) (lf 1876069) (lf 1876069)) (lf 3440955)) (node (node (lf 1368103) (lf 1053936879261270060) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1130488178931875862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 7453277323980437848090) (lf 131407411962027) (lf 131407411962027)) (lf 11543863340))) (node (node (node (lf 17717329929) (lf 119855828156506) (lf 17717329929) (lf 17717329929)) (node (lf 1369155863667154988) (lf 1008926169741606970) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1008921229187940496) (lf 1130517869235929162) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121032761) (lf 1071984262045827128) (lf 8121032761) (lf 8121032761))) (node (node (lf 7748434236364146507923) (lf 128656283091016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814563866) (lf 1008918475173527628) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 7010429357724455305228) (lf 14832853149) (lf 14832853149)) (lf 3293463)) (node (node (lf 253975) (lf 1053928082228723740) (lf 253975) (lf 253975)) (node (lf 125908377215173) (lf 1117018060370149476) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 7231916391796985692180) (lf 7047274535) (lf 7047274535)) (lf 3408201)) (node (node (lf 11879620745) (lf 963869284760207412) (lf 11879620745) (lf 11879620745)) (node (lf 8634058124478226456714) (lf 1130500273828397082) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856929895) (lf 7453250307880231714852) (lf 62129856929895) (lf 62129856929895)) (lf 1138814)))) (node (node (node (node (lf 548899) (lf 1116991672963498036) (lf 548899) (lf 548899)) (node (lf 1053937981860438154) (lf 8412580088802280210486) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707854109071898083468) (lf 1130496976098770982) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1076488969238724782) (lf 7674728331454972461094) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9887797121271134789642) (lf 9329164400) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 31339638579237) (lf 8634058116775067467840) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295802005) (lf 6272568599774962565128) (lf 14295802005) (lf 14295802005)) (lf 991345)) (node (node (lf 1237015) (lf 14630649946) (lf 1237015) (lf 1237015)) (node (lf 106115691372719) (lf 8486484176279750525014) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162959) (lf 7231871351402665394188) (lf 123710025162959) (lf 123710025162959)) (lf 3211559)) (node (node (lf 11476967587) (lf 864785694911365164) (lf 11476967587) (lf 11476967587)) (node (lf 1468229559387750466) (lf 1130507969201946632) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 57731273498697) (lf 7453178242589612261398) (lf 57731273498697) (lf 57731273498697)) (lf 3457381))) (node (node (node (lf 1089541) (lf 1035937874786959432) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 1053942376819408950) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1130514568553513002) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 8191264189316566958122) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 136351522422836) (lf 1695889) (lf 1695889)) (node (lf 93696104730989123407855654) (lf 8265060189303468556360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711868629) (lf 8781397851398063046664) (lf 16711868629) (lf 16711868629)) (lf 3514795)) (node (node (lf 50031738707987) (lf 16644030584) (lf 50031738707987) (lf 50031738707987)) (node (lf 532529) (lf 8634085152666482901082) (lf 532529) (lf 532529)) (node (lf 6913040483) (lf 7674755338759085572108) (lf 6913040483) (lf 6913040483)) (lf 3326257)) (node (node (lf 12148056227) (lf 8486511174787770613804) (lf 12148056227) (lf 12148056227)) (node (lf 13490495625) (lf 1130517865075179532) (lf 13490495625) (lf 13490495625)) (node (lf 16712016073) (lf 7453223280784909303834) (lf 16712016073) (lf 16712016073)) (lf 3391859))) (node (node (node (lf 11074183301) (lf 981902375839809622) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 109959619084346) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 138003608223800) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523817079) (lf 8560289146082511536176) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 116561118134336) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023607) (lf 1035937872975020104) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558297154224275530) (lf 8781559980984648679432) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293455)) (node (node (lf 1279038238836817932) (lf 864776898818342940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042021443) (lf 1053965466563592288) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603336999258325028) (lf 8191048004439824875540) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211583)) (node (node (lf 1324114369164140578) (lf 7084369478396991160372) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 120410416455883) (lf 1130500273559961622) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234498218) (lf 7453340374375221149722) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1138746))) (node (node (node (lf 900799099506311300) (lf 123154631360608) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460909) (lf 119855223881786) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 1130534361910591562) (lf 14430150867) (lf 14430150867)) (node (lf 2056429) (lf 7674755366246876266558) (lf 2056429) (lf 2056429))) (node (node (lf 10182836931262867980292) (lf 123158993305676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559197) (lf 1035940071998275660) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 8191020978444014092300) (lf 14832804045) (lf 14832804045)) (lf 3244315)) (node (node (lf 4228112411) (lf 1116978477951549468) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 1117019159479058534) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 909808493555810324) (lf 7449927719) (lf 7449927719)) (lf 3342667)) (node (node (lf 96768164659336) (lf 1008905281033994292) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921925) (lf 1103492969715548186) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324327) (lf 999889283538419748) (lf 69826438324327) (lf 69826438324327)) (lf 963856091493089308)))) (node (node (node (node (lf 1335429) (lf 981884783653765174) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 7896125297933001785398) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1130511269750145062) (lf 6376005711) (lf 6376005711)) (node (lf 7584211025) (lf 8560289140584953397286) (lf 7584211025) (lf 7584211025))) (node (node (lf 112710479093893) (lf 136349911810076) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517816152213) (lf 1008911878103760960) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376054867) (lf 8191029983444245594120) (lf 6376054867) (lf 6376054867)) (lf 925761)) (node (node (lf 10256777044239291965458) (lf 15033417824) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105565935550638) (lf 8634085150467459645526) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269373646) (lf 7231889365801174908940) (lf 123160269373646) (lf 123160269373646)) (lf 3326247)) (node (node (lf 15235080355) (lf 8265060173910305767468) (lf 15235080355) (lf 15235080355)) (node (lf 5436416069) (lf 1130531058946473992) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642341) (lf 7453232285785140805654) (lf 66528037642341) (lf 66528037642341)) (lf 3408231))) (node (node (node (lf 4630585349) (lf 954875280517398604) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 981890277923356730) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 1130534359763107882) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023603) (lf 8560289142783976652842) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 109963377180726) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 8265105225299742343240) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101239497) (lf 882780298319167496) (lf 15101239497) (lf 15101239497)) (lf 3260681)) (node (node (lf 85232590957988797898440714) (lf 8633850931400998748188) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115624304816) (lf 1035947768579670106) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369789635) (lf 8191291194421656813580) (lf 15369789635) (lf 15369789635)) (lf 3522869)) (node (node (lf 12148121765) (lf 8634103141776224976940) (lf 12148121765) (lf 12148121765)) (node (lf 128107132035209) (lf 1130488178797658132) (lf 128107132035209) (lf 128107132035209)) (node (lf 58830516477995) (lf 7453232287984164061210) (lf 58830516477995) (lf 58830516477995)) (lf 3539315))) (node (node (node (lf 1122439) (lf 117656200593419) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 1035940071326974010) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 1130517868430622782) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986667575) (lf 909834881834975288) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 128655746220096) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058732695606) (lf 9150639012831959007304) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956933029675210) (lf 8781695088973470040072) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195157)) (node (node (lf 121506572181645) (lf 8486484144393913319452) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042086981) (lf 8634112179761805312100) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 7231862348601457147924) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3350935)) (node (node (lf 15503646887) (lf 900818889037381684) (lf 15503646887) (lf 15503646887)) (node (lf 129207314784459) (lf 1130514567211335702) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726117) (lf 7674755346455666966554) (lf 15906726117) (lf 15906726117)) (lf 14362435670))) (node (node (node (lf 352267) (lf 1053968765970890854) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 1053968763756265530) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698602707) (lf 1130531064717836382) (lf 14698602707) (lf 14698602707)) (node (lf 1941725) (lf 8560226103384309628990) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670547) (lf 126458065109076) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 1117004866230616140) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 6272568601973985820684) (lf 53332690034775) (lf 53332690034775)) (lf 3178785)) (node (node (lf 6375858207) (lf 8633895976193365557292) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 128651317084266) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777063) (lf 7453340371076686266388) (lf 131407277777063) (lf 131407277777063)) (lf 3342673)) (node (node (lf 127555161325704) (lf 9150639001836842729524) (lf 127555161325704) (lf 127555161325704)) (node (lf 114912724082829) (lf 1130531060154433562) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584177088541573222) (lf 7674755351953225105444) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 85771236016156))))) (node (node (node (node (node (lf 286725) (lf 981879286095626284) (lf 286725) (lf 286725)) (node (lf 10994520700901422022666) (lf 981884780365168694) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323533) (lf 137999715598372) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411994831) (lf 7674611237864660615206) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1663115) (lf 126452293746699) (lf 1663115) (lf 1663115)) (node (lf 3959840787) (lf 128651317035066) (lf 3959840787) (lf 3959840787)) (node (lf 186922681647172) (lf 666607515399782408) (lf 186922681647172) (lf 186922681647172)) (node (lf 8523735103) (lf 8560289163674697580624) (lf 8523735103) (lf 8523735103))) (node (node (lf 117110136283269) (lf 123159664394326) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705591) (lf 1035944470044786772) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 6272586616372495335436) (lf 69825364451407) (lf 69825364451407)) (lf 3326241)) (node (node (lf 158336117375006) (lf 981879282807029804) (lf 158336117375006) (lf 158336117375006)) (node (lf 5839118409) (lf 1130485978969063432) (lf 5839118409) (lf 5839118409)) (node (lf 1071984270166999206) (lf 8560199058696801173524) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490139))) (node (node (node (lf 1204363) (lf 128652189450298) (lf 1204363) (lf 1204363)) (node (lf 1351106279510458404) (lf 8043744286519220420662) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 778319) (lf 1130531060959739942) (lf 778319) (lf 778319)) (node (lf 62129454063665) (lf 999892582073303082) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980976582794) (lf 11543642156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1098981675319459988) (lf 1035933475868033088) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14967038103) (lf 7674584199774221926408) (lf 14967038103) (lf 14967038103)) (lf 3219847)) (node (node (lf 117659959222406) (lf 128658296356966) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362592313) (lf 8634112172065223917654) (lf 4362592313) (lf 4362592313)) (node (lf 6510338129) (lf 909804095509299212) (lf 6510338129) (lf 6510338129)) (lf 3309867)) (node (node (lf 55528894275619) (lf 954857687458938924) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028745) (lf 1130488178260787212) (lf 7047028745) (lf 7047028745)) (node (lf 13282196226605860044872) (lf 999881586957025302) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3457387))) (node (node (node (lf 9463472261) (lf 1117004867103031372) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 918844280247222330) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 1130517867491098672) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 1044931877552980016) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 136351656640566) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220161190) (lf 1008916275210747976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136354475983060) (lf 7231979435594699227144) (lf 136354475983060) (lf 136354475983060)) (lf 3244301)) (node (node (lf 981870491076804746) (lf 900805692213379100) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033730115) (lf 119855224062042) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 6051225691885624573972) (lf 15772442819) (lf 15772442819)) (lf 3277113)) (node (node (lf 125905692565637) (lf 1035922480751755308) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 1130514567077117972) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407546245323) (lf 7453250302382673575962) (lf 131407546245323) (lf 131407546245323)) (lf 3416479))) (node (node (node (lf 145140366778372) (lf 1053962168901124186) (lf 145140366778372) (lf 145140366778372)) (node (lf 167130062790700) (lf 1035944469373550650) (lf 167130062790700) (lf 167130062790700)) (node (lf 941365585509941392) (lf 1130517868833275972) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781943) (lf 1044946171204288568) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 119860189937736) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 954875278705459276) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 6272559594774731063308) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 8117414155484147122316) (lf 8634112140179386712092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182403) (lf 1053967665586847844) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 7453250299084138692628) (lf 1892455) (lf 1892455)) (lf 3260743)) (node (node (lf 11879637129) (lf 954862085505450036) (lf 11879637129) (lf 11879637129)) (node (lf 8634058124478226456770) (lf 1130494776270176282) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906480301) (lf 747687701855387684) (lf 15906480301) (lf 15906480301)) (lf 1106032)))) (node (node (node (node (lf 548875) (lf 1116987274916986924) (lf 548875) (lf 548875)) (node (lf 783720904639398026) (lf 7379562420672666271798) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707800064226900869260) (lf 1130525563267301412) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1076488969238724782) (lf 7453340380972290916390) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9887652997285959254020) (lf 128651921178730) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12282388643) (lf 8412616123096857378880) (lf 12282388643) (lf 12282388643)) (node (lf 14295916741) (lf 8781316786604770230280) (lf 14295916741) (lf 14295916741)) (lf 1040497)) (node (node (lf 954862087049461892) (lf 123159932829786) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11732696719620923932702) (lf 1117009263874408532) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 105785658223678075989245982) (lf 7453178237092054122508) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3260709)) (node (node (lf 2885984291) (lf 8043645201829859950636) (lf 2885984291) (lf 2885984291)) (node (lf 6912925775) (lf 1130496974085505032) (lf 6912925775) (lf 6912925775)) (node (lf 1908841) (lf 8781695095570539806740) (lf 1908841) (lf 1908841)) (lf 3375461))) (node (node (node (lf 1597587) (lf 963880280748900424) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 8634112154473037873206) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 1130507971483648042) (lf 14966989007) (lf 14966989007)) (node (lf 1666396739890462770) (lf 7453367404769078444074) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187979) (lf 126455917625396) (lf 1187979) (lf 1187979)) (node (lf 31339772698647) (lf 1116998268758130752) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 7674593206973476683784) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3318163)) (node (node (lf 50031738724379) (lf 15704506474) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362543153) (lf 117656200806486) (lf 4362543153) (lf 4362543153)) (node (lf 15101305041) (lf 7453340366678639755276) (lf 15101305041) (lf 15101305041)) (lf 3244337)) (node (node (lf 10773348923200854310916) (lf 8486484153190006341676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035269) (lf 1130500272888872972) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 7674728322658879438870) (lf 15638257865) (lf 15638257865)) (lf 3309935))) (node (node (node (lf 10000375941) (lf 1053958870366240852) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 1053952271081603130) (lf 11879702695) (lf 11879702695)) (node (lf 12396716465226540220488) (lf 134703730999352) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2007269) (lf 8560199074089963962416) (lf 2007269) (lf 2007269))) (node (node (lf 936845489248239752) (lf 16643981370) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9076653868811560468630) (lf 9150611991234194735176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 7674728314962298044424) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 1946378253) (lf 7379562406379015110684) (lf 1946378253) (lf 1946378253)) (node (lf 15235326147) (lf 1035951067114553440) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 7010456383720266088468) (lf 57731139018789) (lf 57731139018789)) (lf 3473723)) (node (node (lf 161631833481250) (lf 1116987273641852972) (lf 161631833481250) (lf 161631833481250)) (node (lf 99740291179273090748661770) (lf 1130493676490096662) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 909811792090693658) (lf 131407411765419) (lf 131407411765419)) (lf 12080734260))) (node (node (node (lf 9731907717) (lf 119856096591962) (lf 9731907717) (lf 9731907717)) (node (lf 167133284139057) (lf 1035947767908483130) (lf 167133284139057) (lf 167133284139057)) (node (lf 5839167571) (lf 1130525565817438282) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437736) (lf 7453367415764194721854) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1220629) (lf 13422690376) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 8486529206778466173004) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 7231790286609372577804) (lf 15101305045) (lf 15101305045)) (lf 3326231)) (node (node (lf 516127) (lf 1053928083168247836) (lf 516127) (lf 516127)) (node (lf 125908377247941) (lf 1053968764158951526) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927779) (lf 7453277320681902964756) (lf 7449927779) (lf 7449927779)) (lf 3162443)) (node (node (lf 15637815461) (lf 8265123228703135580212) (lf 15637815461) (lf 15637815461)) (node (lf 8634058123378647646346) (lf 137999044509722) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574827) (lf 7453277329477995986980) (lf 69826572574827) (lf 69826572574827)) (lf 774704907143184412)))) (node (node (node (node (lf 9518817198302440800260) (lf 98965375664180) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1053936882281627786) (lf 8633941017687197483062) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 1130500274633703462) (lf 1695823) (lf 1695823)) (node (lf 7584211049) (lf 7674755353052736733222) (lf 7584211049) (lf 7584211049))) (node (node (lf 112709673787525) (lf 136348771008632) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 981890280339488832) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 7231799291609604079624) (lf 121510330671253) (lf 121510330671253)) (lf 991329)) (node (node (lf 1252030385236402194) (lf 136354072559706) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 105565935550638) (lf 981902374027870294) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610245099727) (lf 7453232280287582666764) (lf 122610245099727) (lf 122610245099727)) (lf 3227943)) (node (node (lf 12013838499) (lf 900814490990870572) (lf 12013838499) (lf 12013838499)) (node (lf 1468229559387799624) (lf 1130514566271811592) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 66528037642343) (lf 8191048005539336503318) (lf 66528037642343) (lf 66528037642343)) (lf 3506533))) (node (node (node (lf 872488965) (lf 109960491827272) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 100064014762038) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 1130517867088445482) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 8560199070791429079082) (lf 2056439) (lf 2056439))) (node (node (lf 1433739) (lf 12080627764) (lf 1433739) (lf 1433739)) (node (lf 105015642841255) (lf 918844282663174216) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101255881) (lf 7453250292487068925960) (lf 15101255881) (lf 15101255881)) (lf 3178761)) (node (node (lf 85231410240267290920763402) (lf 7895981168451274506268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421873) (lf 1008926170815397978) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181475939) (lf 8191264172823892541452) (lf 7181475939) (lf 7181475939)) (lf 3375413)) (node (node (lf 15369281699) (lf 8634085127377715462188) (lf 15369281699) (lf 15369281699)) (node (lf 128106595131529) (lf 1130525561656688652) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 8191093043734633545754) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424627))) (node (node (node (lf 13221666949) (lf 1008923970718318603) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 963882476215304250) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 138004682096696) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 909831583300042808) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (node (lf 66524816023605) (lf 9150620998433449492552) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558297154224275482) (lf 8191291192222633558024) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326223)) (node (node (lf 86322065875085) (lf 900805695837372444) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 1117015860944175200) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727093284) (lf 8781343814799604269076) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3244351)) (node (node (lf 12282290339) (lf 8633895980591412068404) (lf 12282290339) (lf 12282290339)) (node (lf 129206509478091) (lf 137998776074262) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444023324234301610) (lf 7453367395972985421850) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 12886040640))) (node (node (node (lf 1138699) (lf 1117015862219309152) (lf 1138699) (lf 1138699)) (node (lf 11879686289) (lf 123152819290170) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 1130525566220091472) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 8191264200311683235902) (lf 2056413) (lf 2056413))) (node (node (lf 10182981046450943836164) (lf 13691125836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685058221) (lf 9150621000632472748108) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 8559955859918876213260) (lf 14832803997) (lf 14832803997)) (lf 3277083)) (node (node (lf 6375596059) (lf 819749694074175532) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 126452293828710) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 936830091722686484) (lf 7986798631) (lf 7986798631)) (lf 3178833)) (node (node (lf 127555161342116) (lf 8634103146174271488052) (lf 127555161342116) (lf 127555161342116)) (node (lf 44535388921869) (lf 1130514567479771162) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 1044925280483213348) (lf 61030076833871) (lf 61030076833871)) (lf 1008892087766876188)))) (node (node (node (node (lf 1597573) (lf 119855827861562) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 8043699250522946633782) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1103492970520854566) (lf 7449747535) (lf 7449747535)) (node (lf 7584210993) (lf 792726996664057898) (lf 7584210993) (lf 7584210993))) (node (node (lf 112711552966797) (lf 10470015004) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675319574692) (lf 8634103152771341254720) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7986733143) (lf 6272586614173472079880) (lf 7986733143) (lf 7986733143)) (lf 794689)) (node (node (lf 118209782145171) (lf 126459138850916) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819284142) (lf 1008923971792142422) (lf 12819284142) (lf 12819284142)) (node (lf 123160269340878) (lf 7453250294686092181516) (lf 123160269340878) (lf 123160269340878)) (lf 3162411)) (node (node (lf 12013887651) (lf 918828889500385324) (lf 12013887651) (lf 12013887651)) (node (lf 7047028805) (lf 1130534357481406472) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 7453250300183650320406) (lf 62129454227529) (lf 62129454227529)) (lf 3228009))) (node (node (node (lf 1409392645) (lf 963882479772155980) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 1008911876090232890) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 138000520904752) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056419) (lf 8781695107665167712298) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 117659958689846) (lf 1695919) (lf 1695919)) (node (lf 135802505322663) (lf 963880279876485192) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950549) (lf 909801896486043656) (lf 16711950549) (lf 16711950549)) (lf 3293449)) (node (node (lf 85232590957989897410068490) (lf 774704905331245084) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953567408) (lf 1035947769519194202) (lf 12953567408) (lf 12953567408)) (node (lf 15369789603) (lf 5682272796012252938260) (lf 15369789603) (lf 15369789603)) (lf 3424567)) (node (node (lf 15369347237) (lf 1026915280557473836) (lf 15369347237) (lf 15369347237)) (node (lf 15638012041) (lf 1130494775867523092) (lf 15638012041) (lf 15638012041)) (node (lf 1630363545429098570) (lf 8191102050933888303130) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3252619))) (node (node (node (lf 1237127) (lf 117657073336406) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 1053954470104891450) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 1130525565012131902) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130791) (lf 936856480001851448) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 12885819456) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058732695604) (lf 1053952272424058952) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 9224371956933029675162) (lf 5534689831825006821388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227925)) (node (node (lf 846763051944411276) (lf 8634058096983858167836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 112713432342723) (lf 1035953266137808996) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229092) (lf 7453223277486374420500) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567)) (node (node (lf 8486322024707295297670) (lf 900818889976905780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439491) (lf 1130517865746268182) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906726093) (lf 8191264180520473935898) (lf 15906726093) (lf 15906726093)) (lf 14630871130))) (node (node (node (lf 614411) (lf 126451354222603) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 126451354222650) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1130534363252768862) (lf 14430134467) (lf 14430134467)) (node (lf 1941693) (lf 8560199085085080240196) (lf 1941693) (lf 1941693))) (node (node (lf 117110136283283) (lf 14227996756) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356244535) (lf 8412724220483030745172) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 7231799293808627335180) (lf 69825498701915) (lf 69825498701915)) (lf 3211553)) (node (node (lf 6510092317) (lf 819749697698054188) (lf 6510092317) (lf 6510092317)) (node (lf 8412670172895966150788) (lf 1117021358905032810) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526567) (lf 8560145015501272629268) (lf 131407143526567) (lf 131407143526567)) (lf 3391829)) (node (node (lf 1400875) (lf 1053941277307781172) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1130534358689366042) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666995278) (lf 8191291207615796346916) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1116978478823964700))))) (node (node (node (node (node (lf 548869) (lf 1008900883859898412) (lf 548869) (lf 548869)) (node (lf 10994736873683535806474) (lf 1035927976698921014) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886822541) (lf 1130507971080994852) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411994799) (lf 7453277330577507614758) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1155085) (lf 126453166358630) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 136347495825466) (lf 12282405043) (lf 12282405043)) (node (lf 186922681647124) (lf 7231790284410349322248) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523604031) (lf 8781695128555888640080) (lf 8523604031) (lf 8523604031))) (node (node (lf 810733704834072708) (lf 14362214486) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 69823216705567) (lf 1035944470984310868) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364418591) (lf 693631312187310092) (lf 69825364418591) (lf 69825364418591)) (lf 3178789)) (node (node (lf 158336117375004) (lf 1053936877918699564) (lf 158336117375004) (lf 158336117375004)) (node (lf 6912860233) (lf 1130488177992351752) (lf 6912860233) (lf 6912860233)) (node (lf 1108013067185963174) (lf 8781559987581718446100) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3277151))) (node (node (node (lf 1335435) (lf 900825483422728203) (lf 1335435) (lf 1335435)) (node (lf 1351106279510409228) (lf 963870384271835190) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 909391) (lf 1130534359494672422) (lf 909391) (lf 909391)) (node (lf 811091) (lf 1044928579018096682) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 11543756844) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 1053947873438023744) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 6272640657369000624136) (lf 16577650839) (lf 16577650839)) (lf 3227907)) (node (node (lf 1269787) (lf 15435956326) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 1035945570495938646) (lf 4362592305) (lf 4362592305)) (node (lf 794719) (lf 999876089398886412) (lf 794719) (lf 794719)) (lf 3375405)) (node (node (lf 55528894341157) (lf 8265105209906579554348) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 1130493675819008012) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257893) (lf 1044917583901818902) (lf 15638257893) (lf 15638257893)) (lf 3162479))) (node (node (node (lf 10000343173) (lf 963886877818667092) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 954873077803057210) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 1130525564072607792) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 7453340386469849055280) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 12214845494) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974220161174) (lf 1008916276150272072) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136353804878024) (lf 7453340364479616499720) (lf 136353804878024) (lf 136353804878024)) (lf 3260685)) (node (node (lf 119857170497674) (lf 918820090991296540) (lf 119857170497674) (lf 119857170497674)) (node (lf 614467) (lf 1117012562812010586) (lf 614467) (lf 614467)) (node (lf 15772442787) (lf 6125012668180596998164) (lf 15772442787) (lf 15772442787)) (lf 3309881)) (node (node (lf 125906229436549) (lf 1053936878321745964) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 1130517865612050452) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307900334283) (lf 8560054946807259938842) (lf 130307900334283) (lf 130307900334283)) (lf 3383707))) (node (node (node (lf 145140366778372) (lf 119856096477274) (lf 145140366778372) (lf 145140366778372)) (node (lf 1369155863667154988) (lf 981902372551442490) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1008921229322190992) (lf 1130525565414785092) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577650871) (lf 1044949469739221048) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 123158724870216) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629418) (lf 8043744298613848326220) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 6493920523659648335884) (lf 14832853205) (lf 14832853205)) (lf 3227927)) (node (node (lf 990895282651824268) (lf 1035913683719208988) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 117111747322053) (lf 1117018059967430756) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 8191120062033862934548) (lf 7449944167) (lf 7449944167)) (lf 3293511)) (node (node (lf 15637815463) (lf 8043744285419708792884) (lf 15637815463) (lf 15637815463)) (node (lf 8043708269824413548682) (lf 1103475377529241626) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1067481769849749676) (lf 7453232293481722200100) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 16644137080)))) (node (node (node (node (lf 286739) (lf 94567060717612) (lf 286739) (lf 286739)) (node (lf 1053937981860438178) (lf 7527136373262611120182) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8707854109071898132620) (lf 1130531060825522212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344681134) (lf 8191210143922015158310) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 9887797112474035109892) (lf 128652189614186) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 8265060184905422045248) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 5682272789415183171592) (lf 14295916693) (lf 14295916693)) (lf 1040481)) (node (node (lf 7822230220957683957892) (lf 125358956118106) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11732696719620923899934) (lf 116556689178708) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 123710025195735) (lf 7453223273088327909388) (lf 123710025195735) (lf 123710025195735)) (lf 3309861)) (node (node (lf 2886000675) (lf 8486367059599694495788) (lf 2886000675) (lf 2886000675)) (node (lf 1468220762757857346) (lf 1130500272620437512) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 62129454243941) (lf 6272586621870053474326) (lf 62129454243941) (lf 62129454243941)) (lf 3391845))) (node (node (node (lf 1597603) (lf 1008916277022687304) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 1035927978309894198) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040730831) (lf 1130511270018580522) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 7674728333653995716650) (lf 2056437) (lf 2056437))) (node (node (lf 1187975) (lf 128654940913716) (lf 1187975) (lf 1187975)) (node (lf 65424767508503) (lf 105561572900928) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101255893) (lf 8191102041038283653128) (lf 15101255893) (lf 15101255893)) (lf 3350935)) (node (node (lf 50029859659795) (lf 16643981424) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362543153) (lf 1117010363788755030) (lf 4362543153) (lf 4362543153)) (node (lf 123709958095056) (lf 7674728317161321299980) (lf 123709958095056) (lf 123709958095056)) (lf 3260721)) (node (node (lf 10773348927598900822020) (lf 981879284283686956) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455598217) (lf 1130507969470382092) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016101) (lf 7674755344256643710998) (lf 16712016101) (lf 16712016101)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 116557561593940) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 109958679560250) (lf 12819243183) (lf 12819243183)) (node (lf 12396716473473078771788) (lf 138002265882680) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2007253) (lf 8781560002974881234992) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 1032250) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 1026930674659786824) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232909905947) (lf 8560172030501967134728) (lf 52232909905947) (lf 52232909905947)) (lf 3244303)) (node (node (lf 15944730714125) (lf 8043645193033766928412) (lf 15944730714125) (lf 15944730714125)) (node (lf 1017928978064244931) (lf 1035951068054077536) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603338648727339076) (lf 7231817312605183361044) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506491)) (node (node (lf 161635054706722) (lf 94566456623148) (lf 161635054706722) (lf 161635054706722)) (node (lf 99740291233317385788735498) (lf 1130494776001740822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 999883785980280858) (lf 129207851638955) (lf 129207851638955)) (lf 12214919222))) (node (node (node (lf 13490004101) (lf 1026943869671735392) (lf 13490004101) (lf 13490004101)) (node (lf 11879702701) (lf 1053962166686400570) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1103509465611436106) (lf 6107603027) (lf 6107603027)) (node (lf 2056427) (lf 7674728344649111994430) (lf 2056427) (lf 2056427))) (node (node (lf 46732801187861) (lf 13422805064) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559221) (lf 1026932872743518284) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 7453151215494289850380) (lf 15101305037) (lf 15101305037)) (lf 3162395)) (node (node (lf 778271) (lf 1116978477548830748) (lf 778271) (lf 778271)) (node (lf 117111747289221) (lf 9150639029324633423974) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024039) (lf 8191147083631627206676) (lf 6913024039) (lf 6913024039)) (lf 3195211)) (node (node (lf 15637717129) (lf 981883683269722164) (lf 15637717129) (lf 15637717129)) (node (lf 8634058124478159274122) (lf 1130507970409906202) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574823) (lf 909817289648832548) (lf 69826572574823) (lf 69826572574823)) (lf 85771235573788)))) (node (node (node (node (lf 1138821) (lf 864791188308672523) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 9150449851752004452406) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465227) (lf 137999849816102) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913489) (lf 8560199068592405823526) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638464533) (lf 8412724209487914467392) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 7453160220494521352200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 991297)) (node (node (lf 1252047977422446610) (lf 14630764634) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12886466742) (lf 981902374967394390) (lf 12886466742) (lf 12886466742)) (node (lf 1008928926708973774) (lf 765688906225369100) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260711)) (node (node (lf 15235063971) (lf 9150485875051465343020) (lf 15235063971) (lf 15235063971)) (node (lf 1468229559387799618) (lf 1130517864806744072) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 62129454243913) (lf 7453223278585886048278) (lf 62129454243913) (lf 62129454243913)) (lf 3539301))) (node (node (node (lf 1409359877) (lf 1117002668079775816) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511117) (lf 918839882200645690) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978771065200842) (lf 1130525563669954602) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2023651) (lf 8781559999676346351658) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 12214288438) (lf 1695883) (lf 1695883)) (node (lf 105015642841239) (lf 954873079682203720) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950551) (lf 8781415865796572561416) (lf 16711950551) (lf 16711950551)) (lf 3211529)) (node (node (lf 85232590831888008332066826) (lf 8043555121041219354652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624304816) (lf 1008926171754922074) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504023779) (lf 8560199054298754662412) (lf 15504023779) (lf 15504023779)) (lf 3473717)) (node (node (lf 125905692565667) (lf 1008900882047959084) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 1130534357749841932) (lf 15638077641) (lf 15638077641)) (node (lf 1925227) (lf 8560027925209495666714) (lf 1925227) (lf 1925227)) (lf 3473779))) (node (node (node (lf 13221798021) (lf 1008923973604081750) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 981896874993221690) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 1130511271360757822) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 999903577189630008) (lf 8121147447) (lf 8121147447))) (node (node (lf 82814444134824463330082835) (lf 125357211287616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1405158271937331252) (lf 1035937873914544200) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 121510733373595) (lf 8560226073697495678984) (lf 121510733373595) (lf 121510733373595)) (lf 3522835)) (node (node (lf 103914386186389) (lf 8486421093999130017820) (lf 103914386186389) (lf 103914386186389)) (node (lf 55530505183301) (lf 123153758945376) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132933) (lf 6493992585651732906004) (lf 130307766132933) (lf 130307766132933)) (lf 3277119)) (node (node (lf 12282355879) (lf 1053941275965210676) (lf 12282355879) (lf 12282355879)) (node (lf 120410282221763) (lf 1130507970141470742) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224435015574619766954) (lf 7674728324857902694426) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 13422911560))) (node (node (node (lf 106507) (lf 123154631475296) (lf 106507) (lf 106507)) (node (lf 106114751766673) (lf 123153758814266) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 1130531063778312272) (lf 14295916739) (lf 14295916739)) (node (lf 2056381) (lf 8560199081786545356862) (lf 2056381) (lf 2056381))) (node (node (lf 10182981059645083369476) (lf 13691240524) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058205) (lf 1035940072937799756) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 8781316788803793485836) (lf 14832738461) (lf 14832738461)) (lf 3293467)) (node (node (lf 4228112407) (lf 7084369473998944649260) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 1117019159881777254) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 999880487445397524) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211601)) (node (node (lf 127554490237064) (lf 8634112153373526245428) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912724082885) (lf 1130517866014703642) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324303) (lf 7453340379872779288612) (lf 69826438324303) (lf 69826438324303)) (lf 1035913685531148316)))) (node (node (node (node (lf 1204359) (lf 119856096297018) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 8486421108292781178934) (lf 24741897609229) (lf 24741897609229)) (node (lf 647243) (lf 1130514568285077542) (lf 647243) (lf 647243)) (node (lf 62129856716849) (lf 7453277332776530870314) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6346382602072256233604) (lf 117659287601196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1098981675319574676) (lf 1026926275673751616) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6376054807) (lf 7453178234893030866952) (lf 6376054807) (lf 6376054807)) (lf 3162371)) (node (node (lf 100065692762246) (lf 128658162139236) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581121) (lf 1008923972731666518) (lf 1581121) (lf 1581121)) (node (lf 122610177982670) (lf 7674611223571009454092) (lf 122610177982670) (lf 122610177982670)) (lf 3195179)) (node (node (lf 15235113123) (lf 918828890439909420) (lf 15235113123) (lf 15235113123)) (node (lf 4899512329) (lf 1103463281961631756) (lf 4899512329) (lf 4899512329)) (node (lf 66527500738633) (lf 7674611229068567592982) (lf 66527500738633) (lf 66527500738633)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 981896878281670732) (lf 2483134469) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 1053947873035026490) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434569) (lf 1130507971886301232) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056403) (lf 909823886718599216) (lf 2056403) (lf 2056403))) (node (node (lf 927837190414745734) (lf 126456051843126) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 135802505322647) (lf 8265123239698251857992) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711852233) (lf 936823494652919816) (lf 16711852233) (lf 16711852233)) (lf 3326217)) (node (node (lf 120407060603027) (lf 774704906270769180) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953551024) (lf 1053962167089184858) (lf 12953551024) (lf 12953551024)) (node (lf 15772475619) (lf 7453160227091591118868) (lf 15772475619) (lf 15772475619)) (lf 3178809)) (node (node (lf 12148056197) (lf 1026915281496997932) (lf 12148056197) (lf 12148056197)) (node (lf 1044949476249731208) (lf 1130496974890811412) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1630363545429098538) (lf 6494019610548032061466) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3449251))) (node (node (node (lf 1368199) (lf 1008926172627337306) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651750) (lf 112158642372666) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085524113) (lf 1130531062570352702) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130775) (lf 999906875724562488) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 12885934144) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115755) (lf 1117002666804641864) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029609626) (lf 5682263784414951669772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277077)) (node (node (lf 990878240020267148) (lf 981870489130188828) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571876035) (lf 9150621013826612281444) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003056068993060733092) (lf 7231871355800711905300) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162439)) (node (node (lf 11879637157) (lf 918833287546896436) (lf 11879637157) (lf 11879637157)) (node (lf 129206509461699) (lf 1130525562327777302) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726061) (lf 8560199061995336056858) (lf 15906726061) (lf 15906726061)) (lf 15033524320))) (node (node (node (lf 1155211) (lf 126453166243942) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 126452293746746) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1130534363923857512) (lf 14430134419) (lf 14430134419)) (node (lf 1810621) (lf 8560226106682844512324) (lf 1810621) (lf 1810621))) (node (node (lf 99516339626117) (lf 136353669906516) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823350956091) (lf 1008922872280514644) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 7453160222693544607756) (lf 69825498701911) (lf 69825498701911)) (lf 3244321)) (node (node (lf 158333969612828) (lf 819749698637578284) (lf 158333969612828) (lf 158333969612828)) (node (lf 8412670172896167501956) (lf 136347898544240) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941351) (lf 7453367392674450538516) (lf 135805726941351) (lf 135805726941351)) (lf 3473749)) (node (node (lf 32438613270563) (lf 98964503134260) (lf 32438613270563) (lf 32438613270563)) (node (lf 130306155323589) (lf 1130494776941264932) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503584177088541573198) (lf 8781587017975575740452) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 85771236130844))))))
set_option maxRecDepth 524288 in
private def p34589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c340d482311876063c1198c4904323154753832d054e3c5e1328ec103993c563e087109e273c340d482331e2319dc76b4f0f8f861bc2786c1a904ee093c18c81a904e609de33b86730cde0914124808304aa3a8204cc1a90cee19cc33780ad01620c6413b8099048a3c2e1248ea18326085a04cc1a901620c6413b8c49063e02cc05682190ce219bc04c80c507d631e46398efb00fa3baa1fdc3f10ce20ff41fd8c6918f210641a1839b1dc631f4218851b0a3e148424c8ea09e0f1f043af4ee3883205d405586cb0d9e1a8435487750ec6112c27d838e9dc31f0c36647ef80f60cb478141a98cee06a40a48ee11db20cfc5fe831901623ada0d4c6b118763a9c77182bb184e063c1538efb035202c418c831f1e0d06a63588c3b03521fbc7538ee30576309c0c782a71df626bc62a807b1e123c141278c488fdf19dc33a866f00fe02040b187f904021fba784c32d1e0f07340bf87110f821bea782c319017e0c7c20a8f0382fe3bfe0558efd9dda1bea771cea7054e3bec33b86410c6a2f84164825906320c7c19f820f022a1b8c35086fb02fe3b860a48ed917fa3adc0a680c3176d3b663388ed58102050a75bcee3029a01fc5db4ea78cee0c5c4dec31d049e0cfa4d7c6410c6a017402f82c91dc126b635a80629353036408f498d839a25e637487ab0e2d203e08a80630fdb1b8c3dac7c10d69080e3e186da835319c40d489b104061a444c64203863e1ac461d86710352201477d807b0f6a080c35887ed1875080e0d48ed9137a19dc33886410c6a2f84101831d0592076c4d6833f03ce26bc2c78c7e840719c40d482590626309c4bc82ad18a906a677d86b1187601ec0d48811101e0c7c3da8202901f1ac461d81a90632264c1278c49065a3152372c6410c6a0b22101c6b1187606a44c4866f1396080c408880f1df63b644de807b134e09e418e80bf054e10544d486e5184d26a631781db03ce271463f85911d4d269e33b833e8d6319bc16cc0831df906a616c831f03523bec03d87ed016202d435847ed80f60c7c02e831d054e0aec613818f039a1c4438a86a10d521ca436787ed04ca31223f6cefb04f21fb405f841501551fb633b867500fe02045db816317fa05343f64983831e1b9678081cc8d571aa4341c6cf01550b961fd83ea85b306a418b8319054e0aec1278255184e312461d818f039a1c4435087290d221a3413341a99df619c45f082e518fa06a418c80bd04aa147c61d84990d06083e06780d51da906a677d831f035202c405a80bd049e09546248c3b00f61aaa0d4c31f05ca31f45f08efb1db226f4338866f0c8218d418e82a718aa0b240ea820f1876260c5fe80d5022a06a41a0834718e6021475b41a98dca1a9435186e30d421b0406a807b035200cc00a818d1822014c0278bc9176e053c04641a9863e1b8c37286a10d4a1cfc35189a703920b640d48c11034a00524d3c31f05220b5a0d4c1c905b206a460842d98d160b624c1cc550cee19c4320862f0102051c00c80cf01b62f2414f81c9022a304437182970d421cfc16b42e597c23bec76c86770ce21904317850305ca01f42688bfd0102051c77f80190056033c06d8c3b17921a0c18f8983063a0a9c08d8c55053e1b8c0e486a118221c1c0c68297008606aa4c1c0811df61ed605886b1817a093c3558c488d070c5c18c82a704b2046c61386eb031e073422fc6ad0e310b9627e850309f23b644de86750ce219bc31f863518e6021477f84ad1876269c4c189a90a6a16f43d186b10f6a0b945fe8147005a0fbc215852e85cb133c172868308bd3c0638c80ab0d5a1b4a779c6711de53bfe3378efd84aa084a77dc67102d205ac5fe8be11df302047794ef7831e073277ac4a50a3d3bce07081469de30994777c0ab0e523bb63e086ca9dd70994774c7290d421b2c773c41901551aae33882650e521cbc35086ab0d961c04055842518fa146c290818302923b8c0a18bfc9dcb07b419f4ee38292052c0a68bc9176e013404f4ee181720c7276fc0b106393b6676c8edd8c6a18bc2d7866c9db7124c0864ed98f0a273276bc33f06311e1634587849dab3b445fe49cd93a21a344e648a7914e1a344524ed383822bc2768c671137f02040a347858d26273a3c1c651050e0a7a3a7c7b50c591ce63c2878b0e9d1ace3e38782890f1ce43598781090d26f64df868d13793b3e3248e91805600b42a446318c7a18c47484ecd85e61a02765c25504193b2612982109d8f13cc2f0836d081111ae2ee84e907b61022230c461016611aa762c46d09092bd600c802d06ed08be0c9822f04192bce14d80dd020d2bc632882ef05392bbe06c810695db2bb4577858f0b362bd2577caf90b222bca576caf115de16545764ec384d23b063888ebf8f821ca23a8c7c10ea13af617886809d771d9475cc7ab0dd1065e05b80bb006106560ca81970c913ade21883ee9d6b0ee40394eb3886a02fa758c4ef081d3abe02d8ead876601ca755c0d902113aa627784129d4f18d433689d09d4b10b42344ea38cde2a12750c38f08963a7e3af87c10ee93a7612886109d372e542688b989d2b02141a48e949d3310b428d4e9780b603241d780729d2b0fdc21583e69d27071c0dc80309d230bcc27b86809d1f0664106478f8f8a1e3a22fc5350c59115e22b845f017d3a3623b847900613a2e0cc825303b9) (ReplayFast.packedGroup 6 0x3cc431a863d0b1606a437286711f2e3e647cd8b750c3e3e3c610818f1ee2109c38986a51e3a1c7c09882071eef17b459e4b7580fe19c4337896716da2cec53e8b75013a17dc1f580bd1eed3e6e03d867118d6109c60f861f031e3c7459d813114f93e5e0948f6f00f63cc431a863d0b1606a437282e5084e3e6460f818f1ee21c4c352871f040e08147cb86710bda2cf40988f1c9f3319bc2dc861d16d93e5e60f8ec31ee1273e79886350c7a162c4e781a89edf04a479886350c7a162c7ad81a90dca09dc2138f6f00f62ea45d28f711f2b05a47804f6f843a273e33789c1138a17b44e741299e6218d431e858b1eb606a433881290462304c5c684271ede2eac01a8f7d07460e7c61a8c2f1d2a30cc5d58be91e6619dc33a86710cde058c0a68f9312ca0f144ad4f9382d205347c8c0ab011e3e2e36587c10d813dbe7b781291e6208c45c6807f1f160e8c1cf8c35185e0314200805101453dbe0948f3104622e347b78f5b0cee19d43398277048206f403f8f8b009e0e8c1cf8c35185e0314200837f0142124c0b042318cde020c12a8213046209da094cf6f00ba19bc094808304aa084c10b827700363d76060807282533dbc79886350c7a162c7ad81a90dca3ccc6098be9084e3d740648f7f0252259a354c07f008a027a094c66f0c3230e40f78c010316073c38a86a90d9e3e3c09489650bda25a2094c12901553e3e3378a7f0bda29ea4b3c671167629f409689669eff01740398f758cee19d4022804702c93d760d484271eb63ccc7b78f310c6a18f42c5805d0dca19c461a861f167629f45698f77073602c47ae8c2e9edf3cc431a863d0b1606a437283991ede09dc3588f751756304c2138f7d171a0ee461a861f124d3df601a8f3700ce073c35a80130d421d7c1c84f759eb63dbc13b83991e6218d431e858b03521b943378f7d1eea08744e089c50bda270a7bacba917023dc42138f369edf0e6479886350c7a162c7ad86e503523dfc1188f331f163dd47b782e588560b927b7c4270d5b3e3c7b887191e6e1ab45ca87671edd3e3e338866f17ca307c2dc834714f62ce41c881310d5f1da405586af0da93cde38887190d421ab435a87671e6d3e2e798823100fe18d431e858b1eb606a43728c13171a109c7c480c51f1602f41728c33068e0e443af87670d421ab435a871900ce3e3600281ce9f173d6c5f48f3300ba0c7405f82a7085a074461b871502ea1aaa118c07f0cde0954109823103e53e263388f3317d230d45c684270c3e2cec53e81311f0f02ac36586cf0d421aa435a87631e6f3cdc0334f7f87323cc431a863d0b163d6c0d486e50ce219bc7be83b91efe21f45b68b3b14fa2dd42fb83b31eee09545f48c2f02620d0c7c2c0ab07221b3c7c1c7bd0ec53dde7ad8319063a0c7c153826d0e521a843658711015607447bb4f818462084a7bfc61f0c320ef463b4f7d87320ee47ba4f798e321e243b34f7580f618d431e858b1eea3de47b887110e2a1a8435487290d9e3dec30f8bf718ea109c0ba80aa9ef719bc5b68a7d040209a27bcc07b0cde30845f28c23083a187c0ba8b6d14fa02ac10086d30e6209a27bac07b0ce219bc7ba841d0c3e2db459d8a7d040209a439486a10d961c440558f711eef04c45f24f758ce230847b884270e321ab43b38391072a0d1c24c8c6b0862147a7b9c189042d3dc60c781ce9edf0d1c1c84f6d8a3e12647b5c5731ed30d1c1cb42e580fe19c433782e49ecb3cc47b24f67840229f27b2c6770c8218d4164833f062d3bce1a3849f072d1b96372807f1e6230540d48f651ece30a40c78f5f084e1c5435486cf1de602aa7b3c2551e213d96337807900f62fac6148ed104aa3d8e01582169ec319bc0e68ef7031230a412a82168dcb06a42138f31182a09dc5d686b100ee30a43728f6101560c7405a8ef382d205ac5f58ef317a53d860c786cf0d521c547afc573039d3d7602580728dcb3cc40d48c1504ee1ac4614818f054e073438a86a90d9e2eb403b842701561b947ad816917d53d6e0408ef2939f19bc4e189c70be6273a7acc0d51e813d5e05586cb0d9e1a8435486b50dce3d560318f5380060452135c26b01553cf679e841d172d3d462dc8c4e9e9f023413286c314631f0c3954a0b810a10ac05f497d8cde282c4be820114613d367a280aa9e833d040554f4b8f7a1b9a551c66f155e2a9c2f98aa29e930cb47784f47865a314a7a2c6e71e871ef43674f418da23cfe75c81149e7b2e5c055861f04d71b4c13587318d5a1cc279dcf3917f205e45e54f3982e205d45ef4f37800e0e4279ac5b917b53cce03c807b17d13cc612c8f109e5f0a5c16b81150e7e3cb63e086e29e4b00e4789c0631e1b02ac776ceed0d693bee3d586f4841f19bc77d41a98cee19cc33781a91e1a01fc789809904b2083c1208efb8332085a107c1a91e4a026477d8f1318220a9c15d8be1041e045437186a10d6a07945ce8f2b8072018a04ccefb01313ca6153831f1e2d3c9e7608264813306a404c8f2318913c9613983169e47093c790c273063102667898c11184e062c786807f0352086433b86730cde09841208255042e00ac7688bfd00f23c7412a866f1e1a01fc10b802101323c7e20a80be9e3b02ac77886cf063e1aa418b8715054e07323dac7b50e213c660b881149e273c4c12c8f19184d3c6e19682649e33)) (q (ReplayFast.packedGroup 6 0x7ac5c389a700c609fc01b82988e7b3fc478842eb9fe2190431a866f063a0b240ed81df0567182c0944285855e0a145f782190db60bac61642af850a0a0c3a587bf0e7a0a9c14087711eb63a9c5eb8ed718960abc44682b29daf0a9c7538f5b17ae27ee1568c4a93b331642118c608db702043378ed685673d6c1538ea717ae020410c862f0c6a19bc60c82b313b2301c0f0819103c6077c5c982150cda30fc7fc8c2d043a018c5d786b71fee1f0c5e186db01a23fec16782d11551276676886410cee18bc0d1829d054e3a9c04082190c6a19bc01580db042a2f0c61682970436276461f82d303ce22be33689fa911b0a9c753897c8ee30a9c1428ea717dd0a1610c866f115e0a141538305111e22343b88be9042a00ac0cc8be50562047c5e547718cde223c10c8f5b0ee23b5e10a89d580563b423b8cbd1060f0aac6154285915e0bec32086350cde0a147ad82c711810a1610c866f17d20c1c041818904290a0e14282fb115e0bb4141828104fe0c1c7ad80810cee18bc33886410c6a19bc16389d5053e036c0a34307843219c43378be901060854109801b005e064c0cc80b1017a092c12b83ef17c62f945f58bfd17ea08840e6807d08462e9438c80a30f120fc43698771079a0d145f8840117ee187c055830716f522be17d88af1dae3fd417f89f50c8218d43378ffd03be0b144604ffd93ea19dc31786410c6a19bc19b8a15058a076c0f18aa10cda2fec5548595154d27de2c88aa893eb19dc31786410c7a18d4339866f17c6086c5f5829d1ffa0b140ed81e70cda2fec2ae8fff13ea27dc2c889fa9fff19dc33781a706722a727fec6770cde0ce450a4ff585f619bc5198ff517c6086c5f586770c5e190431e86350ce619bc162829d03ce27f42ae81a716c93fd617d86770c8218d433782c517da077c5f5833706422aaa76bc8af0cde0c1417e8aab1dae3fce17d8677066e2fb40ef82a917c93b5e31786410c7a19cc3378be315e227f40d38b650aba16bc5f682d116f922be17d866f115e0c1417e8aab12fb19dc19c48af85f60bae7ad82eb0432190431a82c70d1a25f2175c6410c6a19bc1638a32850b19dc31786410cde0ba41758285050209fc45789fd053e0a747e68bef1fe23b5c7f98b869daf3fc433b81eb1dad22be7fa8ffd1fde2e1c7f886770c5e19043378319067e07ac14e88ae9ffb2fbc5c98ffd175e3d6c5eb816b1fee2f0c08a86e30dd21f043d586d90e2e3fec77b8043183207846034ffd843e087460381eb187d3fd67fa8bef1ff2018c35a86b70f821f0c38886db1dee30647fd8baf043e087460381df187d3fee04086711fee2f0c079814902853fde04086711fed3fe60408671006a00dc5d78bc31fef036c0aa81449feb3fc47f78ff38632269e18f8bed134e0b5c3a387450f121eac35e871700c63bdc01c8be503be2f8a7f7cff11fde0c627f8c25d049e04a27f7cf5b1f9a19dc31786410c6a19bc4d38271063a0a7c16481db13f2182c4fb8fed8bde06a27e9cf5b0c8218d433782610252097418e8fd305913fae337825d1fd310bc3074fe797d216e45fa4e9b9d362e1a7f2c66f1fc710d43074fe181aa3ea27efc66f0c1d3f7621780be9fb70a5c0d54fd9982607440e6856b031630e40f78c009faf15943054fd5886a146a7e9c1db0c153f461a380149f9f03043544fcd81b63b425ddcbbb1742052c5d24bbb82a205345dd4fcb8cde182a7e4c16b17b53f1e0b5816917953f0e0b4816b17d23d6c5e84f3f9e7e3f0a7e2c11501aa03445dd4fc38da21c5c05585f903a53f061038fbf81563b8438f4fb18f821c72372cfb10dca2eaa7dec08304aa19bc10982170432062478e4fbb863e09b27dcc18f0ae6074a7dbc57303a13ed63de87149f6704545e84fb1844208746004faf8dfe3eb63de86b89f5716e460f4fa981563d1408d4f9f8ce2126424f851f18453e663e38748964b127c5924f658cde2a8455185ef15553d0e38f8a3104d11b9610d8ba6825304a47b24277806e018a118c6410c6a0b2418e41299e6219bc094808304aa084c10b8231036207d41de8f4284cf15cc60f412982523d6c0d486e51e623ccc7cc8267065e3e7c60f842704ee17ac2f98fa29f4f1f0c3614fa38ce22d14544820102621a86777826884ef3cc437281a90ace309413b81a91e6219bc33884270dca3e9c13487290d423e8c59f4fa78cde19c410d821d17fe2ea40f782e51716308459f8a81074607fc7ce8fa58d421ad403542778cde187c2f78c2105ca09dc5d4821d13953e6e1538ef684cf3d6c0948f310352099c197c57317c9099e0d48f990dca3cc47cf8f5b1e6618742dc86710cde2cfc30e85b908460cbc7d186a10e52099c3488f9a9f471b2c38e82091f4304c4055432f8c3a16e4211866f182e0cbc13687290d423e740ff8a809f3f06a42b981289f3b1b2c38e80ab0262082a7cdc66f16f53e6609481a91e623e5e2b98c129ef717bc2f58b409edf03147aec04f013d3d0e13b805d008a3d725bac07b031e3dc45b6c2070e26273e3e1871e8d4b3d0c38a412983521b94798863d0c6a162c09486a5139e19dc3378f8f04c6080419f8aa0939f19bc7b38b6c8d4b3dbc094807b1e6218d431e858b1eb606a437289cf17ca063c7b887110e261a8435287290e3e081c2dc8bf505ca2fdc30f8f7a939f04a44e78f6f00f6) (ReplayFast.packedGroup 6 0x1ba43e087ab0df61b4438b81810156074c29086710102051c00f84150bea02fc28d8251084a31f277fc24f06393bb606a817100f60b8c1588135142a3d2c3794ee1802a02ac77086a29daf1e243924ea18cde300c61480831d413afe06c8ea297f72fec5fe4aa183262a82751c05d094a04825fdc2e318752d8e0b9807916c52db61258c128ed31d6c3b4422d80fe19bc116821296cb09443074b63861204d43ac87890ded2d6e7c580aa96371b340554aab81a603445f28f5b179d2aa661482e3187d2a9e0418986954319bc041822904292a767d7817e95071a2c5b44a79811a0194519cfad0d89285606a811488e311c427d84d493ef01ec10242d385a602aa4faced101b6059a4ebc24b042d261e3378986939305ac0bf811513833d2c37f49bb8f561c8a4d3c7250f121b224c8c07f018608cc7ae49878332094c10b497b97be1a245f048c1874622be05588239dda01923bec019008a059c0a2473d9dfe060a169c7ab0da10ace36980aa84472fbc7ad8bd6841f1f143be414384460abc159820f1eb60b4c5eb816b187e1cf433b86750ce219bc0a38143005600b406d8167118230b4457897b18c2208c20a842307de3162411c07b104525ee5eb86750c6a19bc31f8fdf085e10d462d8c5d0a5e12b4292849f163522be616873d0ce219bc05e83ef18b222bc12d8c19044e2dd2457cc3f185a01ec4578c6091833d6c5eb816b0ce219bc36d8217013a02f412b83eb18c2316403e88af8846208e7a48c4a85a73d6c33b82d31046190431a82c685a7190431a82c7063e19bc169420f856619bc5f7820f115e0c7c169c2d3134e3a8a457c2b317de083c157867710470cdc411488d8e3a3afc13248238cde208a107c20f0566190431a81d7058920a60c782eb96da3bda107c2b3055e088c10782eb17c9083e5f7873d0cee19bc107882903b622344c389cb05fe0cdc4c8488d97d62fbc33b862f0c6a19cc337824103c606f45f683370cda2fec1908a9d13ee2a82414cbeb17de19dc3378bed066e0c84411c2d3147d0bae15782b30cee072c19b82ea8e7b19dc339866f010601fc12288088bf319bc77b81cd1ee62fa2175c2b317ca0abc5f58bef044619bc0b68327147e20a455582651de20c1439684150f7a1c540e88fdf0bf22ff2159c73d055f088c32086350cde0abc7f882b305d63d6c7538319059209cc0ed89c70c163fb44e042eb84460abc7f8831d04460acc1578ff10c5e18d433782eb04e61ac44e38be91046079c0ed866d17f627042ca89c8904719bc5f28b750aca17bc305809885d7088c1578ff106310ace1578ff10cde3c844e542af855e18bc320863d0c6a19cc33782b317de0bac13982d310460bfc5bd82c503be079c0ed8bfb0aba2dc42c78b6490470abc1598bef05d609cc169826f0c8218d441181db0589208e337860b1eca2ff2175c2b317de0abc31786410c7a18d4339866f13960c144bd89c7058a077c0f381db17f615744e0858f13750b4e33782d305fa0c1455542d38cde28cc17f8a1485673d6c33782b304e6228a159c6410c6a0b1c157862f0c7a19cc33782b3142a2a9c555830517ae312c1568c1903be079c336855d18be2aa42cd8a9c8567190431a82c7055e19bc15982ff05fa28ca159c6410c6a0b1c5eb82b30cde2302159cc4b0cee18bc32086350cde0ab416782d31832077c0f3829d115d0abe33b862f0c8218d43378ea3130e09cc1378a3f06320abc7ad82c714120c045eb8c4b055a0b3c60c89d703be0a72157cbef111a2fb2111c6410c6a19bc1118ea305663fc41578f5b1d4e0b240ed8a8114f6182c7f642af85663fc410c86b1055e19bc111882317d20bac5f2818f04160c7439082a70e931ef438a8ef685d719dc31786410c7a19cc33781df03ce2f8c14e855d0e92275a159c2af04460acc17549a786022822175cbef0cde209410c86770c5e19045f6888d147e09c41098be9134e3fcc1548be3053a2f941758fff13ad269e3378219104a2fbc5f6888d147e09c41098be90c8218d450489f503be0b12446cea30cee18bc32086350cde0c0450482c503be079c14e866d13ae0b5454142b39d4619dc31786410c6a19bc7ad82c7141225f451f830117ae312c16782d3055a275c5418c19053a078c33642af84461cf415982ae8e93069c53c42b39eb63a8c33b86410c6a19bc19b82c7147e28241808c3f065a312a157c2230e7a19dc3378bef17d62fb419b8321147d0a1610587210f7a1c54141cf71044f159430442238cee18bc32086350cde0a0c3a487c70e4e0a147f889af055e3d6c7538fcd05920a7c0ed82b3010219c40a181491d4e076c7f883191fa63f347ad86770cea18bc31e86730cde077c0f3827902ce157430580870352089c7f78223034e2d6c2f78b6284472f34111816b0ee301ec78242278cde27f45b281a7044d1d2e258810c855f19bc157892c8e6b1a4c5bd42eb8c5e18f433981a3043615740f38bea855f086414286b117d22fb479989af1fe20abc175821b043e2fac5d2807f01861cd47e3874b0f121c6477b8be503ca2e1c78f8f248e972f2c7e380c300fe1bac3818fc5009a027c0a4868f03011cd63588be9063a0c6415d831f17ca3bdc38887c10e7e1a2c16d42eb84320a143588be91fe20abc14187490f8e1cd45f182eb063a0c6415d8be51dee1c643c486bd0e7a))) (q (q (ReplayFast.packedGroup 6 0x41fe3948fee825f19bc097860ea0f7105c1a38f9187460e42097c50518da31d420b866f016e0d1c1d1907b18ba0c74153812f186e3e4479c82bb184641f677b8fd71e6d3e461d1850518da0d1c20b866f1f2231b420b80790d5d04be18e82a7063201e43378987042e308c0c48193181a00e403386b50f821a7c00a812f1fa141ee1d18347082e01e4337817301561b3c3de87631f233f5c1c84f118cde085c0c988231819141603c86710cde05d42688f91016a02f412d825d04ae3c442828c2d18b20fac1fb83ef068241ea282cf1108723e4412b825b017a02d426881751dc601e4338866f0a0a0fac1fb83ef068241d4337907b8c12159483cc4250d5641de3b1871507220e7c7b88c1aa0eb05d403c9049185e00d421290768a0b095c12d8251017a30cc6218505183d41c6212856b203d14160c7866f0c1215940e78f010e2a14143de8a890e421d54102826306193c467c8825b017a02d4268817500f219c43378f1120e20fac1f783f106820d241139074a0ef0e7c457507582ea01e48298c65084a41ce1cf8f86a0e319bc6358c1f0836063c833c2271e01417606a901c9f2319bc7f48f90a02b19bc0418217004241727c8d0651e22419c26881751dc601e4337904318d6035420d80ab0d961b343e087c30d6a1dd4378871f026a183c63580b701660e8c80a8f910409419e3378fe920cd41be5d8824520db08744c0505d8cee19cc33780830426085c05f819320b9419e7718f1120ca19bc833860ea0d7106c1d1845109f60e52833c07909a231ac0ba841b01561b3c3de87630d9a1f0c38f86f10d961f043ba86b500ba02dc05983a3202a08147c88135019e004482fc38f1f2712640904f91829219d433982191f22027c052805108113e46635841b0cea19cc2078bb10116297c27e844a9e2305d47c94ee3826204b40998f111dc6417c12e8f9118b9417e5ef8f9120be317282ac4150c1d3b8e096813100f24154771843920ce094412e8257202e30b42128c3f006a08745ad808ca0d310bc7ef5063804602fa771d05500f219d433886730cde418c042843307d60fbc1f883410692104c043906704ba3b8c80b5067a0c641962198fdea0c741542688f11026604b48218c5904ba417e18e8319054e0c7c4e44f11826604c43378f111f22317412e831d0576308c7f4825d063a0a9c18c866f1fa241846364fd198ea01e420b8fd1130630da7e8cc75082e01e4337808304263ef41398c469f2301e433782e3186e020c12b905b042e31b40c48193181a00e47c88fe918e93e4620b80ab0d9a1f0c3518fd09e234154268812d026201e4338866f084a3c4421c842f1fd6405c7c88c589e2304c42689055084a3c4403c86750ce219cc337905f010a10cc1f583ef07e20d041a48413010e418c12e9053202d418e337807902621344212905f20c310cc307505f98b2097418e82a70576260c60f4f118cde3c442179059185a3c7612e860e9e23017433a86710ce619bc78e808508660fac82d83ef185a0d2412e8413017e030c7884f1d80f219bc6198c59010609544c382130632085c60f821903123c741398c42a0bb0314124505b810619bc12b8217005e19c421983eea0ab0b8c0988f929f2302141f5803507e23e427c9c42509a201e4338866f20aa10e421790591866412404283eb006a0fc47c95059885e415e33782570c1d415621284d100f219d433886730cde4144042843307d60fbc1f8802f06820d24209808720a6412412b8216a0a701e4771c3a31dc541463378c3318d6020c12b82170746064c6048823815600e4411504f98fa127c5f0504d8c7e18d42568671185a2f4461b8c3b093e1a2458b504b976e0b9463c501798ba316c5d784d1202d412661b8bab186a13441728c32a08f0b8c09e50458daa02aa811c2e30cde408a821cbdf09a22f6a820c7bd0d4d40fe18f827a94e317b4538503d87de409c1a48c5692f73ccc338903d14e604f406a897aa07b2fec1718bd1186e1a2424f850ca0771ad4033503987e20faa81bc14b177d40d61f8844a981f0e940ef81e71e56303a819c03300cd40c624f8bdaa05f050c7f38bfca05b2ec45db84d1205716e41e7495f8ce21a24268895ea05302ac813c6cb0f821ad4812c03b073e019a4a2c14d1289408e2dc8685150940861718011002604f41e4820a94d3127c3448a68a03f0e947c3501d893e3ea280dc427083e31ca80cc6cb0155405e1728c58a02b00140334981864e0b8c4c0501381561a8436587c10e523fbc616821b180d40467998be9201f063c780500d85c629aa805c671185a30cc34484d11679402603c8c1b175200ec0a6808ea00f15cc7b84f019e02073a802c7890e32073a3e2c41701551ece3e287b30c5928ae3388a2b05fa0c0453950038ce2284454a83051475400617183089fff3eb43964f0d9e1a01aa7fec52b18b53fee24c85210a313fd661d8aa11821215633a86350c7e01ec03b807d175630cc172849f095a14bc61a852510a93fce34e8180860f0c1c6164fef864e09b27f6cc590556313a7e9c52508a13f167aa87890e3207340078005101d3d5635e86eb1ea93e2e35281d0945719c451582ff14093d963d587569dfb14940558efd03093c9621080aa9e4330fc1588bd28beb05ac76c86770ce202040a380db0cea059c06180cf0292063c03d81150dc6) (ReplayFast.packedGroup 6 0x9144c490730cde3b8a839c6010722098c1cf8c4098af017c0fe866f0ce2021421286770ce602ac36586cf0da21f043de87ab0eea1d8c3ab8c57204e1a24186905320d60b9474a842b048a0fac05f8a891312116c1318c41073e294a835cc4506423142829c66f150a19c40428425151217ac1d190359f220e541a084fb206a0fb2813c42501561b443d587570d9e1ef43b186cb0f821dd43608c49204e1414186832118a9409e04286710cde412c63c9009843a10ac7d1d0392129315e62b86892111315e4b3842501561b443d587570d9e1ef43b186cb0f821dd435a805f18f214141d18311054e29fc2b281dd0322304401c806694ff0e8c7c34571825e0ca42678a7f0ae21aac04286710cde02f41f78349068210940ba807901561b2c3e086b520f215cc8128c1a8ae30214338866f017a0fbc1a48341084a05d403c82e3015618d431e858b02ea19bc81386d10f561d5c36787bd0ec610946138c690ae20e7c281838e94ff133c0978c570d5619bc3388329010a10940ba807901561b2c36787c10f7a1b043ba871514fe41cc7d1905305ca3a5421583eb07de0fc41a090770ae640227d1c42500f205d435580ab0d9e1ef43b186cb0f821dd47d185730c3641aa7d1c6ab00f219bc60a861f1f462dea839c7150ec60214338866f09fa14148298e9508560fac1f78023068202fc83b845d0be617bc5a84a7f825e109403c8175099e315c35580ab0d9e1ef438a87630d961f043ba86350cde0ca431e858b12ce414c282907314fe2a142f583a31fa541ce03c817501561b2c3e086fb025a41cc843cc1920eb0c6418f817ea0e71b4c3c487ad0ae6424a831c2a70639259e04286710cde259a829cc2118b6063c2b9831d054e074a62bc12f0c6a19bc194863d0b16133c0ba807905c6315c813c68921313b8e84b8a8498c30d24061841298af309c0c7866f0ce2021421280ab0d961b3436786d10f821f0c3de87ab0d6a1dd438f87630eae081462b8c490ada08741a48bb707fa0fb262bc66f0ce2021421285710a0a31e44b3c42b0196418c1f74505874614122b8c31105523152282c0850ce219bc28184fd071e112c1a083f107d9133e212817500f2133c2828aa7185a096418e82a7057641745e84505825e133c3558329010a10940ba80790ce219bc2828571017a09541f78c19069215cc8398c568ae3141409784cf0d560ca4338866f010a085c01783ed07e20fbc2158213043218d431e858b084a05d403c80ab0d961f043608775212a42441fe809d0ae213f44b48967089e15cc61049698cde17b42f78f8f025a2592355c1a918c11416267812f084a05d403c8c3b182630b44b486ab0a0925a619480850ce219bc05e83eb07de0fc41a0834920a641d2282c715063a0a9c7db44cf86520214212817500f219c433784cf017a0fbc1a48505154e40a4617450586520214338866f099e02f41f7802f0a0a092c10a8219025e18d43378671065218f42c5808507de0d241f5842502ea01e405586cb0f821ad42b686890ae20b9484c807901561b2c3e086c10cde021433883eb07e204b40498ba9175a15cc84545718cea19cc3378413013a426c33789688adb40946344505825e421c61d44cf865204bc212817500f219c42828aa70156133c74a9027185d133e26784d105c32a9c61a8c3b0d120b848448ee318510b865538c35084a01e40ba80ab0da61e243d68c3b0d1219bc17090930ada15c42b3862d18721edc3d887a503ce30a430f85c116f5424e30d86008a0b04bc31a866f0ce20ca431e858b010a10940ba807901561b2c3e086c10a0a1a248438213042e00bc1f783ed0856424c84dc12d21332a1453f90978bd62a2284ac0350121424e1f8821901561b2c3e086c10c6a18f42c5866f0126424404e896992e225b42f58968a1232ecc5d483a3211b15cc7c350878d1204bc212807902ea02ac36987890f5a1b2c3e086c10c6a19bc33883290c7a162c0428c130ae629fc300812d0c3630d4824842b006a40e40474505810a01e4338866f1876084c10b8219005e064c1f68c1107e20fec01c8091176d0ca62688505210e13448468c330a0a04bc639842502ea01e417186892122093462180ab0da21eac3ab83290619424609784d118e61a248468c3305c64212847c49902494236097842500f205d428284d10496310c05a898718e6095462c868904ce422e05586d30f121eb430e86008a0b10940ba80790a0a02aa841c1e70b01141609784d10a0a30cc0ba86cf0f7a1b9c38a908b18b20c741538ef72106307a845c6d10f561d5c639817505c61a24186908b064e310a845d08518e642263378a850c7a18d454481e70bd6160453f5085a10a31ca282c12f09a231cc212817500f21412843cff118b1421631e86350b16099c53f5083857628548214ee38c3e2a22282c66f0106261c10b8c1f0312099c780428583ce31c2097c0790ce219bc7718505025e0214219905b07de30dc1a48c6700760e7c1428c7505ca2ed4832825104b6311c611821d031e08140338fad0e410a1603c84191fbe097462e8173115d04be2828ee300f219bc636812f085e420c12d825d04ae308c62e8c37031e05cc84283c705094216217866f20cd420e834812ea103107c80f412f8a0a31b403c866f18ea105c09780bd04b6097412b8c2318ba30dc0c7817320cd)) (q (ReplayFast.packedGroup 6 0x1e40b980ab0d9e1ef43b186cd0f861c7c378812f0ce2408481980bd04b6147c28d8499071e0e8c8324b6596ca28cc03c817301561b3c3de8715025e19bc83c8c73183e10d41415079946601e40b980ab0d9e1ef43b186cd0f861c7c37886cb0f821dd417181fd05f604bc338866f204241e47fd90770a3e097c24c8227072d2d96097866f16ca09348198fe318e540ce519807902e602ac36787bd0ec61b343e1871f0de21b2c3e087750d6a0b8c09786710cde408483b83a318360e3c1f883c507ea126481988250412147c10c80b3086a028c5db4b65825e19bc8478c73086a2d92847ca3300f205cc05586cf0f7a1d8c36687c30e3e1bc436587c10eea0b8c0978671204241e47fd90770a36094483250798ce20e8c60d838f078a1264105851f031e10d461350778ce219bc7fd851f0a3612641cb85650c2641962958c789ff710b421a8c78983719c41d1838f1ff6112a519c173025e01e4338866f20f2021421883eb07de0fc401783491836253482d82150432109c20c8c69209615b401d8a330121253604286710cde10c41f783490a360fac17d81270cee19d4617842708320e7c61d8c3505ca419422c8bab02c6094419d814d18520c9c4a64c1b8ce210c428f8499010a19bc1f78349068241dc4c3905b01561b2c36787c10f7a1ad43b1856d071e0e5c1cf8573183541de3388431010a19bc1f783410d5e41da83cc12f20f2406c84d8173025e01e405586cb0d9e1f043de87750ec6423c55390a198662a9c338834720ee10b48508c351852187c1d184511ff60e3a83bc6710a3e146c24c838f074641da850caa7085a30d483d856703ce30e2847d09b025e4284041807902e602ac36787bd0e2a1d8c33790a5183e099c0e781d10312004c15382b1042e0e5c5ed80b9211d429603c80ab0d9e1ef43b18671068e2e9c76d80bd0a3e146c24c838f0746428e2958c209db7020c36687c30d461b2c3e087070d6a01e43378213042e086400d802b0312064c5ff8039002a06ac03380d305220e7c5de8edb18352e9e1a3808301561b3c3de87630ce219bc2b983970932147c05e821706530624780412b810619bc1258aa1045a084c10b8219031201e405586cd0f861a8c36587c10d820ca401c8c67183e2ea41a3812a86531b343e186a30d961f04360807918120ca45d3412b82560232850c07902e602ac36787bd0ec630cc609909f8ce20d1c2b9839720f6126461a909d885a147a84dc12f20f231cc80d8c3b02e601e405586cb0d9e1f043de86b50ec63e0284cc4991f513e0633883471f020e8c63c9097885a4256295851a9f03020c338866f071e019c24c80350072147c5db8c11017a3e02849c6cf0f7a1c5461d8083130e309c3378ff50496062c10b81cd004200ac15382b1023e2f82848c25b0c1d41e68449078a1170ac47e25089883e1064619905918d541e60b9807901561b3c3de87630ce210d428f84990a3619bc8288347072e0e3c2b283a30c26095c83bc52b18694146619905920a141d621a90538cde2d921e1c0d5061b0ac47d4412f825e0c341e19053104231740b4907398fa109c03c80ab0d9e1ef437390731846096418e82a7057628545ef5073884e01e4835c18f18cf15cc780482180f205cc1718c7d18ce19bc3388427010a02ac36587c10d8220846238f87150231d4172842b0bfe2ed2540c66f0c3e2a242f98a809043319c63e842701561b2c3e086cf0f7a1d8c38a88210d9a1f0c38f8775049a259c63a906b1f22159c0f38c7aa0d70214338866f0682004c1f6820b07e242242f6844c904331f4213863d0c6a308c2c5818f0ae6074c4108395054e0ac424c812517bd414e097830d18fa0f0c213808500f230dc4c38c230ae63e5462e81731f0e319e338839f0746319c74a8c74a06b17bc5405027984631f480bc63d0c6a19bc804c58b0ae629ea116c24b04590f0e097830d18fa31b42118079024e0f0c62e90091846096418e82a705763cec7ac9042a01304bc1868f95186e04a47d1c079049e0c74153816913053e5603c866f0106261c12a8c23042e0c740c482a71f2a073262bc16901550f0e097830d18fa0f0c5539023186d133e105800f02690f0e097830d18fa108c03c817301561b343e1871f18460f0c61b85b905c6063c10543c3861a04bc63e842300f205cc05583c3188e18742674571860a17bc0e844cf81561b2c3e0907e8787020c36687c30d461b2c3e086c1061a01e4337824b045a084c10b8bb504320624194c035212a02341e1812b82560052186c4cf025e0ca42b8830d0d560214212817500f219c433780ab0d961b3c36987c10f7a1e2436087750ec61eb462b8f31187e141462d9009202d17fe10e8fa28a0b141430f89890bfd315e097842500f205d426783290ae20c3435580ab0d9e1ef437387630d961f043ba824d12ce315c8138c5b063a0a9c15d8a1517b9409e3378505150a262604286710cde0e8c77185eb13113b8e1d180850ce219bc81a4c57849a259c03c817501561b2c3e086fb025a315c83a8c5a98af02ac36587c10eea1b3c3de8763010a19c433783a30c362626228844d09f60fc41c7834107d90c360ba807905c60214338866f18ae02f41f78349068209340fe84250cee19cc05590270d961b3c36886d30d121f043de87ab0f121dd43b187570f5a414c186906b05ca) (q (ReplayFast.packedGroup 6 0x106436a503382e6106403c90330155412e05d86410c6a40de1628124a06710cc05e84190cde1b3436787c30f7a1bc43b18c571fae3e427acc0bb024205cc05e80b700f219bc01580cf01b2085c09e813705c640da62bc17300c201e40088347027a0b8c8284c0f825a1f22361c67121290f96338851f0c8218d4127831d094a0b22142c0ab1e8a045a097c66f1e390186097867100c2146c14286c307ca303c7988ffc981f0f940308285025e01e460786ab084e315a607c3e5025e19c4030851b050a19bc78e8ffc950302ac36586cf0f821ef435a87630dab423c1c743e58d8619c409780610a36148428f8499050a01e420c83a307ca318c3558f31187e187c22887790ef61ef43ad87630daa0e54055813115010f961d184190d8619c409780610a36148428f8499050a01e452686ab181e04c4055813307c9303e31a863d0b16412c7ac4a4d874610647ef825d04ae30b460c818f149a0e3c1a0834720f23162526c66f0ece1e2438c8227039d1b0e338812f00c2146c28f80790d8642b45268b65203605a40558c0f20653f8615d831c981f0d1c24c86cb0d9e1f043de86b50ec6303c1c74a4d8d860934338812f00c2146c856851f09320a1403c8419149a316418e82a7057605a47f08bda949b018409786710a3e126428d85210746106403c866f068e0e3c3af87630f821ef43ba86cf08960f140558131096a293274fc5651d3d1b0e0308285025e01e482986ab084e1b0c62bcfa10ec61ef43678c569f43109c338851f0932146c7d08341068e41e4133909b072941e6338866f206b02141f74fa1884e19c428f84990a360e5c2b990a28d870a1403090530d56109c338812f0a36148428f849900f20e8c36183e518ad3d662138f8f1d3f0e5474f845087cb109c338866f0d961b3c3e087bd0eea1d8c225838f072a0fc41a083e504cd1b0e1d1828500c2414c35584270c6a18f42c58671025e146c290851f093201e41a3838f0ebe1d8c3e087bd0eea1b3c228844b078a3e84095c66f150a17bc52f4061850a04bc21a842d00c2316c09480bd050a04bc216806118b60c74153841500f205a409582bb1eb22f72095c061025e10b41428169086a1aac218841500f230842b9812b1e02063c61a46ad8d1e114230dca5f206a2a12099c6cf0f7a1d8c36587c10eea0e8c338834720f60e3c2b98499182a146430f907880c30a140978431082a02f403c812700c204cc62c831d05760a9c7e38f5917b504ce0998285025e10d435586c30cde16e454290910cde0e8c526863d0c6a16b42c0413380c204bc21880bd050a04b4099861b18b20c7418c82a705760c7c4e48bda8c37105403c8285025e10d4355813101561b3c3de87630d961f043ba83a30ce20d1c1c784990a32148430d845080c30a1409784350d561b0c1d18431082a01e409380610c7a18d42c59087213e099c356509f825e10d431a863d0b160a14355866f0b722a14848d03514f5421e142812f086a1aac3618431082a02f403c8131025a02ac36586cf0f821ef437d87630e2a421c0c7857320f6074c8318c588d870a143619091154e3cc46165091825e10d421686c307460a143558431082a02f405b81270c7a18d4337858b0dd2084c10c8f890262297c825c573150230527c4c079214a310c30f86a08dd301846148c130ae63e22361c12f0862105405980bd016e0a143618aa7186630b41a3831d06320a9c15d831f1f862f4406a89c9022a05240a690370dc61ba45d5804d0f821eac05087750eca0fc460d46c3850a04bc21a86ab086210b420a80790c7a18d42c586c314fa2974825822d1826427c7e186aea09705a48484a5d8cea19cc04383f5081e297253ec26714bf3e3c53e4a5d8cde297452f85f314b51b0e142812f082a02cc05e80bb016e01e4098812d20961b0c848822d1e0a30b2848c285025e10d43558431082a04ac5d5504b850a04bc21a86ab086210540958c328d8700d41a383f5011e1b1436187bd0f861d8c3bb8c1a98cb0ac42dc8a089467017c12680be87f731ac63c85b907f5251661d822d176d0fee31e86350cde40246104285a15604bc142843114660b8c337842708320fec8488023810a19c4337843107de0d241a0802d0046146c2958079184231940c7803b073e019c35a87c10d3e1c4400a8ef701aa0a9c08f8bdc87f70214338866f025e10c41f783490a360fac03c81270cee19d463483fb209631e41cf845902c62512855c671025e0a14218851b0a3e1264042866f07de0d241a083eb07e205cc03c80ab0d961b3c3e087bd0eea1d8c85550ad810a19c433783ef0692008c1f58673049a259c05f80c31d5142ae60d838f073e14ac6324285825e31c414250a9a0a6406a853c327147d31c633884150a36107c20c903298c719bc8484b65849a3f7a1e1c17300f20f0a142ca3300f205cc05586cf0f7a1d8c36687c30e3e1b2c3e0877505c604bc3388b6520460a1428f851b0932148484d838f072a004c1a185670416318c3428c710bd6294c22883ad18d5426e1d190338a5631aa142ca3316ca408c81982e3025e10b463582851886187c3428a88850b0e8c03c817301561b3c3de87630d961f0435a908f1f22159c142508f800e019a83cc52108a140ce5b28a3300f205cc8118c1f2043099c8074b65825e19bc5b2902118e610d484850219466) (ReplayFast.packedGroup 6 0xf92170c2e107ca093418e82bb054e0c6418f8169154e01e433883a31ef640cc850843101561b2c36787c10f7a1bec3b186e7214a126428c8521030940ae1a3902aa14b0e3c008834702362f6a7d2c3e5049a0c7415d82a702d22a9c7d28bd0a14341cc61b503380f23bf27bdc3a305c20f94126831d05760a9c0b484351ef62f7c7d2ca151f4a1b8a7bdc16900f23dec05550298ce229cc53584ff14cd3dee21982e107ca093418e82bb02d21b3c3de86e71ef62f6c06a8f95893e045a7bdc6cf0f7a1d8c1f2824d18d319bc819486b94de29c453942e182d221ac030807901560b8436687c30ede31a462e86ab086231641a390a498d30f94435807901561b343e186f10d961f0435a82e1074601848588a7f954e30dc2188a498d9e1ef43b186cb0f821dd455390a121250b8643583e500f20b843558a7f0ace079c62f42e180f202ac36687c30de210e427c8437074602dc03086710cde0b841718a732052292409c813d0d1231a40a480cf01a60d245e483ed00aa0d9c08442e18da21eac3c383c108720f9403090931ef6126c170486b886a21ac599c17302ea3172435c079015610cc1f2824d0cde1d7e7eb86cf0f7a1d8c36687c30de241ec7c88c5718b10f963af83e5082a414c432c42703510f963af824f135e0184338866f10d60f945998c210196259c82980bf183e06a404188650b72304a599c1690ebe01e485f43e590d61d7c12780610cea19c4337843907ca14bc7ca8c230a4a2cdc599860f166a17b40d44f9582d2093c17d866f1f2a183c355486b82d221aa85fc24f063a0a9c05590bd8d961b3c3e087bd0d6a1c548604f05800a018a435d0bf0ebe093c4358c2112ce3c12435c86b0ebe42f40d450c180c63e8e00281cc9f2b10e4127831d054e19d429790c11f463e5461b50c180f20184338866f0a4a2cdc59985f31f1542fe0b4863510d618f42c5875f0352018485e90bf08623c1660f83470ebe093c43581a9016602dc4d7806100f202ac78286cd029a1f0c5d4876f045a40ac60950bf887219d4338866f0a5e308c2928b37166617cc59850bd8ebe093c18e82a700f241962b98f8a90d71d7c127831d054e01e4217816910d630844bd8f8b9f1602aa435c169085e19d421a852f00c219c44358c230a4a2432435c75f00f221aa60dc525030921ae127831d054e02ac36787bd0ec61c544358f910026074a435c24f12f51d7e43580610ebe414c5b6c6ab183219c431e86350cde2db23afc75f10d6316c60c80610ce218f431a866f085e162c7b986aa90d71d7c43584151836414c33884150a36109c8324c1b983610942138c7c98371054829486b90d61d7c60d817300f2414c05586cf0f7a1d8c7d090b58ce2419428d4c1b80c219c431e86350cde10b421a8ffb18422db62c58f7290d71d7c03086711836414c85a8c231842309c34480cb14e621ac43680bf05c62db285ac17300f2306c82990b5015542ee63a8c37019642ca4afc14d12bd42d603086710c7a18d4337858b216a3dce2b98b39167a17b459d4c1b8ebe306c0b9807901561b443d5878700c219c431e86350b163dcc6118c21184e42e63448f7b167a0e242b38ac3076e30927b9c17300f202ac36787bd0e2a02f405b80610ce219bc85c857314da2cf417183050d1230dc7b981d2a17305cc03c80ab216b01843388c7d212640de171868714e5306e05e80bb02e61d7c03c86410c6a10cc2178c6b18ea0d1c05586cf0f7a1d8c4bd8ef3072e2f7424c903692f719bc7eb475f8832306c60c897b00c219c485a851f0a36414c24c85210d5619c431e86350cde0e8c82585730b161d7c59e8b390f8242de2f6877508a142d60308079086a10c43558c590ae60d1c83d90a50ec31d84851c7c30edd306e20c897b1836428a859c083049602fa851c6710a3e1264829807902e602ac36787bd0ec6412a846c08507d5412e1d1904a983705cc4bd806100f210d421880ab0d961b3436787c10f861ef43ba876f0ec6423460f8c27068e428c60d508d874618d421a863d0b1602ec03c817301561b3c3de87630d9a1f0c37880610ce24234171813d14da033c00880d50ae60e3c7c98be0a11b01e40b980ab211a424a858c2e3215f04f40018066a15702ac36587c10d6a019c0028f00a14b40ac1e58c2d07ea08b45d745238a46142a7bdc6890a1925ee03080790ce218f431a866f08320e8c4bd90530b163dec62e8c190d5605d42b980ab167a2ce436586cf0bda1f043de87750ec6114427f904a9ef725ec20c807902e63dec05550a3a0560fd484fcc13045a2ea2848c68916793dee20c83a320a61b3c3de87630d9a1f0c3b786cb0f821dd435a80610ce219bc8439091010a0fac1f783f1068211347bd8f90a1230e8c20c806100f2423c7c882670ae60f3c61185eb1fa5421e21c86750a5e01843388c7d21264036292900ca0970e3c1ca8341068e41e41338c7292f70e8c20c806100f219c431e86350cde25ec62e8c1902ea412c355858b0ae602ac59e8b390d961b3c2f687c10f7a1dd43b1845109fe0e52825c0bd083201e4337843318b21abc819cfd720f53c465d7822d185925ee1d1841900f205cc81980ab210e1264825807902e602ac36887ab0f0e1b343e186f1017a02dc03081270cde25ec8278f11042e127c0c48c67179d421e36787bd0ec61b2c3e086b50746))))) (q (q (q (ReplayFast.packedGroup 6 0x3dbc5ff4a4d8d9e1ef438a842f103b19bc141479b85c2026403086770ce2190431a8c5b05c60b1419b8a2b1475089e03080790ce219bc3cd842f20b230b40b980ab044e1b341cc839f0f8630bc378876f1d2a315c307905101621ece1e583f108c91e6e1fe80990cde308461a8c5b0106095c10b821302e61ba60c482190f350ff617083fd02520ff404c82e11fd631121fec2e1187e05cc03c83fd01561b3c3de87630d9a1f0c3b78099188a018433887b3154e30a4374909710411ece6248c45103a10b47d043fd85c230fc0b9807901561b343e186f105c230fc0b98099188a018403c905918522aa41fe813d02720e7c06780d3029231045e080550926042204cc41901311e6e03c80ab0d9e1ef438a80611de207341538a2a8d5b19c430f8689168904ce3d9879a81330b8403086710c7a18d433786ad02663cc404c858b167629f460a857310d73ddc59c413385c21ab409983a300c219c45268aa710d62b040b98b330d56147c28d861f167612642908e9e95831ab45268aa700c20b844358133074601e4338866f01561b2c36687c10f861dd43b78ac10d5630b430f902b10ce113481c8c5895831ab45268aa700f202ac36687c30de21b2c3e087750d6a0184170886b02660e8c59f82e315812cfe3388c3b0c3e2d1422886890a42146c61b4a4d85c21ab4099806100f218f431a858b149a02ac0b986ab167630fa526c6350c7a162c1d186710d961b3c3e087bd0d6a1d8c38a904b0932147c40e8b3b209e01745264b3b8c3e29f2526c499184e413c0338005039a0a9c092481d8c6a18f42c58671187e30546248c470ebf1a242b98b3c8d5b04cc3378f1d0266318c33886ad02e62ccc28f849914991ab61d180791e190ff603c82e101561b3c3de87630d9a1f0c37881fd00c219c4554881d027a033c00880d5071e3e4c5e9422780f219bc6098227215504ce17080610ce219bc0998aa707fa3cc443586ad02e62ccc3558c2d0862187c62c85b9167d1ab603082e102662a9c1fe8f3110d60e8c03c867101561b2c36686cf0f821f0c3de86b50eea1bc43b1875f15820b8c355861f0d5a2d12560c06100f242ba435c6710cde2aa44358c488ebf19c43378c2d185230ec30f8b45167e1a242f98c3720f610c461943fd826602f421a83fd16663f8479c43fd886610d409980bd0ebe0c7415382bb074601e405586cf0f7a1d8c37390a507fa3d5c5ef43fd96ca40c21f2cc47093e2f4a099c3a305c2018431e863507ca162c09981730d5629f430f83fd187d29f6338866f168a2cfc2f98b3a87fb305456085731e6d04ce17083e502520b841f283fd03fa01e405586350c7a162c1d18ea117f6308c60c8c2708620b8c0998a7c9d4307f40308bfb183229246134bfb80f202ac36687c30de21b2c3e086b500c2049c85580670ae6000c3558bfb02791ba661f8a4918910ff6339867705c219bc05e80b7024e10e41d183e50dd2084c10b819304920864017807901561b2c36787c10f7a1ad43ba87631d420ff421b8f891f0231ca1fec3a30ce219bc1f683f107fa113430f856c8dd318d431e858b0dd230ea750cc151d4231240c58c6687cb02f41d182e10cde10d41f281751666308c6238319063a0c7c1538f1720fa30da78bc0bd016e19bc10b821318d3062410c8f1687cb0f9405e875f063a0a9c219807901561b3c3de871516ca3bdc60f4b6580f202ac36787bd0ec631a21f2c75f05c201e433780bd016e0e8c18c831f07ca084c10c80ab0d9e1ef438a8ef1158302f418e82a7016e3d8460a475f886602f403c866f0ebe02aa1f2c66f18263f5c85542e187ca0b8453fc419082a093420f842514fe259c8544a7f8ce231d463590ad0a350b860b482e0949319c4171868914e50b861f2824d154e01e43388a49063a0a9c1708fdf03523e9406a8ac12142426428f42e194920f94126831d05760a9c1708aa700c201e453f81a91f4a2b04850842d086230d45b28c6a9f4b29241f2824d063a0aec1708aa700c201e45ee8bd112ce2f6c5b2c0ab2056428c3664ac180f2417253fc079085e3dec82e8bdc94930b841f2824d154e018403c867114fe3f7c05586cd0d9e1f0c3de876f0ec63e9456090471042146c8568a4921360d1c8159076958301e41f2824d05c229fc7ef80ab00be01843388b6505c629cc40f8689017e032c63c4a7f85c201e456080ab14fe316c2168c5c94ff1b343e1876f05c23dec1f28aa700c201e453f8821085a10c47fd902b18d53dee21a842f18e92b0617083e5049a2a9c0308079158202ac36687c30ede3dec7d2cc2d18b61aac4b3902b18b13dee03c80ab00c219c481b8b658da21eac3c380610ce2424c344850b0d322d12560c671085e316c81b8c3485c305a47bd83e505c2018403c86710cde0e8c7d2903316ca06a4839851f0a3602ac29086cb096a1f0456090b7158540ce7bd83e5049a0c6418f90329ef70b841f28aa700c201e433883a3207a3dec05586cd0f861dbc8238c2d0d563174815851b215a3162823c6cf0f7a1d8c36687c30ede1bc41f28aa700c201e433888210a3e146c24c90ad071e292400890469043018403c8c7d186e20848158c6ca07b0b841f28aa700c201e4338866f216202ac36687c30ede421c61686ab20563164042903ca10f1b443d5878709f2018484386890a4542c61708f7b96ca) (ReplayFast.packedGroup 6 0x33c01683a30872105401182e1086e0fb41f88b6510c2413403d80ab0d961f043ba852508952d9601182e10c6a18f42c58c7d186e308c5ef807b0ae6063c4c4c2b11e7e28ba430c3a30046050c4308b3b00f602ac36586cf0f821ef43ba87630896262427d8be1167f0c346134b3b9f2e30ea430c6350c7a162c58b807b10c12c5e61d8c1317a229be34482b1145d148e20a802302862ff45378aa71e663f9c21882e117f202ac34486cb0d9e1b443e087bd0f561dd43b187871312148a537c02317fa0e8c20a81430ce218f431a858b17ca15cc5338fe708622fe4526909094cf008c1168f7d174929360118bfd17ca15cc31a863d0b1610e420a82e1086e2fe4344888510c302ac36586cf0f821ef43ba87631dc50f2601186770cea19c4128894d07922fbc62d80811db2051c00f80db14de008c1118bef1ff21054219843518b231741a38a4c879319bc128860f0792253401186710c6a18fc05b8415086610d4170886117ee3dec6358f5b028e01f45338bdc90c3008c21a82e10866105405b83c904a219c431a863f10c220845fa8c6d00f63d6c0a38bdb14cf12b4067849f162e299c1828fa89553190431a82c703b92186011843505c2105412882268793253412880230cee19d4338886117de316c0408ed9028e007c06d8a6f0046088c5f78ff902861054219843518b20f2462e4a7381023b640a3801f01b629be53780be90c319bc128860f004610d41708433082a02dc430807b129a094433880ab0d9e1ef43738aa917ee3dec7ad814714e62f72554c0230ce2089c5fa8c6d1eb6051c5ed8a73819e3e52538c2b1203921864a6886094df030c0b343c9879229361d1849f145701944c3c38f130b3c1c35a494d885e414a2ffc0230ce219bc5f78c2d010217fa430d05304a2008c05b8433086a2084170807d082a094401180ab0d9e1ef43b1822717ee3dec4bd8f5b1de62f72410c0230ce219bc5fa8c330bff3d8c0a342e182ee05ec5ef8f5b17f1089e3378fd7025f01f4357907a8133306435586710c7a18d4337858b0ae62ce2030c6710c7a18d42b9858b10c22cf434490ba80470b8401181290046089c20a812e8047089c17080610cee19c42ff80230ede0264171833b0f370c9c51d4099844e008c21386aa8047089c011825b0cde4152011c8210f3617fc11384150ce21094011909518b9008e1138425083e0264170806105c625340118c70929b07f433b86710ce631b41728245176a08744c248218bfe089c20a8c630132107c2128c6b004631d23cdc227082a318c3cd85fe8f6728ac801479b844e0264170841f084a310c0118c468bff089c20a85ff084a1e6c21387b2903f0c9c80147b38ce2425463e479b844e02642138c788edf109c62445ff844e0ff461684252112253461b43fd882a415a113c2e1044e04a4337822704ba026418e83fd1fd20a9c03c8c210576318c5ee8f7b01aa05c480e43fd87fa089c12e831d054e026403c866f1dee1c643c486d3015605d47bd860e87fb0ff404c822704ba3fac18e82a706320c7c3378c350106261c358821718d23082113ca4d0f3602640b4807907fa02ac36687c30ede1b2c3e086c100c219c4337822718b61aac8158c59010a0b9421585ff175d089e526879b013205a403c83fd044e2a9c05586cf0f7a1d8c36687c30ede1c7c37880610ce219bc1718a6f14e6207c09e81390022003c0698149040a086410e821b14e22aa43d98a490be620841cb8ac18932147a3d9cbc9176e304402987b2955319c403082e3103e29cc03c80b3085a10ac410902d0d12027c5e48053182129c63388a730cde29bc5388c78949b1e6c0b4807907fa0b841138aa701561b2c3e0872900c230ec61686770ce219bc19b8c2b06422a4c54a85ed04d921ae34c826c8f3702640b4807907fa089c05586cd0f861c7c378866f04b61e6c4358c5b085e184c2b2857b203e317a435c25b0132018403c867105c6207c09e8139001e034c0a482050432087410d9069178e2ecc6058c6300a602cc04f479b84b62a9c3378c35085e184c2b2857b203e30e2374cfab184d15b610c8264844f02640b48079044e02ac36787bd0e2a1b343e1871f0de21b2c3e086b507fa01843cd86e90ada0b8c60c90070d5515b631a863d0b16018403c86710cde29bc539881f027a04e4536800f01a605242f98205179215b410c821d00aa2edc3d9c0c5013d1ba631a82270c7a162c0b483fd00c201e4338866f0dd2306461686ab010615cc59c8f01167a06242f6821504321a82374c0610132089c3cd86350c7a162c0b4807901561b443d587870d9e1ef43b186710dd2309c60987b31f4242e461147b3817a10ac76d8347183d1ba603082e10132089c3cd86350c7a162c0b4807901561b3c3de87150dd2293480a80b10c6a18f42c580610ce219bc3d9857310d629f23d9c06101321e6c03c80ab0d9a1f0c3b786cb0f821ad433890b50ada31f474a907118e631fc1a383ad0f6529363388c3b1f6e15cc536830516791ba60308099044e1e6c31a863d0b1605a403c80ab0d9a1f0c3b783fd0cde02dc05e842d0856293410b86e90425293661d88210ae6402a3cdc6350c7a162c338866f18423dcc63c422782d2089c3cd83fd00c201e433880ab0d9a1f0c378871f149a3064171881f027a04e40078149040a086410e821b1752)) (q (ReplayFast.packedGroup 6 0xe7c82f450580462ff42138beb085610c45fb8bf90a0a1ab2291c43318c50cbe0b68227050619bc33880850c8218d431f832f1eb6051c166802d07de1ba4215843117ba308463c8c75095a0ac4344849f144d0cbe141802317fa2f9419784272022148c83c834917e20e7c8558f371043002c0e7452380462ff4213832f17ca19c431a863d0b1610ac218882117ee293443142838cde008c219905b20f200b41a48ed117e22f945f4803b073e019c35a87c10e220a0a113c2270792008c0a18523154e30bc7ad8859176630bc3388081028e036c80d8861131230cc5e2807b006e02ac36587c10d6a01941d1909b18ae146a4c4c07d01561b2c3e086fb1db20524193817e90c330bc3388081028e033c7ad901b0046050c430807d01561b3c3de86e7119626242dc904f022d26267ca8c36919726245f0486198662f6c636807b093e0a1242ccc43185216e4624452382da089c5e386710102051c067802b0c8218d47ad82cd20362ebc291851f0a3612d429588cb0746426c63c8c2100fa2e9c6204523844e2f1c0408f5b0ce2051c01580cf175e406c42c80ab0d9e1ef43738861044e0f245e38f5b10b219c40408147019e190431a82cd2036148c4eb86db04322c5a42cc63f0c6a12b431e858b00fa31cc5ed8c6d04ce127c42c4b178c6a18f42c58b3f1de21a842b98f8f05fa3e2a4ebcc431e422f4c1f2807d1f51148e5e380811eb619c40a3802b019e2ebc80d8523162e275c03d9020975f19bc05e8bae978f406c0118bfd17ea2f940b6857300fa008c7c58bb985522fb2410c083004619bc05e821703123c040e782e11e6e0e8c62b43eb86761eca113c22718c6089c1f58f5b02da3f7c12b8523183e422c5ed4523868e107c03e86710102051c0678f5b01561b2c36686cf0f821f0c3de86b50d461b9c38a8523104221865e78f9f022d20863388081028e036c0678f5b031e005401b8bb90beb0ac477b45238ce202040a380db04ee2efa1f5c22700462fd463183c900462fac33b86710c8218d45f283eb0a3e146c252852b096a2f2c1668bf706760ac41d1832714190fae0118be51fbe095c5f4818f083e01f433782e120cd089e05e866f016e19c41f581470056085c06d8023086a0b8421782271f9615942bd886118ee30d4635807b2101089e05e866f016e19c41f581470056085c06d80cf1eb6008c21a82e1085e1054410807b01561b2c3e086b50a46089c13b8bc48a4709dc5e34227882a008c21a82e1017a089a1f5c023086a0b842178415017a2fd41138bf68793008c0a186710cde0f241f58bef04461aac04081471ff200b4291807b0b7231641f78415085610c462d8c5d074605e4457452387d617fc1258c2c87d70f2433a86710ce619bc29185f5154e09345398c67185e10e404283eb07de31845194c418ce202040a380cf1eb6008c0a1807d084616e46098bd117f70ac47a049d780460b843388081028e033c7ad8c3b18fa2fec03d84251e991abe36880aa8beb0f2429180230ce219bc357851f093217d404283ef005e00b41a08ed117fa2f941978427072e1d9c3c4871913ae008c7b88be88beb148c33886af0a3e126428d83c90046050c320863516ca3d6c53982cd049614ac25a85f511960e8c84d85b91869232e45d88ef060a232a2facf5b0046050c5f08c3b184e0ac42fa4b65a036008c5fe8be517ea30bc2b9834715420e5c5f188838ece062c80246af8c6a0f2431e858b0a46008c338866f05c2220c04283ef005a0d041a48ed117e22ff45fc832f073e109c3448391110a1aba441c635079218f42c585230046050c320863f20362d944418f5b14e60b34256824b162e01ec59f85b904ce31b45ed868918812cfe3388081028e033c7ad802305c22f848278b3e910718d431e858b00462fdc5fe8be517f230bc06586890ae6020c1258883017d2d961e4901b00460b8429181430ce2190431a8e9f01023d6c0a38a73059a033c1258b1716ca01ec05586cf0f7a1d8c373904b17f6127c79a4e9fa036008c5fe8be517ea15cc0974a738cee19d43388a72985f008c81745238a4630bc05e80bb07922a9c6338f5b0ce202dc0a3802b155218f431a908298e301ec7d44c6993922f42633c02302862fdc5fe89671fcd30be2918c2f18af02f405b8023028619c4337842d1ff610c45fb8c6b028e16e40158217186930be31a83c90c7a162c29180bd004618fc617896718f22fdc6108c750ae63d6c3448bdd095a310624f8b26985f008c17083c9017a02dc338866f185e3d6c0a3802b019e2ebe10b8bae962f18d431e858b186e2cec58b4c2f882a02f405b8023028619bc5fe8be517ea3f9c03e8c0b842e06246334baf882a008c0a1882100f602ac36787bd0dce2fec2dc8c1f175e2f6a5fdcbe1175e309a410c415017a02dc4108c1317a201f415880ab1e8a3eca430c3a3082a02f405b812f10422f1403d8037115d148e31a83c90a463d6c37480bb0ce202dc0a3802b0c7a02f48418aa88dd302f433780b70ce2051c0158217019e3d6c01181430c8218d4166886108621ba45d9c17717c22f6c4c4c5b917a11ba620a80230286262459d807b01561b3c3de86e70dd215cc5f08baf856204524c4c6350c7a162c20a80bd016e04bc6398c1f10422f6c0c7807b131121867ad86410c6a0b3405e866f016e19c40a3802b042e) (ReplayFast.packedGroup 6 0x40bc0b98c59183230b435585b90b1602642b9813114f50b863b88bef20ea0b823b8d0751665089e26890430562308a030c771044e190431a8061059a18f4337858b10aa316460c86ab17ae15cc2dc89fb1459215631a82270c7a162c3b8902f0c82018416682e310aa307c5ed8c7304ce0ac450348558ee2089c81786410c6a018416682e310aa21844318865a046309a431c2b117c2232c80b48618c6a18f42c5866f1412281c2dc8c270ad607c463f4855804619bc5c58b8518ca2e723b8c2270c8218d403082cd185a304c5e882b1187618f431a858b167614363428a2e844f190431a8061059a089c5f78be517960ac431a863f20ea12b45fc849f0d0e289a113c061044e190431a82cd1e6619c431f9075095a143462c8c1918ba2f5c24f84d113f62892286d07520a62534171863f0c6a12b420a86750a5e1dc4821850d01aa307c5388c6c8ee319c4502902918460ac45ef450d882a13448218c2301aa2fea113c6410c6a0b346168c3318262f441588bd10ce218d431f9075095a30dc24f84d1144901860308227205e1dc428646df98fa19d436f45ff84e202fa286c50d0ce217fc62c8b6d09a23bd462e45ff8c6a18f42c582e30bfe307c639857314bd17fe3388ef505c619bc2ff85b9150a1a2481345ff8c6a18f42c58c7d09a207c42ff46df8a5e1b7c63c477180c2089c3b88c5918e60b8c34290848ee318d4113863d1e660184286858b082a02cc337877118321aac1a38573015616e4367809914f61ef4096876312ca0e441cc8f7e8ee30b8c8118415016601743208635184e063c05586cd0f861bc438f820504323adc09a80cf0dd30b1408f46df8ce24032361c52514d517fe33882e3149229b4613856b18fd1436011863d0c6a19bc5c58b93172a2e7417185b9201108c63a48754844f08c48294061986617fc61d842317d23ccc11380ab1876108c33886cf0f7a1d8c030851f09320d1c59d839680c31b443d587871876108c6098c2d186e1a24268850b0a4a0182113cc331876108c0558c3b0846008c5c686cf0f7a1d8c1138c37085a0d1c59d8c3507220e840f88c38844f1b443d587870d9a1f0c3788423185a1a2426882270a1917fe1288023171a148e31e86350cde07c4141c5870c1508c621a8415129a3ccc055823112fa0a0c2918bef17722f92291c41501561b3c3de8715086a008c2918b93183207c47b8856b18bd148e15387b3065e134461185098552314a197cc1f0552313a141c41501561b3c3de8715016e094414185f917c90a0e20a80ab0d9e1ef438a84350c8218d41628ef71832307c61184d10f6508c636887ab0f0e1b343e186f1082a30b46198be9186a30dc26885250a12089e24c8f588047089c141823104b20c6418e831f054e0aec011832f1f8e17fc2188a72865f148c011c231044e3cc419782270462096418e82bb054e0c6418f8aa714e6008c2ff843503510cbe113823104b20c7415d8aa705063cec1f28c2e84630cbc1188523844e04a4113866f04ba4182118c523065e089c11881288d5b1eac36f40238506008c0a18fc30b723f22118c2271eb6097411845ff8ce202040a380cf1db205247ad8283139205bc5ef4523865e089c011866f17ca2fac29180830d62095410b821906320c740c48f288a47008c5fa82270cde30bc5f4825d063a0a9c77b87190c1e182c3c4842f0aca1d9c83d8bf6865f0a0c0548227004619c43208635049e148c18e82c91eb62f940b78bf920ea06a46178b650ae6299c24c83a318ae147a141c22705063cc414185ff065e089c141825912ce0c7415d82a7154e008c7998bcb17ee29fc1d180ab0d961b3c3e087bd0d6a1b9c7a9806485070cbc2918227050604a2291c085044e008c3208635049e0c744b382a705923d6c5f28bf7074601ac35a87c10e2217e2197c227065e096418c86770a460cfc2ffc6710102051c0678ed90292089c12c831d05760a9c18c831f154e017c5398c6901661dc2291c227065e096418e82bb054e2a9c0118bf51e662f2c2828f5687df0b2477f432f844e0cbc7f88f5b0462089a197c32f00462fac5fa8be507de141620a8421082e2fe43618bf687df008c5fa807d044e02ac7de86cf185e2fa43de825d0e2a0f267cd831c865f089c01186410c6a093c18e82a705923d6c5fa8be500fa42f405584151fbe2192113c0230ce219bc1e4822717de30fc11180811eb6051c01680cf065e31641f783ed017a1054219842b08620fc42ff86ab18ba01ec0bc886101550f9621a8c62865f008c113822302d6089c011822317de19c4040814701b62f0c13b86b50f821b8c365807d019e02ac08b84150842126428f8c5c844f0f24113832f00be2a9c291816d0cde19c404286350c7e1ab42828ed9028e00b406780db07de0fb420a842b08620fc425683e50dd22184055807b17a2215461b48618d961b3c3e087bd0eea1b9c4308bdd1f2a31d2430c3a310b3187c22646e998762f2463c807b006e23021f2c1490046050c6238bd307ca2f046148c49188a1a24534803700f60e8c1008a79135602745d64505804619c45e58f3317fa109c05586cb0d9e1b4c3e087bd0f121dd43b187ad0a0a41e41a0834917e20e7c1c78499093e147c5fc46ad80463d6c7998bfd084e02ac36586cf0da61f043de87890eea1d8c3d6850520f200b41a0834917e2))) (q (q (ReplayFast.packedGroup 6 0x82c10d85b918220c9c0f78a410c4a31fa284cc3b186a0c9c1f5c61f1545099e03080210cee0cec14186750ce609140b1826710c6021c33b8061067619c41f5842d0a36148428443eb80c2008433b833b050619d40b18267031e0b8c0b9807907d61f0c36687c507f50fae17180790e3e408c102821d176d099e5d58327029a0fac34789528273008c3378b9d171a16e417190a6810f018401086770676218409c80870a1904e63b886df0272099c61142839852408c62441318c7a18d43378282804304c412b866f0106084c10c806102e601e40108c43064e0ff4778402180c204c433986770cde020c12b8213042e064c1248021043205cc03c802307fa250c21a80bf018225045c749438cee0cec0b98079118225061938ef09183008c33a8671171e311c06084d1017e10bc2978c450a4a2a4453582ff166d218e8368ba890c319dc030833b1826021c0be413180c219dc32086350262310c61982e3058a0cdc627832f0642280240fc41b01551b1628d851f00b61b123cdc6711476290c0118b9500b631b428184fd14721b1451e47579866310c33b867320dd04c6098842f00c205cc03c80230cee19c4337833b0eae2e2c6098c1500b603241718327147e28ec1e283c709a228dc0558c230d96146c3e0852108b21bec0c1814b029a2ef45d4804d00e51d5e098842f0ce2425404345098cee19d4339824502c60fac284875705c61e6c33a86730cde0c9c4c08a3f0dca0f140248a371d2e10423abc02320da2e02284c2e3175a05344a1832318790fae0b980790ce219bc6148bab029a0c9c169c18312a2253c38083c705a5021e33b8061067605cc03c866f0dbe1dc404382e3103e0fac2688327147e0f1c05586d10f561d5c2849000903f21546234087810e19dc19d843902e601e46148c372092207c21080ab054e1b3c3de87151fb11dc633b86750ce609140b1877105c621843cd84d120da2ed23cdc6710f3521863388bad188e053426889488ee319c46148bab186e053419384d1129d1b7e0118671171a2e3c74d82e30f35143642a8c2282631dc460982e300c23054286805b0cee19c419d8131018201141938a3b09a21b7c611485589a20fae33b86410c6a0b141f5477180c2143402d86770ce20cec09880c1008a04e436fc4350a36147c362c4b500e504e6060817300f205f4171818f0d8a1b343e186f10e3e081410c86a90c7e052409c813501aa410a362c7c51e4a31d231fc045018201fc33a86730d52028c7bf8227876610220bec6750a5e19c46148c37186a0c9c2688525152104c633b8061067619d433886410c6a19cc207816302fa10d428f84a5059a04c20bec6750ce214bc31f82e3044e13444a48a6b02fa28ea31fc6750a5e30a45d58c37186a0fd41938525151d14360b9807900462e2c5cb8b8d171e105c05586d10f561d5c1718173004619c404c8327086a147c80082b1094a2e12170cc79176e31fc1fa8aec845b008c33b8675173a3a6c5cc8a49171a08b40b1895f1701099e2688a490dbd04c633b86750ce6103c0b1826705c6024417082b1184204c45d442e197ba04c45d14267986a304c5d58bd107ea05341588940844f2ed463a8131829a0fd44a340998cea14bc01186711d362e643618b96812319c43378a09140a0f14501406180c2020c337824b042e00840118091170e031c05f82e117fa2f945fa8bef045a19d4320863d0c6a19cc2c5857302620b345e582b1044e28bc2078689085a2fe2048c06103fa02447888aa1180e00fc17089d918b201e433780830496085c0c4834702622f5c06a81711dc1024617080610cde020c12582170042190431e86350b1604c416680990ebe024460f8bdb18e6099c158850c812319cc33a822d081e020c125866f0426086410b86350c7a162c0c481fd012218fc3628bcf0556305a362c6730cea103c1588bdd17460fd452e8573060a2bda31fc1fd0cde089c2b9909f0c7e3082113c6710cde089c514463f87ea28842f98a22844f28b41e28a1e812301e45f08c79128a3fd406a80908133190431a8131059a0b8431e858b0132307c5ed8c7304ce29bc636409980c219bc041824b042e0084550822d04260864170807902e6026431a81f102621904166863f044e1dc231fc6350c7a162c338863f184e308c61284d10ace28a231fc63f0c6a12b433886c5145228942b9904e8d8b134463e85730a19026680d8023172a0264362875f81961ba621680be826301843378083049604c410b46c58c6a18f42c580230ce22e2c5ce8e9b0ebe2e62170c0610cde020c1258217045a19d432086350ce618fc4a6840f0d8a10d41708bf917de2fd45f28bf7174a04c41fa82cd179612b4158849f14350b8603086c5086a19cc33a822d129a103c33780830496085c0fe86710c6a18fc1708c5918b63c4462e813107ea13445eb84ad093e2b9a362c66f0496183a170c07905c219bc03080830496085c0fe9075211204c43628c1f17b631b4158905c8d8b41d431a8641059a01e4116894d0cde020c12582170312084c10c8aa10dd2035436284d10ee309cc3d946c598ea30345da8091868e00fc1fa8091002a410436246e98ce619d4207867120862f745d183f514ae2ba41828a1c826300ac01086410c6a1ba204cc023172e2e245c0803f07ea2d6c04840618c7a18d4337806105c2) (ReplayFast.packedGroup 6 0xf9602380810cee19d4338877c845b01f4465822d02ee0fec2dc8bc901a20f921fdc177182630ec61c82b10ad23e2a1f2c07d119608b405586cf0f7a1b9c08a82b1182616e46134329804208141288522812319dc19c8021024e3d6c3208635059a050c0488c33189e0cbc19183fa81231ecc7ad8127028619d4339807d078e0f141f2850502ee0ca4048840f1fee260c1948177177a305c5ff8aab0a130c8c7974505979e2f5419182a907f72804100897687cb18f431786730aba18d43368c131f862f446158c0118720ac4191818b1e02285c2c88a1285c30f14170809106530aac1588c168123024450742e1979e2f5419182a9141d081609381431eb60204011866f17162e545c2816d056201845ce85b9171a05f612589d5042d018603e80230cde09444a68b97082e02ac36787bd0e2a01840e98189031e085c5c6406184a225ea010c0230cee19cc0108aa700c22fbc5c38be9205e096c0be8beb03c23f9419b8bed17c609045fc832104361a1c4c9417d80c2008401181e5170d04e610d8c0481330934337857b0c1501860108aa700c2026462c8c2d02721aac2dc86ab154e30b461f8023172619dc339866f03d2078462f8c070482186410d89c6827319bc12d8fe90cee0cec33a867118b6318c21a852f18ba13442928b370d222a4204cc67700c20cec0108aa7004619bc04c8b95188630cc3ab832705c601140608a43147e1e6c1f2820518e504ae0f08240813300840308677067604e409583b90cee0084030833b0272026409582e105c605f4064805f00e50b860b98aa71e6630a461d842303d2078461c8619202504ae04c802100c219dc19d813902e62a9c02f832905c607a40f0812a845b105c2118c78825719dc3178673048218d4336817d1e6618f480d85810256030403f86750ce6028c7568408825718f431786730aba19d420782e1045a16e40954329985230ec61a83270c3e1a145574099804219bc12d8fe9013108b605586cb0f821b041168c03175a053401f821f011908b637286a082fb19d433886730cde011c0228f7500962eec208894912960f144a340998042096c0308677067604e45538f3300be19bc63180b7086a1dc40be88c10c1619d42978aa7083e05cc0ed81e10f660ca404c84d104363d1c7784139954e008c5c786df07ca04e2030c02100460fec0108023045a018401081e5154e008c5ce902317190186010824d0cde3f8c030443980462e5c5cd8417068e0e847c240618042008c03083fb83ca2e4a030c02100460184116c1e517290186010806103ca08b21f5cfbf041501860108aa7129a079403043298ce231d461a8c5109a20b8c1918a3a813319c46008c0d05c61344361406180462e341718098804300845f28bf500fa01845f78beb028619bc0b6832707f60fac8178bfd0106108c05586cb0f821ca47788fef043217ac194821487d72fbc282816d00fa02ac36787bd0ec60faa1fdc06100422fac5f7832702da19dc19d8be517ea01f432086350cde2fe421280ab0d961b3c3e087bd0e521c541628bed05523fbc5008a19103217e47c58571017a15943048bfc85a7012c74b40218042018461f8c5900f219c40b482d30d56276405586cb0f821ca41fd8c4b065a09b430f850918b50fee0b48079187e30644ec80ab0d961f0439486ab0cee0cec62c8023172619c43378c5d09a20fec0f78c071896062c1968f0104da17ac54943fb8d5630fc31e86350b06317c30c8a7c85a7306416983fb087219c4284cffd1d310fee0b4807918b61f1436787bd0ec6105c1f5c4350ce219bc30485650a3e12647b442d382d201e462e842105a6416421780ab0d9e1ef438a881d18590b4e61f8c5d09a219dc19d86750ce2316c297852506662a42048c09105fe288a141c2211de1099e2f58b3c810f16e463e40218cee018419d802102e601e40118671010e2e546218c73064e0a0c1698c6d04ce011406086c5082a1432133c0790cee19d4338866f1762058c133814d017a254c4a8851b0bee148439e42d380462e5402d8c7302e601e433b86750ce2109434480ab152a290c365812d0f82254c37d8f7502c6060c06085251d6a31aa141cc43064e31cc33b833b0cde30cc1718a3f148608162f68a40810f19dc030833b0042021c141820505a6008c338832707f62e2c02280c10d8a309c31e8635085a30842c583ea87f70c9c0b980790ce20fec2118509008a0304362850d810619bc05e821304323bc2284c17300f2108c05586cf0f7a1d8c19386711eda020c011866f017a10b410982191e790fee193817300f2008c3388b9d008a030436280830cde02f47fd821304323baa169c6770cea19c40b18267017a146c28f8521093205cc03c832707f62ea40a682d287f705cc03c82d3029a2edc21180ab0d9e1ef41a385730ec60e5a169c6710cde0b4a102c06100420fec613820518450fee1fd867706760c9c31e86350b1615cc3428aa487f7215463e428382e601e40118671171e30543b78c49040a311c141804501821b14041866f017a302a141c17300f219c405586cf0f7a1d8c13380bd1ed9099e04186770ce619bc7858212840b19c42688689122d021e33b8061067600840b980790c7a18d412f8283010e04e402d826700fe030405f842d0b16142417183fb0f8a1b343e1871f040a063c4324205840a)) (q (ReplayFast.packedGroup 6 0x1aa2227c18f00f610e6171820b0e421ef438a8438887b0c9c0bf81490ada1aa221cc0871ded0fbe0b982b114290e066dd8d9b01aa380c17183810292021c704832116c50e0606086a9060e086438f87c30e560994166c3211c1108b611682cd1c1a391c6e98e29198e36a41c08171031e01e41f784391af601340b8818f00f20524282806b087a0314227450582e21ae43de86ff066605fa21ec06b07321414103871f0f861b3437e80ab03021054290843d08d239ca282c063007639b4035807f0432028c200844f874639ca21cc0d5031e01e401b82770d6a1f0434f87111f3a00541c581ce870305c40c78079070205241f7c3ef07fb2dd410387210e3e1ef43e186b90d9a01ac1c380aa87df01fc10c821b1bee013c04f80c51ce60fbc3de86cf1dcd0fee017802d03923b1c08743ef8d720f961d1806a878f207c20d85250d961f0437d8775030a098c227438181aa05c403c81370de61bc43de87c30d721b9c366806b022e0e1405542cd859a380c6558dbb1b36021c170430780f601fc1058209031a08647ae8de685c305cc1718a150dc61f0435a807b1eaa1e243928f0504150b360438307193e364c0bb8fc4845b0b84166822d1c0e380c6558dbb1a2a01ec19dc2e3006a087410487250f121b240a6808c845b0ac41168d92859b0b34170807902e60c1c7038e031b363454171821d04121c843de86e714290c1e03c830705c6063c197c20b06531d24390430782e636747e28cb485c338347238dd31c52331c6d48d2d00f2063c0b880d5006a087410387210e3e1ef43e186a70d721b3400a8067070202aa166cdbb1b9634346e28077043a20a2157c2310415099e28d851d08f61382118c9bb0de908b603c82b1192e367467f82e3031e00d410582238e4208163de86b900c5051e3c48758827305cc1189000826305c4048c2ad1f89021e0438d9b05563822043c2b10552368a030c0210c8218d40308f5b07dd0186010824f063a008412783190122018401086350cee19d431e813902c6021c0a1813120ea162c0d486710cde08140a3866f025a25b44b4896a828f19bc30d41318286093c338863d0c6a19bc0f581f10262160c0d4814709a208165a08a7d0bde2ce20a3cc23186e2ed46068c7b043e15a45ba4139818e008431a8641059226bc127807f017e04e479180208273011403f80a30d5218fc2298f7e810f008431a89af049e19dc33a86710c7a19cc0b1808720ea162c0d4902f0b72304c5d5814d0ae61fdc4ad875f078a103c4ab40878cea008412783190ce6021c5fc8be9205e2e944a6840f17ee14bc29283f514b20804139899a82571d6c3b94087804201841278635054e19c431e808703e204c42c181a914fa17b41334087849e05a418c84d11846021c4a68fd080c30084127831900c2024613986b080c3008c5c58b87004205a412789af054e01f45c68091025601fc0618061017e06a420a80ab0d4a3ee2095c02100462e1c12786770cea19cc3378163170204ac0a68e9b0ff21d7c5cb840f07ea2562048c023171a2e1c0b4866f012216e405b860f173904ae01181430cee19d4338866f02c62e040a6895c813b1f04377409180462e2c5c685b900c22e72010c0230cee190431a86730042049c7ad8091066e0b1c0a1809d172a31646218c4f17b63fb41908a01028e2a9c6198201025604e20a3c09d0122310c60f8677066e190431a80211eb60b1c5ed8fed18b2313c1908a191402205c0bb81270286051c61986db04323d242fb83fd18e5051e77b82011e4d04e64bb897505fe25fa04ec07d0042049c32086351eb60b1c0488677066e08b404e8223189630fc0b5813918322a9c0f08c2d180e086c20f8f4882730cb4093822302d601f40a18671055a284450083c71e92086410086db185902760108091045a01f409386410c6a3d6c16381430cee0cdc3d983c7013a2a9c0f082051da2049c32086351eb60b1c0a18677066e033c06d82af02ee0c9c0a38ef1055604e418342af82ee30f46018bc105561422102c07d055d027601086410c6a3d6c16380910cee0cdc11682cd03de02720a3c3271de202ac50086cf04021ef45df86e7013102767ad8127028608141f2805b010219dc33a862f0ce2190431e86731db2051c01580db02ce0a7c060809d0392156c1b48072859b19dc19d8f5b0c8218d4166807d024e050c3d983c7055e19c4040814701b63b640a481771eb60b841938f0285c330545e08c031e42062c4c68098855f3d6c5e98bcd02da0c9c778821904361b6c5e8422d80462e4c7ad8023171e2e140bb83271f9a2e0c06880231eb62e1403e86711db205240bf86ff0e021ef43d586e70da2045c0558499082a108428f8b988133034408a40918042049c0118091055e07945c98091154e00840118b95171a02642dc8b9c810f021c61b417d805a0df204cc16d00fa093402f8f5b010219c44a6809908721594554802b028d024601081270286008c04882231726316460c816b00fa07ac0f88c4b180e317c156818b02fa092c09886ab13b215a4780417d80fa30646168ef70b721c643558789129a1b4c3e28c5a81230084040866f02fa0242102c2e10f650246010820503e20ca40f58091040a031c1f2805b1d69024633b8021024e3d6c0a186730122091c7fb822d1f92313c6048bdb065e2f1419180d11e5d) (q (ReplayFast.packedGroup 6 0x1894774826c85c30ef40fa42cd84da18941dc8e728413008405582a71b7638347018e0705c60b8468a821d04121c8c7b282cd0da50b866dd8e0d02e6380c1718e07004202ac153807f070232ac1708d9b00ba0c9c184863f0eaa1d4c6b0873b139e013406c820b04120624007818d043200c45b18de702920c1c05380c507f60a4416b8e08870336ec7068e030702381a31fc1690c7d0fee00e83fa80ef01dc7a7428380ee0a0a3b1c07d210104be20f812e8ebb106c7e9475b80fa40aa3acc4211de502660b580988eaf05ac08b474f82d63f123a3c4191f2104d603c8134840f01ec103413780f204da09ec0790279023603b808c879b01f41e643cb80fa0f2a047c077011d024e03b8092841701ec10543cf80fa0f3a104c07b041104ee03c813a8e8b1efc3a747438f7e1e4239ec7bd0f391cee3de87428e171ef438546dd8f7a1b72392c7c120311a7e3e0869e8e3f1f043d3471d8f821db206bc75d01ad1c663ae873a8e2b1e2c3c047118f621e92387c7b10f251c263e387988e031d6c3d746fd8eb61e8237bc75b0ef51bd63c487ac8de31e243cf46ef8f121d1a373c7890e1d1b963d587868dc71eac3a246df8f561c0200ac7c300291b6e3e187088c5b1eec31646d78f7218b2351c7b70c59035e36b80d6802b1a8c00a469f8d3e0052369c2e302e60c22342c1690d091b4606a8f188d9f020c76446cd81063b2a365c05315e508be041822e87cf02141f340a780fe029a051c07f01451576326855c8543194415042a38ca20a8a1f4c08507d10fb604283ec8ba719bc2e941dd80be077210bc083042d0836041820c8423020c10842138106084a362c0831d1d0856041821489bb19c426e45d78cde175a26fc67109bd138633884e089b719c426d412580ba0492039c05b00e5028603f80a0813f01fc04f40a580fe0292091c05d0245048602e81208ab719342ad45638c9a158a2afc64d0abd15863268560892f193c24b45d58cde17522ecc66f0bb1174633785d0853f194414f42a58ca20a9214ec651053919b6325866c828302040a0414581020512271c67109c501861e080608d87017c74546ab80462e62354c023172918be0118b908bef008c5c44571880a1a0211dc23b0d01133e30c86251c323854116c25d1fb9057e02d8415017e09742138e18815708b40af8e0d1c8e374c7148079031e02ac696821d1caa10e619683328157391c6e980ab198e047c19dc6a51af50cce4468206823f05a4199868481571a94022805d018201cc08f802b008a030403f8e291c8e02ac10c821b0d52028c6fb8e55067a13dc196816111b619f417b85d70a720722055cdd31af6052c0b4818f00f2081c5ba871f0f861b3437e872b0156060413484411ce60eec21c415f845a057c267833b1b96381c70f8d2100f205cc171818f04161c943c486f70bed0cee19d8dbb1a1a371403b821d031e15c219dc173067618bc3558cb48d732a74031462f80ba063c317811e867701e47018cab06763452358c6231c69133e11684cf1b96381c70f807902e60b8c0c7820b0e4a1e2437b86b10d4a35b2358c07901a6052c09a44cf82be08b42678dc5196a05cc355c3270d0a1a946b246a78a8a00c2352c0d90bf11a1e20084648d0b052c54e82768ceb177434044cf82be08b402e8675099e327c33b89a91aa119de193816d031e01ec03f82770d6a1ae43e087bd0d961c7437f872d0156081c0c2817f1fde086410d8441029236cc7b78dda899f017433b89a9099d19de0c780d302960aba267c07b031e0b8c105871f0f861cac36687210f7a1c540b9805d064e02ac7b88fef082a15942f88d870c2202c4267811e8ceb01746dd817305c60c9c31f89a91ac118fe0a5844e8adb178434044cf819e0064171807b00fe082c157871f02921f0c04f872b0ad9057e0af8dcb099e381a2fbc5f900f2033c06c8135029e35b2267ce1f00f2063c171820b0e3e1f0c3a981731c7e0aa4191900082bf08b426785f7064e388419e82a9117105760af867f02b917de03d818f0bee18fc686821d0ae315c4103463f831e01ec171820b0e421ef438a85711dee087431ec2a91a4918be06780d9055e186e0a6814b19dd17de0c785f702da0c9c6e685238552148a2fbc18f00f60b8c10585f7055e033c2fcc05d023d17de06081490d5208642b8c71f0f861cac284c32704c90abe03d817305c60abc09a44cf9c0636ec03d817305c60e0468a821d029a082439287890d921bdc2b84381864e0b8c0b980c1070208643548149089f05fc21ec07b0e021bf43d587c30e461bc4267438185c60c9c03d888d04110bae518871e845b08b41758e0d1c8e374c7148da902e2063c1c08d2d029a39541568f088703374c0c780d502e201e40608e55055a3c242848380887315ac73b4381831e081c5ba87210e3e1ef43e186e70d9a045c1c680aa85d70bac6e58e071c3e113c6d042eb870210f41758dc51b3a3474193814d02e60fbc4e0817e85d701ec0c782eb0872364a2b8c08d000604d2175c2b1031e01ec2278d0d043a0baa227c2b1065f063c03d82e3065d10f67018dbb1b36345403d817305c6035410e82090e4a1e2437b814d02690e061c0844f1b8a36740b980c107de1b8c3e086fb0e5210f2227c44f1b260ac40bb818f064e148e3a4850d80f6030437f872102fe081c284c1490432) (ReplayFast.packedGroup 6 0xf1c73084030476027c0518159080a1ec211dcc4d04750f1e06c804d00f610fc10c80a307e20f1c7518e628a0b05a43c485050f0f02c40628e610f030f9403d87808a0b1e243be804d02d21e1c42a8219013e028c0a484010a0a409472d47878f1239844308219013e052428283e48efb1ee40b4818f00f6223419687890d0a0ccc69f8d5d04320174027877d018a1e1c6c1477d865a01fc04f80a302921fbc35c877d007610046bf488d823e35ca131c26319791e663cc8ef684c70cb43858ca3009e05a43c48c9704c605240a58c89103f03642fc8107054e0a443d5c7ab1ded098e19687ef02fe105437f87031f6a1cc47b8881f04d9089e11380770182098a113c0c1044d0ff61fe86ba8ee7087c3b94771806a1dc21fec6df07f921960a6821d0ee101de6dd80771c050ff67f9817e86cf03140c780330076392420080a304320ff205cc03702d201e43428063063e1ad405c80b10f8502e603186b50f861c9405c8366880703140ad840301411e0635a86bb0d7a1c943e186df0e620c7c3c04863863e1f0c35a486182d221560c7807b07f910fe03d82070f3e1c844e78fad163610fc03548178c961a023fcc5690c323b0c0e7478b893e046a1b3c415083a02fc12e8e4e84c70114039805b00fe05a40c78263077607d43c58219013e028c0ac8405067e1fe43fb85d70a8a2182131c04500e60e6402d88170432086c04f8149060e21541314307813e056c0ac80a300fe0d9c204833f060d0d9e1ae836706d22184086802b0391218607c81b30061215620c8dfa902f01ec1038333139e0cb440b8b1a905314ac2344227808a01cc1dc82268f17063c03d8b7506660cb43d94227808a01cc0b48077031e01ec3c582b31dae081c10c8226902f1064730478b815601fc02d877d0296011403b818f0f3a05a44148219013e028c27b81610f1619f440b482980f6081c199879f0e460cb436f8e610882060240fc5650be2334c40ec25d0c21098e03d82b30e4a3b5c37d8775040e05fc10c821b04c6028c6fd83f108991df620a8d83083a1df46c344cf854e133a40cc4a50249205e17b87f70ff3236c131892a8fef175c29c85470391089e7e7822701451f1e10c80a28f8b018c0358035074634ca3e1c18f1e2a1f061a681cc8f33117c3cc4231826a08c410547bf89e61a023dec19503911eee2008d828f73086c11147b79dee117c20c82b2844f13dc0b0867d044d1ece2b58e648f63313c62686808f5f39843c48dae8f5b02f418e47ab8e2e1b8c16b47a785aa22c23d2cd250f1233fa3d0c56b1ee1090e03d870b06660874687423f848619f411f479f9e86081a3cec045018201ec18f833304323f3c05184f705e605823cdc25d06351e6621282b28f2700ac071829f03911e461b485e10c62156a2b8cbdb17b215c46d7478b808a0b840394789855a3bdc4bc86d08efb097405f477b82b2056c34046879e5a1b42267c31f062901de2678cab00ee05a403d8e09065a1c2c6f3804f0ef608643be803b1c221a1c0a4809f018a38543c3c3a300d61ad435d86bd0e4a1b7c3988781830a11041364687865a1fbc0bf84150dfe1a1c7d6806a8d0f0e641d186868efb01ec03186b90d6a1aec35e81490e4a1b7c398809f030a09b406284411c291dee03d826506661cb400282048d0f385406286868447063401c8223040d133e05584cf00ef34540a68077065a382203bc21d00f601dc0028332848b177c1224773807e06343b8c08d134e081a267c0c100fe016c0b48e09065a1c2c6f381ef1c2e057c2674753843205247e744cf80f6133c777826c8e1701ec10d818d06650d36153831a869708f4340432f869a0d2c324423d809e08f420380a2847708f411d4307809e08f418380a30bba228c13188da860f013c11e80a30bba24aa166c0630fda1b42104c18d052e081c0d5870b0e4102ae01080ab054e082419782cd0412008405582a7060e37147148d1d02e60c9c0a68753196a00d435c47539a3a0c9c6e2814d0cee37ac3a9814d064e05cc0e887171e2a1b7c39481830d323fba33bc03f044201da280c4251c650c1e104818f059a008405582a7060e343410e83fb8652081a183c18f07f6082c10382e3043a34b2166c209004202ac153832f059a082401080ab0a0237147148cb502e60c9c3428d65054e1d3c6ce8e29064e19dc0e6800503160c1c35c476f8432142233bc2a70e9e367471483270e2e117c36f86bd02fe3cac183c149060e37aa280c209059a008405582a700f614046638dd30e9e05a408f8ef71b5235ec22f82b301b23a8c2128e748a03063c03d82a71dee1c4c38b845f139e1b7c7b2820b040e0b8c10d8c9f1b6619dc193874f02da35441878d93056603641838149030614047518ddc860f036436581210cce0b12166c209004202ac153832f0412008405582a7059a38a46e28327008a030403982e103de38d418383b91c611db639d86fe860f01e40b483068eab09943968fb5039a07440c58deb0ea707bc31fc56b1c690b3602280c100f6063c1668dd3064e05b41998ef704321c5c22f8f151f9e1b7c15987290292060c7f7844100e60ee46ed42cd831e3bdc3898f15139e1ca4105820705c6086c6fb8045018201cc0f78e551cee0cb4166432f9c8e372c1978e1e87f71c84165cfb503990b0e161863b05950e067bc8390860f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c0c7807700fe1d4c3aa843901b207c43818723040e08643b88fb5207e14323b8c7a11ced1c8e02d807b0e451c0e73b8251024217e473c86670ad20b1432285d90b06249221cc7531caa01140c78d7b01a610e473c82510e06081c10c8fcf014613dc0b082f304f51c0e381872088731d4c6bd80d3087239523aac7531b521e2472a4753831e0b8c10587211f6a07c477b8f7105521eca21cc1eb03e237dc73b80930ad210e436c47038dba024c31ec1eb1bed133e021818f00f6133c0b4863d198e320c17187028c7b063c3a98d2d05c6082c3908fb50c7a3bda3a9c05b02d205240c7874b80f601fc7e78219040e1c8e4e78f1f16351c0e03f820b0e42273c7a58b1b07de105464b86c980ba02fa358c17302e236a2267c04300ee133c641826f0be1133e0b48251031e01ec2678d2d1a720b8c10589cf084e2c6a267c149099d17c60a48fcf013e01340a58c88899f09bc7e743fd855204e2021cdbb008632ac2678d15029a05a41fe85f08cef047c04645f1806a018a267c077018601fc0218cab1b76307c7018c1d099e0abc706824f0be200e401d80371bce38446b08991047b08f43bd45f182d201e435c8063063e1ad47d68f2d0a0a366c1a686d08a0b017405f84150d050abe22786b500c6000c00282ae889f0b8c04e8fb1089e003c10544cf818605240a589911ac2379c026809f0432088a227c2e302e604d221fc2e3064602e2021c0771c06010c68a8dbb029a07ac3b98de6808701dc0218dba86cf093c3af42b7808a031c0f58fcf014208dc11c87bf02bf042408880dd0539021e308860f0a7e175a021c0c71c12011403981eb1bce380c0438e0d00fe057c0c681f11c2e010c6b0824f02d201e41b38fcf0292056421f8d9b01b217e409082b7053a1d2a21fc16900f21c9435786fb1d7205fc26786d086cf063410c8fc08087034c0a58043052e024c37086e7035e15341d98e10810f38241718323010e34540a680b982d2113a043c0451c120c8c1718169018e07ac0398de7031a02e41058d610e461b7c7b286d3054e021c06c812302fe05242588108866700f419942e189320482104c0d3052e010c04986e10dce06ac08fc21904f502e60c680d300860abc3a982088157185c7b885fd0e021c6a03bc0771b9601e470f8e071c7e02ac1708cb90f12368402e81690172348401a814d00c61ae435a831f0e4a1f0c05a80b1023d02e60b4807900fe0d9c0628e4b017235b406c85f9054e1eda1b3c07f02d2017403c811f0e4a1ad4031806b06ce0e8c72544399e2a3dc2116c05d04590b8603b8e1f0156381c6e5816900f20b84690814d0ee637b40c781ef1c9a15ac7b88f010e2e109c36f8e4f02fe097418cc31f06310b86703816900b6063c03c807f0182011403982e103de39342b58f01023f105408f4333843e082208fc0bf04ba109c727409380860a5c079407780ee024c7108dc5015605a4196811f196a0ccc68e8403806a053435c433380f205a419681311b3a1a146b284031c620054199440381b23a8c719841b1df90cce0628333029205fc35c870300761cc4716826508021f1a199c0c5013e028410c840104ca38b4396803b0409047e7108dc5023e37141968169029a05fc381873104da19dc6f581ef0d61047e710811f1a3a0114060832d02d201cc3aa8219013e05240bf82e10dfe07bc7da863f03a1047e68e832d06660d4c6ce82a7018201fc02d816900f217e406c8d65029605fc37d811f0e490d4e15686d0866705a43758f2d0e621bec132817f043205240a68fcf1a390c1e0e780130721098e21a881c84870afc15b8648847715a430c85fc844f097475940f78a72175a00ac07900660134027805100c635946f58e2d0d6e034c0c5829704061b6c00a80f706a606ba0c3cf790729047e20a80bf04ba109c71b409380ee063c08f821d00f6024c21c8dcc812701dc0c7811f043a081c76b86c90e461b7c03d8169029a21940c082b30ee205fc04980410a42105419683f10876396c65e8e6101920ebc231411f80ee047c6e68d0d031e02ac196822702d605bc6c98ddd0476327c75f818f00f60cb419982190e1636cc6a882770d6a1aec35e8f150dbe1cc477b826d054e3b7c027809f02921a640c3423b80ba1c2c6d9804f00f60ccc10c8bf501823f3c05184f7047601cc183845308b2099a11dc07b066608647e7870b1b66013c06080a309ee1e740b0867d05ee1fdc46d4227865a1c2c6d9804f031e01ec1998219044e327c11d8d51080602c406287811bb508ee01b82770d721ad435d86bd02921c9436f8731013e061413680c50882376a113c18f00f60cb4199821900fe016c0608fcf0a1a05247da87ef02fe3dc420a87030e6209b405f85f104ba378208fc0770156089c692818f065a090c0b487a504c6320c08f8cef00a608ec0a4881e880b1aec35e86df0e6221ac0c242639a4a1e940c7832d048605a4024823b0292207c30d423b9a4a063c03d832d0666086412187ef02fe105437f87030df63ed43988f7104da15942f88d3904ba18343e1833f0cfa0bbc3fb422780ee02ac11386a904c605a40c7807b0efa0134282823b065a0ccc10c8403016203143c0832d031e36bc06c85f9103e0a9c0a48f0888070cb4026809f02921fbc0bf86ff1f5a3ed41e3c06b070e3dc211dcda30f0e1ee46f7804d031e) (ReplayFast.packedGroup 6 0x18c35d86e3064a19ac16d411f855202ac6f5899102920c8c35c817f000a0b2c37f40b986461ae2055c18b1e561ed40e6408f8046010c03b80ab196a371405c8d1d1c42093c06381eb03e237ac71a818b007e047c6ce8131011e359406c85f9054e18fc0e987131f4e053433b408f807e062c03c80d3052e053c04986d90dc21ab434f86e70d8e0d040d7808f0a9615341f88e2d00960ecc1bc41319c42047c6ce81eb1bd6062c0f8831f02d205340bf86ff0dba3ed40498d6501b217e4153863f03a5047e0f58deb031607c408f8e348173371405c8cb503e207ac6f5818b008a01fc710824f018e04c43648415047a08246b280d900e604842fc839909320a9c31f818703a508260c5824f041108f602281491f9e08dc0a58d6501b2041c2fc8223850e0a72098ccb503e238d40f58deb031638846ce811f855a0d4c375845f0ad6074a05cccb503e238d46198c3103d637ac02280c7066a09cc7e780a309ee1a042ee85e1080e38b42a6891e8157008c7148077196a37140218e2101560aa40b980790316073422f82b306460aa40c581cd0e2e3ae41f78d9d0dc60b5c14b8d6501b23a8c280409381a6024a055c1eb1bd5008e0218077015602e408f80231a1a00d412782b68047030c08f8bf30046373409882230d6a3cac0318db3007600dc4c88dd5047a3542111c0c300fe093c78a8ef71ee20ab46c9816f0d92377421a85731bc104c6061807f049e04c435a8f2b00c601ac6d98033007608cc0518dd50802376c1d481ed1bbd04c603d8f150e4a3bdc20a82ad0d92364a08fc169023e093c03d81310196088c15b8035006e34cc67780d91d461f1469a86b508361c9215bc0630d6a3c541e442238f4a00d4201886300c504c6127807b02621ad478a87251dee105415382230d920abe01285f884631a64448422382621aec36f87a5080605347f9413180c601ac0988035074a07b469b41319e56018c01a8d0e823f093c03f80c300f6047c35a8725082a1b240c78fb1040e086435d86df1e5a04c415b843e8263093c061804d013e052481f817e823f3cac031806b006600ec01b80c3049e047c4c8823303da052405184f70446056401181311cfa31bc1a5413180fe0ea4098805d087504c62b887af0262100472d42239b0a35fc1d487ba823f030c03f824f089e017405f843b082a052421c8273013d02e605580b900ee010c08f8dd31a1a00d403186b51e2a3bdc1548dcc823f374c0b68dd30186063c6e6832305523bdc389871708be273c36f86bd040e05fc0318219029200cc04f40b98156010c03d80770172030c0658169023e34b473980351caa1e2419980631b5235ec35a80d91d461c9420d8e74823f05a415740b982d201dc02180ab023e063c03d80b90462082c1718d2d006a018c35a8f150e4a3bdc7b882a704460cea118c07b04610cc6128827a817301dc02180ab055e02e472a83331af6013404f8149066201ec0bf86ff0df63eb47da83c70e490cce0698685006e052c03186b50d6e3c541018ef7059e03ca195c5dd0bad0ade34280370296018c35d86df1fe50abe0c7807b05c6082c118c721139e3eb47da83c71635088e069838b0d3d047e0c782231b520b8c157820b02921c847d68f2b00c6365c01a811e844704c43588fc50562395208fc99119fd02e610c8233044637da055c04300ee02e41188c9f065602ac063824f031e047c1a68ef6815702a40b78ddd018e016c0f581f104e636cc6ef82b7044e0d9c6f08ddb0ad202aa195c0c71b9a016c127818f07f610e43e184150e0e02fc00b802500fe34341958333043e00fc3b98d5103560524148810687f7031c02d824f031e01ec0f582731b660adc05f843b082a052458d83fb139e343410f8206856f01fc686821f0f95047e1278713139e047a118c24f0462031c06180cb190633440a68169056e0c7c20c8438856f05a40bf86ff1f6a0f22118c2b702d212c464b805d049e08c4641814d087908c60b4818f00f601fc21d80bf046217c2258c7891979047e08f8206856f0adc258814d02d2016c127843c896305343b984b0899f14e42ad44b183d6113e6cb87891bdd10fe69f83531ae50ade15b843f02d2016c127844f087b10ec012824f031e17e41538ef70e261c5c4e7843c889f052430d804701b2042403984b1024110fe0b4805b049e01fc05f8415008a063c03d83fb0d060acc21c8fb51dae0cd477b8207054e086405184f70d4a058215bc7a500fe05a402d824f056e10ea21ec6df040e05fc10c903e887701ec05f841508720c7c78142b78be208645ba814903e210ec5ec8bdb02960adc69f443b8f121eca21cc18f00f61a0c7da87c087f7016c3a54231843210547e040b98086063c03d80770172031c06180cb193e331c641816919a20b8c0a6843d0462082c22781810006273c3608b1b0876023a05cc04300ee02e46e98c9f087e34341fd8d930872063c0a481511aa2011c06c81eb020e37346d9829106460aa401f821f03560b5c371870c87f70ac421f8d0d0656063c10f83fa887f05b40c78dcd0646148a21cc773065707ac6d940b980ee10e40a6843f198e0b8c19580b8887f1dcc31e877303d610fc6f744398086063c03d8077099e05a421c8cc719060b8c776807f0416325c4e7805d1636105405f8251084e334a21cc4391a5a10fc692443982d2)) (q (ReplayFast.packedGroup 6 0x20c2ea80b7016a0214041808687070bcc03a87070cda192c3bd807f01020594340838309f21c1c33682af016e02d401480830b5618443358643095a0e12383c65f070b214c42b84fd10b90e0e3bd864b0d0202dc056808500fe16cc2d785e708d207fc249840a80eb01d41c284f907061b5e042808109d6137a1c2c3850fa1100e0b48402870b126406a82af016e02d418e851d0709035605a802703ba035432dc65d0cd90e1636b83050fd501d624c87d1055e02dc05a8027010201d428b865b0cba077418e8383070a1b5c1828707025a1ffa36bce571b560ab4707465b893202dc03a85170fa20abc33680d5070602041c28c0f0fb90ec609683859b9e36541568dbc87070e0c42f850310ed0e0e27d869910cd035605a80270b56077203ac499055e1d543d880d500ea201c34c880a80eb19b40ff80b7015a021403f8029002e020c044846306ee01d43f88849107620ac04584431a3e34bc10083570f1d01d60ff87df0d3201d20ffc08500fe07fc1db83b1081507fe05b80ad010a01fc014801703fe02dc056808500fe178438641ff88d20dec20540d589321ec43aa87d10cb60a0403f8029002e020c33d84e901120ddc06a882f100e1fd4424884106aa022c23686d71a36080443840d589d21d5424c87b101120abc34c880b109e01d603a8842811316cc3364075816e02b403f80750052005c041808108c60ddc41a83550886375c6d68e2f1a5e05c406a81ff07060e140448ee08f6302dc04280810c7214742714709816a1c2433f87af863a0ce23d2cd07043e36c23d0c68b0d26224a3a9c085010603d403f8029002e17743a94501860a14023cecd0719f20ab468146d7810a020c07a85d710de14c41ad86d70f331c54242478f909a03d4425478989ee103a3c3c6110bb11e066a5814d19d11d4e208840f08b20dea381c7270e060b8c3a947378e1e1cda3b8c2f300fe02043b8477d829a33823a9c07f01021d4c38147278e4e0534393807f0106052c672477b816a021418e80208ee313c40b14755810a020427387548ec31f243e680ef0fb11d5623a84e08ea71d341588d3d02a233e23a6c07f0102351c0a88d0285db080417685bf0e221d32118c23110e91d2e387854e8e4f01fc04180811a0a05446a4470790da0c1440d4237883e08da381c07f01021c0c383472380fe020468381511a951c860f5833e87d719441f54205830a081437f470d88d2103a384c085010211ec27047079a9a054468447038296053467546fb8fda0452370c051014506760ce819f0c911b7603d82b28db3107c1a383970ec20f3a363c0cb08cd1a7e0c5869e8847108c7b5442180fa108439241ab831606aa114c24b04521b060c9820c8d63012403946ad8b3e166c56945958b2a16642c88aca8d4f1a4c3458ae08cef19dc353868d0d222ab2353cb7f0d362ac233bc6930d161a5c55745538a6a154a1fac3f507e633b2335c5d90bba0f9a0c0c419074606041ca463f80a6043231ec0b10635186e0418255017d17d62ee85d281a3034406a8cde8be3039c4df4577843a063c4fb457180ae00c2175c26505d627da103c18d0436081a2acc4270ace0e42291c61f04d9145607081228a1b0a1c17b829e862b095418a45058186028a280c2010bda38aa269c4351d3912c62998550889f15dc384878c887f11ec26e411181b60502085c1110032042a1bfc54f0e861e8a1bac375003a0dfa21ec6370ab910ee442868d10f9083e107878f0a9e189c242443988ea125a20dc66709590fee33382c687df0bbc0e082a487d70bbc34043c786da15821d9c4e907b6136a1c5c101092d0d9e29e853b00610d4e23a84da869b040c151434b85da3e6437c433b8a721572199c27f05d90c9613983368623095418e42e78ece3e0c22f88210d050b2e03e84230e490ade27484e0826704cc2bb429580a2028211ec2e3062108de1a383a5030d026601e823701323cb4360423782a20232112c53f0ba1082619382b3028e0c22101c4f102cd06be01d839f030f0e440c0c98500c9056e128842f0c19056607085f8829f145423d84da827703840a041358c2e159c2fe41318556045208fc0e70281043e2ac83b106f103de73082ad1b5d03d62ed80f681e7050476a80e909b50276153816f0f31024e2a386a6811f3ed42fa40778ed20e3a021c2f70539008e03d82e307d5005601180770086023c08f80931aca371471080151a3a00d403186b51e5a0d4c6ce80d9013a1adc7d3808d04321aec36f81690806060418f80f3019638c42928ea31c6503ce127827a802b024c6b28e21049e37146198c3100fe030c00a815902b603cc79580631bd600ec1a58e2c81e705a403c86b51f5a3cb41a985051b3902766e28149002a053468e4015812635947108dc5186630c406180151322027c0508deb043208e411b818b00723cac35a86b71e5a1b6c1a981ab1b3a0a4406c87bf021d024e71082fb1b8a0984069803700c61ad435b809d1f4e080c098809301e603d414a814f1a3a023411287271f321acc1738135027605d423784d2829f3714710803700c61adc1018131012637ac12780c3046640fc3424131806e018c35b86db0292053c68e80c3002a264404f8deb0432062c7ed411f811e008c6e2804300ee38a471082a9015637ac08f81ed1c69047e7148e21055205cc08f8d1d006a) (ReplayFast.packedGroup 6 0x55424b488989ce11d402b888580a6125a3ccc46d06b213e43cc87948de31bc43b3488190ea1e5243ec661058921e60eb82c28f2f1994164462b8cca18aa38cc04f014d12263ca87970e321c5424482988c57076c2c34241837a0902244c62b091121d638a848a90e310ac1f4486185e22182437d0350856104a40fc0850062041c40f438b89e60dbc1c547a385e2205a3a1c7a30e860ec2436c86d0d1a1a2c586486d961e1a4c588486990d21a343478afe90d32c3c34c8b008d2b1a54434868d0d162d52434c69516ae1a4c5ac46958d1e1a6434a8b7e907721a441d486b8d1a2d4a434c68f0d322dea433c86713e21a344f948678d1e1a644ff486590ca1a5434b868b1535219643286910d3a2d62432cab10d1e2a62431c02d003a043222dc45b017d2186139824890bf1c543ca485d837a158a42bc273037a092242acb090bde2c0a429ce410a4a390a428c5ed0be62b4a427c5ed0be62d32426c5ed0be62c12425c0ef1139212623f8648908f140c58c484588fe047420d484381de225a420c5eb160d1d164f2868d13c517063a287a30b8120fe1ac8ec48ffb1ff456c41c586e207142b047358e6a1a343458b788e6b1cd45be483d96961a345a4483b96a61a345a847938332094c10b434b84fe0d2c0a945a989e216a2087c057021d008e0b980228b1f03643c9444f8b1e113a417c42d0a3904d621381348f6f0e943db462382ea188a239c64f08e506ae01c81aa8d5b1644356413182ee04c23adc41f0eb51d4e2778752905b095411746c584a61b12415c04f0391208684683e908ea207e1a48496903715cc0c3481384ae02fa406ca8100020034515480b8e4a00341c748078c8a161a402c5390bb61572401c647059120061a183928e0710cc12b85cd0c19061e0c387028b43248447a835b11f9165e2ce85970b422d7a3ffc7fd15ae17ac56e47fd8bde17b4568459b8b1e16742cd8ad48b2b2b342ca8ac88ff711d426e45438a8600c2168c8c7116a0b4449947f781920eec03946cf83321b3a2c4c4310b11182e2ee854507b2174205cc16d017118260c881dc8963182405e860a889f14cc25885ef089d1fd6028809e876b012c1da8072811b054404647f389e6125a242c46f09091fc62b28f8a8fdf13640a247ed8a5a1a0236ec9f71dae1b723efce691cc616e471247dd893e1d5a046c22101191f6e32184968fb30b9c1cb87d3801a1f460098f008f970e6c64c47b787421eda3e4c2b10e9d1f1e1538f8a8f8b062c0e647c18c7612b23ddc2f904f51aa6398826480c3018435447b9873a32ea3dbc39d1999162626c851a8b0b162431b85848f670e7c72e47b183163c023d7c1a70aa9061e0098005030d1e76299854e8f1f0e6c643477b87460e8466c47658cbe19b20d7c343035d1d360e9897902351c9e2b585731d111c8e330866c8e1313ac34047078a6e161a36ac6bb0eca0e8c36a47039e6e073a060c18b039d011602280c100e51b5e12c8fe08cd70c84136462389a204f230ec17905650df602a849306f9185627483d3029d055e0ab81108b7b117429745a985f2058c10180db137d149e02e8121004a02fa239c4730a03199c32444f986b20ec629a854e870b13c4297438388f612b21bfc67d0cf6058c0b0804d01450dde2f682ed8a6a0dfc2de42af851603f4151417d803205f2118c051014d03de32e85a90cd9035603f808304e606ec11f40879c4e34a410e8e4480eb1f4c3e88075010e1dc43e480d50ee212f407b41ff816e02d404280830c6e19743c340f7804a005c08482af016a0c74381408780ea1dc43e887a10ef60abc05b80b5010620343fe808709de224407b88690eaa1d4c18e88950c1e140444540f7901a224427787710ffa0a0405a8083004e020409680f7111608046e08d8f055a0aac6dc8dc303ba07fc6e3857b03ce372430e8dbe83ff020c040820117ce188c30a8dbf05da0cd429a86810bc221e207bc4ef101a021403f80170106009c04080f50bba1d4c43c8eb10bae193c22c853f0d0220dc44085b505de164c40981c9034e36da043c2af016a021403f80830102211404580870402222c07a80f710d204b46838cf905560c7468440f790f2211405a807f0052005c3aa885106fa0c7444a835b060a34aa043c2af016a01fc0418d1719f60aac18e8d1880eb1e84118807505e602d43d74075810e01d406a87d1055e03dc3aa84b303fe1fca07bc0f70fea1a643fd40f780ea03543e882af004a005c07b8109070a04b43ee41ff816e02044298517076103de06a82af00fe00a400b87090f62200c423866d011220b40ff883d01160d541bb80f683ff13a40ff40f799fa348c1568d12810f01d405b80ad010a01fc0148017010213e404387550e121ec426f86d71006215c3f9884709d202241bb8463107a20b40458355088634ba043c0750fa20abc04380f70fba0354042808101060054012801709a20e0c08487c9070b020403f879d0e9a1c8c15681511a7903de07b838389661f6a07bc7cb0402009400b81090e4e149c3fa408781aa1f4415780b7015a020c1c184f7010e119c1c280f7100a217c433883f0402111c6cf8e05055a388a07bc0b7015a119c042866b100e202c4008447078a03dc70a466b810a020c100866b1b3a38841568e028cd70f14420869910850e1643886991111021e1c1867b010a))) (q (q (ReplayFast.packedGroup 6 0x338c30f841903c6338401c80670d7a1afc39886f714e609b2554c61f03d207bc6748ce319c215cc0608fb50e5a0cb41364a9b8bf203840928cdf14b305d446fc4a519e505660ac8cde8f3f187c3cf48c18ae60d0c2138396812f0be404b8166916b0a743c1805302111e0652c87809097356c6b1821b1ad50bf63bb82fd11bd182630481fa8eef22d4463444d909624021f9c3f3089a16e43bb90a3079911361f9844c916f0d241bd48b5916e22e2425c84b1169099e28d8267017d22561d1839b199d1f5608187d4890f121c14c47eb83b607e23eac2f709ea23021b6c5e106d91f363f586930f990db6279836d13ed1f363f5868b1125113e2f1844e85ab1f3416a87d484cf19c405b80850102099a10ec21f043a355a06ac0d500e9224631d86450b011fae448858d112a1f5434887ea912b02d4391831d15351df63be8d44912322443468894900f18ec4034aa599c215346764aa38a3a2a8627284e090ff21fc34688868f0f02dc05a808501061e1a54ecca70b7232ca54dc32500e90abe17782ae8fb713cc1b687db078d2a66016848102820ada1e9c3d30a22136a07ac083010a03d254ac52502de06122c8c591124d26560c581d292c722c434688b492c325844b1440188020a5248dc5bf132a246a549c4f314412a4606e8030951f01340534a85837a29fe2f1855c909321240184a7d886a10c41124a7b8cf619f40b1426584ca3caa53cc4351e3929ce34e84508ac717842b14a7189ea125a52cc15114b1156e2ed855a920b18e44824a6f8ad60b9a536cf791ee1206e213881a94d7095c10b4a6983b607d2533c14b02a2342a52fc1e505d529760a68d4e94b3052c6834a5780520de2526c68d1131292617981629487067410642659ffe0992451c42b1145290625e8a3f946e28f64998a3b8d1a24ba51bc68b146d28e60a08a2f803228ba51bc69312610ba614082e885d70aec19e418d831a086c1754a3199ce33843858ce4945f00b41bc4a2d91361a4c44c4a2b80f6086c7784a2980963aba2d9c5b30089289e0708120944b011c57747d3808e0432173c2e70fa60e4250ac5db14290c961788324944701140f9444d882e11324a0c057039110f60e08941053a19f421e450d82061432510c66f0bba205a21ec43d0cd9287e1778222943b0f8c26d49618d1a258250dc65b0b5e1c8c36181f48e73015c4e044d58e721352374c0c900b61ba250cc08304a602fa09bc41f068e0e3a069c0d302d204da0cfc213041a067c2e8478b82f21e2a19dc5db0b620cea50bc5df0b6214e40de855c942b14e42e947fb89ce1fea508c5b30e45283e213818b070128260bf8faf00c9215e1cf8e7e8d3f13d476646598c8a18dc164424980721a7c81d40a181420922227c2f110ad023632c844e807b00f4046423d82e608f20e2c5e503890f1e2f083c693c713944f1498589d626120dbc5e3036d281e06c8120881b0bcc19c420982da0822205c40d0cf6102a502c2a90f89280e15987310cd50e062b983811ebd280638b86bb1f1a018a36ac6d507463ae43ab8011000628aa4ffc04700e527ee17a868093ef01fc04284109093269442449f58c7218ec07549ef89d627ba163c6450c6e0b1a2bfc57f0c91080e1798202916f0bfc45b49f18a2214ba4f7c14f017d268e1b989a2836f14f40db855c93d7015408649e7851e26fa4f2c47d069d251e333894693c7143c21f49d99bea34a410f8e26844338746f482211a2d270604289c0930b04fc4c249d78496084a4e3c9c70d01099e13384de93ab092c10649c793ea058a4e0c349006126ee12a82169297048416445018c9a140432688491295195e32b84e08a030a1c28049b9859226c607286488ef71dec74248498cce21224d7c0f9006126a6144828b0061268e17b83651345269614689a4934f26e44d884fb1355269614780309347040c15782a3051200c21e2caeb078a2cda4cdc10305492436333847f051e1922482c6470589233e46f893305aa22d217ec2fd119d16fe2df890d0a0624124cac91709f6242a4c9c6611319037606e80df0c91263614782c4931313ac26d4985890613724c1c9010d1a23f24c0c68d132925fe4bf869b0d2224c24bfc8dd0d1a237a4b4c02512d125f6476868d11dd25ee6d683a3192925e60fc86b103e925d62c98b7292db11bc2368b1492d7256c14e4969802e0434460496795c61a3456f495f92be2d1a2a9c5530909250e4a189a292cb078c164495f8d1a2d0a2a1c0b30a3d117622e8455017d15062a0854292bb0d8424b47058dee1c124adc1b3037e00c22c3c5ad0b0d1d0e3a1845a907b20f4347869916d124961ad83591569217e1ad83591565154e42f8552909f213c4928b5692b313f427f8b1488e32d142388b2c8b7f13f427f890288b714d42df445388a6116a4abc35b090a254e42f855492a31a3448d494f82c2058c026810c929b02cc28e494b88fa3a4a4a4c4312119251e23e8648928b10ac84649438d1a26924a0c63b0cd924962f58b4e923f10c41f445378a6e157a386c53d036a15822adc5b10ab5195e218851c8cab01fc04280ad016e1c32329c6530cae195451748db82420b0a465c8cb13de13ec4f548cb89fe13f44f348c1810201fc0b2486f90de1042451c34907d1160e33281db0a6e169c2c1465b8b56196a44bcfcf077d2236026809e9117) (ReplayFast.packedGroup 6 0x10d4128860d04c616dc67586ef216602fc6728081031e008c66f46ef80ba33740bb86cf812233a2350c42d019220a2310c07b04361a8230ec1ed19c118061fb84648b47078c670454d89da125a284c42903d2079467a8ce719d21864196861d0e6209b2108cc8119d60c9c1dc8ce10072099410c821b19ca066436182110aca173411b8cee88a30aac67443ff8c3209b21dccceb03be339c19e8ce9064e0aac45c4387883200e41d480670d7e1bdc35a871f1e0e0e1c67b86170ace11440c0907b19de10c467984ff0c010e1e20c80390752019c35f86f7086a33cc3108fd2869707a40f381e30af632046748ce719c200e41d180670d761b7c1a5843519e605bc1968c1a8697096c308433383ce339a185cced0686168a184c1e503d2339c09a8cf485430e843fc419b833633c40bfc16b08320aac19182a106121bac7a581470dde1bfc55782db05ae05fc0a980790d5d054e0a986f91f320ccc345830a861305ac08a80090d5d0a860b586df0a52061211fc2ab0316073438b8fb51d721a0c004811483370aac0b583b90336338c0c581cd0e2e3ae408c8499093e33cc295882e83370324155832305f6068c089854d19da07940f48ce7067a08fc1c3864503360b1c150897713a6086c0d38ce51426094c4028210847f0aac19181a302d6086411f850903fa1cb4394872f1e961cec3a886df0da20b5c184834b02fd0e1e67a82ab064605ac1ff8387142628342ce859f1fde0b6c371872e870f0c8c0b581db070e1b146724387843628ac4c58387131d0ffe0d188050aba1b3c1ff8ce508ca1054515454d85560c8c17d81130f620b1c0f4835106460bec0d18cf50abe0e742a68a8d03ca0cf23d8c1e5067a28340f4839d19e91d361568ce88e03016c041881283a702f434487b119e5003e1298ce500f60934673825b19ee02f420e861f208a2c6c3808f0f0bfa18042dc868919de33cc28f84cd09b2337c06882e30279002e0bb82b100161a0c7d48fb5001e074a005c00900161d32134c61f04b209546718ce50bf633847b88ec104d12bae0b5816d15d33374573c2bb19d526c607189b08f6b1ed40334823819633c420c80c7190205ac03d80cb19e20e8c4114ad984c633da56bc5f919b9048e24c849f024505660bc817502b12b562db821695a715943084acd80b6031c05f4ac987462ad62958cf0941301e40008cdf14122ace0a48140956305b43924aaf80f61a0a556c60d03c616dc5184aa99dee3392552c42f0f6314ac28e45718a0e097467b4515865e15c21fac05f17422e7c795806319c200cc0c8803b00620cbc6764341882e01f41fa8a7319e607c4673851506821a0a28ac16b02d214521fac41700fa07c467383f50eeb1a0c0b7816b02d233cc28accdd19be038475143f5882e0d1c7c183910aca01f428a8cf302de149439287750eba0fd430f80b10166184467b45159f0604dc24c8fb5068205b40b5816919d6337466f8515054e0aec67187c50f610d061a087b183de33821a0c07d082e3ed40f4834119d2338c67b8a050f6233ac2b2826294e701f41d08cf5073633b420c816f0566117c53980b3076929ce0b7807d074233d40f88ce7083207bc0f4834119c233a46718cf7031628147808ceb0aca2072500c18b083202cc21a843319e633bc03e816f0a4a3c04392856b0eea33d41fa839b076a33b24d6c32d03090fd620c844b076a0fd20acc15919b9247e10d8ce48247048c66e4507884a141c6794883918215cc44148a383e2339a3fcc62508a10d0655483408de31c0c67b4269843609a22d1c56719da2a941ce85590de2168a3d4d0451e0204ac00983ce8e7b01ec80746fd82de05ac6798cdd085a14ac1c0c4a50a390c0e50086df012205fc66e8149047601e409d8cde84771c9478086b51e09074603d807d19ca33bc215861a809307447c58f15000226b2002c04901920014109c39900e500160f78cf50c32109c2b986fd0f5217f42db86010e5a032402d826105ce09b41818ceb000a08ec6798381085a0d1c30d821319dd1bf62b984271f063ed41c8869780263d7a2fdc13519ea0e542d2c1ef19010e561d1881a8427084c640881b073e33b412fc3f71145084e2158ce719ca17a40e5808500b603240f78cf50426097c05f4213884e0e54679816f04250e5639e83948a0f107c20c8cef19e2021437443958ad601ec30c8427123d073e1fb8cec800b15a400285b70476073c38d87690c3210a410986010a0e0e5211dc6190312004c0c78ce504aa084410c82690e5a3e0c2ac40058c3215a43e6823b0bf610742148cf119e61694002818f19ca09543748c810ff2019c0e886bd054e1cc47dd831a8b4b18642b481cf0e363ed437e872d0b4a1a5c13647f98e361bf434585a4842718642b4891f00f6002c67287f9039e095410c871b04261c042db85fc923f3c043508189031e08643668ce490b305ec0b98cf309b2337a39ec16b02d2337466f80e10cd713644df434194e6320209ac1350a46187c2b383a108320d043bc87a908a21a3c30043418c3e159c1d0873d0d2e169209ac5670742187c20c872d0e521ccc7c1871f0dee15641ca81350c0221642288341068e13fc2db83f119de247c679431999ce187c1d18a7319ea33a4555873104da19ac18c8cea95571d9c35e908f0ab10c6640d8ce304b20c62539c3a31036)) (q (ReplayFast.packedGroup 6 0x3e093800f022e038466e815304a609641268ce519d6339c228818c82a7054c67b807901c233740b88127001e045c3578eb9019e00ac0ee82a7051e20147d4878b01d633c424c8cf3090642720a9c07901c233740b88127001e045c3578eb9019e00ac12d81dd054e045208bc0e1003e00940158415084e109467b8cf304b6077405f828f01d6120c23f8542801f049c0708cdd02e201e40078cf702a61be421381e319021c9467086b51e55003e0b98cf1001e09640708cdd02e2033c00f80250af610bc67a80bf0f62032435a8f2d022d05ce0ed817319ce003c0708cdd02e201e420c8805056633dc398857b19ea1894136831f0f3505ce0708cdd02e201e40b98cf103be20140f28ce119ee00446404173824e038400f802501961bfc0f38152801f05cc67a833301c233742b28ceb02e633d42bd8cf701c6109c0b880790566051c0678fa90932003c24f8cf30dea00ac0c68ce503a608343c982190bbe16dc53e8603084e038466e817100f20bfc135861f156a14720e9c0790411063603c82e30411003e0b88253001e339467881d3047905ce675812701c2337400f80250b1a054c12d8173082a106405f8cf10f62032c06486b519ce3cb436882a7042105ce0708cdd02e201e406786af1d72038c08a415393ea22442c0864301d504967d1806681c703842288cdc811f023c37940e181c6049467b825b19c6038412b8ce504ba33ac77b82a919d10386071812519ee096c67180e119be0974675825719ca0b8c0c78153017a01e4067802d0e263ed44e78f0f0d06082c09e841f0b6e0632092c2130e26038c0928ce7049a338c12581728427038466f80e3024a339c1278ceb04963394171824d19c6063c0a980bd019e00b44e78f0f041604f42db85b9031b133481a8cee824b049467180e119be038c12c8ceb04a63394171815300f2109c1598731064e06341ff8380824b084c679842902a6038466f80790d063e0c159845f0ae63d7c7c58013054e0e5c24c81248427109c0a980e119be01e42b983cc82e7401c672415381c205a466f40e381c633dc0b98ceb02a6338c0708cdf00f215cc21381690719038e1098611173e2e8407180e502e633ac25582bf19de15941e442bf8b920afc32444ab8426183a1e4c17319d6054c67180e119be107c1e48cf302d201e41e6cf8b054e20621e4c07902ea0e368318f8a857f0afc18e4213879a33c40a98ce3071a339420a817319d6038466f8079042633dc21a8cf302ea0acc22f83c88427063c20a80e119be00647af85730e361cf43b48175042633cc1a3843119dd0f361c68ce5082a02cc0b98ceb02a6338c0708cdf004a08b42168cf719e615cc0ba873c871b038466f8169082a054c67180e119be01e400c82b30d06411422f8f8302560bac67b838d085633c42b986970427105405983910e8e084a1c6c0e119be01e420a815319c6411409582eb00560e3410b4213842632021c6ccef19ee105403c904502561a0c7c182b30dea16dc1c684d119e610b46788573068e17f41c8844507990e3620a863c85d710540158435086633cc67784d1068e1f720b9c0e119be01e4067802b02e60bac3728efb0956105421a8433208a33cc677812b09a2188c1a382e3071a0f3a255c6e51df60bac0708cdf02e6054c671807901ca038c0158ba1173e1f1c2b2866319ca085c25585b70b9a33cc677842509a21ea2331c173019e00b40c782e30e7a3dc409e841f0e26133467789cf206a16dc10544ab842e172c2e686490cc62a8c255851e8f8f184417543e9a06a0fa427484dc8dcb0bac0708cdf02e601e40a98ce30d5e105438b802b083e33bc30885651ee23394285c5cd042d0e362db821719c90bae67b80e119be05cc0a98ce300f2109c3418f8305d612642b987d1072d0bae213812502a6338c2b980e119be01e40b987c68583109c39e415382a6076c0708cdf02a60aec675817319d2038c0728ba1173e0b0432482a700f2142c67b82eb19e210641598147064600ac3698ce50b9629aa175c0e119be054c15382bb19d633a42858cf702e6047403c801f004a10bc05f8323019603241758c8111b223541c683891e19142e0b98079003e0094015842705661abc0a387310dca2014678850b017e032c6738f1b06460864369820d19c9142e678842702e610ac2168cef19e61344344830f0d3a142a402c4270612320418c83a303ce3e1c2b38cf482a70394071802b03ba03840a98cde8fbb2b541e74153973e2e842be86f902a6320237cccf7084e01e437c81e919ce33a467a8169065a0acc39883fe82a72e7c5d0857d19ee109c2b28079024a198c324857919ea0e9452c8f86822f1f7408b8cf30932147429580cd04f2054a038c1e5019201c46738cf10c4a0e8447647b199e2032464083a500d51cee01c880e8237046c75d81368aff0e8c5398c808afb15f42bf463d868e0f3a1c0cce103c633d2008c25b0072079c67a87cd07520e1c0338a330d6a1aec13c8f071e5a1b7c1c08cdd02a600443978610870333a431e8ceb02da0c8c54a818519e614841c0463d857618f20a9cce902d604c408a8ceb054e18f205cc6bb0dc61ad43a88177064602e416d815305ad1cbe2b287468e3f079c67a441d883a1a0a37fc2511fb91be60f881e50b09008e01186ef83ce338a011c1f11902159420c857319ee) (q (ReplayFast.packedGroup 6 0x14e42b0409d8072206c0338ce30d6a017c7d882071036339450c8ce281231c0c03e8cee809333d41db8ce9021e339c67a842f012202bc05880c9190203a4671811719ba0274672812b009205bc67984a515490126196804919da00ec202806280930a9c0558ce10326002c02b89c119de107c5698048825733a46408ce3022e337408cc00b0bf102760878ce919ea02440648c81085e03a46718117013a337208bc2ad0e9d027603d800b1d4617e404e8cf281d302c42bd8610812333a4217846908ca339c2958cf3084a05bc196811919c6045c2b2809101d2097412b8ceb19ca0aa43a48aae81d3183407480be8123016c02e8c810122337208cc05f04b615ec50c8aac822f0cb439e830319ca1c04640410f99ea10bc065810f0aca07c42bd8c8119c616b423284690a5633cc212816f035e33b41fb8cef00fa08ea087cce919ea10bc06581e719c6056c1db846508d214ac679816f03e232040488cdd00ba007c074c0f50ea612f42da40e780160b82071c32107fd0386067872481a30e942ac40cf801605dc0bd8cdd01533a8c679401f81961bfa007cc81001e007c05482510ebd007e042801e801f003c02f80cf19c502a66408ce701c2338c0688ceb01ce14ac15383271902003c054841517422e7c28e851b01c61264333847b19be046437581470e621b4c672876f1485039e67583271902003c10883b919ea33842bd82650d86247a068cc8101c2338c29580d101c7162400f40d1882a147424c800f001603443ab831d1d720ad415e86bb07e9038600780cf8e9e1f24153831d19d5007e20f8cee801f096c12e8ce30f9233aa005c00f19be002c212841f083233cc6778cf10a561622005c00b01c633dc0b9801f01c23374067816b0509038e0738ce30ae6007c0708cdd02d61f62005c01f01ce338c0708cdd01c603a467b8573001633ac127825519ce33941348f7119e21c6c3b48423118233bc74a8cec81d3007c0738ce301c23374067825d04ae33ac6728177056231c2071c01f01ce338c0718cf3001e337c0708cdd019e1364677807d01d233dc12e8ceb02ee0c32074c00f19be038c67984d919de133400f80e719c6038466e857300161b6467585b904aa339200fc0e119ba05ac0738ce3025633ac00f825504ba339467b807b20d5007e24c801f01ce338c07482a7025633ac0718cf3021e039c671802b0e7a3c04672818b0d9a0c54670822904320c7c7788ce6821f15942b98ad881d312640718cf301d2043c67b8173086a2b4c08b412b81c2337424c80e719c60ac4074810f19ee05cc3418fad1f6a045c2b5838919ea1f1409285a519c1045e0738f8b19c5043e07480e719c615cc7c5801f81c633cc0078cdf003e009403e8cef086213642a180be81d3038c679800f19be02f4074807d19de136428f40e981ce338c3418fb51f6e33dc12b8aa881cf038c67980e704a6339412d8cf700f6038466e825919d605dc822812b01d202f40678ac1050903a60078cdf099a13643ad8cee81cf003c66f80e901ce038466e80cf00562e845cf8117021e33dc2be817303ba0a9c0b58fa8821f045c08780e119ba0c2436a8c80822f043c0078cdf01d2039c0708cdd019e00ac5d08b9f022e32040b5830919ee15f40b981dd054e3d0208bc0e119ba126408780cf005604f40b58116827b0e8c0718cf3001e337c016807d000233bc032843109b20f9c35f851707e21bdc290844a822f3d048228f13054e1da4003872f03b9043e0718cf3001e337c0708cdd005a007c0128cf1085a02fc0b580c91902045c24c852b0a2e133426c8cef00fa0d1c58d87251e26428c35a803b00720f2c3d88ced19c20fc40878cf4822f038c679800f19be038466e80cf050a203403e839f19de33b426c8e9481c7038c08b82a70622339403d813c822f045c67180e304b2038466e8179093e003c66f80e901ce033c0158ba1173e1e2c37687691f5201ec03e800d19ca33bc1cb85650f2607742e782bd0c91038e67580cf01c23374071878b0dda1da47a5811719c605e424f800f19be039c0158fa9155e0034672839704a615940b981dd19ee0fec344885a82e700ac03d807d19ca142c677413d81c233740bc849f019e0a1208bc0e119ba05e424f80cf022e33dc142802b00f601f46728cef0b9a29aa08bc0e119ba05e424f808f8ae61f62007c13d19d6045c673808f001e338c0708cdd02e6141c64090630e9d05ce09e8ceb022e339c047906300f2003c67180e119ba05c408b87f102e504f608b8ce7001e338c0708cdd056204f208bc11719ee003c67180e119ba05c40128251031a2b343678c80831b045c67b80e119ba05c403c8415086610d4217904519de33cc6788769068e127c2bf838e82e7038466e8173001e1d34671417399ce023c0078ce301c233740b985070e9e32020b9cce7027a33ac08b8cf701c233740b88079019e3ea424f815384c633ca09ec08f022e33dc0078ce301c233740b88079003e0094015813d16360f0c0c690a30932127c6728cf305d6085c05f85b70b9a33bc1a383cf099a150a09ec0e119ba007c0128415083202fc67880c90f923202047c11719ee003c67180e119ba05c4067825d04ae33ac67282b105c6023c0c6813d084a10642668cf319e214ac7ea411781c233740078ce30e9a109c0708cdd02e201e4007906519c5) (ReplayFast.packedGroup 6 0x2c0c3839908d22b24679816f1f161f641538122817702e40118cf1017633bc0608ce52166017466e8005190205ac09740c1817633bc678801f19ea1bbc0118005190229b483d40bb99e202e40428a3319c6008c20c800519020e8c0c340b98046007c05e80bb016e33d40028c8103da079c6708ce3007202e467b80c10e363c543b486b501ae33c43af842b19e633bc3ac842301ce337206bc3a300cd02e60028c810072002c024843519e233cc0c083a302460a9c09e4023803e33d40028c81001602e467181ed19d2338401c81330ae615d42b7811319ee01241988cf104320e8c20c8023022a019c67986b50d6e3c1c78a871d0db628140d58ceb0526056c2198cef00fa0d1c09b82490936127c09186a30c5a0a9c38880d71dee051a0adc57319ee09442b28ba1173e18342ef87c30d0208ac67241338266044e00f80b919c6044c678831f000a320467a81ed19c200e41d1802300ce33cc35d86df152904ce33f867b000a320400f8cf503da338401c8ce90172338c09980bd082a044c678827b0432091c0fe85730aea15bc1d1802319ee019c08a8cf308661ad435b8cef1e0e1c7436d807d068e04dc0d582490936127c14986a30c5a1c4406b814788b613441e74133826633c433f867b000a320400f8cf503da338401c80b919c615942b983a3004633dc0338cf306621ad41238f0721661c0c02e8cef19ba127c09b41338172338c00f8112822b062c01c8067035a1b9c35e4113809215cc67b40b98e3e007e0028c810f9a044c2b2811519c6017c05c81df19c2159c67b801f026504562b5811382261f84089805f00ba16344038797022904f64ca80390f690456089805f19c6017466e8ce9055a1f3a089c1130b1a04542c287cd027a28ca08ac7cd000a320408a8ce3017204f60ef8ce1000a320401c823719de10ac099c38719e104560898cf7000a320421383a5030d044e3e680051902007c1288cf1017e0ea42198cef20f61da435f800500d63202038c12119b9001608a8cf50f9a00146738071159a10540f28ce300b6044c67b801f086a33c467983a10ad605bc1734113822a33d43e6800519ce01c4566841503ca338c0f58ce10ad203047da877519ea338c2b485e90b0a10ea038c00519ce0794671811519ea0944127824b19ee33ac672856902da0b02002c07119e2032408a8cf50f9a016c00581330226001467b842f017e096c12b825d19c63394675807b031e3dc4193816d1e021c5c20f84250dbe33bc679818302921fbc66f83fd19d100160388cf1022a33d430c800505a60c2a002c07119e207840028ce2822701c467881330a42044a099c0c9022a33d43e6805b0ad6159c6718cf704b63f72089c11319ba01c467880c9022a33d43e6805b027a04cc03d807d08763394677842b017e286412b8584827b032408a8cf50f9a016c0058415084a109c05f8cf319ee096c12b86a119c633941cc83af1ee20484676871b09321da44004133826633ac0b683270192045467a87cd00b62ac439483ff19ee10bc05f846904b60e641738ce28267032408a8cf50f9a016c0e8822d19ee1864213813d0e561ca4851872502de05a46798cdf1d3210b42c484cd0c3633bc3ad8ce482270984674832d026633ac19e811303c2066c670411399d233ac1558113058622e2099cce902d601c467880c904c2045467a805b03a204cc67181f50ad60ab400285711f1504ce02d80c903a2045467a87cd04b21ba405f8cf3085e142467b40718266338c0a38cdd02d633a4196811519ea1f3402d813502fe33dc675815b0a4a33cc038822682b70e8420c81850e0a1fe20a3c13319c6045467a86250016051c2fc82bb19d63fbc39986f708320a82099c11519ea04cc66e814702b504f609e826c82b710641d0856b0ff21de47c18fb5060d04ce08a8cf502d610641d08a6e822b04cc66e816b02b633c40f881e903de339c6718ce119d20cb415687c50e2e3ed422f8eb90dbe1cb408a89ad04da002422082b282b716340248cf7077604cc66e80c90d4233cc21481ef19c205ac02d81e919c633a415687c5047e3ed467581d10d0504ce2c68159093204cc67881ef0092338467b82d303d233b44418ce28267002c099816f02d233cc66f83410cd633ba0acc00b024104ce4518ce9068233bc005813319da016c02589c108322e845cf832d03de048467084a7094628ac0ce8ce4828f002c29280a882671064005839b06860ef40f781210bf2338424c82a7071e1d9c7c18ce908be1a0c19687c5104e297c671412599c60494670818b026633dc7af8fb50e5a148c09ec32d19d1049620a800b0bf633dc219843519de33cc03e83470afe05bc17382b30e4a1a0c2b5845f0d6a3e0c67a838f02460a9c09285a4826710cc677843519e615fc03e84151402320401c816f115d04ae67b843319de10d4679857f068e01f40c484150016072c0c8819919c2339410d81170c420acc34186dd0c4a3b5c7c18207071e0e442dd8123093a126c24f813319ba0b7c573411782b2043e0bc817b15d102e6519801183be338400580110d8633944118ad680231c7c0658cf119d22bac0ef8ce100160ea40358fad0172337415d8ceb0646282420e801119ed02e60658cf10752077c670806b0d6a3cb467482a70072208c3688ce50172066467582750d9903a615385f88157))))) (q (q (q (ReplayFast.packedGroup 6 0x38625c869481af01e42a48e910036041a068c2ef0671033e1b4856280830154431837a807f00d401f80411941030600d802b021102ee06b8419130d02e60b1804d02c102a62ef87a2800b00142cb80a90b3e16645ae40a98b2e02a45b340af8b5a07ea054c54b0b2e25d204ec02f041a085412b860a812f0d6c2a7409186de1fca047c2ef143e014c3c1407d8826103c1a4903480f300b400e810680ef19f419b407180e23a1430c8e5080e3185c30f8e5280cf13ec5964065962613fc5984063966a25645a2405f85e6050202ec53f0a7216d2024c1e7066d008e4c08998803f19bc53c81a8802719444fd40118bc61582007c2f7069900361ed832a8017191431b82c480131ddc17e8301060a2322003c2ef0f0500162ca86ad0b362b7a001c4b10c2210cc2eb40018002003466e80050832109c2128cf119ee003c6794001801a33740b580010012338c003800d19ba00146408f130066000c01d80391e8233b467082a7003d001e003800b00f601f403c8ce519de337c0cc81410d9a26fc26b80968013003466e8005190205ac3674001800a32040068cdd19d605dc000908b19c50006008800d19ba33ac0bb80051902000439286b5001233b400980330072338400fc191000e02c405780051902002c0ee8565138233bc0f1876319e9004e0068cdd19d605dc0028c8100023c4a004c005190200ec009400199d6003466e80010012004c35a8f2d026233a2009c00500c63202008c00d19ba33ac0bb8007015e0014640800b054e0044671801300f601f40048ce519de066400f8ced0e721cec670401f8026002400082a7001a33740bb8007000a320400f8ce7019633c41d386fb00c9007e009807919be0024153800d19ba002c1938ab31391004e0068cdd02ee001464082a71ead00460068cdd19d605dc002908b190100360088ce300263c5408c82a71dee339400682290f8a3382008c00d000a32040ef8ce10072001c0028c81001a00442b280cb19e2056424c81808027001c00680cb19e2001464086b507c9003600680230d6a3c54783801f19c6056424c800b094a33cc212838f002603a40e6400d80461ad400f8ce302b212640028c81074633c402484a5001a33ca011c01f19c6056424c88df084a05bc0028c810fb2012467883a30045007e0ac8007015a0014640800b0bf2199c15c801f0d6a0fd2011ca810002035a00fc0051902339c00585f902b21264783801f19ea0e947518cf3084a043c405401f801617e415c81590cce12645d08b9f003e15942bc800d0c9212a4679401f8ea2002c2fc8ce9057633ac19082a703c633847518cf3084a043c5158421061e339467786890de100362128f07072e00340b78724800f001c67886fd0016007c1708022809315cc0244023803e0174011841f084a33bc02f8cf28047001c678802319c61f6404780498ad6012467b405f800e33c421680051902282c02f8399073e2b240e7846280bf001c678802319c60014640881b19ee012412b856b19ca3dc438d8f150ed21ad48478392803f008c671800519021b3c66e4007803e008c671800519020e5409283a3083233dc0c38565000e33940418257017e017466e805f01223c3202fc17700ce33aa003c02319c60014640801f08320e8c0c38565072a33dc092800b000e33ac12e805f00ce3374364808119be05d4054406782f2054a02fc07b0832001464083a31e19001e0118ce3031e01ec20c800519020e8c00580070d062a047da8499039a0ac403840078832001464083a30046338c005817719ba017c0e6871b1e2a1ad403380070242126403b405f82ee33741538a9a8047007c13080051902008c12d8cf700be0c64678405f8046007c02f839904a6339403d825919d6096c67b80051902027430c8cf5075a33b4213803b019e22ba04ec25319ca0964675809d20fe01ec070409d84b6109c67b405f803e008c02f8cf5000a320412c8ceb04b633dc67480e3074a1cc4555405f8046094c672807b04b233ac12d8cf7003e109c02f809d19de097c1a483f71d2a16dc50a837910b2015c1598ce11dae081a04ec02304b233ac1298ce504b633dc00f82610b72078c67483211461017e011825919d6094c672801f000a3204676803b073e001464081e300ce33a467086bd0642086c354402380be008c6788a0b19de008c678805f003e001464080b919e610b450c80bf19ca1f3467a804919ee16e405d8399013902ee3e6804919ee33d4216801f000a32042348ac9013b02742d140b9804633c40028c81001602e41d28cf5009233dc05d800519020b2c35a81e31e56338205cc41f00fa008c678805f000a320405c8cf5022e22bc01c85a28177043c0bc8ad681730d1c0028c810f9a02fc2178cf701a21da435f806a8047017c00f80051902008c67a87cd0c4a0ea405f8415017204d467b812b086a10cc0ee8cf319de0a9c087807d0176337415d8ce9140633aa05dc49f023604dc00187690d7e035a05cccf50aca001464083a9003e189409a8cf7086a10cc6798cef20f63e0c3bc875c8047007c130800519020c641a58cf6803f339c00f8cf50dde007c67a80bb01720014640802319de039c676839f003e33d405c80bb004633bc0738ced068601240608cf681cf0eb430040c1941e1872011c07d003e02ec0248cf7084e02e401180051902) (ReplayFast.packedGroup 6 0x8ee1778ee482a31edc0a841858476061208ac115066d015602a8057054910a67448e3b0b723a0a211c3a31d0d0fe63468afa875b1ac4039810505490abe17784230a560cfc0f682af15e2088c32386450512047c06a83ad0ff60d3c1fc894488470bbc24985570f06179c03a842087f70fec3d98cbe8843124c173c36105cd107e34c8b1e879b0f34033c0d105de26f2031c06700c51076498868f12311066322834e882f0cc414f440f9ece270a204c68d12451016346890a88030d6444084f887ff21445704063963a2d5c281806287eb1a641fa406792b2019c03143fd8d1a2b1a1fdc3a3073632ea1fac68f15c10fce3478b6887cb1eb428e43d393422bf41308a62853b0a7414f80531d550f3e1ac8953107d0f363918661050e287c17781e301b10f2e247864887931a6443543c78ffa2b721e1c68d12590bf617e82e108e504fe09f8030877b19c438442e785ce0a7a1d4c84311a5084610888fc801f07040074363878e0db41b187da85cf191c1d4400f85ce1f54007426b8cde09aa105c67b0415064e23b81928777105c1f943b9850e22d205dc3a301750136026886e876f169c29b42e78faa0b9a1d7c5e10ab909be13781f486af0d641ab88f085ef0bdc4cd43ad86620b5415243a985120cc404882e885270bbc323847908ee0a4a0e3c27303f506e6278820301b62922007c103001e29c40e381b8846708cc28241b18b222482050c01b036202821d3c60903f1019603284fd108d0e5e08f8111053d0c5607f81bf03660c5207fc2f700860a9407f82e8862b0bdc13b82e9053d0a8e14482a285030a0418a41b983720ae2099c13315110e561b28289066109fe13f80ee872713940d443918d222a7a1c7c0b103b225e21c6c34f05c10e1e06e8108870713c47664381840204b46e4436f84e609a20e1c1db0e0d06d60e181b500610d9e31f89eb0abd0d8e29d853d0661091e1b182468583193433785391219043e160853b021d0d4e748890c8147006405140b98172028c524419f833e17521a6c25f14721fea06cc0d90591014602881668697193c33884750c910d0e023849681b30a1c09080d9053d0cc60828330865311d41944341944e0582199c7a711b90cc607e8030865f09e419e432d8a22136c0c8838507ba0f8443843298c9e19c444487bc8307060c4a540ef88da03bc243424785c2091a193c17b09fa140c55d432384e6288c430401389de004a190c6a712cd0c663028607017d0c5610085c08623193c34f4309861222a2075c0eb012200c2187c0930bb105964df8164861b26fc524430b865e0922184c2cf11750c1e0fb80c703e90c160fb81f50096031e063807285470304151430384f20bd212ac0c30149092612a8248847f095411f424784aa091a0adc25502b5049612a81248603095450542ff84aa145217ec25506cd099e12a826685eb09542ff42eb84aa27ba087c255021d0ba612a89a885cf09544d142e384aa1172170c25513490b7e12a845285ab09544ad42cb84aa207a160c2551d2502fe12a80be857f095422b403184aa00c215cc2551d19004e2f280128567069c08c42b18bca1e8a154c2f309ee2882150c6991495098e1778273067d08c60538231009e02aa09ac13508d500362ee83db001a175429f826281e713a41ed80f309bd0a6612a823f143a00c2049c25501250a4e12a896a850b0ca42bb427784aa03fc4d7427593620482136c39f1c2509ae2ee84ef07d509a6179833e801f040c007864714e109966f985251be109861008742827b0d64299813c84bf139c21c425b8a1e0e0a12ac7e50d1a1fa2129c10305ee29c4128c647053d066e440855482a3066c42b8cd682971df40a8814b1a01089e465822713d9092e33c833e829b349c0a68dce84933a3424b4247928e2122120cb6b0d1a2d9a11fc483090200c211ec2f1067d007e00f8020802314e4008423b82d205ac64742378a561182116c84f16a108ae36282d90589089e4f9850313d1087627e84fb1579086e32787be80b7016c0238a90843322841c4889e842b15141f185d884271c9c70d4211913203bc458420b8c86171c270420992e61a344b74207843a00020fec6bb04ed04c617a81bb054904be098812e812f0d6c440809683a7103c3fa8408802306f400841a18a8e068203ec67f0cfa01f20e8c01714ad073e096846f09aa0ba20e6c8ff113603bc45941af823e3b3c0a041ad8b5e2a120d5c14113c504ee252813b087d06a60a084e083370e8444a419987ae2a62095c0cb025505662f28158815319bc054419389e625720c8c4e507a5063e29c855a81a7052c069418d89de16f20c5c4e706a506262ed84ce830f16bc21e40c5818a10020c1c28f1371060600c858e82ff0b543f3417b95722b0c27f8abe82ef0cd434041738c72200a0adc10101f6150209ec13d107d05661b485b110b9033e2d880ce82a7076c161414793f21a344fe413d8e961dfa09bc5e305e209cc120413586ea0dec0288eb08233154439b811882672d140968970826304c45b985f316f104c62f685ef16dd04be5bb8b7f0bd62df2095c42f08d104964f783e1017d048e2eb85d104ae1842020c4930081046e02a849315ea043208cc27f0531045e2d78722822b07cc089c25903b9043e14385008157176c05540e9924a2adc1ab8ae481cf0bcc071c279067d)) (q (ReplayFast.packedGroup 6 0xc540718947017e1514289843f070901562ee80028087003c082850d143e132c11d8722801f04140078269081a093c02b877105de0c540718043005a11f405f8ed30bf2144c3e04043820a003c134840d049e015c257877105de0c54071802d08fa02fc2fc8513070a12b417183010c6e0dd44f2400f81aa003c08282ef062a06ec139802f05ee0152007c043030e0414021800f0995010e021845a80ab0454265404380ea010c02a805703da1d942654055820a015c17784f50206094c14f805501fa0de41a4827104f20a2c11982eb02c9010e08280430c760bbc02b807505ee03fc15284cb0cda09e4138865b0b1a0a244ea86450c8e03b435280bf095a10c421a85d9069e0d4411683f507fa057a116c22d0d3209843468b4a84c30f24427840107a508b60af83f310761004434415f969208b453a89b704c22d42082c45b00ce057c02b84af0cce0a1c50f82ef053a077c16440d1820a0342150c2a1149d0a8e34c8a7685270bbc22842638846336a12cc437017d057e02b82ef02be287c14386670d2a12cc391829d12c9057e0af869500ae197c11d866c82bf1a5402b84b305de0a940af8017054604541388279017e09363d680d080bb09341cf805c849b39bc1d18cc4844b299c52e800083ff0e8c1cf8d8083bb1e3c64541cb9dfe10320e3c4091241041650f8efe80af015c0828269038e287c0f68722838f015c0c4c40d1dfe09a2082c05704d21034263850d1dfd03f63ea810305cd036628f852e811b23b4470844711cd01761cd8cc880af0894177805701c60eb202bc22505de0234156808d00ae08940e081b300ba03540e8800704d61774198405d80ba0bbc112808d036603f406c81f900aa071c02b84170a8a041421c838f0d82175c18e8076820b00b433782ef0ca20a1c0c482fe81fb01540428349082d03660e081ff044a015c02e808d03be09c413c80d901aa0bbc0d98055082e0d8407e80050a8a00b414983210452175c2ec867b03520c3c2698a3708de1dea07ec2ef100e093206cc08d044a124c003408d80ba07fc02b822505de023450f8af1054a07ec0fb80d50c8e0a24190810504e209e420b81dd04c60f7c1ec846502a1023602e80570cde08941778651034606fc0d980d903f20abc21c8007050e023407e808501260a4c3248189857a0cda046c1f903960624193807f015a02dc12c846502a20232193c00701fa0bbc149841701260d3a157c05d01b206cc0df805703fe089417787eb01aa0a4c20b826307be0f64219832684c714fc1a740d980ae03641778225036606fc042841707be01741ec827908ca05440ff832081b3077c0d981bf00ae089417780d901aa0a4c20b8545069d0366177800701b203f40908287059205cc31b8787069e105a12cc5dd08d9071e0dd81c683ff017402b822505de115c3368259037e06cc31c863703fe117c131841680bb017411282ef04760ab624982a483b3110c48c844511e5017602b8225055a017411d80ab0b6a0bbc5788289054a041450f80d5082e18ec323866f09220fac0ec834f0b8a162a0ecc0e303ce0762156c057044a0bbc11d8a1f15e20a9406a86470c8a0a240828417022a098e138827908c60d3a12cc2ef0cda18ec126c493053d015e11282ef04c60f342768057143e2bc415280750c820a2408283eb082e09341b083950bcd093602b824d03e609c41569061079a098c02b8a1f00ea0bbc11282a5020a2bc4144841701c609340f9827104b20ab415784ed03ee12f4322863b0b1616d41b189490a5d0abe1ee80be855b015c1128af105de098c15281050c8e287c03a82890832105a12cc24d00ae0f3411284ed15e219041f581f704c60aba126c225079a015c25e82ef143e0934156833704b20c72156c1e7064d09361e6805715e219041318289143e01d41778651067e0ce41268113076e10fa128c2ad030b25ec1cf87ca80af08940c28263079a015c27682ef0926001c14f80750c820ba421083eb06ca179a046c831106a20e40468832830b0f3411284bd04760c9c131823b044a0f3425e82ef09da09441ff80fd0a420c7c3288291067e0ce4065824f072e0c0409081c103be018421f8185106a1a4c41b41858f420612237c909122a140c49943ff93220cfa1e6c3cd09910f1e1ff83c6882f0ba420b44438886112447a4331892a0d8432a833084a3094424b446d89e61042235c4ed1d79112e17787208867038c232422588b609c41128a1f089508961128432830b11ac0c287b91985061616e876d030911ae1cf83a5080508960f68723098d07660ec8225017e1eb403b41158cb60452112c31903b20894231c3df017d117e391865b08710c3e232842f060202dc18740038006174a12bc257041911762e985d5010a024a22dc2ef067d115e336863b15e1114e47488e311c2255c47244039bb234c42018cce887732c46578cb3192210ec2b38b2488a32bc4144811485af0ab416b425d9bca344410f8e00806f00dc12e444b863a03421e1c3c31255110634985a085af0b5c3d5873f19261a1c64e443f8fda0b8c2f3443d932e0804528432782a20c8206cc2ef050e199406c426d994a0e6c650425d84da32b210ec25d063905ee193817b043a2b1a136c39b195100de1d1826c806b00dc01a800087ff1ffc1ff443b953a32aa21cc1f902260cda219ceff01a1) (q (ReplayFast.packedGroup 6 0x4d2116c4b70e4609a4073827103ce028c0aa8232844709a41388261060508561898878808708b4179804304bd06863378643030205520cec2230a3a10d404980bd042a0de20cac66f051a07540ca819d03410a2629982b284bf09a40738271047e028a092c2f301ce0cdc18981248317242c4778931120204f4494418391da241c0bac389124d0556330864b0c86191c0c140df84be11d4273838b01f600c41eb8155031613840ba882f0815024e12f810101f6024c06f42878a560eca074c0e90d32217a140c999034e277213fcdf9074609b2135c4e704d509de6a986d11a8109be2ee84f308ea0ecc1ed894d1d4a074a135c475018d08f6327809104790986278832d0a2211ec1c282bf098d096e0eb81f2842b083410a4257879e294c13f895484a71134108c68d0421094618281f7060e011c2a6424d83ae09ba0a9c1db0cca054a0c8c319032100ae015828d03aa252a09ac3db0bba04d2111c4eb130a088a0bcc6150605053e2ee814e82eb13dc203888a82e305c46c881791b9d05c60b881751b4908fe23a823282a7054c4c68120843b19bc10e41af9db206ba075c19301d508f600387bc84770d141dd413d8b3a04f2111c223053108d61d8879d16e1055e3fd8157069908ce3b884f1065a02fa116c64f0cde177c23540a3814602e2111c081010a137a10ec0f501560b0410e41c1838204da099c0bf01720afc1c28511014503de09980f6843b0dcc1b282fc823f11d4273811f0695076627a801902020592051c9bf014606e205cc4f105e602e20e1c6650b4e070a0e7c4ed0a5e12bc2a141cb894214ba0e0c79314fe06dc4dd800a837313c40dc830c835719f419f411d8cce06ac08e825a837f1e4c4dd82c483770bcc1de41b384e608f20d8c10b0422000208fc11f018d06a621781d28333024c2ee89f6814f029c00c8140832314fc2c5404f809e08ca0c3ca110985055611f83d7056e26240aa882f0f1106060ea81d7001d05f60be869b0d3a2d2206fc0df006105f654b8699153d057e321854506f2125a046c1d90119037e11f80de80871774021414f8c2a0f6c0914145916e3ac2025c04b00e504c65ae83891641045603981f2811f023c24b410f8cfe19f4209841101920c02070c09301c2020c22e41058b3a164c4934103896e19da07fc0bd063503de2388b5680d701ac42688548113191c20c406f80de022473d409d8a8a027407b40f9816202cc30840e18962024c2e585c3016a03fa035cb0f10822c2a032c06500d500de1fd8251006d037e1f1834e81ab332c1d18e7a81a31a341c840af8bba0cac12b85d0805b064c273802d03520f74410408f8c861e1c15c4089873639c2037c3a1073a39ba033c4ed0a5d015e3378674800f001c4bf40438cde086a016c02d09ce0f8c0d4400f841a000a003c2ef0086038c007865100ce0fbc0988007054a0a7c06a81bf0c8218ec25a80af05d20624044809f00de034406f835d0332116420583c107a2023c17d805701c1037e0c485e70d02139419c82fb146e0382068c6450c7616b42c08103043a077c19b406f80ce04c4177804301c60a940df8007053e062404f800f0c7602241f781b301aa02bc25a82e905161914323826b00de03441f1839281a30514068833905f60382068c0d10f5a0ce2068c08f0d9a20742ec8349063e0cfc0f681eb0209023e07182f5066d01be322863b01c616b418c858080cf0bbc02180e3001e194403781b303760a6c03380d101f21034134877104ee12d418981df03da07ac09080bf057e0b241c28635077e023c28883830dc226fc53d40d185de019c0af83b9004a010c071806f05360a740878313017e037c08a819109de003c15f8a110382053c1ff81a3146e05f4205835101a105f617783b9004a003c18982bf086214ba08ac2ef067e01bc0e0815f05de010c033829b053a043c00783b902fa009418982bf0229057e0578042829f01bc0e0804304d6003c033829b05de12ec1dc829d004a05f40878313057e0cfc08ac1ed03d60efa087c33703be0b0a084c68d11e90416082869303610416220840281a31cd4068886d0d1a2d1c2a98b6a81a32c345a1855316cd02be25d800e80df010c177800f0ca22bc411186410c76191425d8189070e01bc06882ef0446003c057829281c3226c2378915118a23fc0e788cc80af194c39a869310da1a2c3c28a8312da28d40708a888087003c177805700860a7a081c6450c76161a07fc54508ba065c3084057801e015c07eca110d2903de1ec832a81c314d414040c78cae137202bc05708b5030e1f0814e80af072c02b408f86ba0b7c1df405785de030c02b83e5067101960328b3d09f62c9a035c065169d015e02b81ed05de06cc0df80d5011e105c06184c50cda18dc00780f70cd20b5406d80df037607040c081eb07320a44114824d1d3a031c1df806b06f9031e74e82290d8e01ae2fa83e909c608a40ef81ed03d60c7c48d83c30fbe0b7437186bb00d610ec16b8c9a81870384007408f80ae06fc0168109001e12fc34a4075918e1a34461405795e2003c021c63b01121a52007c00f08960bbc19f800f05de0a9402380c6801f015c1778651020a003c50f808f00861dc42788269081a0c4c03a8673138e030c11980bf05c6144c1c24075881a0c4c1348771000e03e41438a1f05de19441c1810f046a) (ReplayFast.packedGroup 6 0x192c2a582f3066e0c4c16c8129114e02fc1a9861502ca16cc02d8359078e0a844758069040232da02dc7af0f2a1c5424289130d1a245a01ec58d000e00f202cc00d004625fc34a80070cb62844391858d0366094c01ec86710d200f4245877f0e1e08d41d887af0d1e26d201ec09506b214d42998ad0801b00f44bf800d00b213ac061405992fe003401186950cb6284439182a9036601262c6831f000e28dc15380150b1a152c003886710d20a5c074820f05b60234229876b0dc607f41d5401590ce21a4074848b0efe1c3c3d7879d13661a644e1400d8d2a152c4bf803d002a196c23d86670c960654006802314220dd4003810b00b6094c024400d88f613a41d9814f015204ec16386cd001900be0ff81dc802b1a540118007021600f44bf854b0cb628440d9801506ea00bc12a805b1daa0162017c54b06ea001c085833d03560c4c76a802f00b602cc0528059844a2584024868f08990126230808d1b0100562ee80651daa0c4c391858d1422126400380490cfe0cfc13c81e703e20c0c1ea819f0256094c08585b700b2102c04f801b006602bc1068531002a024c04ac86710d20d6415081190502069c4c040939b02321c1a380ba80b302742a5835106f6006c05785310a9e1e5443a88688093177403283130e46284432d864b0cde28840bb804900ab02cc1ea81a9033d01262ee809d0b1a001c085854b0c2202fc28d819f01260154129804880ab16cc0874049800e219c2ee8845054e015432185cf0332106c04a82bb000201640248d5f1ad60a146b1409386f63a5411f40658e46196c19e8339064a002c0f3828d10f9016e074886880b3219c434804906b20a8202ac5dd00aa060436081f2809314c42a380e10232068c02c403d8046061c262402392fe152c32786950cb619842598049004600f423a826b035e06ec2f38273035500f6011897f0d2a12cc02486610e46152c01e82f3067e09cc0f385e7024a0b243208310807b008c024897f0d2a196c04984b10966198401587231422193c18f8007146e152c15380cd03e216cc0f481ef0252024432c803d00f2016a01ec51900ca118416d808d0e8239446fe8d3b1b123e9c01e40cd89661c8c508831f146e0a9c06681ed033903362a58007063e28442598ed502021464230865b09620c4c33087230c9e04a419f867f05e2024406e8a8f00f203341f6825881bb001c51b82a701d6047c24b40238d2a12cc02486610056196c327854b09e6008c23a80df009b06bc135402389e625fc34a8661096600ac3918a110cb60c7c0038a37054e0134179825b07160cfc13981e703da04fc07d8a07137e008a026c04912fe1a5432d80930966198401587231422193c18f8007146e152c15381931daa1524026827303da07c406e8a070047246c01140dd9daa1464075827512361aaa026c54b0cb61984259802b1daa001c0c9854909e612c4391864f063e04a40d582b104ea050424980dd009a041a0a0c007146e152c153814101d7146416d891b10ce1cfc7968277052e03aa0a0c661047a047e0f1815481271a54049897e81230484748827480c71c8c19e81e701350126024866f0d2a19844bf84b300561c8c2c68a110cb60c7c0038a37054e047c2798a210bba0ac400581a104de0cf418986cd001e3b542988645012203b4503865903c6008c03182270b7e269c0d381190545008e28c82db0e7e3cb4075802310cd03ae6da86d11b31008e0d38219004502464bf84f30d2a28842598a110cde0ac413785190cb6198401587230bba002c2db831f0a9608f407582bb00ca07cc04885b3019203e40a0800710ce057c0a5852912c1057e14b81a7034a362c6b7879f1acd01960bd806500c60e24346841e823f012434a866112fe12cc3918a110372047a0a0ce511bfa1c2c71c411f8126152c50886610966044476a831300561c8c32d831f000e28dc15381ab067e19fc17882430342003c0598645023e125c50382c903c607a40ce411f876a0402088c4e7023e09ac08881410032057a0dcc31f146e0a9c0f381ed03e2031c0cec5190237118448d82db011a1b8c6fe8cd50d763caa080c51908c2046c046891b1bc636243428cd4818f139c063811e81271c8c04981e70679024e259809a80931a54330897f09661c8c508854b05e613d415480a900920cfc028c4f505e619bc015864f0372079c51382c913ce0674049810100a1012617987230092026a0c9c079032500be308819f07ce00bc2a2800e848719fc33e881d033e0f9c1a4802f003a01e412441b984e609e41bf8176824b13d477c8a0702c1030e06183030249026e4c988da80c312dc33087230cb6192c134840d01ce09cc0f381f1060606e4051845501360e1421880610706055420382430cb20e3416442438c9604847488242847f01b404a80cc822b19c413482f304e609c421f89f10605031e3218659144e031a048c091047a04520cbc1930122065a0adc269081a039c139827113ae12ec11f81b904be0b8c022838514f2056c09780050b6a098c71e843d15b5056e33281db0b16190c318815b080e153212dc479091a123c12d413f85e612cc330819305c20d0416440df88ea0e2c06f80c706c204fa12dc24901360592119c07304b5074e2ee80b307aa11540e942158242147c0c68215017d002e138833503ce002c0074135850e)))) (q (q (ReplayFast.packedGroup 6 0x3404a80f5010604dc05b80b50c26005c3238049012a045c263800d016e005c323803e802f003405b8095022e03d43e680b5004a005c3098031021a041c3aa877110fe246c28c84c90b6200f41094031812a0034041813701ea02dc05a8613006218e402180498b62012425d87710f4201fa024c0b70f9a021404180810a3a138c48d84290fc5010e04a8117098e003405b80310c7200fe0408085012a045c2648aa10a3e02b41b684ed08ca14ba018c095001a02dc07a80b50c26045c3e68025129600c42d8803f09761dc43b08d8d0f4204ba01fc0b70a3a131401ec5b107321f3405b80ad010a020c1b6875506d6119c48d83bf1d123a0c7428e3b1d020794038823a8063003404a81170992131c05680b706da1d54276846501b10036003800c801f04bc25889cd0412003c39a838112bd00463268058801b00f401f84b7006200341b78676801b003401e8103007d003601e8031001a0044490869300850046008809c808700f4021803e802306f406785e3064604dc0ea81d7042e1934337853900220714123403f806200f401f806900922192034c07d037a01a42d881c080fb178c0de832303aa09cc09b8a1b099604dc13981bd043a26ec19e403d806201f401e84c1012a06f450b85b1036e09340498676812b00340e3403d80fa00c401e8117013613c404a8676813700c401e809b022e19dc04ec5e305e209cc09b844f064a038c0508295002226ea04dc07d007a00c42778095022e025e04b868d119d025e199892e812b178c0de864d026e0c8c5538ebc807b00f40d980308127085c09b407d812601f408b8864812701f4006817c80fb03f40188273007e06f409b8a1b099100c651b803080ef24dc49a8503127d00c60188077022e19da03bc031007b003406889228063019401e807d00ee12dc0e184af039a042c0188209023a02540008231014e04bc258895f0126355204ac9cd01160fe457c403180ee070c257810b096e073408e8031025e12c476a8d5512be0824049c12d001d00c6277864d0bc201dc33385390582074c01881230e1a06541fb81ca80fb0194021803c80ef12dc13480e7095e09c418182230a26028c1718384808712dc03b40238086008c263403d80ca00f403e808d8b6212ec03f826901ce1e44138813280ff28440e6810b0b6201fc04689d112e62bec0458001011f3f3c12a871903f502365088a3a80ff11642f08369112e3aa203ec03d142201de0068240807b00f4035c117038601ac3468ae3165e0e245bb406b95be2cac1c48b72807b0034120800d0cb601ac03b4023804600f203bcacf16460e245b0406b8d1a04c45654043897a010c0ad4069831e0cec160835f0369019602486948063027401881b506e202aa01dc03b0d71018633084b3005605540e489411109016e33084b3065200ac0e4882b03b1016627b856c80af1a3c3468ac5169a0e2458e4049801a045c41e403f801a20f2014c4890aa9009e27a81bb01be179a00ac07d0435003651b800d0fce25fc00680b7016a02b40148025002e001c2a582a70cb6284403980150ee212dc25e81070a4e0dec3b08049036602d405b860d0a9601fc000801700520dec3e680270102072401f805700b20f1c200806a80b335546a182cd1919015e3e6887b101220941448146809302b400b8073016a00940418753061e00bc3eb40158366003405a80b70cb600543068a11015a11a400b8027000e152c0e48049112621dc40a8887102220e444784490bd6069c6ff4049801a1a343478872802b003403f8083002a0bc41398244802b152c0068017000e009c0e48a11016e02b4039865b01020c7c05a8085010628dc15386110f0e175433d867d0bba082c133801512d212cc08d40158106021405b80b50c2217542ee854b03a219ec3e68025002e009c083808f0ec2005201ec64b09e200f2007ca8b0d1a2a1a006ca3f001a25fc2a5864b001e13c4011803d822a0182011c1b30cde0aa4116400f92fe06cc006897f097a001c129800b897a1c8c2c684b71422196c003800b007a003c0a3840100922772007c03d0046015c0078257157a10045944057834e051c200828100931a344ed4023801e26644e587991355003e3468182801712f4003810b0cc212dc01587230b1a284432d864b0a9600f400781ed13aa002c1ba804904aa0004011805b1ab60d6c02c4023834e087c02c835b1ac5002e27785dd0016015a007c0070cb6284425b87230b1a12f401e810b0a96008c1ba800f00b601641ad819a80b7016c3138629090d016e08c8097148a296c1c48a54801f196c391858d0092198401580070346069c02c835b012e212c29886cd00ee003a02cc9df0d1a2782024c049012e14cc4e1868d1389003e330802b0cb606040078313013501264ce868d133d008e32584ef0046015a01ec9430e8a069c01e81190a662c143468b06807b291c532838914c1008e25b865b0cfa068433f8661005612f45088007013a074c09a851f042a063400c80bf039208ca006c00d036625fa006c69500b200344bf80230a96192c32d8a110e4600f42f381bb009100f6011800d12fe0164179865b14221c8c27b803d01da061c325831f000e28dc2a582a710ce21a414b80f105b61b8c35d805b02f207b40f885f706a626fc4a7405b800e219c27b87230b1a039c32d84b11422) (ReplayFast.packedGroup 6 0x12dc003896304fa006c45288fd120e03bc0d181a7075e248200dca3f0cda197426084b7080a006c3468928803300744564005800a28dc012892e800b008c015866d0c72197425e84c1096e0fc400280310a5a08dc00c818b124500661f8897d06ea0064232842b09b600b4281838911f624741aa81051d01006600680b1003100c61f8897d000a0dd40ba83f1088a10241ab81051cfd00b6481891111f2244c09e890e805719b431b81ac8047229c51b8023125e008c012c007001a1a341684023801e0fc4047800f000e12f4085808b00021134346800f000e12f40d8401b871225f2007c00d001e00ac2608025001e00ac25b866d0cba006a00ec00d0039006e0068023004e0b3c003801a804f22f41c488be804723541c488d8803722ac1c488ac8033032c06483a6801f09a43b88303001a02f4007831d0819003e007842d09e210ac015866d0c72136c32e800d01fe008400c80b3017a0e9c13d82f9102e08e42d44019801e10b405e80b7057e10ac05984f1008a01cc4ff8019040600ac336815d0c72136c4df400f801e00b4336865d004e130405980bd12fa008c514801a804700341d3401b881a003400d400f805a19b431a8027081a003425e84c10c9613c400380310cfa002c0048023001d00c605980bd0f761a02016c00d031200ae0038096804f00343d6400b808a002a012c8d1000e0c22011c0d507420e94664401d917e0b3c46c401b862e00240374017892627aa00ac5af0cd9003e18488d08017059c0b180db0fa50016485868d120d000e0018005004a002c51b808c80170dbc0ac809c800b28dc03580038006284451f4003800a076c00a800304f207c40398019024219643154003802a003c00286650056002c0d986cd03b6000c19f867f00361e5c0b984c704d2007400b8978803b0a3c03680c9039e0b84083802c80370cfc33f824b04d201140d986650056076c00682a7144e048450382750f020064072853f00e607240648a690a5e163426385430a9a133455083510782006c12e82210f4a081c77b87131e1e034a00dc93d127224fc1bb893a802b003c0028665001606cc0ed83130006006c13c83350606064400a87970cb218cc00e84c7087e019a00ec4350b15005600280030036003c090800b066a03945138a0700060034263864f09da15340bb8161145e101c00a401b8366199401581db001a0cfc13481f3039220ac00c805300be00563c08a2c800b003c0058003001a0a9c0d9801d008a005413c81eb03e200140398d290036006402386cd024235e44ec80991b4d005600e80150366003419f80450b6a00144bc8e0b03ea391407c80c9105a39ac7338e27010e15cc30f840f16e9007600a800d054e007418185b5000a105470581f70452389c03d8ef71f6a1a0c0b581691b4e289c6e8401d8b6a07e200ac313063e003436b801d008a07940f481e1000a34a400a8e451b4e37d40b58282803b1b5c290800d003a0c7c0f381df000a330c6d38df5007205ac102401d83661b140ea800d0b6a00140fd882b010e229a007c00b0006054c19e82710672131c192832f001a16d40028015001e1ac40f2890504a1003e0068e5904e20c7c153800f058607dc7058a27045e374409c8e26802b105430884271cd5003e3628e2700f6330c0ef8df5007205b4789400b8992000e00181b3038e19a401184bd0cb6002c108818a8007198432d87230c96130c0318313003a0554001831109ea039c05f8017001e02440d9866105920a3c39184c309ea039c00b81490056192c18f800d004e179c28c85f1032e05c4020891b198200ec72f400f85e6130c33087230552177c02d805103e5000e0d9801d0cc2018c325865b00060244164828f0986031c76a85190e460c7c006800f04f207c401e888d020e00cc48d81711982053435c400f80c60074001815509861c8c007833f0cfe005c0598014802f01cc1da8342802b018c19f867f03561c8c2d9801d0cc2192c32d800301220b24147802b0986031c0aa83130b1a02fc03680c905c20b2c00a80170111003e330864b0cb6024416484c3018e3b5418f800d03e61b2c01e4003836616dc2618661018e3b5428c83130056196c391831f001a1b34018800304f20cd40f88a930202118405283fb02f638946938df3029a1dca001c5b7098619840638ed50a32196c391831f001a07cc2d981ab0006191432c894b144a00643c087f712c20994429800f0e16088403b40318cc200ac03081c90cf6006400186451295007639181e704d21984325865b00c60ad439181e703c607a418984c300560c7c006801d03661b34018803f1daa00f406b83ca807b146448d8cc11b9e1a146bb4031867e19fc0d581b30986198418f800d0b6e015408884610a323b5408083fb02f6003a00ec6610c96196c03182b50e46079c0f18313098600ac00686110a3a00f40df803f063e0cfc33f8031003a01e41854031a06a246c018403f88ea013201ec1b30b6e1474261866100560c7c00686cd001e0cfc48d80f302ad005e1a8801680631f7c0074017907a015c11a878d0d6603dc1e48699078a213c176400f9c8638943858df2801b001c007800d012a045c0bf400f801e003404a858301ea02dc05a860e801f001c0068081012a020c09b8117002e01944f1877101ea1e840418081001d009608b8694802f)) (q (ReplayFast.packedGroup 4 0x940168c851aea032402540099482001c12980ed04060dbc27880090a5e0bcc0b0800d001e12dc51f400d824e19bc31a814305ca00847538313001a00747f48f5118a9003e3b880030311002607684f105e60584093800f00121032007c36f0ee2003413483030862144c00186350286007c7a8801c801303b47538013147e001c1b78203098209a4073800f0a56011402786e1001100be1cd897c805b0e844be402b873e25f2013c3a312f900961d2897c80470e744be401b86de02e2007c97d0cfa19ec33984bd0ee2003c20682690016006c12782e2803b1904337800d045630aa00dc4bd00360e14003810b0045006e00e801b02a1007640c800d07f5006e25b84bd00360fec00e80c1000e008e129802e803b00342d58027030a00dc155811300b9006e25b83fb030a00342d58027006e0aac0f3805d04d20c5a00cc04500da05142094009898225f41fd8009005e0a5c4b1401380260e0a007c013001e0e0a008c2f31dba004200bc35912f9004e51b864b1479003e33e840714f6059c06d8016801309fc1cf826c8007001c0014005801a01d40078005149a2272002c0050012042447b4009947e19b431a865d097a1304007800d09de006c15880130056006408583170012258c16783a911a2235c2c98d7c803728fc3368637097a) (q (ReplayFast.packedGroup 3 0x44a8869900071074000ca3f000e00044b184bd000a16bc2c684c10012000c0e38983002e00a2001c0070002258c00285af0366071c0d388a68003130425e80070012000400a85af0c6e000c085836701ce004406d801a800700346bc4001896e130425e8007000213c41798771001609a4206862f00063bfa000c4c1097a001c004831f021600346bc800f1ae200bc6ba852b1aee06cc212816f005632147e781f103de00046b482831ab1003e25e800702160024260800d1af20dd4277800f1aea009c64281f1009606ac00c400f897a0024003810b063e148429582d3018a35dc642816f006a0812006c0231ae2) (ReplayFast.packedGroup 0 0x97f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34589 : (runProg 6 (evenMask 217) (s34589,get4 s34589 0) p34589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h23 h35 h64 h76 h79 h80 h84 h92 h93 h99 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s34589 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4212,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1032,(R Z5418 u93 93),Z1032,Z1032⟩,⟨Z1963,Z6356,Z1963,Z1963⟩,⟨(R Z2850 u23 23),(R Z7568 u92 92),(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4704,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5581 u93 93) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7815,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z484,(R (R (R Z4867 u12 12) u76 76) u127 127),Z484,Z484⟩,⟨Z1560,(R Z5773 u127 127),Z1560,Z1560⟩,⟨Z2409,Z6918,Z2409,Z2409⟩,Z3472⟩,⟨⟨(R u16 (R (R Z780 u8 8) u12 12) 16),(R Z5222 u93 93),(R u16 (R (R Z780 u8 8) u12 12) 16),(R u16 (R (R Z780 u8 8) u12 12) 16)⟩,⟨(R u35 Z1766 35),Z5956,(R u35 Z1766 35),(R u35 Z1766 35)⟩,⟨(R Z2660 u99 99),Z7147,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4402 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,Z5460,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6432,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2895 64),(R Z7646 u92 92),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z295,(R (R Z4779 u12 12) u76 76),Z295,Z295⟩,⟨(R Z1338 u92 92),Z5643,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u108 Z2216 108),Z6798,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3318⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z4891 u12 12) u76 76) u120 120),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1611,(R Z5804 u120 120),Z1611,Z1611⟩,⟨Z2454,Z6986,Z2454,Z2454⟩,Z3521⟩,⟨⟨Z859,Z5270,Z859,Z859⟩,⟨(R u35 Z1824 35),Z6032,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2683,Z7242,Z2683,Z2683⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4528,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1124,(R (R Z5518 u93 93) u120 120),Z1124,Z1124⟩,⟨Z2038,Z6504,Z2038,Z2038⟩,⟨(R u121 Z2960 121),(R Z7692 u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4809 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,Z5683,Z1387,Z1387⟩,⟨(R u108 Z2285 108),(R Z6845 u92 92),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3372⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4955,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1659,(R Z5834 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z7050,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3582⟩,⟨⟨(R u84 Z905 84),Z5303,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,Z6128,Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7333 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨Z141,Z4630,Z141,Z141⟩,⟨Z1182,(R Z5542 u93 93),Z1182,Z1182⟩,⟨(R Z2077 u120 120),Z6600,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3048 121),(R Z7754 u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4838 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R (R Z5706 u120 120) u127 127),Z1459,Z1459⟩,⟨Z2346,Z6887,Z2346,Z2346⟩,Z3418⟩,⟨⟨(R Z701 u80 80),(R Z5039 u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1743,(R Z5856 u127 127),Z1743,Z1743⟩,⟨Z2611,Z7101,Z2611,Z2611⟩,Z3644⟩,⟨⟨(R u84 Z999 84),(R Z5372 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1911,Z6232,Z1911,Z1911⟩,⟨(R u126 Z2815 126),Z7387,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4240,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1047 u23 23),(R Z5427 u93 93),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1971,Z6380,Z1971,Z1971⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7591 u92 92),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z266,(R Z4712 u120 120),Z266,Z266⟩,⟨(R u121 Z1270 121),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6742,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3231,Z7852,Z3231,Z3231⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4874 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1574 u23 23),(R Z5783 u120 120),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2423,Z6923,Z2423,Z2423⟩,Z3489⟩,⟨⟨Z811,(R (R Z5234 u93 93) u127 127),Z811,Z811⟩,⟨(R u35 Z1773 35),Z5976,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R Z2664 u99 99),Z7164,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4455,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z5483,Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6452,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7654,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4787 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1346,Z5648,Z1346,Z1346⟩,⟨Z2228,Z6810,Z2228,Z2228⟩,Z3322⟩,⟨⟨Z602,(R (R (R Z4897 u12 12) u76 76) u127 127),Z602,Z602⟩,⟨(R u64 Z1615 64),(R Z5813 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u64 (R u16 Z2474 16) 64),(R Z6999 u92 92),(R u64 (R u16 Z2474 16) 64),(R u64 (R u16 Z2474 16) 64)⟩,Z3545⟩,⟨⟨Z884,Z5281,Z884,Z884⟩,⟨Z1837,Z6052,Z1837,Z1837⟩,⟨Z2700,Z7259,Z2700,Z2700⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,(R Z5524 u93 93),Z1128,Z1128⟩,⟨Z2047,Z6532,Z2047,Z2047⟩,⟨(R u121 Z2964 121),Z7706,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1391 u92 92),Z5693,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6851,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z3378⟩,⟨⟨Z652,(R Z4971 u93 93),Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5840 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z7056,Z2556,Z2556⟩,Z3589⟩,⟨⟨Z915,Z5308,Z915,Z915⟩,⟨Z1888,Z6168,Z1888,Z1888⟩,⟨Z2757,Z7342,Z2757,Z2757⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z4644,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R Z5558 u93 93) u127 127),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R Z2081 u120 120),Z6628,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3071,(R Z7767 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4843 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5731 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z6891 u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3427⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5050 u127 127),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1750,(R (R Z5861 u120 120) u127 127),Z1750,Z1750⟩,⟨Z2620,(R Z7118 u92 92),Z2620,Z2620⟩,Z3651⟩,⟨⟨(R u84 Z1006 84),Z5383,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1920,Z6248,Z1920,Z1920⟩,⟨Z2825,(R Z7502 u92 92),Z2825,Z2825⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4252 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1072,Z5435,Z1072,Z1072⟩,⟨Z1975,Z6400,Z1975,Z1975⟩,⟨(R (R Z2876 u120 120) u127 127),Z7606,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4724 u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1288,Z5625,Z1288,Z1288⟩,⟨(R u108 Z2175 108),Z6751,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R Z492 u76 76),(R (R Z4878 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1579 u23 23),(R Z5788 u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2429,(R Z6961 u92 92),Z2429,Z2429⟩,Z3498⟩,⟨⟨(R u65 Z840 65),Z5243,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R Z5992 u92 92),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2668,(R Z7178 u92 92),Z2668,Z2668⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4492,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5503 u120 120),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z6470,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z7673,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R Z5652 u127 127),Z1358,Z1358⟩,⟨(R u108 Z2270 108),Z6816,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3333⟩,⟨⟨Z615,(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127),Z615,Z615⟩,⟨(R u64 (R u16 Z1625 16) 64),Z5818,(R u64 (R u16 Z1625 16) 64),(R u64 (R u16 Z1625 16) 64)⟩,⟨Z2507,Z7014,Z2507,Z2507⟩,Z3550⟩,⟨⟨(R u84 Z891 84),(R Z5291 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1858 108),Z6080,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2708 84),(R Z7310 u92 92),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4584,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R Z5530 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2055 u8 8),(R Z6552 u92 92),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7724,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4826 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1398,Z5698,Z1398,Z1398⟩,⟨Z2310,Z6869,Z2310,Z2310⟩,Z3386⟩,⟨⟨(R u16 Z663 16),Z4987,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1712,(R Z5847 u120 120),Z1712,Z1712⟩,⟨(R (R Z2582 u54 54) u58 58),Z7062,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3606⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5312 u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1898,Z6188,Z1898,Z1898⟩,⟨Z2766,(R Z7360 u92 92),Z2766,Z2766⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4660,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1213 84),(R (R Z5563 u93 93) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2095 57),Z6668,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7774,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z460,(R (R Z4849 u12 12) u76 76),Z460,Z460⟩,⟨(R u126 Z1541 126),Z5741,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),Z6896,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3443⟩,⟨⟨(R u7 Z716 7),(R (R Z5055 u120 120) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,(R Z5865 u127 127),Z1757,Z1757⟩,⟨(R u35 Z2630 35),(R Z7129 u92 92),(R u35 Z2630 35),(R u35 Z2630 35)⟩,Z3668⟩,⟨⟨(R u84 Z1015 84),(R Z5400 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1924,Z6264,Z1924,Z1924⟩,⟨Z2831,(R Z7526 u92 92),Z2831,Z2831⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5442 u127 127),Z1076,Z1076⟩,⟨(R u35 (R u7 Z1984 7) 35),Z6416,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨Z2885,Z7622,Z2885,Z2885⟩⟩,⟨⟨Z289,(R (R (R Z4748 u12 12) u76 76) u120 120),Z289,Z289⟩,⟨(R (R Z1313 u30 30) u58 58),Z5636,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2189,Z6759,Z2189,Z2189⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R (R Z4886 u12 12) u76 76) u120 120),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5797,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6973,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3505⟩,⟨⟨(R u65 Z849 65),(R Z5257 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z6020,Z1818,Z1818⟩,⟨Z2674,Z7212,Z2674,Z2674⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4512 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,(R Z5512 u93 93),Z1118,Z1118⟩,⟨Z2030,Z6488,Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z7679,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4800 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1381,Z5672,Z1381,Z1381⟩,⟨(R u108 Z2276 108),Z6833,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3353⟩,⟨⟨Z623,Z4931,Z623,Z623⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z5828,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u121 Z2538 121),Z7026,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3569⟩,⟨⟨Z899,(R Z5297 u127 127),Z899,Z899⟩,⟨(R u108 Z1862 108),Z6104,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2735,Z7320,Z2735,Z2735⟩,Z3840⟩⟩,⟨⟨⟨Z87,Z4603,Z87,Z87⟩,⟨(R u71 Z1172 71),(R Z5535 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2067,Z6580,Z2067,Z2067⟩,⟨(R u57 Z3029 57),(R Z7739 u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4833 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1416 u20 20),(R Z5702 u120 120),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2336,Z6881,Z2336,Z2336⟩,Z3412⟩,⟨⟨Z695,Z5008,Z695,Z695⟩,⟨Z1726,(R Z5852 u127 127),Z1726,Z1726⟩,⟨Z2602,(R Z7085 u92 92),Z2602,Z2602⟩,Z3611⟩,⟨⟨(R u84 Z950 84),Z5348,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1903,Z6210,Z1903,Z1903⟩,⟨Z2771,Z7375,Z2771,Z2771⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4688,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1225 84),(R Z5573 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2119 121),Z6688,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3206 126),Z7786,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z472,(R (R Z4860 u12 12) u76 76),Z472,Z472⟩,⟨(R u126 Z1546 126),(R Z5750 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z6901,Z2401,Z2401⟩,Z3451⟩,⟨⟨(R u7 Z723 7),Z5214,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,(R Z5869 u120 120),Z1761,Z1761⟩,⟨Z2643,(R Z7135 u92 92),Z2643,Z2643⟩,Z3691⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R Z5412 u120 120),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1953,Z6284,Z1953,Z1953⟩,⟨Z2842,Z7541,Z2842,Z2842⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4220,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1041,(R Z5420 u93 93),Z1041,Z1041⟩,⟨Z1965,Z6360,Z1965,Z1965⟩,⟨(R Z2851 u23 23),Z7572,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4706 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1253 57),(R Z5582 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),Z6725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3217 64),Z7840,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z485,(R (R Z4868 u12 12) u76 76),Z485,Z485⟩,⟨Z1563,Z5779,Z1563,Z1563⟩,⟨Z2413,Z6919,Z2413,Z2413⟩,Z3473⟩,⟨⟨(R u16 (R Z782 u8 8) 16),(R Z5226 u93 93),(R u16 (R Z782 u8 8) 16),(R u16 (R Z782 u8 8) 16)⟩,⟨(R u35 Z1767 35),Z5960,(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨Z2661,Z7158,Z2661,Z2661⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4407 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1097 u30 30),(R Z5463 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1993 7),Z6440,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2896 64),(R Z7647 u92 92),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z296,(R (R Z4780 u12 12) u76 76),Z296,Z296⟩,⟨Z1339,(R Z5644 u120 120),Z1339,Z1339⟩,⟨(R u108 Z2219 108),Z6800,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3319⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4893 u12 12) u76 76) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u16 Z1612 16),(R Z5806 u127 127),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u64 Z2462 64),(R Z6993 u92 92),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3522⟩,⟨⟨Z864,(R Z5274 u120 120),Z864,Z864⟩,⟨(R u35 Z1825 35),Z6036,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R Z2689 u20 20),(R Z7251 u92 92),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4544 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1125,(R (R Z5520 u93 93) u127 127),Z1125,Z1125⟩,⟨Z2041,Z6512,Z2041,Z2041⟩,⟨(R u121 Z2961 121),(R Z7694 u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1388 u92 92),(R Z5686 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z6846 u92 92),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z3373⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4966 u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5835 u120 120),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u121 Z2548 121),Z7052,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3583⟩,⟨⟨(R u84 Z906 84),(R Z5304 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1876,Z6136,Z1876,Z1876⟩,⟨Z2746,Z7334,Z2746,Z2746⟩,Z3868⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z4631,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1197,(R Z5544 u93 93),Z1197,Z1197⟩,⟨Z2078,Z6608,Z2078,Z2078⟩,⟨(R u121 Z3058 121),(R Z7756 u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4839 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5707 u127 127),Z1461,Z1461⟩,⟨Z2347,Z6888,Z2347,Z2347⟩,Z3422⟩,⟨⟨(R Z702 u80 80),(R Z5041 u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1744,(R Z5857 u120 120),Z1744,Z1744⟩,⟨Z2612,Z7110,Z2612,Z2612⟩,Z3645⟩,⟨⟨(R u84 Z1000 84),(R Z5379 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1914,Z6240,Z1914,Z1914⟩,⟨(R u126 Z2816 126),Z7389,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4036 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4244 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1049 u23 23),(R (R Z5428 u93 93) u120 120),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1972,Z6384,Z1972,Z1972⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7595 u92 92),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z267,Z4716,Z267,Z267⟩,⟨(R u121 Z1271 121),(R (R Z5586 u93 93) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6743,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4875 u12 12) u76 76) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1576,(R Z5785 u127 127),Z1576,Z1576⟩,⟨Z2425,Z6924,Z2425,Z2425⟩,Z3491⟩,⟨⟨(R u1 Z814 1),Z5235,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 Z1777 35),Z5980,(R u35 Z1777 35),(R u35 Z1777 35)⟩,⟨(R Z2665 u99 99),Z7171,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4476,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,(R Z5487 u127 127),Z1104,Z1104⟩,⟨(R u71 Z2007 71),(R Z6456 u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z7659,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23),(R (R Z4790 u12 12) u76 76),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23)⟩,⟨Z1347,(R Z5649 u127 127),Z1347,Z1347⟩,⟨Z2234,Z6812,Z2234,Z2234⟩,Z3324⟩,⟨⟨Z606,(R (R (R Z4898 u12 12) u76 76) u120 120),Z606,Z606⟩,⟨(R u64 (R u16 Z1616 16) 64),(R Z5814 u120 120),(R u64 (R u16 Z1616 16) 64),(R u64 (R u16 Z1616 16) 64)⟩,⟨(R u108 Z2485 108),Z7001,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3546⟩,⟨⟨(R Z885 u20 20),(R Z5284 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1844 u44 44),Z6056,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u84 Z2701 84),Z7262,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4568,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),(R Z5525 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u8 8),(R Z6536 u92 92),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7718,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1392 u92 92),(R Z5695 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6854,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3382⟩,⟨⟨(R u16 Z653 16),(R Z4975 u93 93),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u65 Z1694 65),(R Z5842 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z7058 u92 92),Z2560,Z2560⟩,Z3593⟩,⟨⟨Z917,(R Z5309 u127 127),Z917,Z917⟩,⟨Z1893,Z6172,Z1893,Z1893⟩,⟨Z2758,Z7347,Z2758,Z2758⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R Z4646 u127 127),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5559 u93 93),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R Z2082 u120 120),Z6656,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 Z3089 64),(R Z7768 u92 92),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z436,(R (R Z4845 u12 12) u76 76),Z436,Z436⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5737 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6892,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3428⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5051 u120 120),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1752,(R Z5862 u127 127),Z1752,Z1752⟩,⟨(R u35 Z2623 35),Z7120,(R u35 Z2623 35),(R u35 Z2623 35)⟩,Z3653⟩,⟨⟨(R u84 Z1008 84),(R Z5389 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1921,Z6252,Z1921,Z1921⟩,⟨Z2826,Z7506,Z2826,Z2826⟩,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4308,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1073 u93 93),Z5437,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1976,Z6404,Z1976,Z1976⟩,⟨(R Z2877 u127 127),Z7607,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4728 u120 120) u127 127),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1290,Z5628,Z1290,Z1290⟩,⟨(R u108 Z2177 108),Z6752,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z493,(R (R (R Z4880 u12 12) u76 76) u120 120),Z493,Z493⟩,⟨Z1584,Z5791,Z1584,Z1584⟩,⟨Z2432,Z6963,Z2432,Z2432⟩,Z3500⟩,⟨⟨(R u65 Z843 65),(R Z5246 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u35 (R Z1789 u3 3) 35),Z5996,(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨Z2669,Z7182,Z2669,Z2669⟩,Z3780⟩⟩,⟨⟨⟨Z35,Z4496,Z35,Z35⟩,⟨Z1114,(R Z5505 u127 127),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6472,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z7675,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4797 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1363,Z5656,Z1363,Z1363⟩,⟨(R u108 Z2271 108),Z6817,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3337⟩,⟨⟨Z618,(R (R (R Z4903 u12 12) u76 76) u127 127),Z618,Z618⟩,⟨(R u64 (R u16 Z1626 16) 64),Z5819,(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,⟨(R u57 Z2509 57),Z7022,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3551⟩,⟨⟨(R u84 Z892 84),Z5293,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 Z1859 108),Z6084,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2712 84),Z7314,(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4592,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),(R (R Z5531 u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,(R Z6560 u92 92),Z2057,Z2057⟩,⟨(R u57 Z3019 57),Z7730,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4828 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1401,(R Z5699 u120 120),Z1401,Z1401⟩,⟨(R (R Z2316 u46 46) u61 61),Z6873,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3388⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4990 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1720,(R Z5849 u127 127),Z1720,Z1720⟩,⟨(R (R Z2585 u54 54) u58 58),Z7065,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3608⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5314,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1899,Z6192,Z1899,Z1899⟩,⟨Z2767,Z7364,Z2767,Z2767⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4664 u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1219 84),(R (R Z5565 u93 93) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2112 121),Z6672,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3197 126),Z7782,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4852 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1542 126),(R Z5744 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2391 126),Z6898,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3445⟩,⟨⟨(R u7 Z719 7),(R Z5056 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5866 u120 120),Z1758,Z1758⟩,⟨(R u35 Z2632 35),(R Z7131 u92 92),(R u35 Z2632 35),(R u35 Z2632 35)⟩,Z3670⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z5402 u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1925,Z6270,Z1925,Z1925⟩,⟨Z2836,(R Z7528 u92 92),Z2836,Z2836⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4340,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5455,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6420,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2886 64),Z7630,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z291,(R (R Z4749 u12 12) u76 76),Z291,Z291⟩,⟨Z1322,(R Z5637 u127 127),Z1322,Z1322⟩,⟨(R u35 Z2200 35),Z6761,(R u35 Z2200 35),(R u35 Z2200 35)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R Z519 u3 3),(R (R (R Z4888 u12 12) u76 76) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5798,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6974,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3506⟩,⟨⟨(R u65 Z853 65),Z5261,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u35 Z1819 35),Z6024,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2677,Z7221,Z2677,Z2677⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4516,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,(R Z5513 u93 93),Z1119,Z1119⟩,⟨Z2032,Z6492,Z2032,Z2032⟩,⟨(R u121 Z2957 121),Z7685,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4801 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,Z5673,Z1384,Z1384⟩,⟨(R u108 Z2279 108),(R Z6840 u92 92),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3355⟩,⟨⟨Z624,Z4933,Z624,Z624⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5829 u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2541 121),Z7028,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3570⟩,⟨⟨(R u84 Z901 84),Z5299,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1863,Z6108,Z1863,Z1863⟩,⟨Z2738,Z7326,Z2738,Z2738⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4619 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5537 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,Z6584,Z2069,Z2069⟩,⟨(R u57 Z3034 57),(R Z7742 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4834 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5703,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2342,Z6883,Z2342,Z2342⟩,Z3413⟩,⟨⟨Z696,Z5031,Z696,Z696⟩,⟨Z1729,Z5853,Z1729,Z1729⟩,⟨Z2607,Z7087,Z2607,Z2607⟩,Z3613⟩,⟨⟨(R u84 Z952 84),(R Z5360 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1905,Z6212,Z1905,Z1905⟩,⟨(R u126 Z2803 126),Z7383,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4696,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1232 u120 120),(R Z5577 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2121 121),Z6704,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3207 126),Z7789,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z473,(R (R Z4863 u12 12) u76 76),Z473,Z473⟩,⟨Z1553,(R Z5752 u127 127),Z1553,Z1553⟩,⟨Z2402,Z6905,Z2402,Z2402⟩,Z3469⟩,⟨⟨(R u7 Z725 7),Z5218,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R (R Z5870 u120 120) u127 127),Z1762,Z1762⟩,⟨Z2646,Z7139,Z2646,Z2646⟩,Z3696⟩,⟨⟨(R (R u84 Z1022 84) u92 92),Z5413,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1954,Z6288,Z1954,Z1954⟩,⟨(R Z2847 u23 23),Z7552,(R Z2847 u23 23),(R Z2847 u23 23)⟩,(R Z4112 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4224,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1044 u23 23),(R Z5423 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1966,(R Z6364 u92 92),Z1966,Z1966⟩,⟨Z2863,Z7573,Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1254 57),(R (R Z5583 u93 93) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6738 u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u64 Z3220 64),Z7846,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z486,(R (R Z4869 u12 12) u76 76),Z486,Z486⟩,⟨Z1566,(R Z5780 u120 120),Z1566,Z1566⟩,⟨Z2415,Z6920,Z2415,Z2415⟩,Z3475⟩,⟨⟨(R u16 (R (R Z783 u8 8) u12 12) 16),(R Z5227 u93 93),(R u16 (R (R Z783 u8 8) u12 12) 16),(R u16 (R (R Z783 u8 8) u12 12) 16)⟩,⟨(R u35 Z1770 35),Z5964,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R Z2662 u99 99),Z7161,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4408 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5473,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u35 (R u7 Z1995 7) 35),Z6444,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨Z2897,(R Z7649 u92 92),Z2897,Z2897⟩⟩,⟨⟨Z297,(R (R (R Z4781 u12 12) u76 76) u120 120),Z297,Z297⟩,⟨(R Z1340 u92 92),(R Z5646 u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u108 Z2222 108),Z6801,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3320⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4894 u12 12) u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u64 Z1613 64),Z5807,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u16 Z2463 16),(R Z6995 u92 92),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3524⟩,⟨⟨Z873,(R Z5276 u127 127),Z873,Z873⟩,⟨(R u35 Z1828 35),Z6040,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R Z2691 u20 20),(R Z7254 u92 92),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1126,(R Z5521 u93 93),Z1126,Z1126⟩,⟨Z2042,Z6516,Z2042,Z2042⟩,⟨(R u121 Z2962 121),(R Z7695 u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4811 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1389 u92 92),(R Z5690 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6848,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3375⟩,⟨⟨(R Z650 u93 93),(R Z4967 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5836 u120 120) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z7054,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3585⟩,⟨⟨Z909,(R Z5306 u127 127),Z909,Z909⟩,⟨Z1879,Z6148,Z1879,Z1879⟩,⟨Z2748,Z7337,Z2748,Z2748⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z4636,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5546 u93 93),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R Z2079 u120 120),Z6612,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3059 121),(R Z7757 u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4841 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R Z5714 u120 120),Z1464,Z1464⟩,⟨(R u126 Z2377 126),Z6889,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3424⟩,⟨⟨Z703,Z5047,Z703,Z703⟩,⟨Z1746,(R Z5859 u127 127),Z1746,Z1746⟩,⟨Z2613,Z7112,Z2613,Z2613⟩,Z3647⟩,⟨⟨(R u84 Z1002 84),(R Z5381 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1918,Z6244,Z1918,Z1918⟩,⟨(R u126 Z2818 126),(R Z7491 u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4038 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4248,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1070 u93 93),Z5431,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1973,Z6392,Z1973,Z1973⟩,⟨(R Z2874 u120 120),Z7599,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4718 u127 127),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u121 Z1276 121),Z5592,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2164 108),Z6747,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R Z490 u76 76),(R (R Z4876 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1577 u23 23),(R Z5786 u120 120),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2427,Z6926,Z2427,Z2427⟩,Z3493⟩,⟨⟨(R u1 Z817 1),Z5239,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u35 Z1782 35),Z5984,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨Z2666,Z7172,Z2666,Z2666⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4480,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z5499,Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z6460,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7661,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4794 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1349,(R Z5650 u120 120),Z1349,Z1349⟩,⟨(R Z2241 u99 99),Z6813,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3326⟩,⟨⟨Z609,(R (R (R Z4900 u12 12) u76 76) u127 127),Z609,Z609⟩,⟨(R u16 Z1623 16),(R (R Z5815 u120 120) u127 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u108 Z2491 108),Z7003,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3547⟩,⟨⟨(R Z887 u20 20),Z5287,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1856,Z6060,Z1856,Z1856⟩,⟨(R u84 Z2702 84),Z7267,(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4576,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z5528 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u8 8),(R Z6546 u92 92),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7721,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z4824 u12 12) u76 76) u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1393,Z5696,Z1393,Z1393⟩,⟨Z2295,Z6858,Z2295,Z2295⟩,Z3384⟩,⟨⟨(R u16 Z654 16),Z4979,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u65 Z1695 65),(R Z5844 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z7059,Z2576,Z2576⟩,Z3594⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5310 u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1894,Z6180,Z1894,Z1894⟩,⟨Z2761,(R Z7356 u92 92),Z2761,Z2761⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4648 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5561 u93 93),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2086 57),Z6664,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7770,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z440,(R (R (R Z4846 u12 12) u76 76) u120 120),Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),Z5738,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6893,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3430⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5053 u127 127),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1755,(R Z5863 u120 120),Z1755,Z1755⟩,⟨(R u35 Z2625 35),Z7122,(R u35 Z2625 35),(R u35 Z2625 35)⟩,Z3661⟩,⟨⟨(R u84 Z1009 84),Z5390,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1922,(R Z6256 u92 92),Z1922,Z1922⟩,⟨Z2827,Z7516,Z2827,Z2827⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4312 u127 127),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1074 u93 93),Z5439,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1977,Z6408,Z1977,Z1977⟩,⟨(R u64 Z2883 64),Z7618,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z286,(R Z4732 u127 127),Z286,Z286⟩,⟨Z1291,(R Z5631 u127 127),Z1291,Z1291⟩,⟨Z2180,Z6756,Z2180,Z2180⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4881 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5793 u120 120),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2438,Z6965,Z2438,Z2438⟩,Z3501⟩,⟨⟨(R u65 Z845 65),(R Z5255 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u35 (R Z1790 u3 3) 35),Z6008,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨Z2671,Z7185,Z2671,Z2671⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4504 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,(R (R Z5507 u120 120) u127 127),Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z6476,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),Z7676,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1378,(R Z5660 u120 120),Z1378,Z1378⟩,⟨(R u108 Z2273 108),Z6823,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3351⟩,⟨⟨Z620,Z4928,Z620,Z620⟩,⟨Z1634,(R Z5820 u120 120),Z1634,Z1634⟩,⟨(R u57 Z2512 57),Z7024,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3563⟩,⟨⟨(R u84 Z894 84),Z5294,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1860,Z6092,Z1860,Z1860⟩,⟨(R Z2713 u120 120),Z7317,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4595,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R Z5533 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R Z6568 u92 92),Z2058,Z2058⟩,⟨(R u57 Z3020 57),(R Z7735 u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4829 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1407,Z5700,Z1407,Z1407⟩,⟨(R (R Z2318 u46 46) u61 61),Z6875,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3390⟩,⟨⟨Z683,(R Z5001 u127 127),Z683,Z683⟩,⟨Z1723,(R Z5850 u120 120),Z1723,Z1723⟩,⟨(R (R Z2586 u54 54) u58 58),Z7067,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3609⟩,⟨⟨(R u84 Z945 84),Z5323,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1900,(R Z6196 u92 92),Z1900,Z1900⟩,⟨Z2769,Z7371,Z2769,Z2769⟩,(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4668,Z194,Z194⟩,⟨(R u84 Z1220 84),(R (R Z5569 u93 93) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2115 121),Z6680,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),Z7784,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4856 u12 12) u76 76) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1544 126),Z5745,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),Z6899,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3446⟩,⟨⟨(R u7 Z720 7),(R Z5208 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,(R (R Z5867 u120 120) u127 127),Z1759,Z1759⟩,⟨(R u35 Z2633 35),(R Z7132 u92 92),(R u35 Z2633 35),(R u35 Z2633 35)⟩,Z3689⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z5404,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1928,Z6272,Z1928,Z1928⟩,⟨Z2837,(R Z7529 u92 92),Z2837,Z2837⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4390 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z5456,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6426,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 Z2887 64),(R Z7633 u92 92),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z293,(R (R (R Z4750 u12 12) u76 76) u127 127),Z293,Z293⟩,⟨(R Z1336 u92 92),Z5639,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u35 Z2206 35),Z6767,(R u35 Z2206 35),(R u35 Z2206 35)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z535,(R (R Z4889 u12 12) u76 76),Z535,Z535⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5799 u120 120),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6976,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3517⟩,⟨⟨(R u65 Z854 65),(R Z5265 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u35 Z1821 35),Z6028,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2678,Z7232,Z2678,Z2678⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4520,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,(R Z5514 u93 93),Z1121,Z1121⟩,⟨Z2035,(R Z6496 u92 92),Z2035,Z2035⟩,⟨(R u121 Z2958 121),Z7687,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4804 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1385,(R Z5679 u127 127),Z1385,Z1385⟩,⟨(R u108 Z2280 108),(R Z6842 u92 92),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3357⟩,⟨⟨Z625,(R Z4934 u120 120),Z625,Z625⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z5831 u127 127),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u121 Z2542 121),Z7037,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3575⟩,⟨⟨(R u84 Z903 84),(R Z5300 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z1864 108),Z6120,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7329,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4620 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5538 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,Z6592,Z2071,Z2071⟩,⟨(R u121 Z3046 121),(R Z7743 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4835 u12 12) u76 76) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5704 u127 127),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2344,Z6884,Z2344,Z2344⟩,Z3415⟩,⟨⟨(R Z699 u80 80),Z5032,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1739,(R Z5854 u120 120),Z1739,Z1739⟩,⟨Z2608,Z7089,Z2608,Z2608⟩,Z3620⟩,⟨⟨Z969,(R Z5362 u127 127),Z969,Z969⟩,⟨Z1908,Z6216,Z1908,Z1908⟩,⟨(R u126 Z2806 126),Z7385,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4699 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5578 u93 93) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z6708,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3208 126),Z7806,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z476,(R (R (R Z4865 u12 12) u76 76) u120 120),Z476,Z476⟩,⟨Z1554,Z5768,Z1554,Z1554⟩,⟨Z2404,Z6909,Z2404,Z2404⟩,Z3470⟩,⟨⟨(R u16 Z774 16),(R Z5219 u120 120),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1763,(R Z5871 u127 127),Z1763,Z1763⟩,⟨Z2652,Z7143,Z2652,Z2652⟩,Z3708⟩,⟨⟨Z1023,(R Z5414 u127 127),Z1023,Z1023⟩,⟨Z1957,Z6292,Z1957,Z1957⟩,⟨(R Z2848 u23 23),Z7558,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4228,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1046 u23 23),(R Z5426 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1969,Z6368,Z1969,Z1969⟩,⟨Z2864,Z7582,Z2864,Z2864⟩⟩,⟨⟨Z247,(R Z4708 u127 127),Z247,Z247⟩,⟨(R u121 Z1265 121),(R (R Z5584 u93 93) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6740,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u64 Z3221 64),Z7848,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4873 u12 12) u76 76) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1569,(R Z5782 u127 127),Z1569,Z1569⟩,⟨Z2420,(R Z6922 u92 92),Z2420,Z2420⟩,Z3488⟩,⟨⟨(R u16 (R (R Z784 u8 8) u12 12) 16),(R Z5231 u93 93),(R u16 (R (R Z784 u8 8) u12 12) 16),(R u16 (R (R Z784 u8 8) u12 12) 16)⟩,⟨(R u35 Z1771 35),Z5968,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R Z2663 u99 99),Z7162,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4423,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5480 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u35 (R u7 Z1996 7) 35),Z6448,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u57 Z2945 57),(R Z7650 u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,(R (R (R Z4783 u12 12) u76 76) u127 127),Z298,Z298⟩,⟨Z1341,(R Z5647 u120 120),Z1341,Z1341⟩,⟨(R u108 Z2225 108),Z6806,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3321⟩,⟨⟨Z599,(R (R (R Z4895 u12 12) u76 76) u120 120),Z599,Z599⟩,⟨(R u16 Z1614 16),(R Z5810 u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u64 (R u16 Z2464 16) 64),(R Z6998 u92 92),(R u64 (R u16 Z2464 16) 64),(R u64 (R u16 Z2464 16) 64)⟩,Z3527⟩,⟨⟨Z882,Z5278,Z882,Z882⟩,⟨Z1831,Z6048,Z1831,Z1831⟩,⟨(R u84 Z2696 84),(R Z7255 u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4556,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,(R Z5522 u93 93),Z1127,Z1127⟩,⟨Z2044,Z6524,Z2044,Z2044⟩,⟨(R u121 Z2963 121),Z7699,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1390 u92 92),(R Z5692 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6850,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3376⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4968 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5837 u127 127),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u121 Z2551 121),Z7055,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3586⟩,⟨⟨Z910,(R Z5307 u120 120),Z910,Z910⟩,⟨Z1885,Z6152,Z1885,Z1885⟩,⟨Z2751,Z7341,Z2751,Z2751⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4640 u120 120),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5551 u93 93),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R Z2080 u120 120),Z6620,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3060 121),(R Z7761 u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4842 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5717,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6890,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩,⟨⟨(R Z704 u80 80),(R Z5048 u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1749,(R Z5860 u120 120),Z1749,Z1749⟩,⟨(R u35 Z2619 35),Z7115,(R u35 Z2619 35),(R u35 Z2619 35)⟩,Z3649⟩,⟨⟨(R u84 Z1003 84),Z5382,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1919,Z6246,Z1919,Z1919⟩,⟨(R Z2821 u120 120),Z7495,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4250 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1071 u93 93),Z5432,(R Z1071 u93 93),(R Z1071 u93 93)⟩,⟨Z1974,Z6396,Z1974,Z1974⟩,⟨(R (R Z2875 u120 120) u127 127),Z7602,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4720 u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u121 Z1277 121),Z5601,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2166 108),Z6748,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z491,(R (R Z4877 u12 12) u76 76),Z491,Z491⟩,⟨(R Z1578 u23 23),(R (R Z5787 u120 120) u127 127),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2428,Z6953,Z2428,Z2428⟩,Z3495⟩,⟨⟨(R u1 Z823 1),Z5242,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u35 (R Z1787 u3 3) 35),Z5988,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨Z2667,Z7176,Z2667,Z2667⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4488,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,(R Z5502 u127 127),Z1107,Z1107⟩,⟨(R u71 Z2013 71),Z6464,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2950 121),Z7662,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4795 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1351,(R (R Z5651 u120 120) u127 127),Z1351,Z1351⟩,⟨(R u108 Z2269 108),Z6815,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3328⟩,⟨⟨Z612,(R (R (R Z4901 u12 12) u76 76) u120 120),Z612,Z612⟩,⟨(R u64 Z1624 64),(R Z5816 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7011,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3548⟩,⟨⟨(R Z888 u20 20),(R Z5289 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1857,Z6068,Z1857,Z1857⟩,⟨(R u84 Z2707 84),Z7278,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4580 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R (R Z5529 u93 93) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2054 u8 8),(R Z6548 u92 92),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7722,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),Z387,Z387⟩,⟨Z1395,(R Z5697 u127 127),Z1395,Z1395⟩,⟨Z2308,Z6861,Z2308,Z2308⟩,Z3385⟩,⟨⟨Z657,Z4983,Z657,Z657⟩,⟨(R Z1706 u99 99),(R Z5846 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7060,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3595⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5311 u120 120) u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1897,Z6184,Z1897,Z1897⟩,⟨Z2764,(R Z7359 u92 92),Z2764,Z2764⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4652,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1209 84),(R Z5562 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),Z6666,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7771,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z459,(R (R (R Z4848 u12 12) u76 76) u127 127),Z459,Z459⟩,⟨(R u126 Z1539 126),(R Z5740 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2388 126),Z6895,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3441⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5054 u120 120),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1756,Z5864,Z1756,Z1756⟩,⟨(R u35 Z2629 35),Z7125,(R u35 Z2629 35),(R u35 Z2629 35)⟩,Z3663⟩,⟨⟨(R u84 Z1012 84),(R Z5396 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1923,Z6260,Z1923,Z1923⟩,⟨Z2830,(R Z7525 u92 92),Z2830,Z2830⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4319,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1075 u93 93),Z5441,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1981 7),(R Z6412 u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2884,Z7621,Z2884,Z2884⟩⟩,⟨⟨Z287,(R (R Z4738 u12 12) u76 76),Z287,Z287⟩,⟨Z1302,Z5632,Z1302,Z1302⟩,⟨Z2187,Z6758,Z2187,Z2187⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R (R Z4882 u12 12) u76 76) u127 127),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5795 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2449 u79 79),(R Z6972 u92 92),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3503⟩,⟨⟨(R u65 Z847 65),Z5256,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u35 (R Z1791 u3 3) 35),Z6012,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2672,Z7209,Z2672,Z2672⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4508,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1116,(R Z5510 u93 93),Z1116,Z1116⟩,⟨(R Z2024 u99 99),Z6484,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2955 121),Z7677,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1379,(R Z5669 u120 120),Z1379,Z1379⟩,⟨(R u108 Z2274 108),Z6828,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3352⟩,⟨⟨Z621,Z4929,Z621,Z621⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5822 u127 127),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u121 Z2535 121),Z7025,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3568⟩,⟨⟨Z897,(R Z5295 u120 120),Z897,Z897⟩,⟨(R u108 Z1861 108),Z6100,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2719,Z7318,Z2719,Z2719⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4596,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z5534 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,Z6572,Z2061,Z2061⟩,⟨(R u57 Z3022 57),(R Z7738 u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z410,(R (R Z4832 u12 12) u76 76),Z410,Z410⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5701 u127 127),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2330,Z6876,Z2330,Z2330⟩,Z3410⟩,⟨⟨Z684,Z5007,Z684,Z684⟩,⟨Z1724,(R (R Z5851 u120 120) u127 127),Z1724,Z1724⟩,⟨Z2598,Z7084,Z2598,Z2598⟩,Z3610⟩,⟨⟨(R u84 Z948 84),(R Z5336 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1902,Z6200,Z1902,Z1902⟩,⟨Z2770,Z7372,Z2770,Z2770⟩,(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4672 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,(R (R Z5571 u93 93) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z6684,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3199 126),Z7785,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4858 u12 12) u76 76) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 Z1545 126),(R Z5746 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),Z6900,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3447⟩,⟨⟨(R u7 Z722 7),Z5209,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R Z5868 u127 127),Z1760,Z1760⟩,⟨Z2635,(R Z7134 u92 92),Z2635,Z2635⟩,Z3690⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z5408,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1951,Z6276,Z1951,Z1951⟩,⟨Z2839,Z7533,Z2839,Z2839⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4392 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z5459,Z1082,Z1082⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6428,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨Z2888,Z7637,Z2888,Z2888⟩⟩,⟨⟨Z294,(R (R Z4775 u12 12) u76 76),Z294,Z294⟩,⟨(R Z1337 u92 92),(R Z5640 u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u35 Z2207 35),Z6773,(R u35 Z2207 35),(R u35 Z2207 35)⟩,Z3317⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4890 u12 12) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1606,(R Z5801 u127 127),Z1606,Z1606⟩,⟨(R (R Z2453 u79 79) u127 127),Z6977,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3519⟩,⟨⟨(R u65 Z856 65),(R Z5267 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u35 Z1822 35),Z6030,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2680,Z7233,Z2680,Z2680⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4524,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1123,(R Z5517 u93 93),Z1123,Z1123⟩,⟨Z2036,Z6500,Z2036,Z2036⟩,⟨(R u121 Z2959 121),(R Z7691 u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4808 u12 12) u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1386,Z5680,Z1386,Z1386⟩,⟨(R u108 Z2282 108),(R Z6843 u92 92),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3359⟩,⟨⟨Z632,(R Z4936 u127 127),Z632,Z632⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z5832 u120 120),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R u121 Z2544 121),Z7047,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3581⟩,⟨⟨(R u84 Z904 84),(R Z5302 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1867 u99 99),Z6124,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7332,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4624,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1177,(R (R Z5541 u93 93) u127 127),Z1177,Z1177⟩,⟨Z2074,Z6596,Z2074,Z2074⟩,⟨(R u121 Z3047 121),(R Z7745 u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1458,(R Z5705 u120 120),Z1458,Z1458⟩,⟨Z2345,Z6885,Z2345,Z2345⟩,Z3417⟩,⟨⟨(R Z700 u80 80),(R Z5035 u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1741,Z5855,Z1741,Z1741⟩,⟨Z2610,Z7099,Z2610,Z2610⟩,Z3642⟩,⟨⟨(R u84 Z997 84),(R Z5370 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1909,Z6224,Z1909,Z1909⟩,⟨(R u126 Z2807 126),Z7386,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4700 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5580 u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6712,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3209 126),Z7810,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z483,(R (R Z4866 u12 12) u76 76),Z483,Z483⟩,⟨Z1557,(R Z5771 u120 120),Z1557,Z1557⟩,⟨Z2407,Z6911,Z2407,Z2407⟩,Z3471⟩,⟨⟨(R u16 (R (R Z779 u8 8) u12 12) 16),(R Z5221 u127 127),(R u16 (R (R Z779 u8 8) u12 12) 16),(R u16 (R (R Z779 u8 8) u12 12) 16)⟩,⟨Z1764,(R (R Z5872 u120 120) u127 127),Z1764,Z1764⟩,⟨Z2657,Z7146,Z2657,Z2657⟩,Z3712⟩,⟨⟨Z1028,(R (R Z5416 u120 120) u127 127),Z1028,Z1028⟩,⟨Z1962,Z6352,Z1962,Z1962⟩,⟨(R Z2849 u23 23),Z7560,(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R Z4120 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34589 ok34589)
