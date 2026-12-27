import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s36344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 87046201075363972785569808) (lf 117658213859356) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 105015575691422) (lf 8486529217773582450784) (lf 105015575691422) (lf 105015575691422)) (node (lf 1925227) (lf 8191291198819703324692) (lf 1925227) (lf 1925227))) (node (node (lf 9731907717) (lf 11543085063) (lf 9731907717) (lf 9731907717)) (node (lf 1368201) (lf 9150548925446248644652) (lf 1368201) (lf 1368201)) (node (lf 1477224663142154248) (lf 7231817306008113594376) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 141303419117745) (lf 7305658335394219212826) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1204243) (lf 8264843990133075312664) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 8855301946572114755638) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 8781650052977196253192) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326217) (lf 7674737338654227218470) (lf 3326217) (lf 3326217))) (node (node (lf 1261025489527668744) (lf 125354526933016) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11437512784544503578662) (lf 8486529200181396406336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 8191246158425383026700) (lf 6913040483) (lf 6913040483)) (lf 3473717))) (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 128653330300956) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 131957099724906) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1062978719843958954) (lf 999881586956828694) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293082253) (lf 1026926274868150283) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 131952938975276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996941) (lf 6272631650169745866760) (lf 5167996941) (lf 5167996941)) (node (lf 7986798679) (lf 101166881308704) (lf 7986798679) (lf 7986798679))) (node (node (lf 29138736029715) (lf 9150359763266782461976) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702701) (lf 12214435894) (lf 11879702701) (lf 11879702701)) (node (lf 16577716439) (lf 675616912067182604) (lf 16577716439) (lf 16577716439)) (node (lf 3277077) (lf 7674701315354766327856) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 8855211860285916020764) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925158) (lf 1117015860944044104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 6272586620770541846548) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 702645113813434392) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 7896026213243641315372) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 5682263782215928414216) (lf 1613893) (lf 1613893)) (node (lf 61030076833839) (lf 7305676347593705472022) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187975) (lf 131950455947340) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458380) (lf 98961147363380) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449862223) (lf 6494019600652427411464) (lf 7449862223) (lf 7449862223)) (node (lf 2105593) (lf 1071964470836232224) (lf 2105593) (lf 2105593))) (node (node (lf 10537312389) (lf 7896071238244798824472) (lf 10537312389) (lf 10537312389)) (node (lf 434227) (lf 8634112154473037873206) (lf 434227) (lf 434227)) (node (lf 136354475983000) (lf 828747003226963980) (lf 136354475983000) (lf 136354475983000)) (node (lf 3211553) (lf 909835988728627270) (lf 3211553) (lf 3211553))) (node (node (lf 103364630315148) (lf 8412535038512355262492) (lf 103364630315148) (lf 103364630315148)) (node (lf 12416622745) (lf 1026943867054456908) (lf 12416622745) (lf 12416622745)) (node (lf 61029808365639) (lf 6493992585651732906004) (lf 61029808365639) (lf 61029808365639)) (lf 3260747))) (node (node (node (lf 1105927) (lf 963856091493089308) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 963864884029227052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217785703672605851654) (lf 6051207670890045292552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 8191210135125922136086) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 15033524320) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 9150593965840568942644) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 999900281473581064) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 8191246171619522560036) (lf 3227907) (lf 3227907))) (node (node (lf 118207768879251) (lf 1053925882802569240) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447603) (lf 1035933474257207360) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101321431) (lf 828753600296828940) (lf 15101321431) (lf 15101321431)) (node (lf 3162411) (lf 8781587035567761784900) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 963856087936204828) (lf 14966579351) (lf 14966579351)) (node (lf 864795044384964764) (lf 16107044940) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 131407143526567) (lf 855785094202769428) (lf 131407143526567) (lf 131407143526567)) (lf 3440993)))) (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 8855446047466539712540) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028256) (lf 126458870415456) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545428901930) (lf 828747003898052630) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 221195) (lf 1116991672695062580) (lf 221195) (lf 221195)) (node (lf 12416491657) (lf 8634085127377715462188) (lf 12416491657) (lf 12416491657)) (node (lf 99740291179273090748661770) (lf 738665108095631368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 936849887898239002) (lf 811091) (lf 811091))) (node (node (lf 5570207763) (lf 8855139800492854706200) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 1026920777310076982) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 6051198665889813790732) (lf 5839151123) (lf 5839151123)) (node (lf 3260685) (lf 891813892698193962) (lf 3260685) (lf 3260685))) (node (node (lf 12416393367) (lf 8855491081263790243864) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957927) (lf 8634112159970596012096) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181492323) (lf 6272568606372032331796) (lf 7181492323) (lf 7181492323)) (lf 3424567))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 7084360466799689891884) (lf 29140078338053) (lf 29140078338053)) (node (lf 4765294659) (lf 5534653800828964536328) (lf 4765294659) (lf 4765294659)) (node (lf 15906726061) (lf 7674584207470803320854) (lf 15906726061) (lf 15906726061))) (node (node (lf 774698310208405636) (lf 1116998269764829248) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129204361715875) (lf 8264961099116549947444) (lf 129204361715875) (lf 129204361715875)) (node (lf 5167947789) (lf 7231862342004387381256) (lf 5167947789) (lf 5167947789)) (node (lf 16712130743) (lf 108863999754272) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931262867980292) (lf 8412526029114077249560) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132504104607919) (lf 8855401025763917086774) (lf 132504104607919) (lf 132504104607919)) (node (lf 16577650839) (lf 6493929530858903093260) (lf 16577650839) (lf 16577650839)) (node (lf 3227927) (lf 7674737344151785357360) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 7084360458003596869660) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 15301640264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603336999258325028) (lf 7674539170375017906196) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 83571943997464) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 8855256905078282829868) (lf 15369281669) (lf 15369281669)) (node (lf 11953832472922519257092) (lf 6272559592575707807752) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13503516619794991923246) (lf 7674638250666331865110) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 622603) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 1008905279020564532) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 8781415865796572561416) (lf 16040730831) (lf 16040730831)) (node (lf 1941693) (lf 1071967769371164704) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 8855301930079440338968) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 131953610063926) (lf 12282405043) (lf 12282405043)) (node (lf 14899822746) (lf 8781343810401557757964) (lf 14899822746) (lf 14899822746)) (node (lf 3326241) (lf 936859785516154954) (lf 3326241) (lf 3326241))) (node (node (lf 4228128799) (lf 100066027552796) (lf 4228128799) (lf 4228128799)) (node (lf 9150449853405433594008) (lf 1117015860944044108) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 13208400242012121219142) (lf 828753600833699860) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211601))) (node (node (node (lf 581639) (lf 1080949681804935196) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 11543314476) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 828744803935240200) (lf 127008023044291) (lf 127008023044291)) (node (lf 1657386792661942320) (lf 8781532967083465801750) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473609) (lf 1080990363466727526) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 8855473082258443518004) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 7674701293364533772296) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326211) (lf 7305703377987562766374) (lf 3326211) (lf 3326211))) (node (node (lf 6715326495144419672198) (lf 8265105198911463276568) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916265447573) (lf 12885524544) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038159) (lf 828759097855049740) (lf 14967038159) (lf 14967038159)) (lf 3309867)) (node (node (lf 35736342732825) (lf 10469572636) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592287) (lf 123159664394326) (lf 4362592287) (lf 4362592287)) (node (lf 131407143297191) (lf 1071957876316946452) (lf 131407143297191) (lf 131407143297191)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 8634103132980131954716) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389105) (lf 136354475212896) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307900137643) (lf 747680004065984534) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1269899) (lf 1026920777309929483) (lf 1269899) (lf 1269899)) (node (lf 1515697) (lf 8855464070661142249516) (lf 1515697) (lf 1515697)) (node (lf 15772278987) (lf 101164196823048) (lf 15772278987) (lf 15772278987)) (node (lf 2023651) (lf 855775192826560544) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 6715389545532692463640) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 12214403126) (lf 62126769446959) (lf 62126769446959)) (node (lf 47834326425623) (lf 828743704692031500) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 7674728333653995716650) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 136349643374616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505339063) (lf 136352327729216) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789635) (lf 7231799298206673846292) (lf 15369789635) (lf 15369789635)) (lf 3440955))) (node (node (node (lf 1335443) (lf 85770966892555) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 8264952087519248678956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6644359235) (lf 6272523563778688778248) (lf 6644359235) (lf 6644359235)) (node (lf 1080994218402152620) (lf 7231871356900223533078) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 647185) (lf 9328754760) (lf 647185) (lf 647185)) (node (lf 1053936882281627786) (lf 864790089333997620) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465223) (lf 828753600028393480) (lf 5436465223) (lf 5436465223)) (node (lf 1117028512710705334) (lf 130854232637472) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12147925139) (lf 819738699897421848) (lf 12147925139) (lf 12147925139)) (node (lf 106114751766673) (lf 8634085132875273601078) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843415) (lf 7305586270103599759372) (lf 1843415) (lf 1843415)) (node (lf 3408153) (lf 909831590682116158) (lf 3408153) (lf 3408153))) (node (node (lf 86322065875085) (lf 8412526031313100505116) (lf 86322065875085) (lf 86322065875085)) (node (lf 136901614297269) (lf 1117024657037197384) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789605) (lf 765693303332274196) (lf 15369789605) (lf 15369789605)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 1026904286984699928) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 7896071249239915102252) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 7231790284410349322248) (lf 1630279) (lf 1630279)) (node (lf 131407411994831) (lf 909828289865531414) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433735) (lf 1117010364392734806) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 1116991671688069172) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 7305703361494888349704) (lf 14966972615) (lf 14966972615)) (node (lf 17248952545) (lf 828755800930730020) (lf 17248952545) (lf 17248952545))) (node (node (lf 47830836387863) (lf 1008889885857742872) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 1026926274868215872) (lf 12282388627) (lf 12282388627)) (node (lf 794653) (lf 101164465258508) (lf 794653) (lf 794653)) (node (lf 3260709) (lf 7305793463174249873470) (lf 3260709) (lf 3260709))) (node (node (lf 6375596059) (lf 8265006121918684200988) (lf 6375596059) (lf 6375596059)) (node (lf 172627486654490) (lf 1117018059967332428) (lf 172627486654490) (lf 172627486654490)) (node (lf 15504007367) (lf 8781397857995132813332) (lf 15504007367) (lf 15504007367)) (lf 3359063))) (node (node (node (lf 1630343) (lf 963864887317676076) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 1035922479140929580) (lf 11879637157) (lf 11879637157)) (node (lf 1035945575865442438) (lf 7453160220494521352200) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194321) (lf 747682203089240090) (lf 16175194321) (lf 16175194321))) (node (node (lf 5436219409) (lf 1117021359777448042) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 131953475846196) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 7674728314962298044424) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3514795) (lf 909828290939273254) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551422750854) (lf 8634085116382599184408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846777897163571348) (lf 8855401031261475225664) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332689952801) (lf 891813890684928012) (lf 53332689952801) (lf 53332689952801)) (lf 3178801)) (node (node (lf 35736342700049) (lf 1053928081825824796) (lf 35736342700049) (lf 35736342700049)) (node (lf 4228309023) (lf 125358687682646) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 7305793440084505690132) (lf 1892581) (lf 1892581)) (lf 3359079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 9150620974244193681436) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695665) (lf 131956697071716) (lf 141300197695665) (lf 141300197695665)) (node (lf 129207851638955) (lf 882787994900365334) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 80999653353768227677749252) (lf 105557948629003) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 9150620983040286703660) (lf 1400875) (lf 1400875)) (node (lf 5436448843) (lf 909801896485847048) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 1071947978161569824) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 8412490000317058220056) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 1035927976699068470) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672278) (lf 7453151215494289850380) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326223) (lf 936849889374634032) (lf 3326223) (lf 3326223))) (node (node (lf 10671595675) (lf 7895981168451274506268) (lf 10671595675) (lf 10671595675)) (node (lf 105015642742935) (lf 622664) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007331) (lf 8191029990041315360788) (lf 15504007331) (lf 15504007331)) (lf 3408193))) (node (node (node (lf 872488965) (lf 117656804573195) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 98967589650476) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 7305541231908302716936) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929839) (lf 8781397859094644441110) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647199) (lf 117656804573260) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 8412580087702768582708) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 7453232278088559411208) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 1071961172301299744) (lf 25233924214) (lf 25233924214))) (node (node (lf 99516071190661) (lf 8633895965198249279512) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607889) (lf 8486529194683838267446) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101255833) (lf 6051225687487578062860) (lf 15101255833) (lf 15101255833)) (node (lf 3195163) (lf 909834889216999492) (lf 3195163) (lf 3195163))) (node (node (lf 86321998758028) (lf 98966515908636) (lf 86321998758028) (lf 86321998758028)) (node (lf 16711622839) (lf 1035945568885194828) (lf 16711622839) (lf 16711622839)) (node (lf 15369543845) (lf 882786895388737556) (lf 15369543845) (lf 15369543845)) (lf 3490121))) (node (node (node (lf 11074183301) (lf 10201653272) (lf 11074183301) (lf 11074183301)) (node (lf 56628540137507) (lf 8855301941074556616748) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630151028807) (lf 8191020976244990836744) (lf 56630151028807) (lf 56630151028807)) (node (lf 8855513644349823500462) (lf 7231979443291280621590) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695919) (lf 1080987064931844192) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 8855401024664405458996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 882806691161735176) (lf 62127843434573) (lf 62127843434573)) (node (lf 3162371) (lf 7231979450987862016036) (lf 3162371) (lf 3162371))) (node (node (lf 84023517438318590189256710) (lf 963853888912982040) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 12885491776) (lf 169328347856932) (lf 169328347856932)) (node (lf 12913153249393488019486) (lf 936825693675978764) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227943) (lf 7674755366246876266558) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 8855301932278463594524) (lf 10671579287) (lf 10671579287)) (node (lf 12953559197) (lf 15435874380) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 828759098391920660) (lf 16040911015) (lf 16040911015)) (lf 3244383))) (node (node (node (lf 9739988966106397196292) (lf 1080958477897957420) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 8412679162496524402732) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 693629111553441800) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057660081) (lf 891797393312579610) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456905) (lf 6641530511643681980440) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 7896071254737473241142) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 8191246156226359771144) (lf 132506252353681) (lf 132506252353681)) (node (lf 3211529) (lf 7674701309857208188966) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 8486529178191163850776) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 8634085138372831739968) (lf 1499191) (lf 1499191)) (node (lf 17248821471) (lf 7231979437793722482700) (lf 17248821471) (lf 17248821471)) (lf 3309873)) (node (node (lf 87046200935750735069642768) (lf 8412679153700431380508) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105565935550638) (lf 8855491115348650704982) (lf 105565935550638) (lf 105565935550638)) (node (lf 1974501) (lf 7674737328758622568468) (lf 1974501) (lf 1974501)) (lf 3441003))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 8412724189696705167388) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 8855464099248444571744) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 8781587009179482718228) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10268844169) (lf 819754091852234759) (lf 10268844169) (lf 10268844169)) (node (lf 12416589989) (lf 117659287601196) (lf 12416589989) (lf 12416589989)) (node (lf 1477224663142137864) (lf 7305604282303086018568) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9445818464107209818288) (lf 7305703371390492999706) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1543675923) (lf 8412417942723020161048) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 105565330604086) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 5534689831825006821388) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3178765) (lf 8191246172719034187814) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 8634112137980363456536) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503578646) (lf 8634103152771341254720) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 8191291194421656813580) (lf 7181475939) (lf 7181475939)) (lf 3522869))) (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 131951865233436) (lf 29140078338083) (lf 29140078338083)) (node (lf 1153027620231119024) (lf 136355146301546) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1071985919098699946) (lf 6272631657866327261206) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95118293049477) (lf 1053947873035026439) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218878664867) (lf 136350985551916) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436448837) (lf 6493992579054663139336) (lf 5436448837) (lf 5436448837)) (node (lf 7986798647) (lf 891809487940616224) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004497941) (lf 94568200896536) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 8265105215404137693238) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038103) (lf 6051207673089068548108) (lf 14967038103) (lf 14967038103)) (node (lf 3293461) (lf 7305793455477668479024) (lf 3293461) (lf 3293461))) (node (node (lf 18143888236565) (lf 9150359765465805717532) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651925142) (lf 15033172040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 55531981545509) (lf 828747003763834900) (lf 55531981545509) (lf 55531981545509)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 702645114081869848) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 8264961094718503436332) (lf 15369347237) (lf 15369347237)) (node (lf 55530236715075) (lf 666607513789169672) (lf 55530236715075) (lf 55530236715075)) (node (lf 110620845065368920025317422) (lf 8781415873493153955862) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302673) (lf 136348770959436) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 1026919677798449204) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448523) (lf 7231889363602151653384) (lf 14027448523) (lf 14027448523)) (node (lf 2039993) (lf 936857579513495584) (lf 2039993) (lf 2039993))) (node (node (lf 12147990677) (lf 8412580072309605793816) (lf 12147990677) (lf 12147990677)) (node (lf 3557187619) (lf 126456051843126) (lf 3557187619) (lf 3557187619)) (node (lf 14966939803) (lf 7010456379322219577356) (lf 14966939803) (lf 14966939803)) (node (lf 3244321) (lf 936857586492899398) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 8486322014807327686684) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 1035951066443415628) (lf 16711622837) (lf 16711622837)) (node (lf 56631493189671) (lf 7305649324896429572116) (lf 56631493189671) (lf 56631493189671)) (lf 3342667))) (node (node (node (lf 73735) (lf 1008892087498440732) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 1008900880974020652) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821732469624815622) (lf 6124994647185017716744) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856716849) (lf 7305793441184017317910) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473613) (lf 1053967664244621323) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 123157382692916) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 1071957875511640072) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260675) (lf 828755801064947750) (lf 3260675) (lf 3260675))) (node (node (lf 100615985504407) (lf 1080947480969445400) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973740181) (lf 1053947873035124800) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101321423) (lf 7305658327697637818380) (lf 15101321423) (lf 15101321423)) (lf 3195179)) (node (node (lf 14966841503) (lf 1008892084880998428) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 16643981388) (lf 1564735) (lf 1564735)) (node (lf 127008828350631) (lf 891813891221798932) (lf 127008828350631) (lf 127008828350631)) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3457393) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 9150593952646429409308) (lf 3422871587) (lf 3422871587)) (node (lf 175926222913568) (lf 128657893703776) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630361895557480490) (lf 7010456384819777716246) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 352267) (lf 12080701492) (lf 352267) (lf 352267)) (node (lf 1515685) (lf 8855446056262632734764) (lf 1515685) (lf 1515685)) (node (lf 12175328513094792527882) (lf 747672307484590088) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811059) (lf 855774093314916384) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 9150287705672744402968) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1035927976699035702) (lf 1450033) (lf 1450033)) (node (lf 1613973) (lf 6124985642184786214924) (lf 1613973) (lf 1613973)) (node (lf 3293453) (lf 936849888971980842) (lf 3293453) (lf 3293453))) (node (node (lf 10268876937) (lf 128653061865496) (lf 10268876937) (lf 10268876937)) (node (lf 101717107957911) (lf 126456722931776) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181459523) (lf 6493929535256949604372) (lf 7181459523) (lf 7181459523)) (lf 3522871))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 810742495758942252) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 5682227753418909384712) (lf 5033730115) (lf 5033730115)) (node (lf 16175177957) (lf 8191093041535610290198) (lf 16175177957) (lf 16175177957))) (node (node (lf 774704907278172292) (lf 12885426183) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 783720904639398026) (lf 8412535051706494795828) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12248998395249496195084) (lf 7305649318299359805448) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577781975) (lf 111063023042592) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876947) (lf 8486313005409049673752) (lf 10268876947) (lf 10268876947)) (node (lf 12953460909) (lf 117659958689846) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 828744804203675660) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277079) (lf 8191246178216592326704) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 810733699934355484) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288719541) (lf 15435874376) (lf 106115288719541) (lf 106115288719541)) (node (lf 1603336999258325028) (lf 8191048004439824875540) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 83571944030232) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 100067101294636) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543875) (lf 6493920521460625080328) (lf 15369543875) (lf 15369543875)) (node (lf 132507192090855) (lf 855785094336987158) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433739) (lf 1008923973335646294) (lf 1433739) (lf 1433739)) (node (lf 103915460059301) (lf 1026919677798481972) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 828759097586614280) (lf 13893198023) (lf 13893198023)) (node (lf 17181802684) (lf 1071971067906097184) (lf 17181802684) (lf 17181802684))) (node (node (lf 30238247673875) (lf 9150449835259330035736) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170915) (lf 136351656640566) (lf 12148170915) (lf 12148170915)) (node (lf 1654938) (lf 738667307118886924) (lf 1654938) (lf 1654938)) (node (lf 3178789) (lf 1071967774337515594) (lf 3178789) (lf 3178789))) (node (node (lf 6375612447) (lf 864776895194464284) (lf 6375612447) (lf 6375612447)) (node (lf 4228210715) (lf 15033172044) (lf 4228210715) (lf 4228210715)) (node (lf 13208400242012121219110) (lf 7231871355800711905300) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244369))) (node (node (node (lf 1122439) (lf 1116978478823964700) (lf 1122439) (lf 1122439)) (node (lf 12282355879) (lf 963864884029259820) (lf 12282355879) (lf 12282355879)) (node (lf 963883583311200390) (lf 7010438362724686807048) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 202317723467824) (lf 7674737329858134196246) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5435957257) (lf 1117019160485757030) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 9150620987438333214772) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 8191210127429340741640) (lf 53331750363153) (lf 53331750363153)) (node (lf 3350935) (lf 855785095410728998) (lf 3350935) (lf 3350935))) (node (node (lf 7895918115861830975622) (lf 8634040080386325397528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 8412679173491640680512) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038111) (lf 7674638245168773726220) (lf 14967038111) (lf 14967038111)) (lf 3391789)) (node (node (lf 53328528777241) (lf 963856087936237596) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356211759) (lf 8486529212276024311894) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805189808295) (lf 7305766418486741418004) (lf 135805189808295) (lf 135805189808295)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 8855464061865049227292) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744825) (lf 126459138850916) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407411962059) (lf 792716001010778134) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1400971) (lf 1035927978913873974) (lf 1400971) (lf 1400971)) (node (lf 1450121) (lf 9150611975841031946284) (lf 1450121) (lf 1450121)) (node (lf 15772246211) (lf 855758700152094728) (lf 15772246211) (lf 15772246211)) (node (lf 2023603) (lf 882796790993436704) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 774702703623634968) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 963870381587398710) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 7010429357724455305228) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 855785096081817648) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 6641602571436743295004) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 123151745384520) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789603) (lf 7305586274501646270484) (lf 15369789603) (lf 15369789603)) (lf 3473723))) (node (node (node (lf 1597587) (lf 105562176487435) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 8486313016404165951532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277955) (lf 6493884492663606050824) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 7305658333195195957270) (lf 1957999) (lf 1957999))) (node (node (lf 385035) (lf 117653516124167) (lf 385035) (lf 385035)) (node (lf 1053937981793255562) (lf 864790089602433076) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6376005711) (lf 7010510420318724866056) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 891817184522125344) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 819738700165857304) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607917) (lf 8855446061760190873654) (lf 132504104607917) (lf 132504104607917)) (node (lf 2040023) (lf 7674521151578461880332) (lf 2040023) (lf 2040023)) (node (lf 3424537) (lf 936853188446388286) (lf 3424537) (lf 3424537))) (node (node (lf 103914386186389) (lf 8486313007608072929308) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526455) (lf 16107044936) (lf 12953526455) (lf 12953526455)) (node (lf 125909316706469) (lf 792714901499150356) (lf 125909316706469) (lf 125909316706469)) (lf 3408201))) (node (node (node (lf 10000375941) (lf 1035911486239457304) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 8265006130714777223212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47833655337027) (lf 7305577260705321746440) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411994799) (lf 936849887629803542) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695879) (lf 14362402902) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 12080218164) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 7674638242969750470664) (lf 16040714439) (lf 16040714439)) (node (lf 17248952513) (lf 828759099465662500) (lf 17248952513) (lf 17248952513))) (node (node (lf 47832447000599) (lf 1053925882802536472) (lf 47832447000599) (lf 47832447000599)) (node (lf 819754100241744018) (lf 1035933474257174592) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 630813) (lf 855760899175350284) (lf 630813) (lf 630813)) (node (lf 3309861) (lf 7674728344649111994430) (lf 3309861) (lf 3309861))) (node (node (lf 4228112407) (lf 8412580074508629049372) (lf 4228112407) (lf 4228112407)) (node (lf 172626681348122) (lf 15301640268) (lf 172626681348122) (lf 172626681348122)) (node (lf 15504007335) (lf 6494019607249497178132) (lf 15504007335) (lf 15504007335)) (lf 3490135))) (node (node (node (lf 1122313) (lf 1008900883591462956) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 1080958476085723180) (lf 12416508069) (lf 12416508069)) (node (lf 8486466157489704943750) (lf 7674521149379438624776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194289) (lf 765696601867157530) (lf 16175194289) (lf 16175194289))) (node (node (lf 9731940489) (lf 16643981323) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 136351522422836) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 8191237149027105013768) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 8855446045267516456984) (lf 1253401) (lf 1253401)) (node (lf 828761849185206420) (lf 117660629778496) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510223393) (lf 909828289194442764) (lf 6510223393) (lf 6510223393)) (lf 3211569)) (node (node (lf 53328528744465) (lf 1080949679992700956) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691372719) (lf 8634112172065223917654) (lf 106115691372719) (lf 106115691372719)) (node (lf 16712081639) (lf 7674728321559367811092) (lf 16712081639) (lf 16712081639)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 126454307012636) (lf 12013887651) (lf 12013887651)) (node (lf 869299194305118384) (lf 136354743648356) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1071986469458690250) (lf 891795194289324054) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81000833945388945089052676) (lf 105562176585792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154485291) (lf 126455380754476) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 936823494652723208) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 891806189405683744) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 8486276976612030644248) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 1053942375476985910) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419007622332438) (lf 7674512144379207122956) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178773) (lf 999900284157935664) (lf 3178773) (lf 3178773))) (node (node (lf 10537361555) (lf 8412490002516081475612) (lf 10537361555) (lf 10537361555)) (node (lf 135802505322663) (lf 1053959967663112264) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772442819) (lf 8781325800401094754324) (lf 15772442819) (lf 15772442819)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 123154362793995) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 7084369473998944649260) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 7674476113383164837896) (lf 15235342531) (lf 15235342531)) (node (lf 62129856897103) (lf 6494019608349008805910) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647215) (lf 123154362794060) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 8486367063997741006900) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 7674593206973476683784) (lf 7449731147) (lf 7449731147)) (node (lf 3080313) (lf 891820483057057824) (lf 3080313) (lf 3080313))) (node (node (lf 10268876933) (lf 8855256894083166552088) (lf 10268876933) (lf 10268876933)) (node (lf 8855301943827497320592) (lf 8634103147273783115830) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2040033) (lf 6125012663782550487052) (lf 2040033) (lf 2040033)) (node (lf 3244315) (lf 936856486981271620) (lf 3244315) (lf 3244315))) (node (node (lf 103364630364308) (lf 819740899189112860) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953526453) (lf 1053959967663112268) (lf 12953526453) (lf 12953526453)) (node (lf 130307497435301) (lf 891794094777696276) (lf 130307497435301) (lf 130307497435301)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 810733704162213916) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 9150449846254446313516) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 8781316786604770230280) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080995317913600174) (lf 7305766419586253045782) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7600842271574581133446) (lf 1117015861950873696) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 117659824472116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 891813890416492552) (lf 53331750412361) (lf 53331750412361)) (node (lf 3187075) (lf 7674701308757696561188) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279848181766) (lf 1008889885857775640) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856916) (lf 963875879145537600) (lf 169328347856916) (lf 169328347856916)) (node (lf 1576312652513787934) (lf 1071933684510359564) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3260711) (lf 8781587032269226901566) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 9150449837458353291292) (lf 12819095707) (lf 12819095707)) (node (lf 12685058221) (lf 1117021358502264908) (lf 12685058221) (lf 12685058221)) (node (lf 16577781959) (lf 7231916391796985692180) (lf 16577781959) (lf 16577781959)) (lf 3277151))) (node (node (node (lf 79791760533807327459983364) (lf 1116987273641295879) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450151) (lf 8486466138791496826924) (lf 1450151) (lf 1450151)) (node (lf 44535120437257) (lf 6125012661583527231496) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248952529) (lf 936833390257373210) (lf 17248952529) (lf 17248952529))) (node (node (lf 14026940553) (lf 702645109585575960) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 8265006136212335362102) (lf 12819243183) (lf 12819243183)) (node (lf 131956429430990) (lf 7674755336560062316552) (lf 131956429430990) (lf 131956429430990)) (node (lf 3227913) (lf 7305793449980110340134) (lf 3227913) (lf 3227913))) (node (node (lf 18143619751945) (lf 8634103130781108699160) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 8855446067257749012544) (lf 30239992635415) (lf 30239992635415)) (node (lf 17248821457) (lf 7305766414088694906892) (lf 17248821457) (lf 17248821457)) (lf 3375413)) (node (node (lf 87046201075363972919820312) (lf 8486466129995403804700) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 105565935550622) (lf 9150666042126304673878) (lf 105565935550622) (lf 105565935550622)) (node (lf 2040037) (lf 8191246162823429537812) (lf 2040037) (lf 2040037)) (lf 3457387))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 8486511165991677591580) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 9150612004428334268512) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545429098570) (lf 693636808134836246) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 684626317392527492) (lf 819754091852234763) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879620745) (lf 8412724198492798189612) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 7674539163777948139528) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 891813891624452122) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 8486204919017992585240) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 100060658991158) (lf 12819226791) (lf 12819226791)) (node (lf 131956429430928) (lf 5682263784414951669772) (lf 131956429430928) (lf 131956429430928)) (node (lf 3195149) (lf 828759099868315690) (lf 3195149) (lf 3195149))) (node (node (lf 10268893333) (lf 8855473066865280729112) (lf 10268893333) (lf 10268893333)) (node (lf 11437512780695877238806) (lf 8855464081656258527296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6778806339) (lf 5682272796012252938260) (lf 6778806339) (lf 6778806339)) (lf 3359031))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 136349911810076) (lf 55528357404707) (lf 55528357404707)) (node (lf 1153027620096901296) (lf 136355548954736) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16175177963) (lf 6493992586751244533782) (lf 16175177963) (lf 16175177963))) (node (node (lf 6346382602072256233604) (lf 1053947873035026443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 819754093328646196) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388872717) (lf 828752500516749320) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 104465953177632) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029701) (lf 810731500911099928) (lf 29138736029701) (lf 29138736029701)) (node (lf 132503030849709) (lf 8412679167994082541622) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577650887) (lf 6124994649384040972300) (lf 16577650887) (lf 16577650887)) (node (lf 3162391) (lf 7674728336952530599984) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 94568469331996) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076626847213796245654) (lf 1080989262411497544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 195719848542276) (lf 7010456383720266088468) (lf 195719848542276) (lf 195719848542276)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 774702707851493400) (lf 4630618117) (lf 4630618117)) (node (lf 12148056197) (lf 8412535047308448284716) (lf 12148056197) (lf 12148056197)) (node (lf 55530505183301) (lf 6051198663690790535176) (lf 55530505183301) (lf 55530505183301)) (node (lf 13503521126143666798638) (lf 828759098526138390) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1433745) (lf 622599) (lf 1433745) (lf 1433745)) (node (lf 1351106279510409228) (lf 12080185396) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448519) (lf 7305676339897124077576) (lf 14027448519) (lf 14027448519)) (node (lf 2105581) (lf 999907975236206624) (lf 2105581) (lf 2105581))) (node (node (lf 12147925125) (lf 8486367048604578218008) (lf 12147925125) (lf 12147925125)) (node (lf 450611) (lf 128655075131446) (lf 450611) (lf 450611)) (node (lf 1818826) (lf 7305604284502109274124) (lf 1818826) (lf 1818826)) (node (lf 3277089) (lf 999907981276201030) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 8633895967397272535068) (lf 2214846491) (lf 2214846491)) (node (lf 12953526425) (lf 1053965465221333068) (lf 12953526425) (lf 12953526425)) (node (lf 61029808136231) (lf 7674584206371291693076) (lf 61029808136231) (lf 61029808136231)) (lf 3391821))) (node (node (node (lf 188423) (lf 1026906486276390940) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1026915279751938092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 6272568599774962565128) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 202317723713616) (lf 7674728322658879438870) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5435957261) (lf 1117018060974129252) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 8486529193584326639668) (lf 3288719399) (lf 3288719399)) (node (lf 44535388905489) (lf 7231979435594699227144) (lf 44535388905489) (lf 44535388905489)) (node (lf 3293443) (lf 828759099599880230) (lf 3293443) (lf 3293443))) (node (node (lf 118209782145171) (lf 1116976278525280280) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996995733) (lf 1080969471202000960) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101321375) (lf 7453232280287582666764) (lf 15101321375) (lf 15101321375)) (lf 3244331)) (node (node (lf 35736342749209) (lf 1035913683047874588) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592311) (lf 8412724221582542372950) (lf 4362592311) (lf 4362592311)) (node (lf 135805726941383) (lf 909828289731313684) (lf 135805726941383) (lf 135805726941383)) (lf 3375461)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 6644097059) (lf 123155772080156) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421881) (lf 9150666047623862812768) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407546245347) (lf 7674539171474529533974) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 614411) (lf 12080021515) (lf 614411) (lf 614411)) (node (lf 1351817) (lf 9150593961442522431532) (lf 1351817) (lf 1351817)) (node (lf 13893198019) (lf 765686706262507528) (lf 13893198019) (lf 13893198019)) (node (lf 679987) (lf 936838887815544864) (lf 679987) (lf 679987))) (node (node (lf 3422740499) (lf 85772107743256) (lf 3422740499) (lf 3422740499)) (node (lf 35737416622125) (lf 1053942375476953142) (lf 35737416622125) (lf 35737416622125)) (node (lf 1605780) (lf 6272559594774731063308) (lf 1605780) (lf 1605780)) (node (lf 3326221) (lf 1071957877793341482) (lf 3326221) (lf 3326221))) (node (node (lf 12416393365) (lf 9150666008041444212760) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091751) (lf 128655746220096) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 828744804740546580) (lf 15504023779) (lf 15504023779)) (lf 3359035))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 55528357404677) (lf 810742496027377708) (lf 55528357404677) (lf 55528357404677)) (node (lf 5033746499) (lf 630578716770140168) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 828753600967917590) (lf 16175177901) (lf 16175177901))) (node (node (lf 253969) (lf 12886007872) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 8855256909476329340980) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 7674584199774221926408) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 114361557975072) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 8855247886883911794712) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 8412724203990356328502) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068439) (lf 7010438364923710062604) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293463) (lf 882809992917844030) (lf 3293463) (lf 3293463))) (node (node (lf 2214830093) (lf 7896017197248293535772) (lf 2214830093) (lf 2214830093)) (node (lf 12416639157) (lf 1080992560946430024) (lf 12416639157) (lf 12416639157)) (node (lf 195719848296484) (lf 738671705165398036) (lf 195719848296484) (lf 195719848296484)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 963853892201398296) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 864785691287486508) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543813) (lf 828743704423596040) (lf 15369543813) (lf 15369543813)) (node (lf 132507192090831) (lf 882806692101259286) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695883) (lf 1035945571099918422) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 1035926877187440692) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 7010555456314998652936) (lf 14966972619) (lf 14966972619)) (node (lf 17249018097) (lf 828753601907441700) (lf 17249018097) (lf 17249018097))) (node (node (lf 47830433718291) (lf 105563317338136) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170899) (lf 105558217130048) (lf 12148170899) (lf 12148170899)) (node (lf 14899822746) (lf 747674506507845644) (lf 14899822746) (lf 14899822746)) (node (lf 3195173) (lf 999913478834339920) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 864776895462899740) (lf 2080595991) (lf 2080595991)) (node (lf 172627486720042) (lf 1053967664244621388) (lf 172627486720042) (lf 172627486720042)) (node (lf 13208400238163494748198) (lf 7305658332095684329492) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260753))) (node (node (node (lf 1237127) (lf 10470088732) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 1008900880974053420) (lf 15503646887) (lf 15503646887)) (node (lf 1035941177349128326) (lf 7231799291609604079624) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194349) (lf 8191246163922941165590) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288604689) (lf 15435874315) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 126455917625396) (lf 4228243499) (lf 4228243499)) (node (lf 62127843385361) (lf 7305793433487435923464) (lf 62127843385361) (lf 62127843385361)) (node (lf 3449251) (lf 882806693175001126) (lf 3449251) (lf 3449251))) (node (node (lf 7896026202252887867526) (lf 8412724187497681911832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 8486466149786613104704) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008928926440472734) (lf 855785093665898508) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440941)) (node (node (lf 53328528777233) (lf 1026906483658948636) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356211743) (lf 8634103164865969160278) (lf 35738356211743) (lf 35738356211743)) (node (lf 9076870067985174806694) (lf 7674701299961603538964) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506533)))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 125354795368476) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744817) (lf 8855491123045232099428) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407411962027) (lf 101165136347158) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1663115) (lf 1116992772206690358) (lf 1663115) (lf 1663115)) (node (lf 1515657) (lf 125355869110316) (lf 1515657) (lf 1515657)) (node (lf 1053955576127045770) (lf 882780298318970888) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1859763) (lf 891803990382395424) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 774702703892070424) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 1008906378532192310) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426780905495) (lf 7231790286609372577804) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260687) (lf 882806693846089776) (lf 3260687) (lf 3260687))) (node (node (lf 10404098780955983101962) (lf 774704902646890524) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642841255) (lf 128649974612040) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772475619) (lf 7453160227091591118868) (lf 15772475619) (lf 15772475619)) (lf 3350935))) (node (node (node (lf 1597603) (lf 9060286475) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 8855247897879028072492) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 828739306377019400) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929895) (lf 7674593214670058078230) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647179) (lf 1105992) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 7896071253637961613364) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 7231871349203642138632) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 909831583300042784) (lf 25233924214) (lf 25233924214))) (node (node (lf 99516339658901) (lf 8412535036313332006936) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460881) (lf 9150593966940080570422) (lf 12953460881) (lf 12953460881)) (node (lf 1761433) (lf 8781325796003048243212) (lf 1761433) (lf 1761433)) (node (lf 3490073) (lf 1071961177267748926) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186381) (lf 8855247889082935050268) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288719513) (lf 16643981384) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906676933) (lf 101165002129428) (lf 15906676933) (lf 15906676933)) (lf 3424585))) (node (node (node (lf 11074117765) (lf 1080947482513244184) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 8486367059599694495788) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 7453151213295266594824) (lf 56629748359235) (lf 56629748359235)) (node (lf 1080995317913796814) (lf 999900282413105174) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1433759) (lf 1026943867054456843) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 8412679166894570913844) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 8191147077034557440008) (lf 16040845519) (lf 16040845519)) (node (lf 17248821441) (lf 855785095276511268) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832446984211) (lf 1080947480969412632) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 1053947873035092032) (lf 1482805) (lf 1482805)) (node (lf 191321466306588) (lf 891789696731185164) (lf 191321466306588) (lf 191321466306588)) (node (lf 3162407) (lf 7674737351848366751806) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 8486367050803601473564) (lf 6375596055) (lf 6375596055)) (node (lf 12953559221) (lf 1053968763756265548) (lf 12953559221) (lf 12953559221)) (node (lf 16577847527) (lf 828755799856988180) (lf 16577847527) (lf 16577847527)) (lf 3178845))) (node (node (node (lf 40133852209157) (lf 1026915282100977708) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368229) (lf 1116987273641558060) (lf 1368229) (lf 1368229)) (node (lf 44535120453701) (lf 8191029983444245594120) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177937) (lf 101165404782618) (lf 16175177937) (lf 16175177937))) (node (node (lf 11879456909) (lf 16644137080) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 864791188845625398) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 8781532959386884407304) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3383707) (lf 999900283486847014) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768341) (lf 9150593950447406153752) (lf 18143619768341) (lf 18143619768341)) (node (lf 846776247694688404) (lf 8412724209487914467392) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1585320401457250336) (lf 936849886958714892) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244337)) (node (node (lf 53330676293657) (lf 1116978477548535836) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691372703) (lf 8855473100950141190230) (lf 106115691372703) (lf 106115691372703)) (node (lf 1974503) (lf 8191237155624174780436) (lf 1974503) (lf 1974503)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 8855491083462813499420) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545776) (lf 131956831289446) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1071986469458690218) (lf 909809593067241494) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81000834017446539126980612) (lf 1008911878707740736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7181017131) (lf 128654404042796) (lf 7181017131) (lf 7181017131)) (node (lf 5167996997) (lf 999873890375434248) (lf 5167996997) (lf 5167996997)) (node (lf 8121147479) (lf 936842186350477344) (lf 8121147479) (lf 8121147479))) (node (node (lf 801725406134829203) (lf 8633850929201975492632) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 91882494649641645491191824) (lf 1080963973643862070) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104422856248573974) (lf 8191020978444014092300) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3195157) (lf 1071957878195994672) (lf 3195157) (lf 3195157))) (node (node (lf 10671579283) (lf 8486276978811053899804) (lf 10671579283) (lf 10671579283)) (node (lf 135802505322647) (lf 14362001480) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772442787) (lf 6051225691885624573972) (lf 15772442787) (lf 15772442787)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 126452897726475) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 819749695013699628) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 8190984947447971807240) (lf 15235375299) (lf 15235375299)) (node (lf 62129856897071) (lf 828755799991205910) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 81605370723245044590002182) (lf 125351037075467) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 8855301945472603127860) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 8191102041038283653128) (lf 6375989319) (lf 6375989319)) (node (lf 17249018103) (lf 936856480001851424) (lf 17249018103) (lf 17249018103))) (node (node (lf 12147957909) (lf 100065759117336) (lf 12147957909) (lf 12147957909)) (node (lf 1466419) (lf 8855464076158700388406) (lf 1466419) (lf 1466419)) (node (lf 1843353) (lf 6272586616372495335436) (lf 1843353) (lf 1843353)) (node (lf 3277083) (lf 999906881764573252) (lf 3277083) (lf 3277083))) (node (node (lf 103364630364300) (lf 7896026204447548293148) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115288703129) (lf 1117010363385823308) (lf 106115288703129) (lf 106115288703129)) (node (lf 1062975421309026468) (lf 936830091722489876) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195211))) (node (node (node (lf 13221798021) (lf 85770967285788) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 105564659515436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 5682272789415183171592) (lf 56630687883331) (lf 56630687883331)) (node (lf 1080995317645164718) (lf 7453340372176197894166) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187857) (lf 15033491552) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 8412724202890844700724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 909828288926007304) (lf 62127843434569) (lf 62127843434569)) (node (lf 3195139) (lf 7674728330355460833316) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 1026904284635693080) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387137825643986964) (lf 1008911876090331200) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913153249393488019486) (lf 828752500785184780) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309863) (lf 7674737355146901635140) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 105563585773596) (lf 14966579355) (lf 14966579355)) (node (lf 12685058205) (lf 15704342604) (lf 12685058205) (lf 12685058205)) (node (lf 15503777959) (lf 7305703368091958116372) (lf 15503777959) (lf 15503777959)) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 1116987274648551468) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 8634040091381441675308) (lf 12416508041) (lf 12416508041)) (node (lf 1477224663142154308) (lf 828747002958528520) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 17248952497) (lf 828752501724708890) (lf 17248952497) (lf 17248952497))) (node (node (lf 14027202705) (lf 702645109854011416) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 8486367065097252634678) (lf 16040468655) (lf 16040468655)) (node (lf 123159329751184) (lf 8191291192222633558024) (lf 123159329751184) (lf 123159329751184)) (node (lf 3260681) (lf 7674728331454972461094) (lf 3260681) (lf 3260681))) (node (node (lf 1261025489527685140) (lf 8855464059666025971736) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 34638307581975) (lf 9150593972437638709312) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752589668560) (lf 7674728317161321299980) (lf 140752589668560) (lf 140752589668560)) (lf 3391797)) (node (node (lf 87046201075363972919820304) (lf 8634040082585348653084) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105565935485086) (lf 131955757547606) (lf 105565935485086) (lf 105565935485086)) (node (lf 2040049) (lf 8781541973183208931348) (lf 2040049) (lf 2040049)) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 8634085118581622439964) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028272) (lf 125359358771296) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545429098538) (lf 6125012669280108625942) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 106507) (lf 1008905281637974068) (lf 106507) (lf 106507)) (node (lf 1450149) (lf 8486511174787770613804) (lf 1450149) (lf 1450149)) (node (lf 12175202411205714526218) (lf 8781343808202534502408) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974899) (lf 909828290133966874) (lf 974899) (lf 974899))) (node (node (lf 3422724115) (lf 8633778871607937433624) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 1008906378532159542) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 666609712812425228) (lf 5839151171) (lf 5839151171)) (node (lf 3244301) (lf 882806693443436586) (lf 3244301) (lf 3244301))) (node (node (lf 10268893321) (lf 126454038577176) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091763) (lf 125357211287616) (lf 105015777091763) (lf 105015777091763)) (node (lf 6778806307) (lf 6051207677487115059220) (lf 6778806307) (lf 6778806307)) (lf 3408183))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 6715425585324827770924) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 5460866824533992112136) (lf 1597507) (lf 1597507)) (node (lf 15906726117) (lf 828752501456273430) (lf 15906726117) (lf 15906726117))) (node (node (lf 702640716170477700) (lf 1080969471201902603) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129204227498147) (lf 7896026217641687826484) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436448781) (lf 7010501413119470108680) (lf 5436448781) (lf 5436448781)) (node (lf 16712130791) (lf 107764488110112) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 7896017195049270280216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953460911) (lf 8486466144289054965814) (lf 12953460911) (lf 12953460911)) (node (lf 14430036119) (lf 6272568601973985820684) (lf 14430036119) (lf 14430036119)) (node (lf 3211543) (lf 8191237171017337569328) (lf 3211543) (lf 3211543))) (node (node (lf 2214830107) (lf 6715425576528734748700) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361651826838) (lf 1117018059967332424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 195719848542244) (lf 7305604288900155785236) (lf 195719848542244) (lf 195719848542244)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 810731504870522904) (lf 2483200005) (lf 2483200005)) (node (lf 15369412773) (lf 8633895976193365557292) (lf 15369412773) (lf 15369412773)) (node (lf 55530236715013) (lf 6124985639985762959368) (lf 55530236715013) (lf 55530236715013)) (node (lf 13503521126143398363182) (lf 7305703369191469744150) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695889) (lf 1105996) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 963869282075770932) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 7674611221371986198536) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 1071965570347876384) (lf 2105533) (lf 2105533))) (node (node (lf 6641530511650192507012) (lf 8633941001194523066392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417811) (lf 9150666024534118629430) (lf 417811) (lf 417811)) (node (lf 1818778) (lf 7674539165976971395084) (lf 1818778) (lf 1818778)) (node (lf 3293473) (lf 1071965575314260038) (lf 3293473) (lf 3293473))) (node (node (lf 2214846487) (lf 8855256896282189807644) (lf 2214846487) (lf 2214846487)) (node (lf 16711688377) (lf 1080987063388209228) (lf 16711688377) (lf 16711688377)) (node (lf 65427854647335) (lf 6494001592850987663380) (lf 65427854647335) (lf 65427854647335)) (lf 3178833))) (node (node (node (lf 319495) (lf 1035913685262712860) (lf 319495) (lf 319495)) (node (lf 12282290339) (lf 1116987273641525292) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 6493929528659879837704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723713584) (lf 8191237156723686408214) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214731785) (lf 15301959780) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 125356405981236) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 7305766411889671651336) (lf 62128917192781) (lf 62128917192781)) (node (lf 3318163) (lf 7010555472807673069606) (lf 3318163) (lf 3318163))) (node (node (lf 118209782210711) (lf 10201169944) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517816152213) (lf 1116998268757835840) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025162959) (lf 828755799320117260) (lf 123710025162959) (lf 123710025162959)) (lf 3260715)) (node (node (lf 53330676293663) (lf 1053928081825792028) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592303) (lf 9150593984532266614870) (lf 4362592303) (lf 4362592303)) (node (lf 135805726941351) (lf 936849887495585812) (lf 135805726941351) (lf 135805726941351)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3506545) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 8486529180390187106332) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421873) (lf 131956428636256) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407546245323) (lf 738672804677025814) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1155211) (lf 1008906381149601846) (lf 1155211) (lf 1155211)) (node (lf 12416589961) (lf 123156845821996) (lf 12416589961) (lf 12416589961)) (node (lf 129206509461699) (lf 792708304429383688) (lf 129206509461699) (lf 129206509461699)) (node (lf 1666396739890462770) (lf 101166210138144) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5570224147) (lf 6641602569237720039448) (lf 5570224147) (lf 5570224147)) (node (lf 62125695688749) (lf 1080963973643829302) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 6493920523659648335884) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 7231979454286396899370) (lf 3162383) (lf 3162383))) (node (node (lf 12416393353) (lf 131951596797976) (lf 12416393353) (lf 12416393353)) (node (lf 105015777091735) (lf 131954281152576) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772459235) (lf 7010438369321756573716) (lf 15772459235) (lf 15772459235)) (lf 3391803))) (node (node (node (lf 1597579) (lf 83571943604235) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 7896017206044386557996) (lf 55528894275589) (lf 55528894275589)) (node (lf 5570617411) (lf 6051162634893771505672) (lf 5570617411) (lf 5570617411)) (node (lf 15906676909) (lf 7010510428015306260502) (lf 15906676909) (lf 15906676909))) (node (node (lf 385041) (lf 12885426187) (lf 385041) (lf 385041)) (node (lf 1053937981860438154) (lf 100067638165556) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436465227) (lf 6494001586253917896712) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 122058139484192) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 98966247473176) (lf 10537312403) (lf 10537312403)) (node (lf 16174686381) (lf 8486511180285328752694) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553853078) (lf 7231799293808627335180) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326231) (lf 891817192172601406) (lf 3326231) (lf 3326231))) (node (node (lf 1946329101) (lf 8264952078723155656732) (lf 1946329101) (lf 1946329101)) (node (lf 101717107974297) (lf 15704342600) (lf 101717107974297) (lf 101717107974297)) (node (lf 15369789637) (lf 747678904554356756) (lf 15369789637) (lf 15369789637)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 1008889888475185176) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 864785691555921964) (lf 125905692565637) (lf 125905692565637)) (node (lf 125357547602052) (lf 7010429355525432049672) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507192090799) (lf 891813891356016662) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302663) (lf 1080981567373705302) (lf 1302663) (lf 1302663)) (node (lf 103915460059277) (lf 1080962874132234292) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 7231916385199915925512) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 7305658340891777351716) (lf 17249018049) (lf 17249018049))) (node (node (lf 30238650343447) (lf 83567984574488) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 1008911876090298432) (lf 12282388643) (lf 12282388643)) (node (lf 794701) (lf 765688905285763084) (lf 794701) (lf 794701)) (node (lf 3227941) (lf 1071971072872398928) (lf 3227941) (lf 3227941))) (node (node (lf 4228112411) (lf 7896071240443822080028) (lf 4228112411) (lf 4228112411)) (node (lf 172627486720026) (lf 1080989262411497548) (lf 172627486720026) (lf 172627486720026)) (node (lf 16040911075) (lf 7674593213570546450452) (lf 16040911075) (lf 16040911075)) (lf 3342673))) (node (node (node (lf 1368199) (lf 94567060308012) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1026915279751970860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 7305586267904576503816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17248952559) (lf 738675003700281370) (lf 17248952559) (lf 17248952559))) (node (node (lf 5436088337) (lf 1080992562758418538) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 128654940913716) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 7453367386077380771848) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3482023) (lf 891813892429758502) (lf 3482023) (lf 3482023))) (node (node (lf 7896026205551489900678) (lf 8486511163792654336024) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163571364) (lf 8634040102376557953088) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1843297) (lf 882806691430170636) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 53330676293661) (lf 1035913683047907356) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228309039) (lf 8855464093750886432854) (lf 4228309039) (lf 4228309039)) (node (lf 16175128805) (lf 8191210134026410508308) (lf 16175128805) (lf 16175128805)) (lf 3539301)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 8634112140179386712092) (lf 12013854883) (lf 12013854883)) (node (lf 106115557171377) (lf 128658162139236) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407411765419) (lf 855766396733489174) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155085) (lf 12214919222) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 8634112148975479734316) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 891787497707929608) (lf 44535388921925) (lf 44535388921925)) (node (lf 16510632114) (lf 936839987327189024) (lf 16510632114) (lf 16510632114))) (node (node (lf 10403111059) (lf 8264916047727113371672) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446929) (lf 1026920777310109750) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104422856248672326) (lf 7305577262904345001996) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293455) (lf 891813893100847152) (lf 3293455) (lf 3293455))) (node (node (lf 87421711769747) (lf 774704902915325980) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642841239) (lf 136347495530568) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007363) (lf 7674521155976508391444) (lf 15504007363) (lf 15504007363)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 9060319243) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 9150395803058917769260) (lf 12148056227) (lf 12148056227)) (node (lf 15235326147) (lf 7231754255613330292744) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929871) (lf 8191102048734865047574) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385055) (lf 1138760) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 8265006135112823734324) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 7305658325498614562824) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 936853181466918944) (lf 25233924214) (lf 25233924214))) (node (node (lf 10537345173) (lf 8486322012608304431128) (lf 10537345173) (lf 10537345173)) (node (lf 16174817457) (lf 123157516910646) (lf 16174817457) (lf 16174817457)) (node (lf 16711950551) (lf 693631310576697356) (lf 16711950551) (lf 16711950551)) (node (lf 3162395) (lf 891820490707484740) (lf 3162395) (lf 3162395))) (node (node (lf 103914386137229) (lf 9150395794262824747036) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416639129) (lf 1026938369496236108) (lf 12416639129) (lf 12416639129)) (node (lf 15906676901) (lf 855765297221861396) (lf 15906676901) (lf 15906676901)) (lf 3457353))) (node (node (node (lf 13221601413) (lf 1116976279532273688) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199971) (lf 8633941012189639344172) (lf 30239724199971) (lf 30239724199971)) (node (lf 47834058006599) (lf 7674512142180183867400) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080995317913796782) (lf 1071957876451164182) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695903) (lf 1035951068658057312) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 8486466143189543338036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 855785093397463048) (lf 1712209) (lf 1712209)) (node (lf 1157561459784024256) (lf 936849888569327652) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 84022336846697872777953286) (lf 10201137176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 1080969471201968192) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 909804095509102604) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 8781541996272953114686) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 8633941003393546321948) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 1117019159478976588) (lf 12953559213) (lf 12953559213)) (node (lf 16040911047) (lf 7305676346494193844244) (lf 16040911047) (lf 16040911047)) (lf 3162463))) (node (node (node (lf 40133852274697) (lf 1035922481355735084) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416589991) (lf 11543347244) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 8781325793804024987656) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177905) (lf 855768595756744730) (lf 16175177905) (lf 16175177905))) (node (node (lf 14026940557) (lf 6346382606463792283672) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 864791189114060854) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353743) (lf 7674737322161552801800) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178761) (lf 1071957877524906022) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 123155503644696) (lf 13745439023113) (lf 13745439023113)) (node (lf 846777897163456660) (lf 8486511185782886891584) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15101321425) (lf 1071957875780075532) (lf 15101321425) (lf 15101321425)) (lf 3260721)) (node (node (lf 87045020344130017658339344) (lf 10469605404) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 864796144030826654) (lf 126458199326806) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2040039) (lf 7453376399873705295892) (lf 2040039) (lf 2040039)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 9150638988642703196188) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620231151800) (lf 136354877866086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1071986469458493610) (lf 936831191234117654) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81000834017453136398098442) (lf 1008911878976176192) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7181033515) (lf 9150666019036560490540) (lf 7181033515) (lf 7181033515)) (node (lf 42336231399437) (lf 1071931485487104008) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 1071950177184858144) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 8855211858086892765208) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678096) (lf 1116992771199696950) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967038151) (lf 8781316788803793485836) (lf 14967038151) (lf 14967038151)) (node (lf 3227925) (lf 7305766433879904206896) (lf 3227925) (lf 3227925))) (node (node (lf 711654513434574986) (lf 8633850931400998748188) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 7010591510958326464662) (lf 1026943867054456904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8634112179769926238370) (lf 6125012668180596998164) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 1105931) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 819749695282135084) (lf 12148121765) (lf 12148121765)) (node (lf 1017924579749298371) (lf 5534689829625983565832) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 61030076833871) (lf 7010528442413815775254) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187979) (lf 128652189450316) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458404) (lf 105565196386356) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731143) (lf 8781397851398063046664) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 999906875724562464) (lf 2040055) (lf 2040055))) (node (node (lf 99516339626117) (lf 864774696439644184) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 125356540198966) (lf 3691421747) (lf 3691421747)) (node (lf 2039961) (lf 6493947545257412608012) (lf 2039961) (lf 2039961)) (node (lf 3178785) (lf 1071964475802632260) (lf 3178785) (lf 3178785))) (node (node (lf 846763051944411276) (lf 8264961085922410414108) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 136902151184565) (lf 14362001484) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892455) (lf 999880487445200916) (lf 1892455) (lf 1892455)) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 963856091224653852) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 94563100852268) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 675614713043927048) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1076488969238724782) (lf 7674701301061115166742) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 15033171979) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 8486511179185817124916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 936849886690279432) (lf 62128917192783) (lf 62128917192783)) (node (lf 3219847) (lf 7674737337554715590692) (lf 3219847) (lf 3219847))) (node (node (lf 100615582834835) (lf 1035911484024651800) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347742228) (lf 1026926274868248640) (lf 169328347742228) (lf 169328347742228)) (node (lf 1576312102153994270) (lf 7674584201973245181964) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3326247) (lf 8191246189211708604484) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 85767007830044) (lf 12819095703) (lf 12819095703)) (node (lf 12684992669) (lf 1117024657037197388) (lf 12684992669) (lf 12684992669)) (node (lf 131407143526599) (lf 7674638249566820237332) (lf 131407143526599) (lf 131407143526599)) (lf 3342687))) (node (node (node (lf 9740205143287027277830) (lf 1116987274916986924) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515687) (lf 8855401020266358947884) (lf 1515687) (lf 1515687)) (node (lf 1477220814650114056) (lf 7010456377123196321800) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16174948529) (lf 828753601236353050) (lf 16174948529) (lf 16174948529))) (node (node (lf 936845489248239752) (lf 7895909108658213191704) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11745452199) (lf 8633941017687197483062) (lf 11745452199) (lf 11745452199)) (node (lf 131955422773392) (lf 8781587002582412951560) (lf 131955422773392) (lf 131955422773392)) (node (lf 3293449) (lf 8191237165519779430438) (lf 3293449) (lf 3293449))) (node (node (lf 1261025489527685128) (lf 9150611964845915668504) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 65424633159703) (lf 123158187999296) (lf 65424633159703) (lf 65424633159703)) (node (lf 1859683) (lf 7674737324360576057356) (lf 1859683) (lf 1859683)) (lf 3424565)) (node (node (lf 87046201075363972919787536) (lf 8855401011470265925660) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 864796144030826654) (lf 136353804124246) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136355549855972) (lf 7674755343157132083220) (lf 136355549855972) (lf 136355549855972)) (lf 3260783))))))
set_option maxRecDepth 524288 in
private def p36344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c2235c07108d5060e0c190509f1f10e47c74f6b80de3daa863c30920651d863b082a0a18b1be438ec8290e3a049a827d04f00f1430e2cd8036a1831b5c36550bf8f021dbe406876ea17b014c053501f81d2407a85dc2e701da101418c500d809603cc0534fd98b72113a239c08f2019108e03884728837108c363841a8f871e543e14737904e1cda3aec2e501c63f6415c875ca173021c07182bd0086026285bc10302ea055a85ac09103ba42a2042c06b010942ce0af811ca1630c0c32f50af89a217b238ac2bd01c63f5a12fc06704bd02f638a80bca15b0ad4855c04b01e63fe2854c0fd214f131c06d50a59ffa0272851c32701b51c864008720a143198c278509f880a07da84ec7a70ded1b9e031808d0dce41e284dc5f509fd42661db83a0a0ef01bc83b50978cc213fa823d04703fd42562169070a003400405e509385d63f62801c0fd200542463d487bd90521ef2801c09305ee036a387c063017a1c3c41386f700fa001c83347ab817a400c0ac4713817a1c3c3898827102e1bdc3d5807b0012117a844c0bd0e1e1c4c41388170dee1eac844845ea11f0e64200508d80de0be406d508b88f613ba841c1cf0112420a844c00900f9421e20289caa10b0df47f45083821642061be9026a0ff0de4200507d8072027283cc4af00c610b483c507b80c641e623c8460a0ef177423847198e3202f283ac0bd0e1e209c37b807ca0e7018c0bc8158a0e3180c245506f87ca07da7c4c5711f1141b637d87caa0d71c3c05e50698cfe140a833cfdb04bd41060a1850c902720ac409868e8ebb0264820875ca0c3018c83050658df61dd2831c0e700ff018c03f5061807a01e282fc17901ce0b947f4505d80c63f4a82dc405063d40262b884f49fd3018c80487dd0eba097400980071fd1402603186ff0e5a4022800d00104c5416617d9034a0af1ca439d4ff1803202f47f886dc8ed31f743b4505580da0784291816aa0a7083c16d5051822240ba3d8c7950f613ff67fe80bc8e231c4405e4f89817a13d47c4870ea09f40ac0fb504d8df61c1a825c1db20930bec1fe478f90561e3a823c7290e8541163e787950e19410e3b490418fba1c2a3cdc81d0f353fb67f681fca07f10441fc481d903e207238bc717017940f60ba835aa0770d041ad4fa185160b7a3b0c7611f420c62138c271074140e67e38358a06f0d041ac503583b610023c6c27f07511bd61a083cf0dea1e32819c4c901b540c61c784008eab03cc3aa502f80da077c1c78168a04b0d04812502d904e1d823acc8170eb140ae3a186fb902e1bea80fc067203d40a60bc81f6a04f019405e900302b940961ac8219079d408e416878ca043035c20047739f8e1ada3b1c7630ee60c6a80fc03b00f11c1641487049fab3f5418d40a9811e02a2807c08b00ce082480782a10eae40764148762a00340043ac501b811e0154054c0f701514066033900ea02f07140d280bd01363ff638788270e051d56047804b01491bae4ce89b30456283a373c7b1017a1bac38c46db8eaa1d7436d86e70dee1ebc7fe50158e2602f27fecffd00f9404e40b87aaa0231d743ee87aea01f082412f500d856a02a2805c42d0a26119a804c079000a055a803c09906321c143b9c8290ee5401604a84c301b53ffe7ff80bc8e53205c39450038e52400640b87129fff1c547cc81568ef31b9c3bc4ffd801211827fdc0551ff3023c0544725904e1c927fbc065007a039c0bc8fd380f202f47e986f68e7b200439e40a7811e029a7f2cfe50ea93fd60e681569fe7209c3aa473990521ce23d3c8270f4d3fc641487109fdf1cfc0fc4fed817a3f4c39f4feb88020bec21246df817a1c4436f873903291cae39588010eb53fa60ab80791fcf1c947f2c8270ded3f8e3a08fe190521c727efc6e70eb91fde41587f69fbb03bc0fb4fdb8eba02f437387169fb3082412e4fd786323f5605e87711fa7209c3874fb7850e10927d3c0c31017031420046ef8dde202a1fdc2471f4d0fe61fd80d507f11e2e06b83fc8de71bcc3c542199f6e1e3210bc21704321a5a7e8c4511f9f15fc2f64fcd8d361ad27d9cfb30f193f2e1a08fc98d720d6c7e3c81b0efb20ac3be46ed903a1bb43cd84068deb1bd440c86b89f8b0d241b84fc38a1606e27e0c1e307fa03642b64fbf823e0d6a7decf91006d3eee0fa84089f7310241c187978f2e1e1641687849f6f20b43bd4fb5867e0d6a537c1530705266e542854f14dd1cd62a8899a8de31bc439a4fb3905a20623e8c82d0fa11dfe7d786968673207c3bf432986720ca406d4fb18cda1b2a7d7c0310066167a7d6c30105553eae18b81f10815141640e881f0fc113ee27d80c70a090b2e10782cb05553ea6295811c9f4f0eec7d2c3d506dd3e8e3aa8fa1904e1dc27cfc3d70d953e76038846d0d5611aa7cdc7ad1f3320043954f9788da3e562e885db0d2d3e4e06680d3006d3e4610882130d2d3e3e03884cb08d53e3626a80da8faf209c3eb4f8b89de1e9c7c4c8270f8d3e1e17e865c9f0b13147c1c071086611b27c0c06b01f6021211ec251047a00da7bfc3df0d953df61ec86ca9ef708541554f798d6e169c7bbc81b0fcf20ac3f34f758d3a1ae27b9c69f0d713dc635c868706b13dbe189866a9edb0d141f283cc9ed7085417f826e9ed313847b14f6786260afa7b2c4e309d22f227b1c45b08f9) (ReplayFast.packedGroup 6 0x126c04d51dba14a1c1a845d08b02b14766049830101b5475e081810b1a09475636e86f88f5701943d551d380ba00da8e8c597239f1ab434b51cd818e031432d51cb85c6081c15b82a0a393198c18f51c783b2045c0b851c58a3e470e2688470a34f132c8d351c19b32147c6c951bf86920f741b851bd83b60c041fb51bb85a603d47fc51b989aa3e1a8dbc5810b4d46d61958424a36704d41b851b1847e0dba8d7c6cf0d9546b6089819ea3570c0c16551a98c4a1b2a8d3c43908d91fe62d287e90ff146963c18358a3471a542de51a18d1616928cfc24d06e946761de8376a3371abc29751998d5e0e8a8cbc337083546561ea824706ed464e36886caa3230f54365518f86920dca8c6c791067240ea8c5c58f0c35462636983370849461e18083fca30b206c35c51838da61b2a8c0c1410a1945fe2c98591006d1826046808b0c111e6e3cd8408a2fb050c1ba42c186260b028bdc34107a545e610782aca2ef0234045916ea2eb0eec1bb5173903a1fe28b8c32b083945be2c1860aa06b0c0481a516d80ce1ebc8098fdf202a003c12f516b811a12ec3f15169886611aa8b3c0f722cb015c05351638e0a1ea26b5c0eb01be03a46b5516188c2457e84e807c9023019428988111f3605728aec7250e05456e2ca861aa2b300fc23b846122af427403d45698ad215128aac1d9022e067a8a9c0c7018a43742ca865aa20b026488281f8a2a3046c0cf514f880a0724827514d83a60df40ab514b8ac215128a4c52302e1451e0728045094a027287fc62721fd1d8e15b82070ec5451602b8ff8a287078c2b650c38b3a430a2f2c5df0bca1a5a8a0c59f0d2d410e0d29042a27f10ec34b513d8f62117a89dc3dd06dd3f967f2825e99bb0a4c66e51398312415289bc52702d944d610290611fca0972899c34906dd44c62688422a25f12d42588f4b1e82175c236512d834a07da895c4b30fc544a603681df01b5449e0298ff8a24b105c3655123807211ec252807b2243413404d511f88220fda884c01b014d3fbe3928fee8d031d6488446798d0219e4365511d81be00e403c511b85de405288cc0d909f9445e17d81e3215144560f18f8ca0e3081c15090710465444e32e865b22231654310510f8852117a326c64d01b544360888170a18f077c03690c6a21705ac019846aa2130de483b510783f2026c882c7050e81440e26a90dca2030e741cb86969f1b0c247c650ff8b1e188287ec71f0e0d43ee3128620a1f340ac0fc50438576410a87bc54f03f143d61a083cca1e7129404d50f18352049a877c4c508d543b626284fca1d719ec33a86caa1d3031406183fc8827104c36550e78a3e11aa872c035089d438e289815ca1c31f8c7f750df8062094a86ec3090cb9415e0ac90570329436e291816ea1b310cc21150d79f22094a86ac6fb00f9434e2698f82a1a3068409350cfa03e431601d90c4a19b10a423050cb8c520b5a16cc11102d10b5616c86c905a91d8e1718763054143260d080a68fa700c408c837104a51a3e3e9868ea16f100c1fb50a58df601e284ac03b200f431403c476185720b8c0459007000e1d82849c62905b5410e02182070132410c150508b9fce01e2841c4370d2d41f60e887e2a0f701e47f38ff4a0e70c241ff50718e9e1d92835c0e300860af48035067a02e05aa82fc1791fe9416e862901ea02f1abc1d050118a4e11aa1d3c75904b90e7e1cf8693074d403e131901108c11d861718760a00f021c803475d810e1d7238ac0870e29402e04390a4a013019c833500180ce400237ac69f0de93fde07090169f2f01c47cb46e7896e1b9a36dc0690db520b60e38ff6905703ac845482989664022413c2e720b5207e0469070902f023484a455f8982157a40ac2f12105204625c900a901b071c85b4805838e41ca401c1c720bd2006258907a8ffb021c83e47fb85d6403a03ec06300f901e6031807880f7018c03d425d80ce097204ec08701390a8604582a0832b02240ca446380d2118a230c06908c10266043809889130234244445f80d2117a233c06908cd1196034846484c3019c130426580ce0992131c06704c50576032815c82b301940ac415b80ca056a0abc06502ad121e04684868137021c04d409f810e027a245c08d09151ed640f87b48f13207c3c44733903e1cca3f4c81f0fd11f1641587c48ed720ac3b546e1902e1b823a7c8170e9d1c7e40b871e8fc7209c83546d9904e1b623ddc8270ff91e8641387ba8f3f1e843cf47838f421e0a3e9c7e30fa51ee63f187b88feb20343fd47f3901a1fca3dbc80d0f6d1fae40687ea8dd320b437447f1905a1fd23efc82d0fe11e563ca88048fbb1e543ef47cf8f2a1f3a3d2c7950f491f6e3ee88028ea71f743a947d590021f6a3a2c8010e891b7641486dc8f4720a43d1474d90521d32347c8150d1d1ba6408868e8aab1f542aa40198dd20062372c6e500311b8e37180188dc31b8400c46dd8dba006236cc6d90031413e0738063209d41de03390929feb042c0328ff4a0a3131483b4fad81263eb2165c093059502ae04780aa892b025424a426f80de09ba159c09305650aae04982aa855b024c15642af81260aba7bdc0931ef50ac604982b088db01c4236416980da05a20b7c06d02dd05c60368170814b023c052416d80da05b20b5c06d02d5067e048819e88df01c4237447180e2)) (q (ReplayFast.packedGroup 6 0x1bc036806b00c232f46318cbf195e150c1748cb9011a10b424387c30e32071c64548939126150c63c489381a2033c038806d00d6340429785c50d5e1aac1ff8ceb112531e6287806b0ae6327c64c842d241e4244243481589d6136c23c847510ba1b4c33780d3019e01bc036806b0a8e15b42878c79196a31b467a8c8105e6205263cc50f00da01ac030850b25b2321c1798c7918be30fc62e8105034602240e286de98f34b64035881518f231040e3810302ea4b1a40ac0d1019e01ac03080890216073440a920b0e22409c39c8379032a0ffc0f58c92990f01b40358c77190e316c82b8c9ea5b301bc036806b18c631ec62390571915217623a847909b61384275806b10ba33640358cf300da31b40378cb51e9a0344067850d031a150428792d91902152c40a8ce525921b2c20683fca593034c01492c8a5b301ac0378cb5004a006c2a18cef085a121c3df9013241e33d433686cb06d206cc0a352d1885a121a966c1cd241532361f383cc911303440678877881a0ffa43ac36907b204dc1e4485da5a24b3423a847909c23d34068806b004e1b2c42e83df07ba0aac148828b0bea17e496c88890d76206c3f38875191a15cc647487590ee4b5c43a4c8d856e15cc646488990fa222411588e4a5b301ac2b98c8890bb154442e52d78b02169291ad2350d754b5696a8c43184e069462052d5a5aa30b40d48c78a5ab06ac0d18c2aa5a708ac2d652cd88ea11e40358cd90a164b32968c02900364b3e2da844ea59b01ac0368ce109b613ac274929f259a064442a52cda53e01bc0358cb1258a01ac0368c69189a040c965850f258e071c64852cb81a6033c2b650fd813643f409352c98c4a1252963c7ab107214d441752c585e60b94671867319954b0e95c8cdaa2c3005c0039160a58315b464e433387ae0ccc21252bf89c2212a958c071256211e423d8df0a56301c40358c5308ea314294fc06d00d64ac27a6c6c31e9a034c06785330ada22d494f806b08f2338295ec50b1bc54aee227850c8297053c0a58ff0a57311e423d8f36a56f1bdc3d3845ea56b458c04d529d8c5e1b2a8acc42922b146968d291b69e9b034c067929d1e994ac695692b1189a01b403592b382ea31a2958c06d255a4abe0358c90a55b4ab40bc817b1b194ab66da81771c294aae132872b02b94aa6639817518ad3d363618f4d254f034c952c0c109f94a8e87585029b7f05dc0bc8dbea54301b40358c75193a05d462c4ceb80da01ac63a837d19d54a7e0388f44a53b14cc2b6529b82f205ec6cb484990a6212422d884ca34718bc12691a306dd48e606980c124714a6637e87ad08f2117c004807aa52f0b948b6529585ca402236dc6db04bd3ee60e681cf1f711e5e3cb8408a527046c08a81baa5230764947c527030e05aa946c20525170bcc12f528989de4a1e86a87caa50b012c0798084a5073e4c236528189a611b293fc5950c45423e182908ea4fb031c062865ea4f704140d481948ecb010c177820705761b843b282a0a4f30ba40719014a4ef01940ea8716a4eb10f434b527385d60992938c1b1235949be0e9815ca0af073408581a302ea415a936c5c5011a180c104900904be1fec3af83150f2a190a935c44d00b216f2934c1f524cf1e6c35d5265836646b2931c4cf0c2610f424a47f18fe21dea930c193079d497e40d87e70b49497635786969f3f1b547cf525b8b06169292cc3af237d495e22285a4a3571b24893c1bd224e06ea8d0c58f21fe46ac30d47e986721fa48d0835a8ff3160c3fc8604a4ab0d340988374a4a718d42c48604a4a3015c0555111812a024c888524f8616199a926cf3f19c611dc7a3524b99623bb423b8eeea4931fa440452478b06169c8d2d1a50fdd491604780930c5e093416e5243847e0b52920c23f06ed3f967f2807c9acf0af46b3523f89c6199291ec0950122152291dc42d1fe148e633885029cfb350415d8e7ca46f188431186250cb9368e6da8da3034a344291ac81b0efa40ea919c7eb0f0148761eb808f01260ccc90e5231867e048c1ad522f811e02440df522d87b2487a915c4bb2453191c3ed8716a44f36b40d28d089b63206c3be90369b430a74537c0931b4229bc0d281a91b6129be6d0808f012634340d18d4e8d4b1a9453745cf8b9e1a5a912c6ef0cc9487631682da9ce70a741e986070fea1e4a6d0c08f0126024469e8e73035636826dbc5830b4d350e6db8d428de71a7c3794db7a43a36dc0d48d529a87350c73b46f387061ae43798824a4470254048854aa4430f640de521f811e02440de51b58356068c6a34da587ae46d26a1cda50356350a90ec1a3034a344a90dc6850d12145a90cc21b043a1a5a90bc08b05c61c5a90ac0a907be029a909c4b7085a119c848848aa423019c10286d8a41f12ec21685c508cd48362e28464a417042c3d55209811a12e43f1520785e2075c80a520581c603b46165203840a08c2900c0f505923fe28ffc1db033d47f630082aca3f7134c23851f98cfe47de26284fe858f0bdc16391f5841e0aaa22ec10b039a01943889015204e1b743ac845d04c93dc640e8f70a3e7013c04251f18b063de28f7c5ad23db3ddc35b51eb8936125c68a51e98cce479e3778820a3cb1e6c7b951e38b02162459d5157a2ae117a00cc7c30031457e258847922be11928f0c2e505d237428efc03923bb) (q (ReplayFast.packedGroup 6 0x345a2e3c0b50302135c06980c10a0617d446b8f4d11b61a6c35a88210f6e11f429bc4410a1906060c080b50a6e4a9c23c806d1b2e379c2e3884f02f236f22e3d2bd078a0a448848dde8a6f060423b847900da14dc2bb8dbd253614f442c45a9a1d613fa29bc53100da38046cc8df51b7e0dfe06980c10052006c27f844f0bde14f442442239fce2012106c1a51081060610681810a6e3d320c0c0b500d6316410685350a1e1484298806b00de311c0368c3f189a033c030883b109e236c9538c57096216a431d88e506f61c5c62d87791fbe0dfc2e384550d6a208c37881810522312c1458c450446081444e825d080a0de48398c4e844720ec030840307660eec18c888f110e088c114814a99d716e4622437f90760dfc46b48e580d603bc621463b80da01ac61f81c718850dfe0358c4d0b5201bc623806d187e01841bd837f18b60cf42e7420d80d6316431d8ceb00d601bc623806d187e3134621857718ae4ac4258847501de234c22d85110a2a08342d48431011a022462a8543188116a6035806f188e0b941488c4a841b01ac62686c300de311c102820d085e31143f288190b7216a435a88e48863071c804442f841a082c374437fa02a404c2338015086210bc813837f20f50dee2e282f3202a404c2338015086210bc813837f06f641ee35a86e9103118ee29e806b2596316205ac0d3018201ac2b788150c7602d427e8c5690cf1eb48098f99202a00340ac40b58ade18ec40a80b500d601c42b792a719ed1cce012801b0da61b2c8c883d9028d02d639988150c7602d403592a7051632b2399c8671e9a205431d873301a60304037806d00d6337c6588c690a06071c2a0850b0a1e48e433f8cd919c6332c21484bf0b8a03b494b846690cf205431d80d3018201bc0358173031a337c65885032472219c671481d8a1633623f0c6bb10ad02d631d8f4d102a02d4399c5750fc21ccc0c0881d00d61aec42b818d19213fde037806b0a1632d205ac0d3018218ec27e80b490cf17142fa88669dbf1aec241810f8f72208a05ac06b102a33f466f8f4d0a16063467884290092043c05a88318522334a05ac06d00d631cc0e3806f1976081407680b50219043e0358087011220bc61d8c8503d606c4418410d85ca01843888717252a1b747ef85c70b860434087825d0dd2052c40c86b510ad02d6037806b19760b940368c7300c202d422c84b704be33ec3ab86dd021637de2a18c848c772054037806d1bee4324285818d1dbe18ec23b8e8101ce4a9c77e8e65040a05e4830882f0dee0a447f98f2505ca20b422c825e9d0702247fb4e818a164a9c75e463b9e9a06342a0850f0c7601c49538ec28c7700f47a680d100e201bc03680250036009c073863b25b619fc8758369028e06840db887507be06cc1bc82ab1c8238cc740817920f53906038806d00c23a0c6988e470eba3902741c0e702f2200c83d8e82a5b7039c038806d1cd605e442b90610d761bdc2fc85f510321c944288853100a160434d810d021e1ba231dc0e71e9a034c060807100de01b42818f011cd608140bc885720c220bc42a86bb0dee0a444108ff31e521bbc172882d04be18ec3324edf9bee205496d8477051601c49538edea5b74324285881525b64a9c76e52db851637da96cc7bd0ead4afe178908490cf214c09b855110cd432640a80d3018201c486484fd1bf143266fb88150052006c23b92a71be6432422752bd85163712884c06f1b9e0b94074820500da365c0678dbd2536071c4019061210a0de437b8ded1fe641cc12f85c51c0543260378dcf0b4216e46e2803d040a432415a82330e9e1d343ba86f90522377c07482e5063201e40fa8dbca193030400d8ff91a36432415e90fd8522377a864c54f10dd3cae0e38e709e0700e47e94df7902a034c0608df709fa379a6fec1791d4d37de2858071102a4a9c6c0cf43193f11dc79d4c79836e029240ac07100d6205463c8cdb25724af463c806b00da047c0c8881500d601c463c8cdb00da393c0bb92be98f32054038806d18f2327c7364c7989d6138440a8c7925b64b640b984db00e236046fd8dbb1e0637f400a80050216369c2a18df7090e42943df4dfd80e236ec6fe90610516370a6fec1c700de01c46e680cf00c21bdc37e87250e6e1d148a68157032a07dc6f583791b4e100c83985431bfa37dc179916a9e07033c038802503423b8468b81a5033e369a770c0c12211360627584e1102a31e496c8173018201c400d803b0206327c7628e791b02432403780711e0600ec09387210dfa418480f8ee105063caa73cc1ab21f9327e64f92ca9a8b351473c81a91aa935160d581a31a894b6e0c692d88d0f17e422745178d1a1a1c28b52d9993e33ae7a68540993f31e423d881500e201b464f8ceb0a16483e73181791d7533ae64f8c79102a01b46758cbea38316d43654ceb82f605e48e04cbf80e201b470d81771b75327e29a92be990f143c2b64c7980e220540358573192d224e2ff8291051616fc6678ca910bb081494a481589d2205427088c0906f00a400d862b089d205623c84db09c213ac7a680d3019e01b4035806110ba1b4c337867d102a31e4449856d19c231d466a854102e6063462c8c9d0206071c41b8c871a020ba47ff4c8781a2033c1bc83ff19d5224e27584e109b611e442e86d30cde19f440a889318f3) (ReplayFast.packedGroup 6 0x155c06980d1018201c403685310a5e13f435586af19e60f2431d85f90cba35f462b8c4b18b633bc33188e89afb12f4037806d08f2365c6e78dc51bbe380c0ea820501d2340617285c5107a4022679c0190aae01c40368029003614bc349850b089e16e4067802506ea0f740cf854699df01bc0358c470b8a316a66ac06d00d6072c0ea8c5e821b01bc0358cbb01de322a03ac2e501d20184466901502e601d4809810d08ce004c12c90268c771064892420d98f20064038820d0a1637e431d85711b7518ee038806b18a63304259806d1b2600a400d8dbb02f2113c31d85b9107620b46e14cc7840a0972660c06f00e2373417282911bb9328614e8f6c8d0301c403686910a5d083663c8019254e142c038806b106e15ec365856f019e030403680250036314c6c98dbb03aa05e490a853d0a7608340cf806b00e2314c0368d9302f2039c0378dcd01a2009c0d083df07b20f740fc82ab07921d0c3408dd6993b043c23e4c7998f20064038806d0a16378c6c684bd03aa144c6da806f1b9201b46c6806b189a034c060806102f20644417884d119a14c48348dd898f301c4035850b187b31346f184791bcd30be25e806103aa144c41c88cd81d20b943f187ab0dee001403c48c78516010c62248ad80d601bc623807118a600a400d8671089e316c2f785c5119922a62b885131195225e012801b07b60f7c0a3489584124022449c22b06be222e91985ac910f0bac80c483781a6030441b84fe903b0b940e3806106fa101412e88331fb51dce0cf8c828cef030400d9215015219d631686ca8a2f030400d8c78830303440358027056a0aac0c08c2f056e30c2217c69f06d71dcc7da418185720af465040b58576330200cc0b5030201ac21780190aee338464e806b06d60a4466a436b80da01ac63a81c7031a034c06080ed06d613fc1d3c6750e650dae035806f197a0b94361818d00e233e406980c1003613fc875867106d2485468083c9187a12fc2e282d186f2021c8004019885e06040358517003233f423a850b19e500660c080b5085e145c2bc801908ea14f40358ff7103a12c41b58003000e0b44285806d00d60184012801b18da325436586c3038e03bc1b48859028e0bac43a901506f20e9a168c00309620304036806b0036142c6368c950d86071c07782d1198619dc449862f0b6e3fe46548043186d19de175806b0ced0dae036806b06d6142c6368c95038e03bc36184b100d601841688cc301160bac3f18703110e222c44986778cda4b2433b8cf519de49b4667488b81a603040358029003618bc2db8ff9092a32a461b8cef0576126c04e48878c4a189c44942d181a201ac01382d1055a189431386111126023467742d18c5e18b41688893010e30da1b5c6cb0d860dac42cc0d100d6009400d802706d2051c28583df0556330a1b5c85905220daa42cc4b101e21d96443820905d6022c036806b004a006c0a3850b0d9631b40d9887519020de422e436b80d6142c6674019816a15e40c0842f01a201bc0358061004a006c0138cbb19be0634361850b19e200643658369028e06841ef8875036e0aac1bc8c3b198e0114148875d19a5006628b842f00d6060405a8cdf0a1633c42148531031a01b4639806f1976034c06080610052006c42c814306d6029c6568c3b00920814043801919f6150c24a8c850c02183c308810b19fe1d946634019810e10a403084b7093e212c45c8487029a006242cc06b004a006c0a388c710b2150c0d88cfb093e30ea42cc0d3018200a42a591ab0c521252334d21b0b91158630b82b28a2f10bc0358071016a33e42b088d300d610bc038806d18de060466d818d192e1b0c42c80d1019e054c28b88950cd222a41488cd1080a21b61fe8ce68cd301ac03883b319b5145e035842f00e2060466d818d192e216434e86b5103620643be87d10a2e01ac038806d18de054c66d8181112e19a481e888a8cd3050c1d5886d03d222b2217c0b5030201c4036842f08f611dc298853d0a7619a4472ce6b1d86211e0bc88588cd301c403685770af63d147368ec502f2215c426869d0d6a206c40c877d0fa2145c28886cb06d20d6c423451181a60304218c67509fd10be05a853d016a06046fd857700e210bc28592b91e7510be0c080b51bf615dc2bc8ebd11ca14c429d850b109a215c34e842f0d960da47e58846885f215c34e882f01ce01c4037806d1afa3d747328efd08b6115c28886b510422064377842f08620bcc1728f610cd219b442a4d7d8d3a11e435a881b10321f9c3e8921b0b4a21442db80d10182006c013862b0c5e189c42588551ff2211415684e31afa3c4415d8edc9d7b01c42858e009ccf3ab423c8ea89c033aec23c8ebc9bf737ec2858ebe9bf701c46fd850b1ebd37ee07388e500de01b4298853d0a76142c426882f10ae399c79e8eff08b6115c34e85110d6a2064217843105ca0a447934df5a1f24182472c50b00e201b44728479241d239647285771cce05e475f4dbf9e7615dc79e48e59cca05e475e40b5816a2372443c3690d9521ce1ef88728b8f206c3be8fb4830302d40388029003606042e38df92562221c44ec8bb089e138c2fc88d8910f0604038806b18a6171c6fc806d1b2636ec0bc863ba56200a400d844f0a7a212c27185f910a9171e03881811bf615dc2e3420d80e2369c6dd81b9041a)))) (q (q (ReplayFast.packedGroup 6 0x34c067856d19f101d635a810f08fd0126287806b00e201b463785411e9a4a9c67b8c9702ea15c4427401981a6030402484fd00ea0834038806b0032336c66c847519bd0066106807500920064038806b0d02063467b857111b90636106807510e2063436180190aae01c403680490a8214bc35586af05a21a042878cd500de01ac25e8c3303e611d42b88cb519ea171446b41f380de01ac0308cbb19fe171446b885311d620f40f9837a85a3034c068865f0cba1894337873305a21b2a340c07100d6145e64a8c9b08ea325a288c47519750606667847519a5012603a820d003201c403586810092144464b806b192a01ac0c0845d8522323a0c0c06b00da145c62f85131886063466a857b097a0b943b286cb0516234c0c0920508b91d962ab86c90ec9145e23a806b193514460248075255d01263408075041a0064038806b039601246268cdb19b212f423a842919be144442c8c350cee145c0db83db19dd216606980c100d6018404380e10e324b1427f481da3fe31f2288c06b00e2336c0368c690a2612f406980d10f62119c2df85c510b2338a024c68100ea083400c80d100e201ac0308027009233b4629818d0d86207461c80450a220da444b8cef0522068443a8cd105560de43ae8cc48a2320742ab851100d601c461c8ced0afa33dc36286d50da2129414582911182226c16f8cd1062621ba40ec18d00d601c40368c6f0aae034406788d30cee15f467b86d5096603bc145829119563344102881d10d919de2bd86770d95234e44b85168cef1b1406980c10cee13fa024c0190aae083403a88d30d8a15f434080490a21234e00c820d00ea1a0402486cb0af630cc28988d2986701b40358c6d11d311d463948d38a62234a438c06b2562315a42cc6710cb91d9606980c10d8a16a42be40b581a60304036806b18da11d42d48c7280930344036806b00c2009c05a8c6d187e06341b48cef0d860a2c44b81a1036e21d46308291055630a41bc804918ce1d7463240b58516144c2ab86c70afa12f40e580c10036485436187650522034403580271896328c619818d112e1cbc15580b48ecb1b1c364806b01da0b940c0845d18a230dc654818d10b2010c3b2445d819e01ac030802508521cbc1ef83db19de067c6228c2718820814024808708ba052c905472f8a6221c2340c075041a0064038806f00da01ac65b8cb118c6311c65a8513031a11d465d8511112e0a2c2988517052221c40c08cae8a23034c06085a880eb034c060807100de01b403a872f08f614447778dcd1c663c0474a81790b5206340378071112e0a2c28b8291108a3b3c6b182bd1dd11446397803f00ea0064067807100da144434088e90ade15ec62d80e7039631e46f18e4f0d96330467783db24ca145c4728e85034a35c2677c025003614f40a34cc180da01c472780e70342239263cc0e70af60344067807100da31e46c98cc10d9605e4677863b081a37746178dea99df0a446ee8803210a0de41fb8dea98f31b0c06880250036009c0c686cb06d2225c0a38517052206840d9887505560de47204c5b81a201c403080250036009c6dd8ea9031a1b0c3658369112e051c28b8291034221d46aa8ea305560de43ae8e9a91d3034c95286818a221cbc23d8075041a00642ab80d1019e01c40368f431bf239ac0c681d50d860a2c1488f2911d21504340852f0b7a1aac35785ff0e660ffc7618f55185f0df440148e985ca03a403680711cd603440678ec30afa05e440186d5210a0de41ff8f5491cb05e4467d0f900f11446397847b00ea239446780710a2237e2472c72f08f6083406980c100e210c46c048d18dee01e2467c18d0e5e11ec03a80d3018210c4038806d11c922b615e809c8e5f01d410680710e5e3aea423c5bf0bfd1cbe0388f371be2063403688471cc514e63db8857074f208435d42d186d20f2203bc5590fba1cba03ac47908ee083400c80d3018201b429c88e900ea213442485132136399203ac019041a11dc23c88cf11d222b436184bd01a60304037806d00ee01d47328e3109fe19ec33883a721d619dc7348e1906d234bc17985c503960b441e4483986f2400203ac0770a7222b4361847908ee006425e820d00de07542898179107223441458291185e3bf476e8f25040a01d2617c0d3018201bc03084ff0ce23a4c1bd8ec0915b11dc106806d1c9a37f445648e98032083423b8479119e05cc0c688ac919f01b46c88513119d22b629c847908ee083400c80d3018201c4037806d1b02393477684ff185e19fc78a453988f211dc106801901a60304038850f119e22b40c6853909fa3602467c4bd01a60304037806d00c237cc6c88dcb09fe19ec0ea867f0cee36e46ed8d1502f2021c46648ad88f211dc106806d115a399429888471d0101d603a8455252922b606980c1115314c427e420d8a16083463c801901a60304036806b115a05cc29e853509fa233c61f8c431152315a467c06f00da11e46cb8dcf185e43f2456cc790d8600a400d850b089e006410684bd01a60304037806d00c223a445684790bf213fc6cb8dcf03aa144c41c88d1109a233c35d807710420dec91248ad98f21b0c474854100d6142c10680190aae01b461f851318b61b44456857c98b722e406980c100d613fc46784e318ad23a600d8029089e16d42dc8c790d8601ac285820d0032) (ReplayFast.packedGroup 6 0x7fc43a83c51065223e28882e50d0203b40e381730206033c0358025111e4534394874303ee06840d1819f1909223e035868102e633a41e281c7020601844198875118207da406c06b0f7621c4024818104ae1a0420284030a220b9407681c702e600640678025111e11d41648ce5101a07e40d081a3033e3202406c1c7020601ac030874310ea1ca40458089101a330c64083792379223e340840500d6223c67448c180d600940d081a323fe3212447c40301a2033c1db83f690eb1d0c39f87290fc6115c0ac48718522095a288c06f00d6144465a47bb8f7621b629e92a6909b021c0468d64903b0ba43f147bb8092006401d825702e614f439180e70f7601e401d810310e91eee14581030f76039c23c80d3019e357c83086f70e4a226c4028c871b051eee073803b00f206ac436472388ee11e401d810300e201bc0308e011d2e1c8c6ac808701be0a2c74682050f76418422991d48e471c8c1458e8c8e4701bc74b803b0e451eee102808701be418437b87251fe648440ac8455016e097a38ec5510e39095e00c811f253e095a33fc5310a7a213212bc67f00d61eec66f8049096200640368c69020601bc658811f01a2033c0308191192220bc0e380ef05922074394914d101a056466b837908a6095c05e8745216e07fa12bc82f00d601b4634810300de32c403082e504ae332c3708047050e329240ec06b00da31a40e3806f196201840128743202a07e417881a10346207466b47bb81a6030427e853100d601b433f8c690092006408f8191109a144c2bb8ce08ea720dc06980c1003613f427f9215232519fe3dd80e701d23a8406980c10ea619fc27f475380e2012423c8d810f76037c6ba801900da394c081806f1de600ec1438ed70e47081406080290036113c7fc88710b420ad4391875304651eee00c803b00f2223c3dd489784a60a5a447c89700d6006408f806d032220bc37b87250df2012423c803b00de01847568e531de620340e3810302b2114c22b888f0db9225e06980c1106e13f437e8745003201b42b7857b0aee1b2c44b8e151caa072c0fc81ab034634ac3968e08912f01ac00c811f00da064441786f70e4a012408188971d5e226e0ea851302b1225e00c81030dee1c9437c803b009201bc0308805101a071c229851308ae1b7477a888f84ae1f8a3ddc6f70e4a012423c8477003201b472681030f7636fc753851310091eee024847700de3bb423c8f3b0dfe1de437b87bb1fe6034c06880c100e201ac01385032472198433f924d1e2a12fc2e282e90636406432182b523fa3c1a43bc1030e3b1c7439348758df23f84438c0c100364344053486f857a0814172906b10b2100c383874f0eb2480c12e835506f20f2242cc2bd0131214e00c84db823e1432168c3130815012603884db1d5201241488ea2821f030400d8ff88093006403884db0092033c012885303420b4400c804909b6043c429c07100da386c081811f197e01bc8678e9489b70064024803b00e201bc036817b09b62164429886f016e071c0e48e4f1c6639ac72382c9203e1bdc37c86c31fe63f840938013020e097437988db0a7a215a437c049003205ec01d807100de01b44378f011cd63ca4081905a90df012400c817b01ce00ec16488ce90a7216402480e7003200ec038806d10de0b2414888531c9d0b262b782c890df216426d8049003201b40388e6b020605ec073909490db040c0bd90c490b300640d581a100e20304036801b10b2029c6984859834200640d58071018201bc00d8859014e358a42cc1c700320684012804910b206ac0bd80e700e23b846b8829110da42148ff8d7a90db01c401282e505e247fc78f4859834201c4060801b014e3512429c1c711c920f6164886290771c1404c4773838e039c472472d819e00940da819e89b7136c0e3806d00e2072c7368577254d136e06980c109fa012400c817b01ce00ec26d8677a14a1d0a26dc56f009200640bd80e7019e01c401281f90342043c168c19f1a8908362bd86ca821f0684770404980e201ac00c80c100da006c66d8c6f0206012464b8175038e05643948743041a043c67b82d101c230e490a867685a315bc035807100da31bc0e3817503f20b440d586771871043e2b7806b00e201b463781c7020605d40ac87290e86030400d80ef021d0836035807100da31bc00c8049192e071c081817502b21ca43a192a719ee03bc16481f9034206ac1068c38859315c440a420d81de01ac038806d18de071c081817502b21cb43bc8f9900de32dc0608061003602941068cc50ee60b2427484dd19a220ec17280bc841b03bc035807100da31bc0e3810302ea0564394874300de32dc067802501160bac3d584db041a07e23b9c0c10036029415a806f00e201ac65b82c919a20b94076831a8ecb06ac070809a8e670104878437b824e1c7c39d404980d601c400c806d18de01240ba8c9680930dec0248019023e14ec42b869d0a6e01d21bdc53d00910b46035807100da31bc0e3810300de32dc06880cf00c20b440fc87430e5220348a6837910ee339a168c0cf00e201ac01281a1041b068c3b941f38356441a0c6c04101c239e2087c1f9034206ac0538c3880934a9c035807119ee00640248c97021e15c4037807100d632dc0368c6f19b6034406783b7078a0ffc447837d19cd043e038806b0a1e)) (q (ReplayFast.packedGroup 6 0x3cc7c642c9840a0bc412e425783ba46b2118c697210607ce2cc803682ff10cc87741298da61a0a087c42b092e121a086c5d72501034e08b902e81a30f6c8d140cf87be03063688674816b195406c865680931d343ab402980a20212013c69b0b02497c35b401b8b8a4a2a00cc06d00d6043402480270032317c03680d3018211e427e8e1e8033009c08682570092006405a817b01ce11e401d806d01a603040378029003613f40948e35089e16842dc82911c52392410290610df21c143a68061046611cc69940b580d6043403680b5004e0124067812918e60b24014801b1139033e06980c1254502d612b802700da01ac08680490032034c06080b518be033c27e8c72819f01ac086806d04ae0064164828b18c20a4463380cf18521cb40878c5d07be068c43140cf859200640d582bd10e620f205ac06d023e00ec23c92a7051638a470f929b01ce418437b86f90e0a0d547f9806d00de38d410282e504be11540308d330e5a38340448105242101860d58858804f043412b80490032009c05a80610af6034c06084310d95018623b803b0aee0344067806f00da018405b80ad02fe05ec0e481cb1cc238dc145840d07ee38ac1bc913482ff02b405b806d01a2033c03780251c32384471087530d860a4414581d103ae34847098e0f1c0a385c20683f7033e0de40d0913502e621ba030c477007615dc036806f00c205fc70c8e111c421d4c14884bd1a42384c04380df05ca1c443f187050e9a1bdc03c828b1c1e081415e8859024608c20bfc47702f605fc060806d003648541bf8d2e82ff05ec073803b0ade06ac46740b5804e01b4035810d009202d410685110d0230a4036806b021a009c02482570aee31d466a84bd18be006402080e1035601ac036806f18c601841488c6705ca1c4438288590516318205ac6c9106e02d2013c10d009200a400d8129259e01b4086806b03e631cc12b80490d86006429e829118ce03c40378c6305ca12c406780250516318410284eb0d96009c0bf8f9f07be0f6c0cf83c918be3174298837903460714800845b10bd05fe08681f3009201b40358c7304ae1b0c00c853d0522319c0378c630516318410284eb0d96009c02380f1096201840878c29057a21f4422817f0e5d0b3e3a78232804f0344036806b004e022c0438c6518520b3c15544eb81e212c4035806d00de318c368857918ea335427585bf107e4a52275c06b00da01bc63180d301a219746808c7682ff0b9422d84530d3a4a5412f86b50eae206441186dd0fa21bc4084817f039614620f9c049021a01b412b8019023e11e43618e1f2536039c29e810d009201b423c825710ae07cc1aac2911c9107ce417810d00da012423c806f1c6a006401d825700c20b9480f86f705163fcc7148205226a097c34f84550b861ad436c881b0212041c409412980da30cc23b84791cc90436429810d04ae006422081290d8607cc0ba88571dbe095c361810d003207cc0ba81c7020600ec07384eb06aa1502275c1f301ce006401d82570d8604340ba8857105e1104081804900c214c433f884908a6145435a881b0fce01e42f886f710a21b642c385a486ab143c84541f384ae1b0c0868019009204a40f9844106aa14e424143558032012412b812903e600ec391835506ff14c41bf43558032012412b810d025207cc36183550a0a1f821aac103109e15d438e889a83e7040c08f80d3018201ac0bb8c9b106e1d4c1488c2d191e481427e806b00de322c1728087041a15dc95081d5097a144c813837911120df46494129821a012400c8029003604a40ba82c9109e113c298884b1092138c2f78854830301040f94129809211e408680190206095c0358181185a1b0c1488c8f01e201ac0378c8b05ca0304014801b089e3fe405385a10b720ad40d08c89008e0814119874b0ea21d3c7f987210eea0974094831906f20d5420183c88303012400c810304ae0104014801b089e1684043847900de01ac64585b905223224647820505ca0af4119874b1fe6484422a825e821b012400c82570f761c6c41884b109ae01bc0358181021a322c65c82c9011a13ac1488cae89d701ac0378c8b038e05cc081802509d605643d5872905ce1d0c65981f90342068c8ff8c7a89d701ac03780d3019e143c2898cbd0a7a15b20c0c53d0a6a060222ec6ed0d750606024801904ae1eec38d8831096205cc081806b03023264046886d102a13ac0ea85130f560b9422e486d8f76012403580d3019e232c28992c08303006402482570f76060438d88310052006c16488cb08b6235c43684e3089e17bc46c486d8092006412b87bb0e3620c416488ba90673f7c12f483190da01ac64d883100d633ec25b808d00de32ec0b9810305ca2034287851319fa14f4965471b83021eec0b980190206012408f80c100de01ac014801b10da113c29e8535106632ec64d81c710e2334c38d82e501da30ec7fc80a707be06ec2a18cfd097a144c9634833809220cc45d88b90a262052419c4e109c6232c46c845b0bde235a38dc0410206326c0e381ab024e1c6c3928737113606546fb8cfc901b071c07687aa830321b40c046818112021c04580d1019e01ac01280270a2230ac61882ab07be067a288c0c1003648520c0c0490f761444035887103020b9412b868101da071c0b9801902060184406888f0592) (q (ReplayFast.packedGroup 6 0x35b415e8ed4903f011440f509983b2045c0b45095886a00da847c10302b1422e18082b2a10b0e941d081df02d53c1e2c78f06825b0f740964dcd9b9a152a32fc3090cbd065e0cb81baa05f40bc551506787ca2d2a794c34924b93c96833839e99a7334c79284771e51399e7338c90a0e7066c839907b9bbe152a839c5450a8e12540cd8f92a0d306642a34831807a20c2096c23d1fee04b282dc6ad1fb21a5a096c12d06e140f62198ff6a07321240c8502f853a308a80fc6210c9e0aaa80cc12d006d3fde1a5834d006d39561ee844b1ca93f661a78fd89fb70e2c34b4f079e0e18727ecc351006d3c6e26384fc919b019c4664e5582863efa670cef519c23c6c72a88031d5d3efe92a8375069600da7c6c14306ed3dee3578f7986a21a5a7bbc13506ed3d7e2718f628b0f01a42c34f5d82ce466a7a6c6a91e793d1608a86969e7b0d441d04f37a4263d52783c58f0c52188426783df04860b5c3398f069e4f1b0c79d4f158d362fda6ebcdd70d6d3c1e1ef82d70be23e1a732c6291f3d398e3f3925a9117222c1ac4c6d9cca31b423c8e6296df2bfc4a3815316dd3bfe2c192569dd31a745fe4ee18d3e2d2276fd1c703752bae07b914487ff031406183fe95332a641158aea9dbb021414b4851892e2142767c43308dd3b166e586b49d7f0eec8c44ebd8daa18c48c84ebb845622b6456868b074d3a8e220802690eb18d443a4e9ba08a13ca74ac3bf083d2b2e2a78aca9d271b4c19484249d0b1aac34b81f38b2e07ca2d3ccc1006d0e9e1d385a6997b32f42864e8186263dbc2b9840a9cf30d7c1ac811f0d1616ae2d5850c9cdb08dc12280369cc30f148c44e4d8b2e3262724d04509dd391e3d08702874f1fac1d34e379c6e1aea720c0f10cc60ba47ea4c798d3e31e271bcf771b6d0ec61d88e309c6b02f43ea85589be737cc6074e0f8456383a719c193037538c60a183708b5711042d54e2b8b06181a714ccf71025388611592469bfb0c4c7b78dfd080d1cc63be87309c33050c0e04e0f867e4692706c6310d95380e063856c9bfb1bbc3ce4dfb87821d4a6fbc3130ccd37ce31a8c089be31b142124ddf899a12526edc73d0dc516362c691ce9baf1a6c5764dcf8b8a4a526e6c4cd0ad9372e34f869b168537160b5839e9b7f164c11c85bc9b7313346994d918b1218d43034cc3998614326c6c54f15a5360e1cf86b09b03164c10f4d7d8d3e1a7457c4d7b89d23dba591c69d0d3e2c8a6b8c43f006d35960938fe303f1358e2a78be29abf153c5ef4d33886a12525d6c4e709c22eb2697c2870b79340609b81c099ef1a3467b4c398d5a30e267ec0b51e9d33ee41084e3244933e608f835b0f0620947ba4cf79f7e1432679d2d324923dba54bc027152d33be2a98a2099db1a7c5a248d791ae0d7a66ac1690a5d33166628a06978b2f14665c551198b153c4f84bc5978a154c5034cc3826e1502660c6ad0b321a5a65fc54f164132f62208c80997310d4659c05b089d32be08f8fb4994b14f44b34ca38b12318264cc6ab0d2d27b64f68bc993ea153c50549ed8aa615445e449d19932153c2a889ec939b27345ae855313a127362a78551139932665e08553140508c63568230992b32545e58c978aa6283264ac54f0aa227da645cc07135f153c5e949ab93562b242a989ae9357153c2a889aa93632b2c2a989b099130174643c0590a191bb637686b6990347b492d4c79867e41ea631ca4b1506054c4914c6188b61ae44108c5f8fe6172262dc5810d363de2628c33f0d461ba2623d23306bd310e35683a4987708ac46ec8dd1ee530e61369098986f08ac61ac33f06b130ce02a80a698630c2c16b4c2d81ee029a615c69d16e530a621e859e97ab130c2678682920f130c24a48eb8872132c24a48e584860b5a46ec33f207122be20288ae91b707bc0f4896c91b31aac2f6487387ae21ca46bcfc70d75218e43189d291a707bc48348cf87660e7a465c113028d23061f291e4916b006445a48bb83b60ff245cc32f05bd22b681c86ba913b1fdc403866490db0cac436488f82ca466a444c6d10af921f619882de843345ec10c903690eb116c2e4487386560b7a438c24f0b7921be195841a90db090c16f486383d6250a42cc21505fe0aca42bc031033d2156181865a90a71a7c557485181d64a22427c05d1fb1212e0709104909307848a447d382221f4a3aec0670eb901860768060830303840c0484581d64a6241fc08724f120f607891c8906f019c903483181d6457a408c1d510211d8607187608dcf03ac3734355811e0d52399c1050e6520be02188ac90531b248d04827897e483240fc0e521e5205e07e91f8902b039489147fd81de20a23f0c0ed104d1eee25d881e8ecb12dc40b455f83ae157a087c4af021d1d4e1ee91b28e9f01043b243338da60cca3a5c1df211d1cbe08b92908e5b03dc90a47238776465238ec0df0ff91c6e313918a85970c04165471387b6491236dc13524b11a0617f8f7a8cff01541294657892a10d428646558b8a13aa2f7c089011645ea156c0c5018e0ab401a84948b87134428f916887a3206c3c783d08b0f1c4c001801122ad15d63f1801108bd14e633591e70d7514567f3807a8a230adc85d4505899e0c0c30b865889d7458436d4473841249ca218c6a10d3a307a1fbd1b70b4e160c5ea437f975618d45d7435580d6) (ReplayFast.packedGroup 6 0x1a046e94d89883609ec6e44d878396071c6cc4679a14a00e40708403249a018c2018545098610d46998679109e362c6c38715260636226cdd0a500c603840438403261636642a28559098634cc3ea8679017a362c1718d8985d2362430b8d9aa61700e4070924ca61310dc22753018b724b92953d2191f59419683283188cf3103c33c524d82f219dc0ff4e0b8392382a8f0c4170cf319e407e84fea08f10b425b84609fc700e403d4e458186035c27f4d33898634ca6f4c1792536379623c8d929bb3067c41ec01f107931066d38da908f231026eac345079d31261558c489b9f07740cf4d9583c205ba6c2d2a718ce312a6a4c05d006e112c9724d4787320e4c20d423180a24c0406180f90a6214f411892fd02d60ecc1a8803308360e7434b85af089d34f604580891a7934fe2d992e484630a541184a738206365241ec033089d1d762278747806a00cc6c242318daa4c0407d853d00a203cc28591910a7615f407c80c3018a15bc212841b07aa29cc11887470eba10041a8811c8e8f100c69581c7260a475c0ff90470e861d1c38f87791a7e351c6878d1b107a347a6a3c1a31b9d34fe6a38d3f107a35226e7c90b11f2049c02388dc84634c0407c841b0186031483f82309b2b071c0ba81ab00823f8c0ff4d8586a6420a3aec0c3018a02fc028806b0802152c21a90951fb2099c92683a50d223612118c051260203ec07980f90daa15f4285853d14e6106c06380c3018a02fc035854b086a1d742008fd9023a42541188267249a197c3098d85851a087a3aed30101f603cc07c86d50a1601442be85c30a7a29cc2a58087084a0f5c20d91910186031405f806b0eba3eb434082031b0a39147048e4f1cae394c71681c50962373a6c2c087038e36546ec8de71bc637a46e491e109621714804475d886a021c2008fd9023a4254133875d00ca071c6ca8dd91baa379c6f18de9057212c4720475d810e1d746cb8d931b1636146c48d9b00d212c40e282b91c811d760d580411c8a38f43ae8e2c94e71b5421283d70d92106c8c880c3018a100c2b7819f0a8600c4019810102361004155844f06f2163487f927d02524c240438a7300ca071c6ca8dd91baa379c6f28de9057212bc7205047838e411a6cac175261529ce53981ab1c8a394471e8e570c061d82539cd971b2a362c6c48d9b0936198c15c8a72a61706ac48653099a564c1e0e39305208f411c0ab530582ea3442981c08b05c60adc7eb53018a7a00a297fceef06fa3cba3d2c7a50e192756502890503ea2752852c11721494bf60b7816d01864bee00f8084a5f3132c21c8422a5ef00444e7c017201125064a081f503de23fa4a0c94103d6273a97ad2f516fe25340f589dca5eb4bd450681e912ed4bd60fa81ef12194a9631392a4a5e7130432452f180ca019c1c252ef85aa4bb69428296a5d704440b652e9827a0dda730c3d91cc14b9e25784f0a5cb017412952e38aae1512970c143237d4b7e2a3854b087a377a924c4e3088a199492485a487630d241d84e2b853a38aa96ec4970cc94b6e1fa841a993b327435a52c587aa4b12967c4930a894b361e392cb8d9e1092964c3b508354b1e1d58fc4a58b0eac899489da0460f3a302c89d0c094b0602e9094a14303c4850507580c641d2853c0fb00d6078c85352bd896e10b422f52b3820a07140ca52b1855e0aac10e861aa1c7075487152af81f64ab62bb8f1a90ab185c42a52a782f605e46c552a58b1e1872951c0e900f94a8634e8fca87cf0f9c203529f87b24a2a94cc6b30a814a5e1f29278a523040c2848518a5171b4c8d452898c2e1252901c33f240549e61a083cea057039c0fb902b00f549ce1ec819ea3cf479c35b526d8d2a1a441d2526586821ba292fc77d068233dc37452599962171466d520d903611049064381868a0f941c0524d8c2e13541a78cc12161491690c82b290db0f5c436406180820182422c4b1108920f6174883ca44b05d49124f7787ba3dda75fc3d51d7d48e636a857c86ab078c1aa482f81c620ba0a5c065029548ae046922a9fff01947ff4fb9838a3ee2897c4af225d37d60738df490cf01944335225838e423a90dc47b007e01ea3adc75b0dfa01e4003825ea2af05e442284791f32201400a800522ad485604492cca4230cc419180daa41f0134042520d8fce16b28d8c3db2361482e31986649d270f6c365432986523a4c3648682a40f08842d652058682480e0918fc8a3fb154c58d51f985be0b7419182b290fb028443e51ed81aa035c32d51d58c3a1a042f651cf87221a5a8e4c091011e06e28d9c15f074946ae349811ca34b0f648c44c6782f605d463351a38b2608e4133834f043d468613b83a887471a5434883a2a337164c11c919584ce087a2f3c5e70d2d46461ec81c0a317078c1fe50678a8a152c2b481dd01b539562268e549e2b419c5c8443188623c52192d27d0d05094616e82df064a0aca096c251025945861a491d0a2bf19c430e47f1a55a32449598c4c8c0f1fc43034fe39fc6049a8a4c45b17fd449607f856501b5448e15b84069e0b112c2864ed1949e153c5294d679e0a359c7685095812a4252884c3dd026a0702883cfd924b94416263856ca1fb2bb45778a390b1243ce14e860aa1e30f9455750d18336151a867c11f11ad432617b82fd0c39431617b82aaa14b07640b5509b9e26))))) (q (q (q (ReplayFast.packedGroup 6 0xba407884790caa342c981930b84e63442981cd0f08f2198c25880f11a1200f403e87010f9e42842a784f4a5cf09fc68852dd83be436e86d92878312344293fcd07038a34140c49098a4f70a54688518da31a49e22e7c5d50b9d49361ef80a1038148ee316832f1b25368e7fc81b88cef19dc6d15237a436489c0138f14a44f2e2c1f28b42a4372cfc1f28b868a4b149434b520b94ba479e1f28a4aa05324f41f2894c9c4b3dcc59f4d2981ce40a2691cd2305760adc6944d239a460ae47124dffa3ce37fc24f8d1aa3cf129424b8d18a3c303ac94391328ea31c843a8517189821f8a899c49725cd413e82782dca24b073439e819489e3411427850e58f56219c86ec01508bd435691180daa13b03ec907506f96560f945b94ff59626154c4de4a6f9746153c5cc48798e0e1c24394874520de3fd21bdc37b032921a60478091037221a443c8a6e9f673dcc7d98f6c90db18bc436504f803a00b4827506b87ba050c9175065811e024c849504f865e094a826c08f01261b1436382dc9b830aec15c8dc0908700e484e88429fdb0254049927e9ceb444c30f4e6f9d4a05e47254dad82ee37826ced2271b39352e6a58e6f035236b26f7c4b7247535160d48d4c8e8335143a04de9819603241fe4de5819a032c04a8093246d374e0d281f89b7700bc00e844e91df0f5c8b8487990f20a744774daf806a00cc1a945ab8d1216aa6d5c23f1eed369e1ea92549b3f152c6cdcdcf0a893666049809521fd21c6317844d10e1365e16e80f5014d364e1ed823f05ad363e26790dc8e3b413438e4d8784da17fa6b2c5ed0bfd350608181d502b1082e102820b06b134ee07b84c309fd33ae0788318990b0b9412f4c8381d6486a63fc6ad075131f61a08c7b853a0f4a63bc6290b2a187263ac63525ba494a618c3e51eda101c14c8c3098cf160c63386b698e7147c7c74c719e8a00da633c81b10323204220925e84af152c12b854498cb482c2f64c5d8042439262bc0e920c10d7626d835c98ab138c3354c5389aa13348ad4c4980c63122625c0e901da03c464d4c4980ca01a46374c458ae207f2620c40505ce41aa61fc6c90379218683290608cf3040c0e38d648cef218433b867894e719cc28248ff8aa620ba463c3ad22651cb60dc872d037521860d5867890bf06ac0d18d3a8cab12fc32a484381be01f2420c30305651dde26284708d1b1a3428d47418e82345a399c7331a151d066dd81a51b4d1cce6cf81a51b5d19e66a881a31a8119de0d48e748c97479c33540198a16006220bc3090cb50e460fe829b8e8a1dda118c031028d06b60858158829b3d140a341498216065204fd2190555006604f814d01c208c40d6856f080629cc0a4853d0a62021c1c885770b8600648528d950536320c63e8c8500d212c41c7839318fe31ec0e482f11fd900660708097080615bc6398c6f0fe212c420b81c9038a31ac62e8411012203fc633854318e2126c3a7870d0f9e13bc27980190cc6445463b4417808203840fe87410e721c1404d849b18e2150c93d8c5c8723027c0a680e1046206b4020856f080629cc0a48531010e1b542be817f082e31d463787f1039601a425e81fd0e821cfc39c87050fc602649598c5d0a8a0ad426191e118ce0b9c15c8c6b18ca40d41c892a6882f14c429e8d88853707140fe87410e724aca0a6c0e1046206b404f80410ade100c53981490a7a14c436a82010e861d0438f8705024e1ccc04d8101029a15f40bf829b02d605b40ef8e450766465a14dc40301c2080439f87d718ea31bc0e584bd0ab505362bb905518e6317424d854318e105262b7840301c2027c02081ad02f619dc100409f81c208c429e8531035a19e46c3809f0daa15f42e18149038a071c62090a51bca365a0a4c0390daa15f42e180e1080615bc0fe87410e7205246f490a520aa310408081948293100c827409f81c208c40d685310a7a19e436a8d870afa170c04b9191010e100c2b78c5718a601a42588149187e071c04f81fd11fe217c430873f0fe21f8c17088c70936138c62a89ff086a13346ef86250c7644920a4cc570b86314c258806901c2021c20190a520aa3104018801f006607140fe87410e7e1c143f181490132010c675844e82930b8415a829b1891027e0708231035a14f433c86d51b0e15f42e18c5308b6315c2588069012e464404384030ade071c0fe87410e7e1d2438287e30f9e0524482814d09e6026c04f8043061e31141438c4a829b025c8c888431082315c36a857d0936138c62a8909086a13346ef86250c961b2c2b28329082e1a0a0a4c40301c2071c0fe87410e72052462b85c3029a1fc4463849b18aa150c0ca8c40918f1d0438288c70135361e04b919113d131663a08739032919e629e85310aee19e40e281cb1b0e42946d5467981c208c40d68097232214f433c8c590072100c2b781fd21aa1d0a62cc5770a6231640bf89e118a6144c61f8d89a14a151a33cc0e1046214f404b91910a6206b4201856f1b1642942bb8d931b0e07f433c873f187e31643eb84bd0a26157233ccd93007201a485280e1010e100c0fe87410e7e1c1404c82b50cf223fc0bc8d99097a366c6c787e28cf301a485280e1010e115c33c87e31b1e144c6c48dee9b1f36246c74d93a14a05fc6298d931b8f00e43b94d8b8aee151a6c4c2e705e20bb46c482911b8e) (ReplayFast.packedGroup 6 0x17ae1e58d0c84fb4c6c13e45e3850244d4613427d823200c4137827d1a2e174e2f185eb0d2d09f608c803104de178468f81171a0a02bc892827d184e4d2c2e981d11a3a131c68d913584f64c0a819d3370915174e2f0827d184e347c25f80690112174c8195125a6ae00ac01280b301b6037408c803104de178468f84bf00d2045c6828089015e174c8019033a69e3f4a801c1c51a0d174e059817302de1aac2e98696815f0b848018d1f006202bc81985d904dd417e0ab93591a0d40ce05782771a1e0b9c9b25003a6aa02ba2f3c47926cd17862f085e68663143c8b48d16815f342c1728d0f016600ac17080af05e2344c01280db05d634340188fad0662461a057c0251a16400c68d82eb1a1a0b9468782f11a260bcc68f80af05c2040401880b309aa347420083fd05660de41a88d070806104430a85710d2e0e749838d02a0070bcc68f80b30992400a818c2e1016640c27c4c1cb1f11219e25a82f5202914562eb91c489d70bf4819418f90ce117a059d367016644d468d936d09d6345c9738d0b01ae11ec68a8f8322d2170c2df85d70a1e149c68e8d1f1a064dd49b182f304ca485468981db1a0902ce89a8d1b016612bc68c84b31a3a13ac6398d1681671454613818f0a2a309c89a8d1b26da417c05992e71a16070c06191f31a12217498e470f80460212059d1351a364db42758d1725ce342c06b808d011202cc68c8d05087207640ed8d031a260994287846a8a2b341c89a8d1b26da4b9c685870f0112000c0068d0503b2076c6818d1302f214548a6470f9a0e44d468d936d20be4b9c68581c30e1e0bc468981df03b64dc46818d0523ae01fc37e81a722494db60759366a0bf4d9c2df84eb1a2e070c06b905f08da469c2198d191a2a02349b6505fa5ce342c178825b1a264dc49b9905ea6db00fc83a44eba5ce342c9bc8d0303be344c17891351a36341c077936d184e11e425884eb0b8a347c89a8d1b26f2340c68380ef03b2341404481c325ce342c03381df1a260bc40f08d1d26da309c23c8f890cc2035c06a85bf0cb94db69738d0b00ce44d468d93791a06341c07784b103b2341404481c303be344c17890150eb2404c061818726da02141bc805125fa3454287937d88ea443a9bcd1351a3612c49738d0b00ce070c68380ef26f2144c68e81e303ba344c68291d705e20df404490151ffe1d640b98179184e4db69738d0b018647cc9b6537b852a4c129bcd1351a36341c25880ef22ae4d9a9bac4bd26f2345a9b6c2c91a1144d69b392e71a16019c0e191351a26077c0ed81e326e2341c6818d0523ae3474073808926da345c9bc93751f322014688850f052205fc6878d1505ca00fc7e95375a26a344c0f18d1d26e2076c68380e726da345c9bc8d0501124b9c685806703861bf48308d0926ea02f29bcc4c10972347c8b88d18a6eb4b9c68582e526e94db689a8d1303b634140448d0701ce078c68e81df1a06475c9b892e71a16070c25e8513113623347cc8d0f0dfa41849bc5135a26a4d228b8c439021944d69b191351a06341c07381d91a0a02240f08d1d0386035c061840526da07fc2b7850325ce342c17880670386198433887e11a3e45c43b8536da6c644d46818d0701ce0764682808903c234749738d0b05e2019c0e1873f0e8a1f8c3ad84bd0b7e4db468b5135a26a4dde0bc8d06a26b4b9c685837d05e2341c0738c2f226a4dda9bcc2871a114dde6849375850e343a9b9cfe700fd4dc60ef936f9a0e05e4681536d89724dae8d38d18a6d303a49b3d27b184d417e0ef81db1a0e417c6815365871a344a9b1cd0702f2340c0ec936183c2151a9afcd170b7e11c29aec4bf098212ec68b8d1d18e634629adc51308c94d660bc935784fa309a9a5c0e926954d56174934aa0bf417c682427784ee34429a9d34f20b9108e2698422a6a3077c0b8534f807a09ca9a6c4af085612229a5c27b1a1d09f613e8d10a693343c808c2911a21191e68f8663096a03c42df82e101b2143c8088d0300ca074c1328d0b05fe343490b87db0c8d09960e9806506fa4aac80a90270eb2004c13252ab801a003c955501188d2404294ac08b04124a529a3cd1f097e130468b93458a3e34729a1c1190d2d4d0681f8d12a67f05cc0bc933d82d2340a85bc2e3056e42dc43053218a1e144c990533b8a5634727c4c4b31f114ce630b854aa23f447c68842739a2209cc68453378c020aca144c2891a114cd6009825e8ce716fc339865ca66701ac07c80daa66311e42bb8d1aa65f06840cf532d83920b9c3f1532b8a0a29cc33880fe85db022c1769014a65312c425784b51a2e346468f85d725f1400e17282eb1a1e400c6865327899215dc2b651d3a106474a1c9cd110726340a992c1e102d547ae17284b100d203c406384d5099e347468c808d1a0e072c2b887e3202a1f1c80991eb08ea34540c78028a3d712c427792bd23d6144c01481871a054c8e15b8d0ca64305c468150a7897a429c68e531f81d601f298ecd0f051e344218dc2b706354c6e1c98d10871b0e3468848958116225298ccd0d237a341298bc1c30396071c68e8d03098e15dc291856c91a3098c8008ff30006234298ad311261d4c4e00b801a831f063c688531181e20bcc23c8654a14f12dc2588d191a360254853530f984e0a261448d109fcb000c0078fe4a61b49fc68853039a1e)) (q (ReplayFast.packedGroup 6 0x340c05985d300364da413b8d0f05070df488f8d128037056468b84bf25ce342c2e281611a0607340448065015e1c5c38c8fdf0f621ffc1418d0f0bca006c6138017000e119c0a98fd28507058468192e71a1634440ac8d17097e0734057808900ca1c5c7ef85c505064a3468447ff82b2345c25f81611a060734057808925ce342c2e290008ba7056468b84bf25ce342c2e281611a06073404480af06f2400413bc1591a2e05846818101004a00ac05980dd26da036c68d84c7098634744088d1882b3174c0ac85dd1a1505660b08d03006605640ea8d1d09a2439a0acc0af02b2174c2df81611a0609dc1be8d130f8209dc1bc87d5816610023e0c2fb0602343c6869369112905669b381611a064ddc05880b9095a174c2df81611a0602bc080803308d6143c0ac8f990eb6342c2f4935d1a3d1cae68991d91a1919260b08d03004a00ac059911701fa344c846837d1a15174e019846d02c2340c0578101003e031c25684d10996131468e8d191a360754046936d0ba61eac0b980850bd74ddc61345d38066143c237427782c2340c0578101006609dc25684d10996131468e8d191a360754046936d204e143c237827709a234740b08d03095a07542628d1b26da02bc2658d19011a019438b8fdf0b7e17741318d0a84ef4d9c13b8d0f006611ac287846d02c2340c080851f1a3a07540ae8f9926ee4da42df81611a0602bc3ad8d0b0ba617a408d8d1f1a0a130490a42778bd6346c019846b004a00ac059827701fa13ac9a345eb806611ac9a2936d006611b42df846b0a1e058468180af02020754259902701124aac6828d0b0236174a296c07d000e097213bc1611a060404019827705f20bec17b8d0b1a263434235846d0a1e16fc937852b8e5611ca13bc1611a0602bc0808033004a00ac05980db266603746138d0702f2071c7ff80891a0a046c7cb41ed84ee342a0b0c1ed02c2347c08b8d0505130c2468983030bd5058608b8d0503da0584687827d85f6344c17b85ea82c3058468581171a0a07b41828d1305fe17aa0b0d3690a5a07b406c81171a0a0224019852b1a3a13040b08c270bca345c13e9369051117969b485c50513217414441618a5a019c08b8d05011202bc80a90130e2e3f7c05981611a2e171400d9001002e001c1bc84671fa6143c0b9816e82c307b406c80b302c21536293910a82c300cc0b0846a8a5700cc29584b5097e346c2a68d168a574da429681171a0a022405781ed01b200cc059852b1a2e1714800837921b514ae295846a8a5b045c211d0031a0907b6683852d1a2e108c68f803303da130425a8d1d1a36153629590ee83db045c68281c50a9a14b468b803303da09f62df846c83db09f468581171a0a0224057802b004a02cc2a680db01ba07b43e08d128a5b108c68f802b004a02cc2a680db01ba07b4689827d1a16045c6828089015e171425f8d07038a1f02211c02b004a02cc2a680db03da344c13e8d0b022e046401987ff107234642f286490a5a1a5c30a84011a1a0de40b290770eae1ef42114649816607b43248d128bcb02cc08c81ed1a261ffc41c8d190b7e17943ea8d169073184c32486968fff15340f68d13023200cc32f85bf0bca345c3ea84951a311f5601580250166153406d80dd03da344c13e8d0b022e341405784b70faa3474801808920020de496e47d5811207443e0d07f2001108e30085950916108c2168d168c930e74200454d822e192468b84d109961532324c7ff1a3609f468587c10c9234342568067022e341404480af02021f5468f84d5099e347468c81d1085a02f438c873d0f8606542a984868fab082425681171a0a02bc00f801b0b8a1d7c44a87b103a21f5468e842d099a34623ffc7c10c92343425680c703da344c13e8d0b022e3414057802b098a431c2638d171a3e34742e281d111291f0693d8c2701ce341a324c1ed1a261924688838f24fd1926256827d1a16019c08b8d05011202bc00f8717202a1c647ef90130f86192468f87c10996130c68b8d1b0b8a4c4c3eac0c71002309c0c380848f83045c6828089015e12b413e8d0b00ce1c643e1864900620acc68c84ad011202bc03387190f86180438d84ad0066007c245842b089e3452324c4ad0062134c2678d171a3210b481941ed83da045c68280310796343499c82b28a5b151c05986491a2e12c468d852d096e3462296c65d09f2498c34b852d0ad9192629584228abf009401580b301ba4db406d84c91a3507b608b8d05039e09f468580af0202009401580310166347c2af80dd26da036c68d84c5098e130c68b8d1d1a3217140f687ff0f824bcc3b28601056634320f6d36d1a36131c68e80b10e7a1f540ca855b03da341a2afcd1f022e34140e7827d1a16019c04480af0c923ea405e90150faa404c41c850f0abe345c2e289cf08cd157e287852b0abe347241cc1171a0a022405781cf04fa342c0338fa90e2e1f6c01988391a3a44942e2846f1a2d449605792f30c02449241ccfa9006644c468b8d11107206246ca483984fa342c2e281171a0a022405781cf10713ea608c8117098212fc25d8d1d1a2e34647d492f88c93347c13e8d0b00ce045c019914d0d56449432484b5097e346c8778d168c9318042df8d1f1a0a073c04480af0e2e1f6c3245125822e34140189124a29b045c682811900621a5c2ca91258566) (q (ReplayFast.packedGroup 6 0x2349b684ad23d6309c01e90750313072c683416182f20e4a0aec8491a3901f606e807c82b3163c2de400da022343c688815904fe342c14580fb184e342401e82e5018a341c9b486710992006c05986c302ba088c68b8161001a16fc03e86590bfe1bdc300858f205a06248e58d031a1a20b4995808d1a31088e2eb8f83021a19642ff843b0c4e16f2006c6c305ca4da400d80b302c216fc22d86590bfe163c0c48d0302f220b4830800d044506260c4816b02d214a47ed4161840a0b949b4801b0166097c7f986f720c205cc0bc933f1a060e3c0b58d130a1e072413e415d80364dd468e806f2272340a0acc671099213fa05dc433021902c60e59208815f03f4275406f9a0e309c0bc80b1017202ec0ac806f015e342c6878d1102ba344c81f83791fd1057605880b900de4afc685415982ba02cc0ac82fd2151057600d802d003a00bc04a8d19096e345c2eb9282815f0094059806f015e342a0accd07184e343c0ac8d0b02ba344c13b85771a0e309c01284ad016615b40b086af1a0a085c1e58d0d0566185492e83891a2109de6898405184e05e405880bb261634242ec88611ed64c8a0b0c4ad016605842b6415d9a0e309c0ac815d1a1505862a18d19096e147c68b415d816600941c6840082b3009405980af900630bc1bc84011a25009618383091a1630bc689401b82b2345c00d8d05004a12f425b828f1a39009600d8d0502c2340c0578101004a00ac05982771a3a0bec0ae82f71a3e157c26a80db0512346c85a80fb1a0e343c613817910190a260ae82771a3a0bdc68f855f05120bec0ac8d1702c2340c05781011a0e071c8ab87ab26f6309a17bc1591a2e0be468585c504ee34740ae828905f6058468180af0f8209f20aec2fb05f2342c13b8d1d003634140b08d03015e04042a18d19011a057417b8d1f0612344c0e9908085ef057400d8d0504ee34742a18d1905f60be468581591a2e058468180af0b8a09949098d130c060c04686415d81b20bec13b8d1d02c2340c08080ad26da4da468d8d0f0c920bf417b815d1a3e343439387bd0ac10bee17c8d0b04ee34740ac8d1705f64db49b482891a36343c06c864905fa0bdc68f8d0d0b8a11cc96c856085f7058468187c10bca058468182fb02a60de42f08d1302b2345c03280af202a1bec17f82f91a16006c68281611a0601940578031112a402468682051f5a46f468482c7056a100c7eb8d0e85ff116c03f936685f7178468981611a06143c13b8d1d015e0404012802b01660bec17f8d1f0abe135499391151ffe14ac6838673260a0a5407f45e182b2345c0b08d0305f2342c03280af06fa0bec17f8d1f0abe405437d87590a56116c164852d261e3422295c0af05f2400468542ff85f2342c0ac8d17015e17142f2900085f709dc68e801b1a0a0bec17c8d0b02c2340c03280af202a1d6417f8d1f060641dc68642ff82b2345c05785c504c50be613b8d1d0a560bfc68683071a3e022c05782f91a1e4da40b08d0300ca0c1468981d30e321f0c2b0c01b1a0a056468b85430eca3462295c2771a3a006c682811b02c2340c057810100620a242b0852b1a3e17842af826f06f21f04813452b8a560a046138159226a345a2b0c52b02b2345c2b085e31a3d15860b08d030ac205440a982771a3a0a2403280af0202157c05e8f9920bd15869ab81591a2e0584681852b04ee347414480af020200c42f285610f83071c68345e584ee347400d82fb1a0915860328fff0e3241741bc87b1001209bc2df88008a5709dc68e8289003634140b08d03015e00cc012802b0166346c2638d0701b6071c07d8c2702f2150c68c808d20ba00fc01e8d15109e342217dc08d051f150c68c4289804a00ac05980dd26da036c2638d1a84ef09dc141d2e71a1509de1448d0f02b2345c1478d1f0b8a0bec0b08d030166158413b837905050bee0ac8d1702c2340c08082f705f63434689837d0a56438a2b0c1591a2e0a3c68f85c502c2340c0ea8513015e09f2147c2891a1e0bf42af828f1a0d157e018808b011a34342b08d18851f0a2468782fd0abe058468181d502b2345c28980af02021eac0bc9305051e309a144c28926cd174e2e2827c85134da40b08d0303aa056468b8513015e00c413e85c51a3e0a24045808d1a1a3464245c3030ac10a260b08d03015e07540ac8d170a2604049bb87aa84fb45b497b8466803709f400d8d1f25ce342c0b08d03039a02240ac8d17015e0404012802b01660bf42af828901b64ccc07e8c271a0e346c0bc84b11a223ffc1bc837d26810a2600d8d1f02c2340c0e6808902b2345c03280af095a133c26a84c90e32346468e8d1b0f6210b428985e708bd09f60b08d0325ce342c144837d1a260de413e87d48513343c13e92e71a16056468b81611a060a24689848b214e309c4018d068917343c1448d1326d2006c68f81611a06073404481591a2e02bc0808025005602cc813850f0a26347488a932724f603fa144c27d26d2006c68f92e71a16058468181cd0112056468b8065015e00c4144871107961ef468682b30c02185c68c842d09150a260ac8d1702c2340c012802b016612b425880db1a3603ec6138c2f1a0d09f600d82891a3d006e9738d0b02c2340c0e681591a2e02bc2e284bf003609f468793690ffe0df43e08d1284fb09f400dc1591a2e4b9c68585c502c2) (ReplayFast.packedGroup 6 0x1eac68a84790661053e93d8c27007e002406e927b184e006c05982f900f1005e00b8282804b055c7f39060802f00346818d1303a6002406e927b184e4afc0068d0324f617aa006c00901ba49ec6138063003602cc006850f002e03f468d8d07004a1e9c0ae814f267e05846888d0b071e149c6898d1703920bc423c8574829f002400b8335029d0576004801701fa346c00684b109664cec68b414f82ba342c0128ff3029e0de483b8d0d0012005c1638d09059243a468941898ae215720aed31b029f005c0f6800d04ca00943d38009002e341c07e8d1b001a143c06e927b184e006c23c84b1104e4af42328d1f1a3216fc5398d0d05d6161c0e5815c804b005c0f686f70012005c68380fd1a36003428785270a46345c68e84b10396053c1788d112062344a00bc00d04ca343c17b8d0b05ca003428781890dee1e9c7f9802504fa088c12f801708c509f693d80ff001100960c486f71a1e0bdc68582e5001a143c93d8c2708f2346c1118523004a34720c4cd0f05ee342c006850f0312148c68e418985ca12f40c4814f8012037493d8c2700c609f41118d1b08f2053a17bc01b01664a1c98d8168829f422400182fe804b12f43d3800901ba49ec613806308ce00440c487e2801b006c05983928013002468b814f001a13441c6400d8012345c9a492e71a16053c0128d0303a6344c05981cd1a0a024403881d51a3a445468f800d1a36198c8ec8d0d05ca4da421186ff0ef20c6c688828b1a11009617b800d1a3600940048d1700e24d249738d0b05ca49ec613801b016605c41bc84230dee3fcc83b825d04c6343400385bf01264be486c80db1a32345418182fb1a3d108e17b800d1a36002468b927b184e01b48b48d1485ef053c0048d1705ee340c0ea934485ef0024132c5271a2d053e0068d1b004a002468b934925ce342c172927b184e4da40a78d15007e11ec83a8fe5011a16fc9b5414f8012345c219814f1a1a024c0068d1b0012345c03893490166099423691d901b611ac68983030c8d099693d8c2700c64d249b492e71a160b940048d17099634642688d1d24121dc40068d1b09a6347c331831f0806053c68680b304ca461c6894265a6924b9c68582e526d249ec61380630012345c2658d1909a234749048771001a346c2698d1f0cc61f84683414f801a346c01280091a2e4d249738d0b05ca49ec613936900c6022c44a9217202a16fc3ed86fb00da345421991a72502346468f86030cc61912036c03f08f64c7a006c00d0012345c262807124f6309c9a492e71a164da405982f704ca476468684230b7e3e1468a803f00da1efc37d875900f2053c83b406d8012345c26284230b7e11b4213806d1a32347c059807105ee09948ec87bb1a19108e0368d191a3e002468b84c5016601c417b826523b2343430192e71a1600949a482e5110e1d7c3ca90970c850bde0368d19011a002468b84c5004a01c49a492e71a160b949b480b30846225417b872a88474d249738d0b05ca4da40368d19011a49ec6138063004a002468b85bf1f0a1ddc68a803f0a4e4dbc7e942f7804a4d249738d0b05ca49ec613936900c6006c05990092002001c1bc837d1fa60bdc68142659a260724683406d8012345c8d385bf25ce002468b934900da344c0128d0b05ca4da47c7850f04ca149c681406d8012345c21c84c5004a01c49a492e71a164da405991d91a1a43bc8d385bf252a149c6398d0303aa3472012c06d1a06002468b8071269249ec61380b326ba347c2118d1d096612e468d8d19200a00946834423a6ba347c00485151a2d0ca62eb91fa80db002468b801b01664a1c293816a8013006c0598009017201b4194850f07274a1c0b5438d831234720a7c379003602cc0b9814f267900260048d1b071a4c5c683438da5ce342c0048d1b04464d24172927b184e4da400d80b300da0ca4287817102d60de40b988d0844717141114329871a12f41948d1c871b002468d934925ce342c17293690ba6088a194c0091a36131c93d8c2706524cc427e43298012346c9a492e71a160b9493d8c2726d21954111406d8012346c0368223801a347a036d34925ce342c68180091a360b949b480b3097e174c28785131a3a15dc882400988a24d249738d0b05ca49ec613936901664c4411184790962347c0048d0d01260c0c06d806d1a061f0441a80630fc6405483a90890dee1d64003807f02a60972004d2e71a1649ec61393492622347c22882230012344c18483290f82340c894809108450ca69738d0b0412022c258927b184e11e49a482e526d2018c00d80b30fc6405484486f70eb2143c03f825d02e6054c1944009a5ce342c104808b096249ec613847926920b949b48063003602cc00487e3202a422437b87590a1e01fc12e817306fa0ca60b58d02801312c493d8c2708f24d249738d0b05ca4da400d80b303a6340c194825d0ebe3fcc37b92a300fe00240b9816b0a1e44f2194c1d31a060de498642ff88f24c7a17dc4d708f637fc8f0842b263e18d437b87a109110be699f8d0685ef05cc0b4428f85d24052144c4b108ea433213bc6d30651088e68b8d0b04ee34241118d1f26224d9a13bc2e500d24db4256801b01664c5468f84cf09aa346468e808d085a179c0c487170fc640547ef86f72026117c99083790a5a4c3a111c2e5099e346426a8d1d0bce)))) (q (q (ReplayFast.packedGroup 6 0x4649a84f858a6a3e3c23584d10a893c3634f8b2a9e0704ac09d80369a2f071468b4edf83c64c9a74ac4bd26b534a60e38d289cf312d48504d1d8062347243ec3d910f939be25b92d09c83125c9a646038da6180a71dc4b126f936ae0c5920e842b0f6c10a4d3f878236aa109c2131a7d388e06f8fe290ab133c42a4dff83464aca6f7c3b525b510c635984309a7b021c69e4dd387ae47e26b8c625203d094631682509a4f12d47204d238d3a318268fc4ad225d347600f90728fa7007c3e94cc1869e330268dc4330a1901de03b908e9a3301647de4d1781c2374a0d6c1cd0359345602b8435089d105620784150d952256179889483af075c9144d13a5863d0a2f2c6910d2a1792688c141025e07ca469c8d303d607d44eb48d391a6251a687c3110c7a199a686c8eb0a89342e3168f7e9a130f94682447382a611ca683c3d90ec934161a286a49a0747a435b465b89aa196a680c11f1c652bee23a8afa99f309b44674c778c5a3e7a623c58124ad30b61c08c278ff63db257dc5810b91239631783d706562392539c69b004e11047e689cf9036497c40c48ff9e1a35dc15c8f1c91a3307c6128635184523367378cd688cf3ac472b817919c5096e043806301be3c0a0adc0df007201e437b87250f4e021c03181d5097a226c2898fd3002a056c12d846691731d5c38288ff2171225625f85c5201d222e833849101b621762b59068909f188430d83030cb91c5e38b8d231a4d21266d7913e82fb054c0be48398a76298c2a78a5e906b311c8db482d9d1e38b40bc8cb0904f0a5c411c30504dd0ec61ee83b090231b043654805a15606420acc62702b11ffe1a288128f4b011422487a501351f7e11587e70efa39e23ead0c321f51eee29190a48ebf0c240f1875f08011d9619a84248ebf1eec1ec875f0da63ec23afc30903c61d7c3dd83d90382044c2a188b50eca024488191530bae173c1a787c38282142c6b847c187b234023ddc30923151eae25891568f2b071c0fc476583c60c2488a80910ebf48841fe475b8a463652398c4110b3e3ebc01081468e570d0444547278d9e0f5474a46698d421f443ef866880e301c481e4717812e348c71182bd1c751bc604b82b91acd19d689f846a8ce70f945ac464f8972121a326c2ff09624ada324c1bd00a606ea323c08d1bdd191614e8d908b4f0d248b085a68c070f5c33a45eba2fe093416345e987b609347df45e780a630b20bec12302fa1cc47da45e5a27e11ba2f1c6d12351178657d854f15ed174e27185388b0f15948344575831642722b0c3c11eed157e3168241117115761f2852d83d24792295c64f0c9914a61ea919c875f0f549628059258d04e61a483af02720dca288c299079913ae0f4926689a70f7c0dd44738d7605f4378882288c70f6c8cf442387b608fc463427187aa0d2496283ab04e21072208c0330046051a1c9c9750a9e25921c6c6d507b2107a198c5950b1e17fa18dc08705c60ae47ea42fb8c4a1c6c984861a85f342fc1ac42f78c6a1992163c62f0b790a3e31992a485070f748be427d8882481a139c62918ee0b5c319924e84973b7c0c842238be2301c3558be91eea206c3f386930d4e1aac3568b3704462b8c1ee814306ea088428684410b59088e5f482230a1a11047ba881b104a1f9c3be878f0f3e092c61d8a8f0b5a496c1ef8221181618a436586d706560b5c132c2991c6645ea125cc3b151e0f7c31686cb186a1b4c1108c3116fd088e19f8cf917d10856125814506e9029607b80a483db1a5434883a082c312cc0eb87e2829f0f648c140b981da0a3a059c1ab188101be1ec8420803703bc895401787aa4b1a006c0572129002605a865d099e1882003c2831a22001c17282911a1d001e003927b00de002407f80171a32341c00d8d17001a340c61380b31a1602e437b87251fe63e3c8d3850f0b7e4cd44024017801a340c93d84bb0972005a05ccd070166342c0068d0324f6309c0bc806f001203fc0b080070036345c06e8079029e001468a8f8502fe16fc287875b1f322012059c273001a340c93d8c2702f201bc68781610012037406280b320c21bfc3bc80b91a1a144485b8d1281730584003801b1a2e17747b5406f82c2001c05c800d1a06002406e927b184e03f468d8d0700de05e46858d11207e4afc6894161800e0de40b08d0b03da12cc68e801b1a2e147c99441ed801a340c004927b184e346c07e8d071006343a0b0c3790036345c05c800d1a06002406e927b184e4c2c684806f1a36341c0bc90610dee1c940ad850f20a101be00d8d17096612d468e8d1f0bd2471200dc00d1a0649ec25884bf097a346c00bcd1f00de3472003c00d1a0649ec6139377001a340c3e08017000e342c00d800901ba49ec9a98c268037002400d808b01123434682821502bb47fc9268fac800f49ec613800d1a064ddc0068d030012037493d8c2702c2100c00386fd0e8a341c0e38d290aa207fa003c00901ba49ec613807902ba000c0034161802e002406280b307f9057600687c11a05001e0ae8d0f001a340c00480dd018e49ec61380630fc640547e988cd0dee1d64003850f00fe097c22d935e82bb005c0068d030012037493d8c271a0e071c7f48d1106f210440ae808b01124c620aec00d1a06002468381c701fa346c06e80c724f6309c03187e31fa61bdc002803f00fe) (ReplayFast.packedGroup 6 0x47e60978036a2eb153c5af416185ce05828b1cf79210904e61228138972b2e542a989e6a24b028c227501b878a449252fc9950aa6297a33cc1750cf138ce2d58bb49bab0d3480d45ab8b5648a2376c78f034e37522d5ce330b561bb261dc143197916ae36983d923522ea45888baf0d3e160c35c881b0fce1ffc2d58ac51876180c53445ab87b2050c8ba85aaa073124c30d501b8382033c80d90ab20722222719c67316222ea45ac8e3317463dcc460881b03ea1e3c4ab8dd5026e064c0dd84d307ba29a461d8ac49c6714f44ab83450de6054c8b146ed976a1bb47198b11068a1a7c4f48ac51f9215440918ba30a7a255a376ce330dda2ea45888ac523f23aec40c8a690f0a0cac5cc854f174614f4906853112ae0f8c6828b9c8ddb38cc33986ed23f2206c3c78b11068a37540c9869f158a3f2475d811f09a629a2920c19309a538ce719922993d2154c5cc51638a622e72719cb111c661a7c35a881b0f1e48a41f1916314dd48a60a183dd1baa064c90bc1bf242b143468a854a9c672c440a183dd0ce61a7c35a881b0f1e38cc6ea521186564bb4439520d8daa01ba904c3bb178d45d61109174a3f31adc34f8b108ca3194432980da8ce747e43398af4a40f00f43b951f987ca2c428c1d18322b547ae90c82b094e7160453951e98aa225425cdc1730a8129866848f6d14c20a745cd417d83d605f21dec13d077947860f482d09727101c87a830b05324bba4f1c29d22dd277e4ef85530aa22e4a4efc9e30a9e277a196c321065a036a7a4c9cb1e73154c5a64e3d8382015c8dd4e27a28a1432695cd2b1c4e0aec71e4e21868238826b9cf491adf35cc24d84971add35ce79c84a51ae53d266ba8f49093e3cea8ecc2e31dc538de2208c7999ee31e25d3c22b0e552e962a78b4c8f2f0f940fa87971a092c265cb854f17412b0e71b8aee8ddb2e9c5d28b5116121bb456151d781f202128ead0a50375474e146824aa39f42640dd5073828641ca8ded2850381428e0ed81baa0630cd485148b5916a40c268cc8b51a310a6e45a829a9e0722d47815091916a4242688c8b51a21222e45a888a8fab22d43ea47c3916a1f0a2f4c8b50bd117ae45a85ea83e722d40f94e85916a3a122d3c8b50b4d14ae45a852aa00b22d4802400d916a00328dbc8b523a5467e45a92c0815f22d4057505b916a416a8bfc8b522fd435645a90d4a14722d48514d49916a35228cec8b5242109de45a8276a0cf22d48335095916a4252883c8b5220d04b645a812c9fef22d47fb4e55916a39527ecc8b51fb139b645a8e6ca32b22d48ec5115916a445288bc8b5222d08f645a823c81b722d406d4037916a00da8c1cf8f0bd945f61ee91a8a2e739142be5025868a400c1f286f31f72102408581a7032a1cdc2aa4a6584424092376c3e50d3e0d047e486f50dda047c0c9831309a629928b6c59523a9458e1dd838ca2c31134935850c815702ac928915780a614328a9c0ab24a201540ac514d8d56150289fc8b5259e00da89ec697218722d4861428f85320a3a89cc3c5083544d631486ca804b03a40125019916a04fc80c4cfb99f61ad2898c11102d544be9a1816a9dfb11dc77e48758b1221d2853c2f3214d44ae2148448a24b1b5421242018daa07ee1ec8424815b080405681faa24711dc761511f8c6a37da885c62f1efd441611f82828ff312643fc50e787ca448c7b650e58d3618d468150e38c5e30c286dc1cb03f1436636885289feb4bfc72d45298c5a3a4a1dec3c5178e0ef429f853d13da0f145e383bd0a6a0f547e285290d3a1a7c7fa45298a520f145e383bd0a7a0884866c9d10d6a48342864d6584ea3592181c61b0c420c0c04f4d9d86023ea21dec3d5027a0ef47e28535100b06ec0e091c7100934e669c8d9c9a97352c0d481a51b79352e00381a31ab134e66a581ab034634e26aec2b71ab9063e8728011031d411625f84649e1b1a74786409d895e126c2779045013920ee41d87a8a17f12d433184f49e57163c808884e9cef163c8304c978a9e325a70bc4f90d05384622d874085430f7c511420984120bac1504e079c0e07140e68e109c0f3cac7034e0b8c521674153861c9c0b38140e681c703a639da702ce05038a073c70b4e059c16381285bc57709f536b66d68cd6978f0f6c9204a09941227cc2a88bc6a16b133c94450a99c76458c8a3507d811241f27e9c0e900c60ba425f8fd2a14f037c32a50a19b621ad2638cfcd22e63642035c06b009a31c20cec19d0ad6151a84bc59b0926188a2a4c4910a9137066e08006a1233f648e745498ac61522846c5b3089d422624a854480f300ec073817b00f142061468376a0ff022c1719014a0eb39bc84892bca0e70eb48df506184860b1a82fc2a70b3a4652828c3df144940fe0418296a07b167410f4fbb87ca3eea819d21905a940c67ec80370b3a4972813c54f13dd407e04782d4a023194c8ad429b846a090401b41ff81da0c6414d81fea00340044ee479b83d21e6a807c53107be3252504c54f0aa62822801c3e51ba940061f289c89fff3ccc78986631e691dfe8a8877f033d3fa66f08ea502ea392a7f3c27b10b20b527f2c83d0a1927d6568812313e93f8e41e8d9e940f459416a48d391a62de450381e912e13f6e7b5826f060e4a927dfc38707f13ef60ed91509f63148c7d7d1550a8d3ea634992449f2f)) (q (ReplayFast.packedGroup 6 0xfe47748ddf22c6198c2a984a920023d4a995c0352587095c24a80d7235a4b0a04bc38f07b608fc92a85f1084617d413f8971042a07cc3598e33220a0e9c6ec8291006e0acc92180970d2e176c21f84852682458e78693130d6e20643c2881b0f8a3ba43318ddf0aa612ac800844526ad377e78686b710321e146ef4ee999f6377e99b8b6892e31acc71986930d2a25c42208ddf0c6617b42e18d0c874f3c3435a88250f3e0e9c1d74e738a6232526efc6bb10361f9c6ef8c2124b630626efcf0d19f62f7492d8bd29bb3367c548c4350a1612546ef8a8381ae37624b8c3630a190e3e2f8838e92b3112c7fb48698aa625621d3c40b074e101a1d7c9dd0aa62da21c7c5f5071d0e9e5419028871f0ebc1c783a7027a21a409c43af871e0ef4548427d84fa41021c7c9710d5a0d2413683ad074a39cc1ea92c50fa60d2435683ad04da0e841d281df07aa0e3c1d7935a9ce725c41a486ad075a09b41d083a503be0f8c1d38e73071e05ac8b183dd00563ba435a881b0fce4d545c2897d09d6284a75ec98f171e34245fe497192e22a443598ebd0a813e360d383d295230e9c77086b710361f9c5488f8d02861434220925b18413e3677086b710361e3c99593428fff0f747c643a78ffe0e9c1de83ad0d5a09b41a483a11bd204e21d3c3a70ffd4d6623485ec9ce70d2435683ad04da0e841d281df209243a41fe8e7301964a621d3c3490d5a0eb413683a1074a077c1d383d526b20e3a9add2231d094d661a486ad075a09b41d290731f610e9e1a486ad075a09b41d083a503be0f8c82490e907fa032c7398221253244bc1c7857f07ba0e9c9abc981170e13ac50a529986921ab41d6826d074a05948e88e6c9ce70eb48c7920f052d1ffe3598e3312e21ffc1de8f0d267e14f435a88210dde4a6409e8e72a5332cdc5258d7b160539ce35a88250f3e14342208c811ce51ffe4b885bf0ffe4a62665cff10a12146a3ffc6b31c663af478686b5104a1e7c99f87ff168a24f45258b0319020c4c220840705a24104541c1e920011ffe35a88190f0a206c3fb8a83199632048f8858322ee111c986894d11561ffc5b9529992e24a62665cb8d104a1e7c40c878519962a0a4b8c53112e139ce54e8ccb171933b60388e8492e314d435986ab12e232541ee906b0286410480c837106ee11042cb8469067a08840dd81931aca18cc645933b23de1a147398cec92e3488c35983bb0dae25c41ee8e0c92e31aec40d87e712e24cfc64c93558afe165c2cc85a5249e14da9a9c24500b60dda4cfc551133d1ffe1a287ff0a12162a9a8d24f1cda0dda4b8c36312e21432541ca5d124634245414ccb86260f94203468d82a61a343524bc5888226fc4e8869f19022f12662d30d20060f9446081a71332341447b497188821aec40d87e7137e27444e6925b199633142ae8970a3db04dc2694cd5a3da196c66a534f8242162a9a6c96d0aa2240a9a5c3d9078a092a2c5c78502a61a941c2820505e2097c3ab86dd0b16141c37452bf81864afa63dc34518f54d2636286c705ad4c7e98f8b32a68f154c4b153458aa225ca9a1c9c7143a268465089d8a6832f8480dc553144539c61a283d29a8b0f5c195901a8f0740dc3c188250d721a7c34d8b38945f2bbc55a8a2f19422a9a42fc5891ce51cce399885f1a8a39c2593c69b164d4c6698c89bea67f4c3c59f41db9f7a076c99ed1ad06e14cee53b854f151d18ae315814ea66f259c6848bbea62b2c0c5b98d051299406609f8245046e406209fc3dd22760ddc09f8ff6a0330f7480c8ff706e126fe98a89be83af13040eb53079c0615124dfc9bb0a9e26fa593c69d0d3e2c9a482d30712094cd64e1855316314b6696c82d6a6671e3c3cf90e6a663112c01b4805878a20122d5c6b30b554a5e46081a3252d4cae2a98be0a6532d942a989d89523305459e8a91261a2e12993c0f508024832991cb1d0aa6271a2b0c2470ac14c86225834b249d4c7e2a78b1ca63b091c974480587b214d409b8804a6372f4c2a98a14986703dc61953158aa24c5298cc8dd13554c5e2a2854b0d2e15ac8a853158aa62c52989cb210aa62722988c55316bd2cb6596854f162d37ee4e08553162d37561e08dfb07ba04d46ea8560a61f2e1c60b8a95261b0a747d94ab7956e153c559530b82224c92984c0c70675015602a805903812b7e56f854f159927ee5dc855313f54c1e2a9895ea60b14f466153038daa3df2463c247118d4bfe1958200a5ef18bc7cf52f3849208e401b441387e60e7a206c40d08254bbe1ee9192a5cf13542be52dd8aca15f27bdc58f1ef50ed61da83f502c60e7a813c9d503d207bc4b74a05a04e281296ccc3305b54b46226917e9e5308f42c88f289787154c5b04a0597862812967d21905ad4b1e2a7895e9787154c5e150278aa2409a961c547099a095a960c73102994afe1ec8199256f1924959cff924414aae958861e9bb314346ec8546a5470e3c1d24e038186380a94ac05703814a2656992878a9e2b8a941c04d0a1949fe02982dea4f7403c16e438f86920e3c0b5811106e1493e0a2924ea4df15b40ee854aa4d7394c0bc8cde95bb04cc0c84acb95962b72931c1e301b50eae1d592e0a49f04c401b51b3866a106a2d3d205130104e6356826d076e46cc09c85a6a3670d448d949078ac6151491c848d0922241a08ec19b0239) (q (ReplayFast.packedGroup 6 0x1ad440d878f11c6272c6508994921f1acc487854091c727743c1855d121e003c59386b5125617e435a88e3104124ae40d878f19422672487cb8d144215bc0078b270d6a20943cf881b0f1e24162a990248abb1acc2a0855d262523e66238b1a8abb1e0c007855d0b56241447c9311164e1ad440d87e71dfe24fc35a881b0fce496c2208eff0f1e143408f8345149e2d6c14e8f8d08e5241659386b51207206c40c87850f1e331247cc9dd164e1ad440d88f90b561ad440d87e7120a240c77f88fc920b1ad440c87d10f0a206c3f38905188e26a2482c5890ade27ac22d81531a461a3428e863f07da156c3eb855491f31f9c4f28a0f1dfe27ba471c8e30dde1fcc31a813f1bee2662471c6b510361e3c9a1455d801e2c9c35a881b0fce15745aa8b89121e2e0a2aecb270d6a23e440d87e70aba260c4a988e312f523e640d87e713ce285c5088c4713e11e0e48285f91366003c59386b510361f9c3598e330f0623e44958e55127224d4539893692732c9c902492b934e270c53989c091f32bbc4e2920512711e0e35989051c6626cc1e4800f164e1ad440c878513aa23e4495822123e21e0c56a8ab912533424494492b8d6a206c3c7892b085e218471b9297128524ae35a8553065e20843f9892b0b12274c12a8297250a0b5414c8fb31565274e2e6845b158d24ae55d855d125523e647c8e371353240c4fc8d0913a523e64d689a91a1223e24eac6b510321e1440d877d0fce2bbc57d842f148e275c47149b3920a1acc4b5d0d90a8124ee4ea9027178524163598aff0792295c121800f164e1ad441087f312d6241499a8a1d155a271c902893a920b1ad440c878510361df448289b313b248c49a349d993fe2764684890893672af44da855d1259241612186b5103220843f98a1d11da26cc46e842f13f6162c4824a1d8b1231c431a90e50532172c18582d504aa4bb24d9cabb125615744d9496b964e1ad45778b45085e047c4b58a470a1a11045b78b811312218450e4b8190421edc7af8b9496df258443089f095ff295c12183570bd3112c226850b0bd10d5e1ed925506ae05142864afb942225ec9188aee94af1acc00785fe948f285c09189828b47237422085a318f125ae4fe812312d5280e59e8b39167604fc59248dba4b63bfc58e89191631218e50188db10c62dd24a3cb81170a04fc5b549198c6a2bec17b490f988e2d8a471cc4712c11b6e36d8dd4914b1b4470b48a381e242fa0c4c4b3031117ae07785ea8f57039c3d543bd87aa0ef21c7c38f208122860198d1c90f30e5c7cb464780d2191a18dc0e3063521d60e788788c9b11e432645e98e2617a2430c69f24051bc618586f08dd303b4996401b8396006a0c4c1cb0311195607488608c130bcc32a45eb839631121f5c6291e0d0d5e38985ea827f1a8443a412d825a04fa10ac7e71d76160c92d8a4108821a7492f41258d7620643c28ebb114a295a024cca1121d003e2fa85f10d6638cc092821507d60d5c59f8097024a1acc719821507d60d5c35d88190b7e1a7c46e8049001e22844a1858b16d5003e2df800f10361e3c650458b808e1e1419f92f1269d003e48c800f14f1012646e869f0d6638cc1ab86bb056a01244a1800f16d5012646e82210d3e1acc35d88250f3e20643c2881b0f1e0f241c083e504aa2e4a007c04710321e1419f92f110361fdc09081530b160e140078609251a012411943578d76206c3be87e71032160c92d8db71dfe38dc220835719ee1ba434e8b1287d748d410a425f823e3ba210ac097157e1acc7198215012e1aec40c8785155624a46848ad4842b1aec40d87e7024a3bfc04b8ad2824b17c43598e33012e2bbc35d88250f3e20643c288210dde206c3be85bf22c608545c18bed11c62cec4bd8c150d3a0cfc46e81531f560494352838507d60fb4105825f20121d5c26e874d1ede08ca10ac097042a1acc719916315de1aec40c878510361f9c2df8ebb115a08bc11383570886228c98e88a5923a291c6848a7c91471aec40c87851afa2dbc4a38aff114a228c379838502421b9417888328887110c2c285a4a63b0f7c08f86bb10361e3c5a29243837648260c99002a2c72bbc35d881b0efa1f9c217835b16761a2c92b8b1a9407274c48181f514053f9e2718f6e9cab2aac77f8aa49c6f1aec40d877d0fce160c71b925a842b395410a85f11fce486c9ab49d7824627f468489d69cab047c91a8097023e44142f886bb10361f9c3598e551c65441691a8aee9cab39545734fe78d763ba640d87e70a6f14dc92d4e559dfe2b4a1dec3bb263a0ef21c7d06b1ca9025e1c780971bbf0f041ed823f25d125c62a989c4812f0e3c04b832b24120eec1ed814512e221646f88d929bb31aac34a93591fed0e9e16f82dd06420aca10ac98b14422d142ae8b8c812f0e3c04b823f0ffe39cc1c78423012e2f1c0a2823f0ffe08544b8830b074d25c68d8823f052e4a140429243018a3ea210ac38f0846025c5e3823f0ffe17c435985f51c663f9c2f383a70a16377c12b4097871e17c4211823f012e0f6c2988c950d76050c82082831036110419e87e70f1e06ec0c98c8b24b60f3c5a283e51719025e911838f047e0f6c2f884230bea09fc92a897106ea1acc7199105074e376410a81f3265600dc04b80c501b213fc34b85db087e377e24293411e1a4c4c35b88190f0a) (ReplayFast.packedGroup 6 0x54612185f9143a2c3a092c0490aba003c59386b510421fcc09281e5045205440e18af9027e17e458041c3801e1574024812503ca08a40a885f900920794114800f164e1ad441087f30d661bbc2ae8125079205440e1820b027e2d22105ca41223e17e459441c3964e090c2fc8a1d1691054635983c9164e1ad412a82250b122c9c35a88210fe608b422d85cd00ce1edc40d877d1032348c31f8641041609743ac8215112224d412f84411d9e3d8c23f80eb202a070c0a8816f1c9d097e4e786b4845b2c9475d8a40844b162441087f310361f9c553888511062aac513845b1a4636dc2218225045a1734320825d0eae1b742848347102509563598b270d6a208437787f310361f9c12a80cf0a8109663f38e5484ab2c9c46d8a02845301245a241e58092003c5a141558c5e090c163850d1b7e16440a091f8824b15740078b270d6a20843f987b710361fdc3f386b3028624b42868441024a478c0aa925b164a280c7b1896b148a2c5c24c90f282ab206c3f388f91675049659c925b168101262ae800f164e1ad440d87f702aa012409281e515622d545268b531c6e2d442fc864516ad0796007815500922c9c35a81e510321e1440d878f261a298448941e5964e1ad440c878510361e3c5308952824b24b42d5404982aa15740078b270d6a20640248b8d024a17240f282550bf2162435a88210fe6116c2e6825900ce318431f813f10321f443c287b7121e25244538a5918a2054c34688dd0452238c28485070a3a1b8422088371ec613945b24255971a116c35983c9157e162459386b50d6638dc47189431d9e054c72785410b0e05ba0f2c81b0fee1e3c528891b16d617e43228b70824b1ad440d87e7028624b4286844124b62e1a024c0490bf2049428d8155001e2c9c35a88190f0a20843f981e5027e3af20f2cb270d6a2084377881b0f1e079431a8cfb1bee29aa0f2cca114fd012635987830792049428d858902aa15740d0800f164e1ad4412879f10321e1441087f30f6e206c3be858b08b6348c2e6863f0c82019c12a8259009224a461a8fb511c60884220847f0a8201cc2b782970616101c20583ed02f637d2024c6b510321f4440d87f70f1e1f9c92d9177088638dc12f8049088e11cc0a981e503e2332a2c5c81b0f1e162c48dce37145d1e0e09281550aba003c59386b510361f9c0a1892d0a1a110492d930e8b17328453c451b824a05542ae800f164e1ad428d858b0bf223b435a88210dde2064493892b0f06261448d8f6f09c6257a495c8210dde2ba45198f6f09c62b32493c8210dde29ec5fa8f6f09c62ee22c5c6b510321e1440d878f0b16249c71b8d090091249e47689790f062b9228dc8190f0a206c3f38143125a1434220925b125504960aa855d001e2c9c35a88190f0a206c3c786b3126e0f24577842f024a047c493851b0bf220643c2897b1a122fb228dc8210dde17fc782846f127e116c2a0851b02a624744b08fe71311146e727851b128b05bc6ca86c722e524fe53e8bf91fce2eea49bc14307ba490a496c247071d05562ae800f164e1ad441087f30d660f7c0aa893716aa2d4c49f83c9125a16ac5ab8243143924fe11f838f0b5524de0aa855d001e2c9c35a83df104a1e7c40d878f0b56090c87141558aba0f7c49681548b9323b449f8aba82ab1acc0078b270d6a15740aa8b8d126e0f2440c87d110421fcc4a285c9027e116c4a481530a3a155c2a2906921a23e3c0b58e4e8b9317245b84945801e2c9c35a88210fe615740aa8b8d0d6624dc487881911da24fe4a2878316d924de41087f310361f9c0a1823f12d614341c7844124b6251a0aac55d07be0554496c62d0d66240e8c985408b172b5c71b8bea82ab1acc0078b270d6a206c3f388210fe61bbc40c87850fa215740aa892d07921df42c58937120630d41108a1d131d24de2c586b3001e2c9c35a881b0fce20843f986ef10321e143e8855d02aa24b41e48b270d6a20643c28d0917fa17262c486b510421bbc3f9863505ee28742e48cfb0442090c23a91ef176d162e0078987126e003c47686b3164e1ad440d87e710421fcc37788190f0a1f442ae8155125a0f242c58ae9127e2b322c5c81b0efa206461a858b1f6924fe59386b510361f9c77f83df10321e1441086ef09c619ac185892b1273090c3178720926f003c5fb492d828608fc4b5850d071e110492d892b125a04fc22d897d07ca1a32496cbef176e18d491f492b92f234245f541558aba0f7c0078b270d6a206c3be86b302aa18b4197896b07922bbc61a82210e430b5c16f8f6b25d905562ae83df0342003c59386b510321e1441086ef0f6e206c3c7877d0fce1acc49583c915de30d47da811f008e249c496845b0a36054c0aa812712c2262439084e30dfa19ac62b84808a3720643e8881b0efa146c67b8ecf1c9e065e0b6819702dd24b615a8bf9177648fc623863d20e23db2495c8190f0a20843db800f028608fc286838f0882249c0138bcd17da3d7c60a492797e634244c1490f956a2aec09f8abc920724b409f892691c7206c3be881919ee31423c1c8dd0b1610ba2aec00f0aba1e0c4718b270d6a20843f991fd0aa62c145898b19027e17e499148e393921e0e3598541121e15743c1800f164e1ad447189031e72003c59385f90d6a20843f9855326522d8409f8b5a91c7243c3c1800f164e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5496e8901891a036a47ec8e911f3369c6cf463f8c7e076a471c1db07aa1b5413d8424913f227c658472198da1c8447148e983b60f5447448ed8aba38ca474c6d51f6d238e4748c6e83b70ef40ed85408b933fdc2e448db89c213a44b148d59be21882469c62910e522f60ac909521fd229e8fd86228ba7242448585d311f9227e77784791de52246004861c910b3e3c2eb871a9107187430f8095218520de1ea83bf259514262848eac8ea33b346b082bb1dc51cd639a87509017202c27f4813a3d223ea33ac5db0ce91e0e318820c8ecb32ac656847519511d4665d8cb508ea32da39ac73508f611e477d47359dfa3c02393cccf08ea33421bfc37f17651c8623d84771cd51c4e413841c8d1b47cc042814506ed195636a87648c9b26345fd8a9f168e054c695463f8daa0f542bb8425083e0a1c7d28fbd0a8d1576689855d193e337a31cc20511723212138c3bd0a81076e29d8727077a0efc13883d503b6146c2a345e989c613a458a45e18d2a10fa2e6c6950b2e16642e4d24f06e1168e2708bde8b1713ec7a745618c6a286a2aed2b908ea336228ec0d92041146e0f1914301b21002284c47b1d4d141e2dc93211f4909c63548349258a1b3c1df83d504e20fd413a92a281a317a406844e5a2fe441a231cbab183a2a6c7f38bd8888f11348c043ed84be10d42a5438fa3a207cc82d429f8d3a328a11ec29f1919003e11e800e86af0884456400f801e054665f8b36801f003c29e815117ba0b462a78c0a84fb23b4804424d8126023c16e420ba2a24cf2103c62d0126023c82782da82a3003c29a800f0a7a003c10381510ac232520a8c151040e003c09e820b049a377c98687351509082e34f8151040e30ec1ab800f1a7e081e11e82070416054400789ab0d3e1adc40d878f026e3c14904825e840f0544105800f02e61a7c35b881b104a1e7c3c782070aa22412103c5a111ba1a7c35b881b0efa3ed4023833f10321e143c7930d07ca400c7d983830216081c1198751024d082e007853d001e09f45658151001e082c13e88dd0d3e1adc40d877d1f6a011c08f833f10421bbc3db878f02e614342d5844105a2300c5e088d5247e138c29c847d09063f4c7dc900285a31a7c35b881b0efa3ed408f850d0882237402388210dde1edc2a78bcf117a13a429c847d0cca120c7e981e7118109f634f86b710361df464085a3135604dc126420b801e14f413e869f0d6e206c5e289d11356160c105427d82a2003c29e827d05a20d5e986899a85a31a7c3598c8108824c1213ec27d04420b4213ec69f04f90b4631683df0d3e1adc412879f10361e3c618427d91ba47c4573424d8d3e32f20a8c151047b14f400741c38e2609341ab84631e0a11347fb4151939a003c29e800f02a21a7c35a813703862d3c5ae889f1e0a2084377881b0f1e2284286825f089a064c01b834507a60a6414e8a5307be18bc2fc823b05ae2dec1858c54838704dc0b98f05174a488c45081c3047a0e3a0e1cf050a1a110412f81930d3e1ad440d878f0efa208455b854f186a070c63e8a4e84bf41ec2a341c38dde1edc15a85f916ca13a424186650cd618e432a41518d3e1ad440d87e702a22d3c5ba8eff16b905468ba869f190205440e1425984fa1ffa096d04120d6112c0964215828204bc8bf420b8efa0cfc71441258be224e2007c00f024a082c10a85311661082e1f68125137e003c298812504b24104220892d0d76206c3f3820a84b30fb412c825f024a178435d88250f3e20843778b49166e0b444988d7b12210b460fa926905a2479a12cc00f0a6217e412c425f84be0fb6298800e84bf003c807812504be1aec41086ef0d660f2412c82430c5e17c4390830b263e43943358b0b165e138458c4259824a2cb435d881b0efa1f9c92d84410a1a047c2d5903b04b1097e2fa86b30bf21aec40d87e7201e097c1108db7167d04960078531024a111c1f688d3118111ce510923113150fb6223869f0d6a206c3c7893708e6111c092869f0d6a20943cf881b0f1e1df40078aef07da30d224cc4290c9911ce223869f0d6a206c3c78473028649048014473801e403c22381250d3e1ad440d877d15de3ed408f869f0d6a206c3c79242888f0494007853116f2153c5b143ed8a62439c5448fbb123904960928e73001d0496092800f07da14c434f86b510361e3c650933a868f153c5f04125801e14c41a381250be21a7c5b4854f16f637cc67d8b4e87db1acc00781250c5e0d1c7bf85310dad0d1e2fc812484bf0f241164125801e14c40928c951ee6206c3f3825f2082110492d933e84bf097c00785311915097e34f86b510421bbc3f9881b0fce003c04b925b08824104298825f0b56282448c8a0484bf1a7c35a881b0fce496c22090410fee48ec14c916f090a095612b850c824b003c12a825f024a2574298854f12d90496007825504be14c40928c0684bf1a7c35a881b0efa1f9c92d85a30a6216ac77f8925024a2b2212ac69f0d6a16ac12a8ab31c6e2d7a12ac81b0fce3bfc5c3422d865e18b439042298142036a0b7c16f238e4bac0618da2844b3a8c82042158a9e2c6a105d25b1659079631a9253093219920e1ce37156d05462209040824b0f9493440499202153c47e400f8aba003c59386b510421bbc3f986b30092049457a8b0b161a16ac49683c902a228f488f85f9161d) (ReplayFast.packedGroup 6 0x10de068921f203217344a88943004600cc01a80d10286410421b893524fa45140e049518bea250e4a1894f81a2252649685fe928f39749098e5a9287005c36b89430c6603442a084fb125a050c82087ff0a1e38cc22091cf0d9618c430082210b7e0fe414689470bba236c79b8f58928f486c78a91ef0d0a3b8434f92491641250e0688095203224c621a90408d7b365c16b40d181a214f435e49119eca244243dc1590c4e425418146bd81a21af429f89ec8fa723b46cf848d0cad1af6068813d25d2091c11085351e1a4332346c7d302d919b60f581e916f90dbe4f6894d25ea479449e41ef92ea07bc4a543678c52141a105c15317f5034635e868d250a031407c80d1236208fc349804e81a31af4068828d06dd034635e868d0186082c068853125fa14ec07d801707fe4a1406280f90d26027c69e89310da2464c8d4800f1e2a0fb428683671c0a3ccc336909b1e263cd443d8d2692631af484086bd0d1a031400b83ff0d26027c05f80811fee0d341a580c30416034429d8367126222f42f8800f239a1c8a498c5470af21b2c48286308d7b488c35e4929816a003c391cf1511a23cd235ec6bd01a2005c29d8bc70a624bac1fc8723001e3c5446689908e472f1c49491b08d7b1c8c1bb83710a1a08dc122834d0d791c8e068853b0a6224c400b80d10bc6003c1fc92eb1e2a2334391493181a2142c0a2853b002e250c123815906de3fdc12b8439126215dc722820b0a8d250e06885310a1604c429d8e3312860d9c73689470f06157421d86970bb61ac24a3c131128623b4736494381a214ec719850b028a0dbc7fb892904ae10e43188503841a1572137c4771d510346911826f178e46c41a5924f047e1a4c4a18947002e0d34068850b129214cc0b68503129e157421c8256929f251c27d49498a8238cc2ff8469123524c6007855d1769204e2fe89ec84df09bc49885fd002e141e00789ec84df09bc11b82450b9200cc283850d0d7b42546cf450784de091c49885070d4e17fc35e8e0c8d4f1a9c8a6450784de0d9c11b8245077a1722137c36f12620ddc0a28017001e09bc34685070bf627b2283c0c322a2473428380c30bfe14cc1ea4507929e0a046ec426f86de24c41a5925526a2005c1fc800f04de17c42fd84fb016a15044688fb10a0e19cc4888f328a0f0fe4233902911b63d6a137c377002e2524137850387f219cc466881284df0ddc1b7850b0696254414b85070bfe09bc29980c501b2140c238855c8a0f141c48d4951802e142c27d855d12a217fc299847101b24c224a8c50b0aba11a44a7c5f70a8125267d892ea928f08fc2fa822c92871a3494280f9018a013a49fc46d2502469c06c92aa8a13142464849398a16246249bc6251ae2186a49ad0951ae20bea498c931046e09142e488ed806623b219dc0d501860cea498c36f06ee24a61a58905249d249e2fe8540923713ec2ae49058926095a480cbe30aa6289247cc2ab112123b62498d9e91ab132c31147239216154c4b2443d8b36220c7c9865c87f7166c31143d59b9a151a1dec697087a095a1ddc4910ad1076e42e890120cd005e1dd8016809f0b5416f86292489005e00b804f051a4b12027cebf009e005c1ea922307f6091c39186930d2a0d2c035818b009a021422583351be216f2027c1db077a005c142804f010a22c67d3841a8c7f3d942d18c1083b7076c29992231f4a005c1ea8377009a076c14082930bfe376420d83090802030c0c58084825b02540478d731161005e09680170776173611f87fe825b005c1dd812d07aa0eec2e6863f0da6109231fc01707aa0eec718834b0b9a005c1dd81db07aa4104482856907aa0eec91180172082246c0ed8533069624143ff86950d2635942ff863f0ca6235231fc3bb082e106a2e6d2230b9917766d68e4a8b9b005c1dd81db07aa41049a9844f086a0c9c19a9066802f005c29881da8a0f177414b401783b614cc28383d5118e3afc2ff92c5002e076c94c809504ad15ae587863f1609141e283853303b5141e49382870b9a141c8d388f88a0f0eec49385cd1d7e076c19a832724460f5414385ff06ee3e9428381450d261a547fb843f091a3ec406d856b0a5d173691183bb03b60f5447684690b9a32641a6834b26a123b6493828707aa0eec75f84fb06ee142c2f888ec924f0eec0ed892707aa0ddc11b83d506e20d3434a869306ee14348cf9316924f3afc1dd892706960d9c14b89291257208c20d49299d7e249c1dd814524463fdc0ed84fb0be211a4719850b0ab9249e09881452446076c1fd8e850bfd249635581f30bd9246e9a98070923315744ef49138a3e343241bc73306fa350a2e8c5d10a49107620e851b906e11dc23d8f54883b3d4c67284791ea104a688a8128877f11ec23c8f228763165464c427183c645ca0edc2710a76076c13886cf077e0f541d890410ffe04b462e89050a8a0a1c28d841c84e3076c1ea83bb04e208041c6814325c241640dd491197622e5c2738ba083b70eec0ed490f92aa253c2738950906f339c23a8ce883b70ef41ea81db0d1a0cd432a88370a8123568fa88d4920b4d4c04a84350b9117662ec829691fb47bc4c048db91b625cc271895a91d3124c21f48a79f1e229a471cf8f23f61c6a31fc4e7160d076e0ed88e924460f541bb81451f4a0d2c2e4865511c60a5c193863f11fa)) (q (ReplayFast.packedGroup 6 0x165411685311c660fe441e8c5d06c61b241b083db0b9e494430e8299055603540cf8d43079a1a2c98d925713ed0d8e05283c1107a05b400b800f0b2a0a2c13f82910b7e0dd434982590bda194c1b183678c520b7c68a8d9e86c71aec40c8785262a20943cf800f0c020fe4928809f080e0c946318313268109662ca85d71f1e45a48c1862301b20962134c0a504fe0a2c116801707860f041b183690a62142c97583f91c6609a40078f151f2a0d941b342698b2a173c34b85db0b2a3fb471983f90a624bac2858269120a095c927821f0c22083439a872106fa4c4a134c50b04d210721b3ce5918d611dc72d436597fe26440a98b4a84b318a404f422d814a0f0c11685fe83df07bc485422d814a0a5405283c10786005c116836107ba15041d8850684ab092c7f1422d89f6029413f828b05220f0c00b86d707824954116825902860a0c34986951f7e15047198f7f0c52003c78a8913001e143c8e785bf0bda14bc28d8cd50376150c170863f04aa33a476d8ef91e423d6472f8f5501da071c01e82050206191a12cc22d014a0f0c00b86d706ce1b2a116c0a5051613ec13f801707860f0464a85411c6604d492a8143208241ac141833d0d261a547df822d0dae1b2c3188259252a33b2192ce2f0e2e1fec71f42598c02143c8e785bf0bda146c307894704aa05d41c9425599263adc74588311d6508b635d881b0f1e49840dd41359286153c5b483e5164102a68d3893f006a24da052c22d014a04f42fc80a90a6a0f6c1ee8017026a36ec62e883d0a7a14fc28385f50d620c9434a893500a206448aa936102e104d609e850c814b095422080a50cae08b400b80a907f20f6c1ee86c90bfa17e46dd8c5d107a48dc12c85310d620c9409a80510fa6113a192d1b706e504d6298816d24a21a542b781351a8645446e78d9b01aa222469982ab22bd09660528255045a17e400b86570bfa110491b83f904b208b42fe80a904aa17e400b8657088248dc1ee836e84b3174c7f442558a1a0296285813107f614c40b68657015214ec35880170d920f74116836d0bf238cc0a283f907b61b1c1b2800f1e2a0c942988255083a47ac05288cd04b10d9632b83fb0a6202a429d814502620d94358922322790c9684e8293064a021232bc5f504590966490897f12ca111412c43718b3a0dc230ac00f1546003c6118b9119422d2a12ad1c50eee15f2116c255048e08b41fd853b0bfd09561fd853b045a005c1fc82550c2a24a2326c44d12b1185611683fb066217fc6f2844d08963fdc156c6970a621ac212ac22d002e02a4364850d028a04c412a82ad0bfe45fc2de4255845a17342ff422d81520f74116825506da091c2ecc5d91fc614322ecc24b0a190ab600788f484ab02a411683dd04aa0ab41ee850b06e60d346cf42ad8be22a4212ac0a907ba09541fd80a9002e17dc116800f1e2a0f6c1fc83dd0a7a1764286853125fa1d540078f1507f2051484e8085239a0ab407c8fff0c9917664c888cd0ba742643ad854684d339148d68d8a845b17c405486c907b608b42868269046e174c41e919e8ba7165480891f50c4109a6054822d0d9214341fd8531002e17dc719853d0b2a0fe41ed83dd06e61a4c1a5834d060605b492890951f1e01448b685d906160cec8a887f12052350c2e9422d81521b241ed83fb06ca0db400b853d028a18541fc8269045a3174796422d87f602a429e80170bee08b41ee84eba002154c32b426987f602a4364853d06da05141ed83650c2a09a42ca821f002e17dc1168e3307ba4c6c97584450cae0a641fc92190bb613ac7fa84750ce629d45b38dfd17bd19ce7d983ae89d726ec58f893309d62bda32bcf1520de3dd440c878526264cdc1d746158b2a173c30e8681055643140628edc8bbb113c41e90950b36185228dcdeb1bda11e4627422d86ca0ec4116443da00219cc8378e11244d0fee05483dd19290dc6861843d0126220a125cdb91506195a116c00f06ca32640a2813111ea07ca068c50b02b102a611680d10152178c1b88247047e1b6c125868d002e14ec1fc800f1e2a050c8de85dd132109be648826f1d4d0dde1fc8722815308b429d80a9129d0dc63ff80d084b33c3c76c82bb1af102a606880a91c6104d666b8ea51c96371c6b640a98496034409a80a920d6406209ac13523a63dda054c0d112a2092c2fb85f1002e034412c8bc706ee0a341bb8221069a05b40118e3307f207043f880a92052146c4c88f0d11f909660a180d0849714c4116c0d112a603441fd822d002e092c498800f0ea617e42fe814306e206ec19e81931836096444e87e4926300d42498936845b17d411f8d3f04591d4e00b85fd1e2a003c312859b1262186a1fdc0d112a20fec12580d10ea625242fd81430d822f1c70647538bee165c3a982750ffd0fee0118033005e00d4125859b12aa186c1fd86290556035406c913f0ada14cc125859b12aa186c31483fb0d02034438d85ff0ea7008c019802f0bda249434987530a81255649880d0849703441258953a43e4062125c0d10496254621990408b9b091c0ac424b849617f42e6494396fe0f9459b4615909e036447c45cd81a2173412585f70c1a034430a91451c31185682080d08c1b0314063865c887b02d486186150c1a032c21e4437a1560702125c0d1086e3ddc14681350a6a092a49bc59b126d) (q (ReplayFast.packedGroup 6 0x1e7c41086ef10361e3c00783af2416297420483cd079e0a640d392a5132e18cc1fd43afa6260ebc211c31307ca11721fdd23f14be37dc7a443bf801e189c359807107c24304007858f0d660ab21d6c2a707d50df6328837c874329dc5b48bd9223e2f721a2c6d50d9501de0ea8076828b02840de4139a34e4a0430f40a58b2a460a04bcf91228101c609c8533014a04e4355801700e20eb41a4826d0742025c6f480a506920eb41368c4302ca05147424097814a04e40388349075a108c04b91bf231e4a641d8886b10fe36844784139814a005c1a283bf00e20d24356826d074237a409c834918861ab41d081df214a0f521dfc53d00e202943568349068a09b41d08c4303be17c484283bda2623f921bac057074d0da666983bf0e4d04c68a48bb4814b0d14098907301490d3605f8084846f2f442a78c04827b1a441b483c282630d14052834d0d520d2409883bd014a1aa41a4918f04ea0e9434b915525bd04c61a28237014a488c09e88ed026239b41fd434d812e2402122c26704d623e211bc345014a108c1a68fc5231e1b2411b82450a1a0dd42ee4507906e1c5a275c8e9006d101e2cd92ba877b0ef4961436f8a1616f21b6d29b2551025e04b842300e10d9e6c28db3191e05dc709424791b6243a04bc097048e01c41d68367118e1b241b685bd231e0d2489d859125850db604b824700e20eb4285918e86cf025c038834d848e0eb48c7813d048e0eb46cc83fa85ff00f417f4097812e17d40388345069a14c49708c94869b0db4038834525c20d34122836f090a095c1b3434d868a01c41b692e1231e0dbc242834c86df10c435a881b0fee1f9c98d836f0b06182c9148eff053a29da1b7cb9517ba154c6238a1686db0dbc11b824500e20d142758507080e025c31286b306ea14341b689028a0f0d2400b86af24ba0e941d0859b02ca37a473644eb84ea0dba203c36f048a08dc04b813d0a1a0dd6227883d212a24da1b7c071068a463c1a4836f028a04c492e922321850dbe1ba8071068a463c00b813106de0fee8c78131028a430c1a4913b002e23b49278267043e0aa41e18f25073e07847d743db84d60f0a1bac34506ea01c21e1c8bb2316151a1e0c03709261f521bec8830126430c81c803686eb04f48c74373a07e036a1b7c0c91bd237940b583a286d30c24180861c812f01c41a483630d5a025c2ca869686cf1434227883d0fa50d8e35985fe86c31354427434d8286095a1a2c3ad00e108961a283e50de507a69a28908826b245c2a888f680e301c42fc801703d201c409a80a507863c540078625243617d4112922683d304d403890d9069a01c409a86d1002e02941e083c31322306c5a581e922fa40bc30a8c230f221e4c3c487f51a0a45bc5ff848522950d3603881350da214a40388135002e003c31292ef069a02941e085f506c224f45a189c90f363f321b0c36106c614b44d28a1b1f9a316c40d933310490d8e2968a1486c324344c38fcd10361bb48f2434d802e02941e18b91026a01c400b800f0c4a4bbc1d74225804e11048c983690a1904d600b8135014a0f0c112834b9ac63042112c0a507860d2c6e586b910361f9c64a83c11c66322c112834d1796311c604434d8a9e49a44b342258d72206c3f38017044a153c6238b76844b005c1128b60869717d4038423f8cda08fc0fa8a0a84ff49f4452423f929619b44ed41c38a2e380423d912280e301c44968017014a0f0c0e1800f120107a605283c31201070e05283c3038607a461241f18b1e087c45e41e98386005c1fc80a500e2091c14a85f10c020f046e586b7103620943c7879f131e2e3c5a483e523ca3db41a2840703e21bcc3b18179194d070e00b83f900e217c42e6858f0c4e0964052829504fe0a4422083c30782070c78a8bb5183e26445c88b4b068a1a8c0f48aa3047e0a641e687910f1e1e243da8799070610240bc848309c62f8a0f4c3131bfa101c7738ccd1e3e1e7407584790dde18246fb41c380e224b41a58017014a01c42f88dcb0d6e20943cf85cd0782142c0e181e88697005c05283c300e217c42e6892d1b32163c32682ad13990c960d890bc83d307a4905902923c240020f4c40708120c4c49181e9134909a62c380da80e302941e180710bfd09668d390d30c3508fe3148d92845b17944534071814a0a54192825904d208fc1ee836106ea1a4c11680a5002e0f0c00786951c6648bc13f81c1014601c42f68633183630946118be30b064922116c22d04d2096411f83dd06c20dd43148e93069a0d2c052922f05220b7c0518579227d0d860a1826884b30c94116826907ba02941e083c3002e0a2c13f8143245e0dd434986950a6209640e08057228a01c48e685ec84b30f740dd8193069a0d2c349833d1c6648bc22082590c66070402b913f0aae0d8478a8aa3184a2e445f184e31bf90d8678686bb103620643f387d106c240a490d906f0b4a1a2428c8153164233ec5a443618d76206c3c783ce864b4104134c2690bb2005c052828b04d20f0c1b1822d0a6209fc14885bf07821804286883d18ba05b41b785cf0baa194c1b083671e2a0fe4928809f06ca0c921b7c5951e2a14c41fc82590d260dd436483db0c3a494415580d5033e350c51242598b2a09642f64363845a14c400b80a507860f0427582690a1a029400b83c30d76206c3c787e7001e) (ReplayFast.packedGroup 6 0xecc163836b257e09141a383d5066a10540cd91450f823c921b5c58f089636642268fd924ba23941538037025e066c8598540868f1acc00c86271b3205642c7814f089a112c7ec858d0bf20b1c1d9925d048a0a5c85587c10a810b1e1d9869724ba0d1c195827b058e0ed42a0434787660d1c469900d052e0e6c20d43478766091414b82c7018637bc01442c787aa45540cf839f00620fcc47c42ad958a2bb456d8ad31ed22b8a0a8ca1b144627a450089f709c6116c64e414f8032189c2f885f91b321b543658f9f2606163c122814f2192103c19a88cf22aa151c2a4856501b5053e2c78159089a366400c844b1fb21a5c34c86b510421edc31385f10bf209141d9925d22a61104038829725b6106c1f988f90062367c0cf849101b6020c0a386771436288c4f48a011ebe27da00cc071029e054400c800f07b217e415692f70c5e0b1c98f922307f60fb435d819310361e3c8bd829905ae0c2c29c85e90ad50ab6038814f02a2006415682c7001e0f6435d881b0efa1e3c81d811f0376064c1a3854f163631f451f4347966231f452142ad829e054400c8071001e2abc1a084ed0a62047c7868fc882a3053c1568150868b48d481b917b21ea011c08281cf06f50b1e552854f15510ab600c86b302b21134225858f1b320b1c1ef83ad006e17c494982ac858f053c0ac85f90032189c9818b49088217c435d88210dde1edc29882c708c62c845888f5f16550b1e57b8afd15ea3d7c57c414f829e00641a288a1001e0f7c94e904d079a0b1c1f681930d3e1adc40d878f11ca0a647384345829e00643598345068e17e431786d71efd0d1e0a780190c5e056422586b307be163c4388d99077617c447286b1054e1a5c9498036829f00640a783450d3e01c41a3850d023e0dac9444347801e18ac1f6819307061a7c35b881b0f1e0d1c2a78a7718fa2f721a3c69f0d6e206c3be8c350f1e10f41a3438395de1a7c35b881b0f1e0e0c2a78c7b14590e0e63d8a30856f153c516414f8d3e0d140a786b7104a1e7c40d878f0efa17e40ac84410846171c61a833f0be212ac15b83830a0e153c8738b688a0f1a7c35b88250f3e206c3c790e716fd0e0e34f86b7104a1e7c40c878510421bbc3db920b14ba0e0c2048463151e29dc5348f6920ad12ae34f86b710361df4412879f0f1e12aa0a7c0710032053c1a283d90d3e1adc94485c7023e06ec0c98347056f1a7c35b881b0f1e1df461a843d0a9e29dc5cc917b09d20ada21eca8f04fa141a1a3c347181d0fae5788abf14722b4c7f38ac4868b10f400c83df0c5e0d1400783eb0a220a940ac929d209a0eb434f86b510361df403886b31f6a047c2f883df249a134c0e0888b0336028c3588747006d1446317869f0d6a20943cf881b0f1e01c46188abe8a0f45ec15bc2b70a7110f600c843d001e1a7c35a88210fe6206c3be85110a0e14c40388aef15b62b1409f85178be22bb2288c019001e1df42fc807115e2141e65784eda57e14348c89145018a4c9a21ec69f0d6a206c3be862700324c0c0ac843d1f6a30d402384410c0220943cf88210dde1edc3c785f90b4214c425585f109ba118c7d990e71a1e41c226ecb8b16d22d647af8b72895730d45c790e7154110f600c8627260617e4211c07115e201c451c8423157d0fee1638215842a14321e6c62f0b2645fc0518dd28777217443e83df0776222c8ce82a505ad053e313814e860f03e416f429f958a138c569412588224b0a00cc12500324bdc64a40198bf232540388019053e2b3c58e89f310c214f44b1429fa03600662f88071003214c476288210dde0a7c18384410a1a047c1e6837f094619921e6cdcb00e233ec1e685530ac10f36577842f12e10a7e2988ec510361df41e6829f24510f361e689f0853f3b1441086ef10361fdc5ec86351b220a7c3338ac714d62c4c15b88dc879b2bbc58d92310a7a2582183cec510421bbc3db881b0fee372c2a982a1172a07944f242a199f6138c2b0847d142e116c4fe40198032325213ecba309c62f2a00cc5310bf217c400c86b30d62189c2c7869703fe035404f889083ff45441ea40198d6604940ac85f90be21ac4313858f0606124424286970daa1b2c226825922a607fc9528f6b24324a9c04f853d10f6431406282e1128a00a47a2811b09fe31247028b270d6a208437787b710361f140929341054209f491489f70882100c271866b08fa12ac25f80190e2a3a3213ed2d51a721d043998d6b040a171425f827c8543199491484e313ee2efc7088bd883ff17c459386b3024a05642fc86b10c4e163c18184910d2e1b54365825922a618cc42a8d8f0c1a19747c380d505c20c1c89c9151128a00a4624850b1c0a34f435a88210dde0494201922926264d0433284ed19f613746818fd70a0e27da0d3c71d22390676173840503fd04960d382a1201e1acc038800f02b2189c2c78d9910e2112c35e83bb054e14d401b83c9033a0492150c00f02b2163c0d386b300e2189c6cc85f90be2096435886bb0d2e206c19e878f079a00c47a2811b1fb6151c15083d51c0603548b28891087a1442150c547216e0fe429e8549079215e42b286cb065a0a5c80680290cee10f43068fff05410f361a98d9f054e382c248860d1f0e281a1dfcf2f1e6611e466b43af85d641c2092c32d0249069e2f885f9077e0cf49a086bb104a)))) (q (q (ReplayFast.packedGroup 6 0x1aec40d87e70b4a1a1450d86ad04da17d405293410c6633ec91443e58aa611042228c950a62143408f92a113c10f360b18ebb0799053e0a7800f07ca01c44d589bf139a1a7c3008ebb0d6e206c40c878f0f0a0e045398c2687cb11cc038814f07c912160388ad288e711cc34f931288e7154c0a786b710321e1498985310a7a27745008d0912190f965698b2116d227dc34f833f07ca479437a81a31f9110f675d8a8e829f053c64a42698d5a09b43198fd108f9053e29e814f03ff04f498d41cf876609b467c8f3d2649053e0e7814f027a1acc13481ff1d7629dc1e6c553134907fe09e814f258a14c40e783b30d6610f4356826d244607fc476859504b211ac23985ed052e0cd41e6865088e71ab491181ff11da3304198905b00d6118e028850c887b10f46eb426987661b541eb832b11de19541348d87052d09a6195900d010a234c16a80212115073e29e814f258a17d409e85310862073c4d885a71429073e0a792c50a6217d40e7843104d24612223c6b50bea10f6134881a839f0ecc199414f8a7a04f498d814f039e39942988f0d0d6e206c3be93131f6a047c2868441190211ca0e7cebb149626944308922829f04f4038814f1cca2bbc4298c810b561114569414f80e2053c0e78ad288470cd419380db079b13fc1e641cf90a61adc0e7881a87f70214014928283b700bc0ed42af8a6a0aba151c62705450f3636a92dc876f04bc3e143ad80e2435a0ebc2f503ad0e860778f88855f14fc98242718d8a09c2156d23d227d0a8e06c8f2a84d31f9c15187df04d10a8e5698aed188e2b12134ca9b14d2311c53b4255a45a241c13441ff824a09541a341f1a06a30fa0f2d23325a5073e3ef81638aa626e20a7c9930aa628b209fcdaf24e904f62f88018825b15740964075a12a151200cc075027e053c35985f90dae442c038813d027e058c03a86b3003215044509223088e45fc35d881b0fee1df492e81fb067a0d3c286811f12261f0c1ad848521f9058e359814f027e01d42fc86d72216488c03a813f027a006409b8f051142111c12f80371fb206641e680d9055e12aa09ec6b300ea00640a8854100321acc09f85f9076e01d40a7815108621adc41087b710361e3c0ac844d1b32112c7ec86d72216163c3138245088201c434b813d073e057c0b181f107aa0a640c9917b055901d60a785f90032073c09f853d03ca18bc1ef83a107f614c421886b710421edc40d878f1d9e11342258fd9088201c4450858707da05ac01b819304ce360414c82a3230e07fc148829505be06c421e8431183a01d45c743a1805a023c1d341e5839e17e40a780710a620eb421886b710421bbc40d87f70a1a047c23183a1220a0794211446397fa4a8457843ad8a6210c42fc81cf00e2112c2268441003204fc35b88210f6e206c3c788a12446097c8bf80371fb2064c133821f05320eb421ed17b09b90eb65508c2118fa2bc204ec0e501390b3e0999294839f05646cc813f089a112c0e7910b075a00dc2bc90d084b3158c2488544839f04fc2c785f902b2189c0e78031025e23e40cd80c5228a06e20e7c15900e200640a7813f0a7a163c2fc81510c4e09146cc844b089a3f640f88299006e0aa4285820308621adc41086ef0f6e206c3c7877d04b211040d085a10786161c0b58f2505220a5421e846300ea1374850917b20760d1487a8105039e011c1b3819506260b3c39d40758d6e206c3c7898f17fa2ecc57883672542116c87a840500ea141e0bb8e1a82a336640ac8f7b03f504fe64a85f90d7620843f985070a6205445f08bdd177e2f6409f8b9882a314c421885070bf21aec40d87f710421bbc677855302a2286c63a8a228a0f325400c858f1b320564225844d1fb2497421885f90d6e20843db844100e2054429e846909ba154c902896689bb2b4c5628aed1ebe2b6a234caf1240a263a21ec4dd171d108e2318b8a87a303643c543bb95de0dae3228a3883ff21647d482b300623c920fdc44d089613920f6c1ff0d2d053e0fd832b0d6607b41dd81fb029e006419a83271142111c7fc87c10a82111c911836a879b14d409b8f0508450eee0f681fb003248b41d98335064e0e341fa890701b50dee1ec92b683db32540a783bb00e20d1c0fd81ed081e0f320f6c14f00320dec36a81fb03da0fb48aa83d0884715b484443d184f60e7a0f6c41f0d9216f413d81ec868f049428641fb8be207ea150c03708d214ba0fdc14f00320a841ec81fb0c5e0b5c16f829910b20ecc14b92850a6a04dc96481bb07c6064c21883d10d6907ee15086b300320d1c0fd86c52446108c2de85910a1a330c0a0812f09c9108e211843c8957099c6c0443d889a112c7ec85af24ba1502211c3d9026e070485582c683f70dec0fd82a086d7076c27242a1829e0064150862f07ae0b7c80682d710b20daa150cc9500e2053c00c83bb0a620dec092850d24a2110491185f9016a10c435a88210f6e108c2a28d9f0aca158c2bb803108360a8415883f311fe036c1bf80ff00e60a0424180750ea2171460e84e317b1108e03883bb029e049428686d51b7234cc2be42a18862297c4918a39240a26841508996879b1b548e043bb8a7a32521c1c18b086d0dee1d9801886d70ecc14b434787660802163c3b3052e351c0c8414f8032163c0ac844b1b3211347ec925d029e189c359858d0bf2) (ReplayFast.packedGroup 6 0x99c155826d045a13ac1ed883d048a1b2428581c1228a003498340ab84da17fc00383e1015618c440840ab89f609ac13382ab04da09d413d8281045a1584055812912721fc2094c4fb048e248c78c86f11ae9001e03385f90252019c97b80070be2006421883b30442092414385b10b6e16e410092db0a1a104c08f86b510361df43fb835f08d20eec57641298252019a0e7c6270bb5001e1d980670252095403383b302524bdc2fc8006825317ec2a040ff9d764a22040c14f13d9019e07f829301fe073c1d980670d5a13741ea86d51b4a3eb413683f50252310c1d9820107f60d440408fd9028e1f4a094c6d5076608049428da50d5a1374136840306f242940b591310cee007c12989a50ea2359c73e8dc120ee1d5c39c8dff053a35443b08ea081ff073c1d980670d5a13741ea86d51b4a3eb42fa826d07ea0fcc07f8335081e40c42d3812924da07b43c1857c83db13548574129839e0fd41de40ff87661b546d286ad09ba09b42128201052e094c33f801f00b205ac93987f10cee2432033c1cf07aa07b407f829301fe4a1430883b30daa36941fa83f30b4608042ff8129018e037413f8081114a03ec2388889051a0ef40338fad10ae4ce2033c3b3040223b47ec83a524da19842018379043e43ec1e08543029e46ac69e811f0a521d446b38d2b00ce41dc1758e7d0eb207343ba9015063e3c642588f168a530ecc549852b146d0ef61de816a81ff0fd41f983b30a521b546d280fe8c230a0413d83b30daa36941fa83f301ff168c10085ff025213e405580fe839f0f5436a83b303da106c19b86110d5a09b40e78cf91e7a15f4722816a8c2b3bbc25e8ef48c230ecc20d8529866e17fa1eac54103db14ec1d986cf0c2207b47be83d51b4a17f431843d587661aa426e85f70c523eb4116852883db1aa42fb861107ea0f541fa86a903d918461d986110ac20e7a308c3b304f6106a307d18720920b6a305cd4b1cf6352c8da8da88bd318bc2c9823b0b790ace29a862f04864844135826711ca090c0a882b28bcb0a6c16a44f7973e116c600446988d2288a094c0db09ee04a44444423851a16f21a3d1c325f21512003c5f10bf614f4003834711a20fb40c985e50aa6287c50c89b70846268a2f2cad117ae29d45ed84238682217a003c5fb0a7a02ac2f8858f0c4e238c12c916108464b6c2098a250aa62e5c5688bd714ea2ef44b2845b0246001a209c147226200c420940078a1a001c6ee85b9057a370a2eec6272605104e122841311f1176e2c788908bb31abc313858f02a23dec181849325e5085696882148b5f16bc10a43db8ac20e8c1ed926c8b9b1aa429984dd0b8f094c9728c868923124495545198d5a14621b0c62909260d8415645ab8aa206522d3c5950ca2036c46a85ec8aaf104468d452b8bea17f42d38531066e1b5496d919707e614ac27c857d0aae189445286330bea17f4038822b1532299c540858108b619a453a87e524ad169e41a8c1e87ab1dfc1ea41ed83da0f548d6819f003e101a294c3d909ba14a42758141252914ae31280db0a562f5495545a38d8a1b24212458d86c2151211ac34f046916167a68dc488c705042314529855a4afc8e1856d09aa13ac06c8529089d15ae1a782671f22486481e45659abe303212ac6d50402341c19382548ac342949b083d489d714340a0812f218613aa296c351022214b22a4ca6904562b1229ccc931aa63a4475990a71d7104ee4888c0d0b462ec2095c12b02763c0c14d8fd920bd08d611a905e82bf04c460f411d82be0472296c26d188514a615590968a37016412945199886044484242a7854e0ab209bc137249913b6049901e89bb00c41a78267210912ae16b8859052d0c063be878f06010d861b0861a888f01c40c142ada1a20ab221ec6d31a150fc67f5841e87230cac1a2c3d9078a1092180d03b1a0249e20c1c44706020d5c1ec81a103062b4c5f08b210d3e232446286bb10421bbc40d878f0efa1f9c53990372076319c5ec8221044e08bc08f8bdd0a1a09cc22082990b4a43d41a2917b0b0a0fc40908ddb0329060e2a7818306020d5c94386bb10361df42d08b3714e640dc81d869f1812088408f8c67044614346058747224a234a180c1830602363475d933a860310f4571418389ba0cac6a28e65088e16842d5835707b2483410080d307c60ad42b784030342147425581e308020314170830109fe14c478686b507f6206c3f3878f0a32088416a818304be152c1f684390e420da40e18c4b0632071c1c84183832606c4286844124b649e457740d38306034c0dd44dd888e168426e863126060d5a26ec357245a1b5422384dd066a0c9c1bd84ed04b2036a276c1dd22e513761ab922d088e483425581e308020314180830906f6150c27690970336188c0a0859d006d12ae28e86d5247245cc40544478c060d5c22383d9251612ac34f928918ce1372255c4ab155d111e1ab86d31a1614c478684468a331f9c3be8db7168a30d457745118b02348a26ecebb153912ae75d8a4a86af01c40ff835715a511ce286805921be051a1f2cc5d25c90d5e2a989b903ff0d5c0a7c14f03fd0f36136859e829f01c464a814f15a627dc1a083cd0d3a14c45df43cd9f92048c652414f80e2058c0a7855307ca2884640869d192a14c4500414f82c60f341f28c9514e6154c314814f0a62)) (q (ReplayFast.packedGroup 6 0x3f6480b42a987663692142c15904f717c405a42798d462d2a118c1a9020a022403484bf05d21b7a0e9c42b093e193c723809a839b035c27e80cf1c89060e568854f15c102b601082308117022c88d407f865601fc1ec838280ff060c1e28337066a01fc056855d065645143e0407f878a0cd419b807f015b131c056838d0a0102b6916911680ff02b403f83c505263242056c07f078a02b41498cdb030748b40e6413386aa1d7a056c0ad00fe060c1e2817303420cd419383370806074c12d904702661eb43d787451fbe09e47ee81c90526335a12dc29319c6171413d8cb08267078c19b8327066a0f140c180ad03a610b403f81730342100c82387ad0f5e1d147ef825b04f23f740e38293026631a213cccdf1e9e09e41428ef3251a3b5a12dc17306f2096c7ee8cdf1e9e09e444a8ef284b70de405b81c704c60a4c63483991961074e0e98245a22a023c3af41d3a37213541ec841f0cb61b148888651222607749108649240107361e2832b066a134415490308267148c0e940ad80fe060c1e28cdc80ff060c1e2817303420cd4193840300e60acc099824500fe1bf43a281cd03ee07240e280ad1d0e3cc40489129222a13447a585231e8218240e983991de102b60b983c50566091403f86fd0e8a100c0d081cd015a07dc0e486f70f423fcc099832b04b6153c737425b8ade01cc1e2852303a60de42b684d11e5e0e641ce92a71dde41dc78441cd878a060c7558173078a0acc122807f0df21c140d081cd23be096c16384d52062023c6a842c7878a3ac212dc1a102e60f14159824500fe1be438281cd23be096c7548d5109a2023c818425b878a182413d8e8e83a744349a541cd878a3ab2099c073078a0cac19a81910266073407380df01d63fe46ac41cd878a01cc0c882b3030605cc0d0833500fe1be438281d304b6073404881b1206244541b984d11d560b1c8ef8eac858f3554304827b1a99073612d81d302e601fc37c87050dee060c0d0832b064e0b1c61f875f07b60bbc0e683b485df39ec8ef8d36839b0dcc03181cd22d60bbc9588e9d23be353a1edc3c51d550b1e1e28073032204cc19583351ff1096e0b9807f0dfa1d141e281a1080607dc69481c51c1205cc03f86fd0e8a06842018d2903a61be438283c500e606441598183066a02440d89031222a1344728825b1a6a34c4304827b1a49096e01c809b0936394a0e9c17300fe1bf43a286f90e0a0f1403981910566060c0d08335064e100c86a84d109aa096c70281b103a634a40e48d2d1cba477c72f41d3858e074c70e83b59c3e477c69042c780e609ec29c425b878a0c9c159833521aa135426884ad02e601fc37e87450df21c1437b87a10f4e01cc0c880630306068420181f7058e06c41b9825b1d6a3acc75b8d5322d610b4823849b0c8212221b9cec91ab600e48ee8eca84b7018c17a825b22d6355a163c3c5066a01cc0c8813306564aca159c073078a0cac19a82a983ba078456e92b2848b039c0758eac83070f641958335012a133481881dd256d04ae5a38183167904760388d9902560474003412b848a0ecc159411d848a39dc4368057046a3664998835100660914436832b04863664095811d201a0b1a122c3db0c4e163c6cc83b30bf217c412283e1076a08e41a7919b05520dcc313834f2336163c15483f309210dce818837287e721542c643e1876617e42f886270b1e23e41f990c908350f6e0388d99000e36642ec43d5a21e119479f85c51dd900be038853d005e14c4003402f8a7a01c400e802b005e48b46cc8147257502be05792e68787078c8ca43c18c0e40ea1dec24302790eee110813c814b1ab413680a4869b00741a6424f8d6e1a6c5d5423b849e08ec01b43a38d221a548d083a286ff1d64663437580ba0dd219dc8ad15850c86688850c863f111c00742eb8bf2322414442a3818a47d2144c20f00e2094a143d0ff054647d213fc3c51b49099e2528f8b0511038e071907e84ab12bc24b882a81e303c48568fd4845b1c943d38513097a437444d421f807e01ec64180e71d2d07b64a08968836b0a9416e4177818a44620adcdbd193605dc70f40ab88e211bc063870e809f155c23740258a8217dc0128007009e15041fd80c321d21612027c007004a150402786a909ba17f41bc80ab036a142c0f68141025e00dc84285e10ac213ac246839f09f602d41e191430aba0c842a3837f19c206c477b8ce31e8e395c233815b1aed06d635484dd0a1a06d41ef91d5073e49b48518f791f8241242a2919f052d06d62fe85cd036902ae0038025015615020f6c6a909ba17f428d81b5852e0cec824858481571aa42b0839f074a3ef47e08546809f11c406c80d707fa1612012c9270156001c135826d0a820a0413d8275036a00941ef81a109f61aa41338141025e00dc2b0834707b60f0c0278361036202d41f6855d06fe338c78e8f351d62119c79f803f229d00961ef84fb23aa1b0489a8347016a1fc4012824706fe3d3a0dac27504f60a0427d826d03da104423781b483db0d1c2b089df004b13ec61e83791cce1fc41238cdf1e323b5c7298103038e00920daccb3123104a6264865c815709b42ff827504f60a041358267000e0aac27d80ab03da18c405a83470252142c2ae86c110720dfc36581b711fd04a628686c107da1b2c0da81b9025242943f841ed84d6) (q (ReplayFast.packedGroup 6 0x3bcc25980fd0186002c3e587c90df61ef4382806d1dca03d407c8d611d1e32c424d874f1c46372405dc173105a149c898406d80fa3bcc17482e31dee3b8c0368d61093620bc766820f021e3bb402e80bb06e63a3a05dc0c7017e10cc01b846d1f3a177c7a2406d81e632c477b807d1de602ec0368eec801703f403e8ef301ba13bc24d84971ac23bb407a8ee505d2002a000c07d1de63bd425980011ac203cc07a8ee503aa32c40318e8f00fa3bcc25980fd01ba1f1c001907d02e620b473f85272149000e03187cb0f8e1bec00d800300f5075607e807d1de6037427a88a30cc23bdc2eb860c800301f47798ef5096603f406e80c7010e0004716806503aa1f8c38c87c70fba027627784a51dda1564287916880030004747400b81763bda000c08700fa3bcc77a84b301fa031410e850f05de1e8400d80630002002c65880f91dca3e3c778849b013a122415a82bd0572180476691791dc50bbe07e807d1de6037406387c709de12948b48eec843b3bd40e5808700fa3bcc25980dd1c6a03f429388b283af0194716417f81c63bc207ec21d00fa3bcc06380fd01760ca42eb8eed0a4e147c17791a71c5a3bd407c80f31de235bc42680651dca3584747817f0e061e8400d8e4105c618048588ee281fb087403e8ef301ba031c77b83f31dea103c7768f83086645a42df85d10a1e149c716806503aa03f40eb8ee501ea3584747882d0ae20e0c0d58fef2449075e0328ef51dee01f477980dd0186031405f830b0cc60c6c6b080571fb23a3c200841b1dd622bc0eb431b80fa3bcc77b866305d23bd40ea8065096a0374043927703ae1f6c77586430c02367418d8ee281fb01f477984b501ba03e40798ee51ac23a3c17480871ffa03f2207c3f31dea01f477984b501ba11ec65880f901e63b946b08e8f0cc612940bf85711d350fce03e8ef3096a087406e80c70186170c639851f1dda3bc4235847b011a125c0198cb101f203cc9478e8f1dca3584716817f05d201940e38ffc843b01f477980dd113e3bbc07c80f300d212c423a8ee51ac23a3c776808701fa1c0c38280431dee0ba4388801b038a071c77a810d9cfe38b40c387ba808703e4772806900fa3bcc2588e8f01e6358407e87030f4240b4028821d008639bc778404381f23b9474780f31ac2021c3748eeb07c23b8c021810c87c3185c6ce85cf24f9010e021808700fa3bcc1718e8300360c3673f85431de9087603e8ef3018e126c77881a7886a42d424a844f1dc618042dc91cb1d9903f6028817f09363bc421a80fd070505fe417810d851a3b3207ec44f00c216e476640b1a16a3b8a03ec0f701f63584658807d223a01f40bf8ef701f63a3c07b8d6101ba031c06286f70f4202c410e83f31b9203f477a83b50a163bb433885d7021a469c32c84271de2180424f84b9091103f62bb867109f5038e0d283e0816301f40bf8ef71d1e03dc6b080dd043a0fcc6e480e301fa3bc405885151de903f606e80f71ac23a3c0bf8ef700fa08741f98dc922e2038a058ce8f02fe3bdc10e80dd01ee358407d8cb100fa0fcc6e486fd0e8a1bdc03180c3016203f40fb81a1034a46b473f40fd81fa3b9403e80fb196203dc6b0830d0942069a1f9c6fd0e8a1be438281ab21ee1d3a10ec1cb0392071c77a8eeb1c5a148c76f40e39dde1bf43a286f70e4a01f40bf8ef701f632c40318e8f01ee358407e8ee501ba030c07184b70c2a3bc410e850f0a4638b40d683e18a8639fa10ecedf0a863bac73f84052259038e37b87a70df6021c37480e31dd63b8c10e850f1dbe3bd41168e2d030a44c210ec45f257a109c85a8ef080fb03ec658806301ee358401c80871d1e03f477280c3017e05cc416817b058e372489881110a1e149c2918eef0c2a3bd40e583e100fa1bdc37d87a70dd2038c887845f1dd63b8c77684272202087402d803687c303ec6588e8f105a030c0b9817b1b9244c429383b58a16492a0bfc0fb196203dc6b080391d1e03740bf83f31dea0f8492583b500f60fd60b9882d02f6148c9858dc8876b0f8477784bf07e63bd407e8ee505d203ec658806301ee35840438e8f01ba1bdc1da87e3038a39fa1f0c3f31dea05fc77680fd1dca0ba407d8cb100c603dc6b080391d1e147c1f08f8f1de212ec24f8e831cfe0ed488e43f382fe03f477282e90c6603ec658806301ee358401c80871d1e037406184c1039620fc80986fb07aa492c82e83e181f6031c06181730a9a20b21eaccb11d1e388c0b9882d02f63724898850f0a4e0f5477743b58df21c1437b817f1dda03f477282e901f632c403180f71ac200e40438e8f01ba0ed437487e31dd6071c716811707c2127c10943e1813606848ff43b58976084e2a18ef082ff05fc77784bf01fa3b9417480fb1962018c07b8d610072021c74780dd01860ed4109883f0df6417403c8173105a0f6e8988dc884273a3c07b80fd01f6072c0e481c5038e3bd47758e7f1c5a471c3dd9101030a4554884924d04260a5a1dace8f076a072c0e38ef50a4638b21dac17f1dde12fc07e8ee501f632c403180f71ac23a3c41f86fb00f20e0e2858dc886e71d3c6e4417f81fa3b9417480fb196203dc6b08039010e3a3c06e817f0b86149c77a882d0982072c82e42ef99623bcc44f847b1f063bb2163ce8f196220b40bd82d91b910a9e31483df05be432c05182a68567) (ReplayFast.packedGroup 6 0x101417381fd03ee0c740b984df225e075c805404380020014747809d01fa01f477980dd008632c407c80f31dca358404385c31dde01a4258811b0106142c6e48041031e026438181890fc63bac174875f1ded020e7478043196203cc6b0811b01f2001400080fd02ba21e471680b7010623ea0aecee51d1e3bac20d9086823706ac1c1409d8392071c77588791c59010e74781711c5a071c03981a700c6000403e8ef301ba170c77784b1013a03d477280430df641fc771821b02ba02340448ef11cfe046c006415d800201cc74785c31dde027407a8ee500c605c471681c700fa3bcc25880dd034e010c37d907f1dc6086c06181d51dd602e477b8d9d2672046c938815c83ab01cc74785c31dde027407a8ee500fa3bcc25881a700c61ba437b817e82e301cc0d380631d1e001400080fd00fa3bcc06e80c310f204640b88eeb069e07546e4803b0b8601ec77786f70962027407a800d1dca3bc404686e883ab00040028119030a4c920d3c00500021a5434980c302e644bc416418f80021a4c06282b50572063a00dc10f1de100160d380050a3e3bba002c01b1dda03cc6b0804500fa3bcc252850f1c761ea43de87050009069e287801b1dda01f47798cb10a3e3bbc01f8498803701f4779801b0962170c777418f813e3b8a0bfccb1008703f4831401b8a1e01f4779851f0a4638b40218cb100363a3a021c0b71dde03f406e80f91dca3a3c0e3818f05d2010a05bce8f02ea0e0a00dc51f03aa3bba002c0f31ac205fc74740018002006c77781a71ac2083c05b8eed00fa3bcc252842901fa08c473f85431de241d42878004846301f477984a51d1e03f406e81a50f4902de1078e8f01f23b940d38d61010e01f4779801b1dde12c4034800101ba0a2424d8ef10a8639fc28581c51b9237fc118873d1dee02f405b91d88513083c07c8ee5034e358403e8ef300363bbc07e82891d9a20bc38687cf1cf2010e0218ef68513083c0d38d6100363bbc0008289000b3a3c03e8ef3096203f406e8e030ade13bc3e487390f7a1c140bf8e6f0e9e00147788dc90a86038c0c5930b1cfe381c0ca428980a21484841908d0d2d08762878e3a841f00040d3801b1dde3a3c04ecd61196201f477984b101fa037404e806d0e861f2c10784ef1a2e126c109c2131cfd083e03e85731de505fe06e809b1cde05fa0d3c00101fa03cc6588e8f00da418c03e8ef30002006c77780f319623a3c0ea80f51dca12c407e80dd018e1bdc37f87010ef21f3c0d384f50ade1f848a18eea83ab143c29187ab1c59069e000801b1d1e03d4772807d1de63bbc258806901fa19843318ef703123bac2e7910283130f8c20286e90836226205dce8f01ea3b940798cb100fa3bcc77784b100d203f406e80c7018a00fc8ac807b0b7e1bdc38086fb0f421f3c05d86610cc63bdc88186591dd618040e482ed1c823b8c30b8ef0817701f47798e8f01ea3b94258806901fa03748998ef10a8639fc04481c50dd202e483f8eeb1dee0f84771406d9d1e0fd4658401b8002031c28f867523850006000807d1de6002e77a80038ae23a3a000cef500023bbc0018d611d1e002c043806900fa3bcc25980fd01ba031c0e5806d0036405438887c7013a40742778cb10936129407c8ef11dda3b9402881a680db002c03e8ef3096602c465880f91dca0b8c771806d0f921ef438280bb1de210b424d8486817701f477980b7105e3b34107848a816f129485a84351dd901b607e807d1de6037427784f5093619840368ef0816301f477984b301fa037404e87cb094e13ba04ec07301fa01f477980c320261bec7118173105a05ec6e491310a1e38ec008c50b1dd9002e77b800b1dca03e46588e8f00d203f403e8ef30186004404e87fd0f961f1c37d87d71c4606240b9882d02f6143c1ed409d80163b9474781cb01f232c403e8ef3096618f404e87d90ab5027607e80c320261bec8228e951c46143c716817302f60f6a008ccb11d1e072c043807d1de612cc07e80dd0186006c80a86f72026388c0bd8dc90a160f52005c08700d201f477980fd05d2198c1d08e8e8007000477780691dea03f403e8ef301ea3b9474780031de202340058ef705d2198c1d0400b9de203cc658807d1de63bd407e801100163bb2008c4b3007e2142005cef1011a3a3c0e580f51dca03cc658806900fa3bcc07e80111dc60b8c373800b0741004602b8ef101e632c403e8ef30022027416685b90511027665882ff1d99004603e8ef3096603f406e86f70e021e9c3e7907909ea002e2df86610c19000e74781cb01ea3b94034807d1de612cc07e80dd000613d445186611dee01b477182e320fe0044809800a80db42d428285d524e9004607a8ee500d20374063801108521c44776901d00ae069a005c0fd00fa3bcc07a8ee511463bdc25980dd09ea19840798cb1100216fc30640039d1e03cc658806900fa3bcc25980fd01ba1f2c3e390130016006c001907d002205cc4168e7f08be143c852400b81ea3b9406382e905c63bdc7718617092a00d424540019dea00040058ef1087201b46b080f5013901b677a800100163bc421c806d196203e404ecee505d20b8c0588ef680db02dc07e80dd1d1e01b46e4817b035643e4711406d816e01f477984b301fa0374063806d0dee1c043eb87cf013901b603980fd018602ec711400b80fa))))) (q (q (q (ReplayFast.packedGroup 6 0x140418ef30aee3bd401f8ef1097210ac24f808900c61efa044c4871de1018e37d911c807f01b4031803e810700fc0008dab1962020c25984af1dea31cc77840438002010c85e403f800236ac6588eef007e3bcc2588083002100fe008806d1d1e15dc77a80011b5632c40738eef000a11dc01f807b0dee08b4716818512ad020e021806d0ade00140418c8320da20aa021c06d0ade001400081a1008635840d88e8f1cfe07142858eed016e3bcc07781f90e861bec6418088816f142c77680431ac23a3c0d88e7f038a06dc03681a10ade00140008575196200fc07381f90e861bec03d924b21d647da04fc0df000a388c04f86fd1dea1d1486d404380860042031c5311f1d010e02180e501be3bcc2ba8cb0808701b400080431c5a36ac0228441034215bc0028001196220547798e8f038e1e5442587430df6388c92584c509fe205c0318ee48087110403681a10ade00140008111030a415477a8dab196220547798e8f039607e43a186fb1c46492c02184c507ba16a2058ce2301be448204fc0ef000a388c37c86fd0e0a1d148ef8d170425026600080b905ce3bdc88a8eea8107000425290bd1ac101f61238ef280db01b4779808300da3bcc2858eed0132001404f8535031632c401f8c830df21e8c89584491dde10ac03e409f80da3bcc2858eed013200144ab4099800211ec044cdab1961020e28584a31dd901b6000806d1e361512036c001098613f2031c2b505720af477182eb1d9900160028e8e807343ac27d401b81ca13c404d4005800a38b40b9817500363722002c005196205cc01c80631de600040148eed214a143c397828d05263bbc9428ecd1dca358415e90a880c700e40488005196205cc000828d213a4a141498ecd1b923584772808701c206ac62090b91dd61c0c39787bb218e3bbc77a86151dee01a40e5881c80730014658817300024bec82a854680370014658804d00020212002c17300e605ec4168dc90222001400d8527226e05ac28c80d708e1006e039806d0a8e01cc0368615000a3bd40e5817b1b9220b408880e702e600040ec83251ac24cbc852850f21320764777811100e600e400d8ef100c6142c0218eed257a127c95a40638a1e1abc0488eef00c63e4402c8f29236e0eb4776924b056a20ec887401ba14a426435781d90122044493a8d190036018e89d819e8037021c852850f03b2018c000850b00863bb488787a920261c1480a881f05c24014779400580e601b477a81cb02f63724416811101ce018c0b980010d261a540028d61010e00e400d8397069e0d24775850b1dda010c0418eef0c2a027c04c8e7f012245540ec90a50a8a06840ed90050a1e022468c8ef30ea242a204cc0391dea072c07381a503a60264778409f81aa0b8489790150a1e404c88740999dd600e4031808907963b8a044c0870556122c15a8ef701320bd47fe40838a4e429473f81a503a601f67c78ef08087142c776803900e6492c23d85271f1e3bcc8778ef1082206840e9401b800a3584039806d02f63724416811102e64bac89b850f1dde18541da80110852210c22f400580e601b477a81cb02f6372441680e700c600140ec8546800b014c04786950d2601b4416811102e60b1c8978397069e0d24159850f0a4e3bac9388147084e3bbc30a8e7f0a160edc044924b08be404c17690151dc60bd42458ef6800300142a3801b03420004061915080373a3c00d8d6100fa3bcc0028ef50966000407e80dd018615c40e580831dd6010c716809f1dda02c42ac87d90e5248941c140b1800a3bd4063850f0a2645a4777409f894a392440f4083800a3bd40e5807d1de615c400d8d6100020374061808303f217ac0b984051dca03e4658882d023205ac29380b11ddd020e0028ef5039601f4779857109661cfc3eb855a803701f477980051dea12cc00080fd01ba030c07980f519623b9474780630ae2006c0218eeb080a17ac0c4873e808704640e58879072e143c0b4855902e61f743a481f8803701f477980051dea3a3c2b880f301ba38b441687950e861bec0bf4005800203f403e8ef3000a3a3c04e80431dda02dc65881a7043e00fc37b86f90e6e1c1400d8e7f0106207c815809f1ac1020e0718d611d1e006c73f81a31b92014c000811500863bb405b81a7017603f403e8cb1043e1bdc3d080831de602fc0878ef108723fdc7c281468037010c77680fd00fa02dc0d38cb1043e1bdc3d08ef30a86006a071c0431dda03f403e80b7034e32c410f86f70f423a3c77980e3003502de0418e8f0002030c0798d61016e06948a88e7e816f010c776807d1de603cc6b0808300020014747809d103e1c0c39b80b710f23ef471681491cfd02de07c808301fa0572041c0431dda3a3c07e807d1de6068404180f901e63b946b084a5103e1c343e78e791dee04cc775841b080a2d32041c0831cfe06840218eed00020014747809d01fa01f47798cb1034e087c01f88150dee40ac6b08737013f03d477284051dd621e40ca810b1c59020e0d080431dda00040028e8f013a1a4c07e807d1de6037406280831962069c031821f102a1bec6b080f501423b9404f85431dc63bc4257907e810706840218eed00020014747809d0d2a1a4c07e807d1de6037406180f901e63b946b08045094a207c0c787090e161c343a287790f9e39e477b81331dd6) (ReplayFast.packedGroup 6 0x2667b3828f1bed0236867850c81170f7c36b913481131b0c6f3408387ae44d203ec221029d01ee2a3850d1912232a03cc17b0a0d01de76384051ead01ce2c885bc80db1eec2a24063a5d6065a025c1e30801010e0178aee8037014c08981b1028d00662d9850c802b00b4049801d012a094c3148620802700d4011825280234964671400ba13236542a340058962099a001c69b04f10006747801325c63bd40098ef1011a00446e4800500363bbc03484b70002002c7798003113e03bc23a8d6100f23bb49428293051a061c7728ecd1c5a040c00a8eeb06aa3bdc1748663101a116c915401580263bc4046806309d21f8437487708017012c77a40019dea000495680050022372477a800b196200ec073807b0dee1c9437d804300263bc400d8eef096e01a404680031ac2015c00c8e2d0206071c0ab87e3002a078c1f78eea80333bd402180031ac2015c0478019173a006c77780131de212dc2168005002237240058cb10076039c03d86f70f4e118435086fb00d2023400081e1002a071404e81c91cfe3bac08b91c7222a0e7477b90830b8200dc10186d9020e04243479290802b023c0098ef1096e01a404680010fc60b8404c80db1dca135477b808b24023b8a005c0430002012c0018d610016012c0018d611de6010c03c80131de2006c77784b700d202340368e7f03ba01cc26a8ef7002a0ba433180f080e7023c077807300263bc421684b700d20234002800101b60b843888719017a43843de87b10e8a121c230808909ce096c0788ee480db00040288011032645942698ff8800700446e481ab0005012e00092ac8087000402584c7008613f2025c0131de2006c77784b7085a3bb4021804b0f921be4036846100d202340028ef3043e03bc8998cb100ee1c4403cc1c5038e043203bc6610b7e0b8431e8ef709aa1972021ceed00263bc400d8eef096e00446e480050ade15dc77980ef092e010c2778cb10f921f3438287450e9e358480692850342061c3ca8e2c80db004c778801b1dde12dc3d490130f96012c2b785771de603bc24b84ee8097004c778800100963c6c779404b8f7a043a00cc01b1dde004c77880111b92143c29192bd003238b200dc0110b86143200ccf9b2449004e00980110a1900561498ee4802700446e480131ac2005400181ab1d1d00560098d61002a3e3c036401380ae000405391451a2a442c0098ef3098615ec27e40138002451402b80a7086a34542d080111b920064658803b034201dc7c78eef056a0254002847901d601ec37c8fe10e9a049c0808013047608cc76640198002451403b8f8f00523454747853d0a7e17c42fc82430096006409d8ef2801706848b240039de603940088dc9008200140018cb100163bc48ed91de8017000c658800b1de600446e48041000a00547c7889f00f9000e0058ef301ca00446e48005000200a474781871c5a006c77784b100f23bc400180410cf1000e04a80031de603942b88ef5099a150c73f808309c2139c5d9408380ca00446e48041000a000404d8e8310ea0b849318eea80f3071c24d85730301006e0058e8f000200a40c38e2d038e3bcc0088dc9000a170c03c8ef51f1e15c4778849b0301002e77980111b9201040028eed102a207c658870720261c7c09380111b92040c0828e2d1cfe061c39790a5043a3bba001c6611de603940088dc900820004001800b0a1e01e4777801b1dda00a400a8e8f030e3bc4716849b244a457404d401b8962006a03cc0111b920104002851f0a4e3bd4716887700f1002e3308ef301ca00446e4804101063bbc7c78ef1093612bc04d87030e1a1e843e784f3013e170c005409f9f1e3bc4779810f1dd9020e3308ef30022372402084b101063bb400dc4a508ea006a041cef3000600446e48005000200a474781871c5a040c0418ef109360632041c00300a210d434340039de600446e48041000a32c4001807d894e02c2001cef3000a32c440a8eed0cc2039444f80030866170c7788d1f1dea477c24d87070e1a1ca43e784f30ade01e476785f308663e142a0407980223724002850f0a4e35047164077800a14c468a85350bf234ec03e401580060054779806d80963a3a00ac001002a01b4658401581ca01dc77784b100223724020850f000a01ec37b87a708be005403c8e2d0a463bd474780111b9206ac2b8809e80f300144228f99035a226c186407789ae000444f806d8a6a00a2001cc731dea132c7c78001000622a477940038a1e00446e480050966149c716800300ed012e77784c3000201b403c8cb1255e13fc27e8ef5010635840258ff9019e403203cc06d1dde00446e4800500e6039c03c86f70dfa1d1405981a1035635848b3854324963bd411691551c5902ce261800109fa00142b7857703f2072c77a4079802201e46e4406d8022372473f81050346071462c806d1962039c0088dc91cfe07140d184c3000a00040fc856f09f901b673f84c30022000495784fd1dea01b46b0804b0e5a029a044c00505fa0c247728eeb01da427a041c56f1d1e021c25e8069002237240028001039603840d590e103f20b843a190050e5207647168513211d01b60088dc90ade001408281d103523a3c62c8d1680c700446e48005000202cc0ce8d61056a4512021cc8320da095201fc071028d0046008800100da36ac65880431ac2)) (q (ReplayFast.packedGroup 6 0x704942805f8fe20e4a02dc5330a1a14c480791350dae17e402d8023086a19bc17d405b8a1a02dc2274059828a0d5c4314053a0a60b7a01fc07106a50056029828b0d5e005402c805b00a600fc92e8f91185209d41d285230a8900fe029824100b2474435780530a6a016c807844f0a1a017c68c921f007d017e02c91d1002a044c12f40538a6a014a02ed08b2691014e029850d00b201748e8805b089e015c80785310a660704040405da01e0164029805b0a6600542ff862d065e0b5c357925d2432167c841850c80a7016c29980530c5a17fc136805d00b6014c02c91d10a6214cc659805f24ba18b42e7806d009a0a541a6852d124901b627d806d021e0a440968d1113bd01b62768d110101017602d80530a66017202fc05900b6014c2998f9500bb18b42ff4053802a403c02e802100a5017602d8059002a1abc92e805d00be085c1e6405f80ba017c807824d006e04bc29885330101017e036805f0d5e01641d4925d00ba403c2cc921908da0b5c06c80d702d60ff2036c05f0d5e01641d4925d24da0174807853100b614cc00a852f03c61b2c20686d7013a4864036409d8bea167a02ec05924ba017c80780150d5e00d421d852f0d96017493683a9081a078c845806da0924d2202ec05900be49742988533002a403c365885900ba4d2202fc16702ca016c02c80150d5e3ec40a085230d2e4d6c2a28547185249c490c927a80b714c4807805b0a664a741d985f90dad016e02c925d0b2618bc00a900f0486016c226850d00a7014c1d3405b80b249742c8900f0c5e090c12684e50a62059429a81390a66005494e805b00bb05ac0a4405b8c5e090c25540598d2a016c8308533002a244c1a4805b0a620cf400a8379056a01641c58389070e0ecc148829505160174316850d09f6047c02f806d01c62c22036c1c3083a0da439a82c91f4642ea02fc0bb0386107439083690eca30bc39a405d87161abc1c3838900b614c41a783490d2a0cf400a900f05ae4914420817711b217fc34184db02ad016629a805b0a620d441a783490d2a0054357900f00b218b4197805d250a12ac942900f040e088414d843f00be05dc04e405d865e18b412882db04420a34922817700bd016602d8531069e1a5400a86af09f617fc13685ed1082016402e850d069e005434a86af0bfe09b42f688410a6a016c1a88349201e051c90f83b7099e217419682d504420a3402fc55d0175017629a805b06a20d2400a801d004609042f2829300be0504092405980b60d2434a8015239a455c29a80a70a1a057400d805880b7142c1a4835100ba023c0fd81810bfa0cbc316853100b60d3c29a9285212a110434a833d0d5e403c98b885d242a15a436580a100da064c06d85f504d6061414593490532062460f823725ae1f9481183d283131aec40d878f07a5061e10c8af2830b0e7c3f8829707c62994497418180b60d3c1a890950d2a1abc98b805d0142016c1a78351011e00dc00a81fb0a6210cc22086950d5e14cc0ed826b0bfe060409d86bb10361f9c645925b18162eb45ee418199160d2c2f686330d76206c41087e70dde496c3328c2080bb403c02d850b03820d3c1a890950d2a1abc98b405b86a20d3c34a8015201e21c4298805b00ba015c128853309f60704125814f1b3604ec3058bc882ff0a2c16a40bb97520cec5da4059873e148c2a3401581760d3c1a88059002a02540b8c493006d05763579101048a14ba0abc3790dae19840ab8bb501c71aec7e380e282af070c39a841d0e420da43f0880305e21dd41bf876481c70d6c5624015802a142c02c80bb069e0d4431486950c42024c01b843f0a3e151202cc01500b2014c314900f0a621b2c29980e2802b02ec1a8834f0d2a18a4357900f0a62005405b93170a6614343658c89001a038e2af88d30dad02de00e900f0146322492680e31115005605d8351069e1a54314900f002a093428690950c420a9405b924d20cd02de05d834f06a2403c3148015049a02dc01b4139a50a0c1c042401581761a5403881391b32005209cc0bb069e0d4401b8695027202dc314900f0a1a06fc84a82cd0c4104e605d8351069e024401b813903ba346c7ae413981760d3c1a886950c52403c0cf82ad0a86188416681c08177055c09c925d0a1a017405d4157827249742cd858f257604e492e850d201e18a4299805702ba0b7a09cd25d0b36167403886af0272055c299815d865e0cc20abd00f20ca3c0c89e814102ad04e692e900f0a6605fc0c0815d24ba166c1d88629111e05c409c418182ca1abc3c6919882ff403c945833082e3497430c812f04ad05ae20a83a282bb078c2cd859d0c520ff48c3860f21d241240658053006e04bc96c41578c5241942088d1924fe051a0a4c32f0dad051611f81ee826734141808786824f079461b411b85be07c416a41198bf62f9208bc54f14e104562ab846a821f0a442ae410d80e22bc2084ce6919ea05e4760410785160562080c35b15dd03f66db8aee81f31f7c3cc88071d0103d61ef913481e301c41e440ed877201c4299802481d717e414240e38c5206d206fc3df028902f635582a0807b00f482e40bb8b1e101a05cc59506e102de01987d281531894054406380c6392a04fcba90bf6027a059c5f1049e206c3be80b1877640da04fcbb5027a08846d886ba813b30cc07b81cd2009) (q (ReplayFast.packedGroup 6 0x1db440480991d7643fc95286330cca135c0878113887210d4145828d0aba027a087c11d1b320884979810b9ef630ac850406586723dc201ec065007903fe032886681f701947f840f780ca052a079c0650dc5038e03286dc81bf019436c40cb80ca1b9205ec0650dc102ee79d85b91dad02e63f88191132102de0388ac4814f00542a040a185f23d9a04ecd670de20aec7694097841604aa033c07100cd024e81b892e810b18741658d8280cb0194042808790361aea042c08500e22232033c01500cd02163c785ee80f718a40cd80b9033200d41be836080cb019429d88f280cb237c2a788c880bf4874015403f80be153c2d086b3088e0c7c032835700460f7c6618441004e18a459186b7103620943f3878f0f3e16b4110803f16ee30c4597403f80be1684359844700ca0d5c0118cc318ba20f47198b230d6e206c3f392570afe088c01f869680cb017c02c8447063e18040328a531486298c34f84450d6e009c40d88190f1e1e1461640658a9e017e02c8447063e180402f8a3f14da1a7c35b881b10321e3c3c2869f149e3ecc1c090031182089410481c502161d9c39e85aa80bf16843598e3306ae0c7c22383df01ea18a4359805f0146322416f867d0dad017e1ab86b3088e1684011831f07be487c6618c5d107a18a484a90c30c361884319829900ca14445b4805f1f662c6202fc357063e03d422386b300bd01965ad8fb31625017e2fa86d680ab0154156405b865a0a9a02cc07101fd014619b801300b200bc02d833300a1016e91186250da61a0c20d857d1f4e4452028c05902e613e41fd8337002618942fa80590bf205cc338805b00a20a5c1f2857700f5016e0178f6b0c3a1674495405980b20144409405980a2004c2fe8059023a1b4c0418b9b0d5e15ac2e3814e80b305cc00980510bf20cdc02c85f50da6020c02d850d02e6106c3f881df0e9605a414b803125c9016e2fc8337015a106c28d882680b322c41fd4051a53e004a00fc297042e1c4a009c0510bea17e419b86d302e646246d2841b07b2004c05687310a360a5c411839b072a1a5a009c1730fe2007c1cc8397073a0a5c0098096803f077c0b48031003e1d2c44b405182e617d419b805900a24a0a02cc34d1f02021406180c70836197c13b4053a07624ba01cd03b15c500ae04980950196033473a4023802a014c01180090a6214d402c40238056008c00480390a62277c65c85311aa2005415a805b098613ec27e80fb04de17d48d3405b8a1e017c7564039804635440158009002a143c15a8eab00723ab424d805b00bf019475490a900bd019675680e5010e02747538509228e1c0c6d585270a3e0a4c1ff8e151d5e3a84752806502c102762198cb28073403c298803880bf142c753405b97520d5c5cb402b8046002400a900f0a6214d407880591b6a354402d8eab1b3e016407880310056007c019883d0b923a9c24f8bd306ae27d44b2405b802a0024298853501e2174c2868fe518ba42548cf8051029e017a011c009201a005401185e700b614d4285853100b21424719405b802a014a011c0150046014e29a80f0804714c400480150a6a403401180591c66142413780f721d9008e806808f107a31748b3805722ca00dc06183ff086605a43f8895720520efa004c023201e00240dd4023a01e00243248143025e14cc00a805307f210f4011805b0c5e488c2ff8e851b5e097a029d00f00a6016c362832b0841016e004900f0c92050c097805b01420cac04e40a1a44607ca02dc43d0a1614cc91180a0804710f4004850b201e19240a1812f0a66005431480b9245a029c7198023013a0282011c50b001210f4314900f0a6a1924011863b00b5029e0a1812f0a66403c0048649002a17a401b83531c9a028204ec015201e1aac64c835304224b3a02dc531001213ec2ae851f0a8d014e2858531201e14d400486490046050c08f8533002a03c402991350dae17e4719805b1e2a486c2fa92271d8a160440d87e724ae48d4569405b9e5a335c23d867b1e65014e078800f1e2a3cb466b8bb508f611dc7998f2f01be43b2011c08501e606f2004c5330046050c0d8812f0282024429a80150012016c02986ab03e602748eb8c9906a6084490c927b0c5e38cc3ae80a71226157204ec0530122008c0a0812f03e61aac0a181b1002a32641a982112065014e0298091013a0282053c53100a613ea050c1550bfd0276285802280b714d400a80f1004606c4195817f0a6a0054078802303620cac807903508421b1414588728013014c01181b1201e18a489a85310dae002420c8fa08013008c09780910282430c80791350c52014c0d88535002a426436b805b2126188493d88830646150c00486a71f2202f202dd00f226a014c36b8015206a21ba029c32f004604bc301862d028606c40a08193002a403c02982db05be08847bf86cd013a016c0488170813b008c31681b1201e0b7c0a0812f01220b6c30180151efe0274861866f0c35027636682210286064c02dc00f0532061a011c05b0c06008a036c08501e60702011c50d00da112c011805b002e14cc29880150bfe14d4353875c80db143429985310a6a0054036844f0bf2090c27d862f2132403c09e813902760e4c040c36d02b501b600a850d0a6614c405b844d06960c7c645405b802a403c02d8533001e14d407885312132) (ReplayFast.packedGroup 6 0x1aec40d87df00b21fdc0178e2b15dd009e04380271d760422043c0871da2021c5278027010e01c451480970d76206c41087b70fce2964539853102ce295461585a500ca034c67d4097810e168404b8a3a810f009c08486bb104a1e7c41086ef004e2a840438317081603bc3354087804e1aec40d878f104a1e7c1a0813326760d5c3be903b010e1f9c08d88ad045e089c4408aa1025602f441086ef034203ec0bb80ff0196199426c8a768197009c1ab86bb10361df481d8087110222b411782270fce046c065876901e61cf4550878f034218dc8e5819522f503fe33380ff0cd505de4408341026603cc39e8195079d04ce1f48409038a0f3a095c31107cd046e2218064810f048429e8922804f0d5c04387e7004e17d408d812b02ce29da08dc0870fbe046a095d25b152d009e0138059025601c402c8a38804f18949778087004e1f7c095ca730bea2a6a08dc071004f17d45698aed02ce009a084c0710d76208437783ea81a7138c134409982ce16b203dc5a1007d00de0cd807b006d025e1bc803e808f0fb4286401ba5ee1b54154832b241a147436a82a9065648347d380cf00ca4bfc1e384030daa0aa40238c1b07b201c4195920d07c600240bb8991245a0424222809901a6399415a841709fe3e7c91c82710786036c17083050036211c04b4109977a2c7c0998ad0803701c40bb850b24724bfc1e384030daa0aa4023899100120f64195920d01a6006c145811a812f100c1b3808119d61dd43ac809700de221c74c8dd102ea38e204bc3d90cc604ac578813317f5006e201804700ca1434084801b0a9631cc1b487210386025c0bc866319e105de36a839082df3d8c0324157a42a06e20a6c9f9137a383c4cc413995e6306c5518e211845003e05a800f01e20dda042c22b106901be6648e9f02f2390a029c053051a01ba029c08500de0884038931900de00fc1248053010a01c435985b90b6217c429886b10299014e037803f0b7214f402984fb02ae14d401f800f00de019409c828b0ab9055e29a805309f600fc03283c50aba17c41a34085810a0abc01f85b900dd021601f806f0b72021209fcd991a9204bc0cd81ba810b014c01f8157010a177427d858f00de01c4032850d051604fa042c03f02ae163c037805300e21acc03280f1010a13ec2dc850d027f04bc146855d027214941088352810b00fc03785b9007e01bc11c803f0a62055c09c86b301e205dc313858f1b3201bc110805300e20194644850d02de047c097828d076e17c413a92f30a06157435d84d71036208409f877d0dde02141af86330cca2bc20bbc3bd007d055e01f807102ae05dc57786bb10421bbc14f82f70a2d05de01f806f001e0f6411088d7023e48bc78288a125e5055e029807100de08845788ee1214104e644288e280df04f401f40538bf200fe0388157007e14f40ab803f0a6201bc007815706ae00fc1fc858704b2488c35980f1008e15bc35d800b10361df40bb926708ba0c2c72581a102723b541468cd7119a1dcc01d805282730684110920719ae4a14231909b18c618a41ef813882ef0d5c00790f10fbe479c31480f507be22b4110817e808f055c01f806500de05dc29e80710d6a14c44558b0316d2253455f881b10322dcc19f84451f961cac3f387850d4a054c22192d7008e048411383ef070a20cc065417f865a4d2416f82a5045105de34f8b0282af01bc0ab8b8682e332241d6415780de01c459f8ae70d3e003c3008e2511ba10bc40d8819104a011c3c787850f3e055a037c447191605c40bf81770daa005c0c083d9120e161c03783e31f4e0dec0c9918d023e389c0e04181829e0f94239417782fe20140bb417f82fe111c645417f82ee05c4223806518ee30645e98447167e1a7c35b881b07ae138c325830b241a0f8c180417782e2111c0a7822111ba37ea0b8c017088e2b9a0b5c55d00c905a6225844d1fb1059e222806482cb138c032414d829a143206fcfcb0aaa048406f416180e22b9a05bcc0100b22a1a059c071000d027e1dc802480cb01945cc854f0a762e8a032c071158a2ed4032809f175222b4110814f17521aec40d87e7175e496c220858300e222b42a4877d1032002467b8b9d0d3a499204fcbb5016602da032ca6f00e22b1404f8bb500ca2ea475d88ad044222dc534805b8c5209647bf85870af2016a0aec273023e099204fcbb500ca27a40388553158207fc5d44099a50a483c0e04065976a01c40ae809f00ca17e45d940658d762084377881b0ed6019409e82210132058204fc5a1013e2ed403883bd1455058608e8ab082bb01c45da8b11027a088434f86b910361df461a8ac482b7092409e41579f66439c1d78380813b359c04e8d5d1ad105568e283b68297189c21141498c4e34ba0a3c55115c5049603e903680ff01fc1a2406f80de488c81840c9819203342b64113878e0142039c44b00e5043e1368c39214a31fa085c33d06b90196032813c8137301c02c8a8e80cb0884032876d101202646cc8ebb0cc20ad40878299057e0b0c18783150216135c04d92f302260a1a04dc11d04423dec61586b710361df41ac835f0d160d0c0d780410135042e08e8d990442019440486610cca18cc38d810b25e6123c08982a309fd026e08e8f7b18561adc41087f306f2198c253809b0e0e1d6412e85cb0be22e2a087c22100ca)))) (q (q (ReplayFast.packedGroup 6 0xf6074803c81df00c4056816d017103060388012805700ac2a9804280a7049c02940998132030206fc05f0456019a06dc4e100c9016e02d854f00f5017602e854f00f9001e0038c1a81b3001c09c40b9800e02e206ac0071321033e00381828197001c2b240bf800e051205bc007183d02c6003815e8153001c1a540a7800e04c2051c0070275026e00383648133001c8284097800e2342049c0071e290236003902e8117001c4614087800e23d203ec00717cd01ee0038b7c80f3001c58f4067800e29d202fc00715a101760038bbc80b7001c5b34059800e2a3202ac00714b5014e0038b3480a3001c5c84047800e3092021c00717c500fe0038bfe806f001c608402d800e2d2a015c0071449009e0038a368047001c611401d800e2a8a009c00715e50036003813b0b15001e35d881b0efa001c0a78221206e001c0388026800f001c00685310045003600380090026014c032813d1b323dec2c785f903f60a1c9798107029614c421c891a800f004c0328071000e003400e83bd027a163c31385f1047204fc47181070296140a00ec013000e00342f1802d0026001c00685e30c5200ac029823501ea016c2bc8054801b001c00986bb10421edc032800d07be14f400e802d0bea02a40b08bf11826260491a845b023e14340ab8441214a01e423f401d87be1b24009813d0b1e17e42f8815b047220a447c88e3018a3fe409e82390026366401f84eb0a863f0a003c013000e1b241ef8023027a163c2fc85f102b608e447c80d501b215b415640078026008c00386b30bf2189c8604013803a004c01b80cf004500de009800d02c2003400986bb10361e3c91a811f008e064c60b8c7d15290076009801d005b1aec41086ef00ca001c0068c1917a62a547f38b86803b004c35d881b0efa003400e833d005a143408f835b02c100b601b80a3005900de00e869500a6004c00686bb06c609b435688210dde019422784330bda18cc60c923f17a500b61ef8058803b004c029800700120d8c4509223003a0fb40cc810f071e474482591870146179200ed22300a61acc2868141071e17fa009c8a1244601c41de813d0bf2088411c8d49011a0424003c0370026001c04d800d135e004e02980070d76206c3fb877d006e04742fc85f100e202c45788aef06d62b7a003c05300e214f42988007245a14c429e8053005e1aec40d877d076600dc038814f0442024c0098007029e01c4016801d017e03341a6825309fe04542dc812c806f014c0338221029e019c110803700a20ef4021805c806f019c11080510c52017c11a88d300f6398443e80a3006e47b203dc07d00cf0ef435d881b0efa003481b816080a30ef400688e700cd00fe0ad82ad047204f2013c16315a5008e645800d80f6488c01f814f00e2008c0138051001a153c02d8ae2801b019402886bb10361f9c01192570d161a142bf8027046a00fc0a786290f1e0f7c2d08fc9023e143441e9217032645ec14c82dd001a1882028c027007e053c1ef805100eb028c02cc14103810146028850d023e019435d881b0efa1f9c038802324ae3bfc345810080a31aec40d87e70046110492d80510a7a0b42028c0270d66029c35d881b0fce008c22085a50d1615fc038925b15de009c01f814f10421bbc3be92230b421acc0328c5d089e20f4219835b023e161c03a80cf0ac6493406d826b0bfe1ab42f68633247e308201fc02304421aec40d87e70131008e01385a10046111c35d881b0fce1df41ab83ab007e014402e82210b5a36dc1fb80fd088222fc356810b00b1017619584ed00ce4b2402e827e80a300b4011802706ae111c2d0806700873174157403f8046009c223823506ae009c011862900be111c1eb80510cc2168403382af23da04dc167803680470d5c2d0803f0d76206c3f3877d00460d240218bdd24b61104286811f20762b4a021c02306921aec41086ef10361e3c3be8ad30086009c1ef805115a622b481d822102b9008e01380510cc21acc043802301162f72011c6bb10361f9c01385a100e22b4c4568065088614f43598023044e08bc2b781a1177e23144b3869d01bd021e35d881b0fce36dc110828315a61aec40d87e724b611042c186bb103620642d086b3004e008c92f869d177d0166190869680a312145f085f5008729cc5ec4027804e111c043809700e2010c02c8051056e2b8a028c087004e111c35d881b012e010c02c80510c4a1b4c3be8f7d0249014603883b300a224745448e61133d016603883b30d76206c3be802f234a0494577404380e2025c01384470d76206c02c87df0085025e0438027088e1aec40d87e71032160c92d8db70882088496285f5012e016451c8a9b0d36497a04bc087004e0cdc22383b30d76206c3f38db7044208040a74087810e2a8405b8097010e1aec40d877d0fce40ec08f8537153902de04b8027088e021c0178a73019602da069c4e900c9032e54784e714ed02de01384470d76208437786650c66021c33582e9005e16840658117016d032e01384470766021c35d88210f6e0de420186ad04da165400085ed04c6114403287590eea0c640748480812f01c451c8087804e111c35d881b0fee1f9c02c87df010e025c03883b3005e2bbc07e925b0c6e18d4576826d00024a344f18757093a10ac3de8486812f1aec40d87df0219021e0138071088e) (q (ReplayFast.packedGroup 6 0x3ac00780972346119c01185750af9002608f850b002600140038011000614f485280d50bf20a542f880eb0011008e2a18154802700142fc801300460a642f880b7012e16241e04019800a06c42da850c8023001c00285f90006151c2a5825f1b7200d40198073055e0ac499286c901aa06f489390ab239a17c4004c097011a01ba003c0050012112c11085f9000e041c0118013003a0d0414e80a1008d001e1468003000a002422580111e0a06cc00c86cb198615ec2bc800702d500662db8004802300142fc854b009623ac1468005089617c40084009800a488c2fc801b000600b428680190b7600bc018819b21a2097c0dc90ab1ff6031406190e91c0623e429e807f01aa03c40498008805f001491192f2805b488c09792f3000b001405440218c52014a003cf8f0a8900160388013000e010c0b380050056068404c80550e55001600280c1000e010c02a81670e550016015853d07be0014003800300860084023816702ca01943d987b90fce203c96b925b0cca016405b401580360142006c103200d001600a85f50036003401580050182001c36b80a301ea008c016805b006e00f4023402d801a00ba00ac00d0006005405b400d805600141ef853d001a008600d800301260fe404d80f100c50036001802b000a14f401680b104da0de406080070a1a110402185f5008e1cac11380a7007e044c034822f01aa1144356816500ba0484071875704c200041108c5d107a493404380210bda18cc00680230b0e1942010c3df0036000c34a85970b2a07cc12f802100ae043a02ed03b0fd21e0440487eb0cca16943198fce805b000c01580050a7a00fc043801b00a2035406081a108a2001c08f903b0f021dec3f586ef0f0a3424016804302ce026402392d7016e1ab4688826d02ca319202cc0230c660162002c01d00ba000c053801b00a20304003822b206e1e04377876f008e0c4c07c82c50cd60014395405d800617d405840598c52029202ac01d000e08ac060403d8682491c0018cc30882496c3f287ed0fde1f9c81187b90f3e201c11e8065022e19ac086854102e600f41f481e70811014e001854518a649ba00dc01b015100e62a78042805f000c02e401581c20172006c583001a19943028807093a398a006c4a30ff100267528cd7119a05ec16c8de0800701c429880090a66000c003800d002a047c2868441005e153c571805300b1005600185330012001c00680150106153c017c07900be049c0334015800614cc00381670085002629980090055000e29980030a6217e405184fb001a143429a85b901aa00e400a80f1001200bc942829302363ab402c81f500a900e629980030a6a035429885f9014613ec0068e7300120f640dd843721320202017cde719be05ec75640279aea3a240d48de6800717e40014011816e02d404b8275010a0042001c5330a1614c405184fb1ce604bc0a18003001a009c01785b1051a4bcc01c8daf0a49009e1458002802b03c405f8eac800714cc01580d1028614cc2fc853109f6028c285811f000617c404b8cfc800714cc2fc800d014613ec14a80230be202dc2c480eb012e000c0098f6119fe40ec0808c5f0f0100362998015004e047400a83b3004e17e4298827b0be2025c0064015802a01ec0a0802a80f70054013844d0a19005601380150056472428681690d5e16bc34b4015802a04bc015403980f63cea00ac0270bf21abc00a80391b32163c0a88627116a07ec11083030a62041c072843909f6028c05d807b99be04047a14039804e17e408f85310046005401380710d5e010c27d80a32446032c2a7807b00b200e48f581fb0f020a74788876f09520b02013c0710a6600540038027023e14c402181670a9e020e02c889315c5009e2998531002a001c28680710882020c01380590e56153c06f40838a6201c406780070456001c28684410e55015e1e8908b04e20e1c196838f00ae0b5203fc6ad0b2a189c8b083030926416a025c4930a9500be04780951ae6022a00dc53d0a7601c4017804b076600ac00d920d07c63e9c07d8193231a004a025c02f0a760804015402f8a7600bc1488327066a00ac07d838d03ba012c200402f8a620a44017833506560cdc038853b0daa15f427f8e450986033405780b307e21b248ad85f101b100be03f853b064e0cd4195833700e2020c05c80970bba00bc31380e9039e18ec014853101de431205cc12501720a447a782930b6a338c07e8f3e81730cd419b8291052616d48fb8ce3010b3cfc0808f46810746e4094923880ff14ec05b8071000e004c195853b0036021400e404b8daa01fc91683b3040240c42b380b28037047c29d801b005614ec298919107b214f494281bb214a02e200dc11f0a1a006c36a857d02561b5408f853b0afa020c575804a824b4c0c092412b9a66151200dc11f00361432025d1910055006e08f81252322015c00d86d51efa46ec7fc920d018a0ecc02541258a7600aa08dcd751e320af476b41199ca605d4756406588fa019208bc48300c9045622a80648227114c032410d88ae0192085c45900c9042623a8064820311dc03240ff88f2019207ec47b00c9038622d8064804300841ba40d781c2410a03ec11900f902be06b80ae800b11d400240fb80360dea079c071022503a62c7814881cb163c0a540af819a02ba002c0e50009) (ReplayFast.packedGroup 5 0x2692009c0050022110400780170a7e14ec00180130d5217ec26e85fd2602009c00a801d125e2e9c9a64015804600540f44027800a000c00885f71d9e142c29f8de71bc602cc07f834d1899008e5098ba71369007600285fb000600442fb8ecf0a16110400780170a76007c00e802301a62832011c0050bf60044285800f0a7e000c0448ed70166048c1158864803f0014008850b001e005c29f853b00062b8c069802301664294013885a802700142fd8005002603cc00b8003002217dc7678441001e14ec00f8029005626d45748ad903d60384754402b80562cf4509817d17dd00ae09388930246271a014cae31666049c6014023800a0464044401f800a004c35f8017000600442fb8ecf0a161104007853b003a28340698f4302e23b5c37580e1029a26b200ec1470246379c6f1889301a613dc03e40158246051a009c0050a7e003c00180110bee3b3c285853b0bfa091c0248013002a03844344015a58e25ba009cdf91afe06ac7614011800a003c00b853f0a76000c36186bf0bee004c1a6928505260a34055801507ae006401282810bfa14341fd8411015a427402680c3236601ac7d692c1235a18042a58613013a007c000801105e6007200dc01b1229007e00f801b048d007e06d8165151500767568e891aea3b5c06b8f0a803728fc5168a6d14d605f44cb40198bf6001200ac00500260a4c9664013800a14ec2fe84fb000a17dc361800f002e14fc001804f02d5003e00286cf0d8614fc68383fb001d004679f8f4f02123d1a007c0050bfa14ec27d80050022000c00786c30bee1afc00b816b109211ba008c0050a7e000c91680b2801f00141ec91af000a17dc00186bf0d860f64285922f0a7e1b3c68380b30052004471e800e80230014001853f07b2142c91780b30b6a1afc00b817104821d72007c0050d9e007a004c5f70009001e2fe8005805600e40028043010e00dc2fc804702ca14f406a8005000e442c1ef862f000608342bc90d10a8e0854852916120c2142c0368080800f01c400a802b000a001c00481590882163c313916100e6488c2fc801b0006010c00e803f008e05947b78dfd1012024c3da905b02de02da004c007000a488c2fc801b000600440cd821500121b240d980730b7a4584054853d01aa429400787f101e20a442f8909106ce3b3c04b80b5016201da004c0a924460014008819b042a002400380730b7a1b2c00981c10af245142a280c70929003e002801b052a0a041fd85f121d20e7c0074013800e00149118011033608541b740098d8a14f400292230022066c10a80070032070408f80130012142c00190a501aa00142fc801b0be2))) (q (ReplayFast.packedGroup 4 0x3b4000806125fa081431c87071ca6045408180bc802f001400b85f7003b47148d38544802f3d0c034850b1e7605ac9428017241e0a341498d7505023ab472980dd1dae046c78c80450002071c1728639021612a4805401b9d5a006c66f817302f649ac6f3850b022205ac82a85271b11006e0028173003604646f3804d23ae3c649428d75241e03740018e530a163cec02285f705020a3405580011dae3d0c102863905ca22e4214810b01ee097200dc0050a6600140b9853b069a4bf42fd80ec802f000c89880c3241d004e00285fd0025005629f8004802701c40078c950026110400c8c07181e2dfc571827d19e62a3c1ef8075001e0014009801915c6301c6078c5d0a7e20f484a844116fe09f46798a8f000600543f392d724b630240108c0a802b003c002897717d22dfc47087871a12027c59b4013800a303c00c8c0709f609f45e581671e4d004629d8004801f00141e38011001e004c928800500261b3c1eb91af05a61092009c0050d9e369400280130a76001c27d4013800a003c00b853f0026005400d85fd004e247c51a81231341006e002853f003617f448f401b800a003c00b853b000603cc5248a7f151628d40be89a0802b00140098003001e005c29f853b002a325c00d4015800a004c007853f0a76009c09a801f0246) (q (ReplayFast.packedGroup 3 0x3852007c00f001200544c3400f801a00240088b43001e000c5fb400f8f2e004a006c00d0006003a006c00d002a006a006c00d002d007e069801e801b0024006401f89f60002006c1530a1e003407083471c9d007600a84fb048e0002007c00f16e5006e007894c800b1b0c0024017801e2c0a006c00f17150006002853f000a003c004801d1e8614ec001801b1d5a00040d081ed01c224ea000c00119be3ab407380171bce00ec00d800d1d120414803400d8036000c75680170002337c0738de7007642940068e5280030014004801d1e8601a429d8003002e379c1a69285051a0a4c6ba85fb05023b5c78c8ead0082) (ReplayFast.packedGroup 2 0x280110006005400c8007000201c42a380910049001e000807101920092000c003002a002c007800d00120044009801b03ea007428780e1002e001c0098b4901a600043bb8ea8803b004400380030026007c5fe401b8022001c00e401782a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36344 : (runProg 6 (evenMask 217) (s36344,get4 s36344 0) p36344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h63 h64 h80 h84 h93 h100 h102 h106 h108 h109 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z784,(R (R Z5028 u63 63) u127 127),Z784,Z784⟩,⟨(R (R Z1605 u93 93) u127 127),Z5838,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2719,Z7164,Z2719,Z2719⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4249 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5283,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6771,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2924,Z7325,Z2924,Z2924⟩⟩,⟨⟨Z387,Z4744,Z387,Z387⟩,⟨(R u71 Z1169 71),Z5440,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u102 102),Z6882,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3359,Z7613,Z3359,Z3359⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4893 u63 63) u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1363 u28 28),Z5638,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),Z7019,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R Z5053 u63 63) u127 127),Z864,Z864⟩,⟨(R Z1656 u80 80),(R (R Z5870 u63 63) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2770 u125 125),(R Z7199 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z287,Z4447,Z287,Z287⟩,⟨Z1046,(R (R Z5311 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u46 Z1933 46),Z6794,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3032 57),(R (R Z7434 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z443,Z4782,Z443,Z443⟩,⟨(R u84 Z1209 84),(R (R (R Z5463 u63 63) u102 102) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2221 108),(R Z6902 u80 80),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3417,Z7700,Z3417,Z3417⟩⟩,⟨⟨Z652,Z4934,Z652,Z652⟩,⟨Z1389,(R Z5691 u100 100),Z1389,Z1389⟩,⟨Z2560,Z7056,Z2560,Z2560⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3974,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),Z5213,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1712,Z6732,Z1712,Z1712⟩,⟨Z2838,Z7231,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z319 71),(R Z4542 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5352 u100 100) u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6818,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z7467 u80 80),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u106 Z484 106),Z4829,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5499,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6922 u28 28),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3470,(R Z7748 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4960,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u84 Z1434 84),(R Z5732 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2625,Z7084,Z2625,Z2625⟩,Z3666⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,⟨(R Z941 u20 20),(R Z5249 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1788,Z6750,Z1788,Z1788⟩,⟨Z2878,Z7262,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4672 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z5401,Z1129,Z1129⟩,⟨Z2041,(R Z6845 u28 28),Z2041,Z2041⟩,⟨Z3321,Z7549,Z3321,Z3321⟩⟩,⟨⟨Z523,(R Z4855 u102 102),Z523,Z523⟩,⟨Z1315,(R Z5603 u102 102),Z1315,Z1315⟩,⟨(R u109 Z2428 109),(R Z6961 u28 28),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3517,Z7811,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),(R Z4993 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1547 u93 93),(R (R (R Z5751 u63 63) u102 102) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2652,(R Z7128 u28 28),Z2652,Z2652⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5039,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5846 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7178 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4306,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z5294,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1894,(R Z6779 u80 80),Z1894,Z1894⟩,⟨(R u57 Z2945 57),(R Z7357 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4748,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1175 71),(R Z5448 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z6887,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3376,(R Z7645 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u108 Z582 108),Z4898,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1369,Z5643,Z1369,Z1369⟩,⟨(R u57 Z2518 57),Z7041,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z881,Z5195,Z881,Z881⟩,⟨(R u1 Z1663 1),Z6714,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2807 126),Z7210,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4462,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1062,Z5320,Z1062,Z1062⟩,⟨(R u46 Z1942 46),Z6798,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3048 121),(R (R Z7446 u28 28) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z465 u42 42),Z4793,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1217,Z5478,Z1217,Z1217⟩,⟨(R u108 Z2225 108),Z6906,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3425,Z7713,Z3425,Z3425⟩⟩,⟨⟨Z657,Z4939,Z657,Z657⟩,⟨Z1393,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1393,Z1393⟩,⟨(R (R Z2584 u52 52) u58 58),Z7063,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4002 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),Z5219,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1734 u42 42),Z6736,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2851 u63 63),Z7243,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4551 u63 63) u102 102) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,(R Z5366 u102 102),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z6828,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3208 126),(R Z7478 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,Z4835,Z493,Z493⟩,⟨(R u121 Z1265 121),(R (R Z5507 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6931,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3475,(R Z7754 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4965 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1443,(R Z5736 u102 102),Z1443,Z1443⟩,⟨(R Z2634 u52 52),(R Z7097 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4112,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1805,(R Z6754 u28 28),Z1805,Z1805⟩,⟨(R (R Z2901 u52 52) u54 54),Z7271,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z340 7),Z4698,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z5409,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,Z6851,Z2047,Z2047⟩,⟨Z3327,Z7581,Z3327,Z3327⟩⟩,⟨⟨Z540,Z4869,Z540,Z540⟩,⟨Z1326,(R (R (R Z5607 u63 63) u102 102) u127 127),Z1326,Z1326⟩,⟨(R u109 Z2438 109),(R Z6982 u28 28),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3524⟩,⟨⟨Z770,(R (R (R Z5001 u63 63) u100 100) u127 127),Z770,Z770⟩,⟨(R u29 Z1556 29),(R (R Z5801 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2658,(R Z7136 u28 28),Z2658,Z2658⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z5043,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1637,(R (R Z5852 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2755,(R Z7189 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4347,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5300,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u109 Z1911 109),(R (R Z6783 u28 28) u80 80),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u121 Z2955 121),(R Z7414 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4769,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1191,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1191,Z1191⟩,⟨Z2204,(R Z6891 u28 28),Z2204,Z2204⟩,⟨Z3384,Z7662,Z3384,Z3384⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4903 u63 63) u127 127),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1374,(R (R Z5652 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u121 Z2541 121),Z7045,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),Z5201,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1675 1),Z6719,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2821 u102 102),Z7219,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4472 u100 100) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1074 u93 93),(R Z5340 u100 100),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1984 7),(R Z6808 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3069 u127 127),(R (R Z7452 u28 28) u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4801 u100 100),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1222,Z5490,Z1222,Z1222⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6910,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3433,(R Z7735 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z683,Z4946,Z683,Z683⟩,⟨Z1424,(R Z5705 u100 100),Z1424,Z1424⟩,⟨(R u116 Z2590 116),(R Z7070 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,Z5238,Z910,Z910⟩,⟨Z1765,Z6740,Z1765,Z1765⟩,⟨Z2863,(R Z7251 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z328 71),Z4614,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,(R Z5371 u102 102),Z1112,Z1112⟩,⟨(R u71 Z2021 71),Z6832,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3304 126),(R Z7502 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z500,(R Z4842 u100 100),Z500,Z500⟩,⟨(R u121 Z1277 121),(R Z5592 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6936 u28 28) u80 80),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3493,Z7769,Z3493,Z3493⟩⟩,⟨⟨(R u7 Z720 7),Z4984,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5741 u102 102),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u116 Z2642 116),Z7106,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4218,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),(R Z5263 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1816 u100 100),Z6758,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2910 116),(R Z7294 u80 80),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4716,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R (R Z5416 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,Z6858,Z2053,Z2053⟩,⟨Z3337,(R Z7591 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z545,Z4885,Z545,Z545⟩,⟨(R Z1337 u122 122),Z5622,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2463,(R Z6994 u28 28),Z2463,Z2463⟩,Z3545⟩,⟨⟨Z775,(R Z5008 u102 102),Z775,Z775⟩,⟨(R u29 Z1565 29),(R (R Z5806 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7145,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5049,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1650,(R (R Z5861 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2764,(R Z7194 u80 80),Z2764,Z2764⟩⟩,⟨⟨Z268,(R Z4423 u100 100),Z268,Z268⟩,⟨Z1023,Z5305,Z1023,Z1023⟩,⟨(R u46 Z1926 46),(R Z6787 u80 80),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3018,(R Z7422 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4778,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),(R Z5459 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2212 u44 44),Z6895,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3390,(R Z7692 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u109 Z629 109),Z4928,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1384,(R (R (R (R Z5662 u63 63) u100 100) u102 102) u127 127),Z1384,Z1384⟩,⟨(R u121 Z2548 121),Z7050,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3939,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R (R Z5207 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1698 65),Z6724,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2829,Z7226,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z315 7),(R Z4518 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5346,Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6812,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7460 u80 80),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z480,Z4809,Z480,Z480⟩,⟨Z1228,Z5494,Z1228,Z1228⟩,⟨(R u108 Z2275 108),Z6918,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3443,(R Z7742 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4951 u63 63) u127 127),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u84 Z1429 84),(R Z5720 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 Z2602 116),(R Z7074 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4046 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z5244,Z932,Z932⟩,⟨Z1771,Z6745,Z1771,Z1771⟩,⟨Z2874,Z7257,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z332 71),Z4662,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,Z5387,Z1125,Z1125⟩,⟨Z2033,(R Z6840 u28 28),Z2033,Z2033⟩,⟨Z3317,Z7531,Z3317,Z3317⟩⟩,⟨⟨Z515,(R Z4850 u102 102),Z515,Z515⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5597 u63 63) u100 100) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2423 u45 45),(R Z6941 u80 80),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3501,Z7782,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),Z4988,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1542 126),(R (R (R Z5746 u63 63) u102 102) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2646 116),(R Z7118 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3753⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4244,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),Z5279,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,(R Z6764 u80 80),Z1825,Z1825⟩,⟨Z2920,(R Z7300 u80 80),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z366 71),Z4735,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z5434,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,Z6866,Z2076,Z2076⟩,⟨Z3352,Z7600,Z3352,Z3352⟩⟩,⟨⟨Z551,Z4889,Z551,Z551⟩,⟨Z1341,Z5634,Z1341,Z1341⟩,⟨(R u108 Z2486 108),Z7001,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3550⟩,⟨⟨Z780,Z5023,Z780,Z780⟩,⟨(R (R Z1601 u93 93) u127 127),Z5811,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7153,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5036,Z811,Z811⟩,⟨Z1606,Z5840,Z1606,Z1606⟩,⟨Z2735,Z7166,Z2735,Z2735⟩⟩,⟨⟨(R u84 Z184 84),Z4253,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1007 84),(R (R Z5284 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6772,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2928,Z7346,Z2928,Z2928⟩⟩,⟨⟨(R u1 Z389 1),Z4745,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R (R Z5442 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u100 100),Z6884,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3372,Z7615,Z3372,Z3372⟩⟩,⟨⟨Z575,Z4894,Z575,Z575⟩,⟨(R Z1364 u28 28),Z5639,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),Z7028,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z869,(R (R Z5055 u63 63) u127 127),Z869,Z869⟩,⟨(R Z1657 u80 80),(R (R Z5871 u63 63) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2771 u125 125),Z7203,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z290,Z4453,Z290,Z290⟩,⟨Z1050,(R (R Z5312 u63 63) u127 127),Z1050,Z1050⟩,⟨(R u46 Z1935 46),Z6795,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3033 57),(R Z7437 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z452,(R (R Z4783 u63 63) u127 127),Z452,Z452⟩,⟨Z1210,Z5474,Z1210,Z1210⟩,⟨(R u108 Z2222 108),Z6903,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3418,Z7705,Z3418,Z3418⟩⟩,⟨⟨Z653,Z4935,Z653,Z653⟩,⟨Z1390,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1390,Z1390⟩,⟨Z2570,(R Z7058 u28 28),Z2570,Z2570⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3976,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),Z5215,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1715,(R Z6733 u80 80),Z1715,Z1715⟩,⟨Z2848,Z7237,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z320 71),(R Z4548 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5357 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z6821,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7469 u80 80),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u106 Z485 106),Z4832,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1244 57),(R (R Z5502 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u109 Z2336 109),Z6923,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3471,(R Z7749 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z705,Z4961,Z705,Z705⟩,⟨(R u84 Z1435 84),(R Z5733 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2629,Z7088,Z2629,Z2629⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4094,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R Z5251 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1789,Z6751,Z1789,Z1789⟩,⟨Z2888,Z7265,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z337 7),Z4679,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R (R Z5402 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,(R Z6847 u28 28),Z2042,Z2042⟩,⟨Z3323,(R Z7568 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z525,(R Z4856 u102 102),Z525,Z525⟩,⟨Z1317,(R Z5604 u102 102),Z1317,Z1317⟩,⟨(R u109 Z2429 109),Z6964,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3519⟩,⟨⟨(R u71 Z751 71),(R Z4995 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,(R (R (R Z5752 u63 63) u102 102) u127 127),Z1553,Z1553⟩,⟨Z2655,(R Z7130 u28 28),Z2655,Z2655⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3829,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z825 1),Z5040,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5849 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7179,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4310 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5295,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1897 u45 45),(R Z6780 u80 80),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2946 57),(R Z7402 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4749,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5449 u100 100),Z1182,Z1182⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6888,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3378,(R Z7647 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4900 u63 63) u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1370,(R (R Z5646 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u57 Z2524 57),Z7042,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R Z5196 u100 100),Z882,Z882⟩,⟨(R u1 Z1666 1),Z6715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2809 126),Z7212,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4465 u63 63) u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1070 u93 93),Z5321,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1947 u54 54),Z6799,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3058 121),(R (R Z7447 u28 28) u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4794,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u84 Z1219 84),(R (R Z5480 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2233,(R Z6907 u28 28),Z2233,Z2233⟩,⟨Z3427,Z7715,Z3427,Z3427⟩⟩,⟨⟨Z663,(R Z4941 u102 102),Z663,Z663⟩,⟨Z1421,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1421,Z1421⟩,⟨(R (R Z2585 u54 54) u58 58),Z7065,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4006 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R (R Z5221 u63 63) u127 127),Z907,Z907⟩,⟨(R u106 Z1746 106),Z6737,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2852,(R Z7248 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z325 71),Z4594,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1107,(R Z5367 u102 102),Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R Z6829 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7482 u80 80),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z496,Z4836,Z496,Z496⟩,⟨(R u121 Z1270 121),(R (R Z5508 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z6932 u80 80),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3488,(R Z7758 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z714 7),(R Z4979 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u29 Z1461 29),(R (R (R Z5737 u63 63) u102 102) u127 127),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2635 u52 52),Z7099,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4116,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),(R Z5259 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1813 u100 100),Z6755,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7273,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4702,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z5410,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,Z6853,Z2048,Z2048⟩,⟨Z3328,(R Z7588 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z541,Z4872,Z541,Z541⟩,⟨Z1328,Z5619,Z1328,Z1328⟩,⟨(R u109 Z2440 109),Z6987,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3528⟩,⟨⟨Z771,(R Z5003 u102 102),Z771,Z771⟩,⟨Z1558,Z5802,Z1558,Z1558⟩,⟨Z2659,Z7138,Z2659,Z2659⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5044,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1639,(R (R Z5856 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2757,(R Z7191 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4350,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5301,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u109 Z1914 109),(R Z6784 u80 80),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u121 Z2957 121),(R Z7415 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4772 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,(R Z5455 u102 102),Z1197,Z1197⟩,⟨Z2207,Z6892,Z2207,Z2207⟩,⟨Z3385,(R Z7688 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z599,Z4921,Z599,Z599⟩,⟨Z1375,(R (R Z5656 u100 100) u102 102),Z1375,Z1375⟩,⟨(R u121 Z2542 121),Z7046,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),Z5203,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1689 65),Z6720,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2825,Z7220,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z309 7),(R Z4477 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1075 u93 93),(R Z5341 u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1986 7),Z6809,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z7454 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z477,(R Z4802 u102 102),Z477,Z477⟩,⟨Z1223,Z5491,Z1223,Z1223⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6912,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3434,(R Z7736 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z684,Z4947,Z684,Z684⟩,⟨(R u84 Z1425 84),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2596,(R Z7071 u80 80),Z2596,Z2596⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4030,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,Z5240,Z915,Z915⟩,⟨Z1767,Z6741,Z1767,Z1767⟩,⟨Z2864,(R Z7252 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4618 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,(R (R (R Z5372 u63 63) u102 102) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z6834,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3305 126),(R Z7512 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z503,(R Z4845 u100 100),Z503,Z503⟩,⟨(R Z1282 u93 93),(R Z5593 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6937 u80 80),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3495,Z7771,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z722 7),Z4985,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R Z5742 u63 63) u102 102) u127 127),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u116 Z2643 116),Z7107,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3722⟩⟩,⟨⟨⟨Z141,Z4226,Z141,Z141⟩,⟨(R u84 Z998 84),(R Z5265 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1817,Z6759,Z1817,Z1817⟩,⟨(R u116 Z2911 116),(R Z7295 u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4731 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R (R Z5417 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,Z6860,Z2054,Z2054⟩,⟨Z3339,(R Z7592 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z546,Z4886,Z546,Z546⟩,⟨(R Z1338 u122 122),(R (R Z5624 u63 63) u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 Z2469 46),(R Z6995 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3546⟩,⟨⟨Z776,(R Z5009 u102 102),Z776,Z776⟩,⟨Z1584,Z5807,Z1584,Z1584⟩,⟨(R u116 Z2697 116),Z7147,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R Z5050 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1653 u80 80),(R (R Z5862 u63 63) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2766 u125 125),(R Z7195 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z269,(R Z4426 u102 102),Z269,Z269⟩,⟨(R u29 Z1025 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1928,(R Z6788 u80 80),Z1928,Z1928⟩,⟨(R u57 Z3020 57),(R Z7427 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4779,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),(R Z5460 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2213 u44 44),Z6896,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3412,(R Z7694 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u109 Z632 109),Z4931,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1385,(R Z5676 u100 100),Z1385,Z1385⟩,⟨(R u121 Z2550 121),Z7052,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3947,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,Z5209,Z897,Z897⟩,⟨(R u65 Z1701 65),Z6726,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2831,Z7227,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z316 7),(R Z4526 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,Z5347,Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6813,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7461 u80 80),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z481 106),Z4810,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1232,Z5495,Z1232,Z1232⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6919,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3445,(R Z7743 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4955 u102 102),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u84 Z1431 84),(R Z5721 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2605,(R Z7075 u80 80),Z2605,Z2605⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4060,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,Z5245,Z935,Z935⟩,⟨Z1773,Z6747,Z1773,Z1773⟩,⟨(R Z2875 u127 127),Z7258,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4666,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,(R (R Z5389 u63 63) u127 127),Z1126,Z1126⟩,⟨Z2035,(R Z6841 u28 28),Z2035,Z2035⟩,⟨Z3318,Z7534,Z3318,Z3318⟩⟩,⟨⟨Z518,(R Z4852 u102 102),Z518,Z518⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5599 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z6945 u80 80),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3503,Z7790,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),Z4989,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1544 126),(R Z5748 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2647 116),Z7120,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3754⟩⟩,⟨⟨⟨Z163,Z4245,Z163,Z163⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5280,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1831,Z6766,Z1831,Z1831⟩,⟨(R u116 Z2921 116),(R Z7302 u80 80),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4739 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),Z5436,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6869,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3353,Z7605,Z3353,Z3353⟩⟩,⟨⟨Z557,Z4890,Z557,Z557⟩,⟨Z1355,Z5635,Z1355,Z1355⟩,⟨(R u108 Z2497 108),Z7002,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3563⟩,⟨⟨Z781,Z5024,Z781,Z781⟩,⟨(R (R Z1602 u93 93) u127 127),Z5814,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7155,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z5037,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,Z5841,Z1614,Z1614⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7173 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z189 u100 100),Z4255,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1008 84),Z5292,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,Z6774,Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z7355 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4746,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R (R Z5443 u100 100) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6885,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3373,(R Z7633 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u108 Z576 108),Z4895,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1365 u28 28),Z5640,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2515 57),Z7037,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,(R (R Z5056 u63 63) u127 127),Z871,Z871⟩,⟨(R Z1658 u80 80),(R (R Z5872 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u126 Z2800 126),Z7204,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z294,Z4455,Z294,Z294⟩,⟨Z1053,(R Z5316 u102 102),Z1053,Z1053⟩,⟨Z1937,(R Z6796 u28 28),Z1937,Z1937⟩,⟨(R u57 Z3034 57),(R (R Z7444 u28 28) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z454,(R Z4788 u102 102),Z454,Z454⟩,⟨Z1212,Z5475,Z1212,Z1212⟩,⟨(R u108 Z2223 108),Z6904,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3422,Z7707,Z3422,Z3422⟩⟩,⟨⟨Z654,(R (R Z4936 u63 63) u127 127),Z654,Z654⟩,⟨Z1391,(R Z5695 u100 100),Z1391,Z1391⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7059,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3982,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),Z5216,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1724,Z6734,Z1724,Z1724⟩,⟨(R Z2849 u63 63),(R Z7238 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4549 u63 63) u102 102) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5362 u63 63) u100 100) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z6822,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3201 126),(R Z7471 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u106 Z486 106),Z4833,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5505 u63 63) u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6925,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3472,(R Z7751 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),Z4962,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1437 84),(R Z5734 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2632,Z7090,Z2632,Z2632⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4100,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z5252 u100 100),Z943,Z943⟩,⟨Z1790,Z6752,Z1790,Z1790⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7267,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4686,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5403,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2043,Z6848,Z2043,Z2043⟩,⟨Z3325,(R Z7578 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z535,(R Z4857 u102 102),Z535,Z535⟩,⟨Z1320,(R Z5605 u102 102),Z1320,Z1320⟩,⟨(R u109 Z2431 109),Z6965,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3521⟩,⟨⟨Z764,(R Z4997 u100 100),Z764,Z764⟩,⟨(R u29 Z1554 29),Z5796,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2656,(R Z7131 u28 28),Z2656,Z2656⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R (R Z5041 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1633,Z5850,Z1633,Z1633⟩,⟨Z2746,Z7183,Z2746,Z2746⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4311 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5296,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u109 Z1908 109),(R Z6781 u80 80),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z2947 57),(R Z7406 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4750 u63 63) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1184,(R Z5450 u100 100),Z1184,Z1184⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z6889,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨Z3380,(R Z7651 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u108 Z588 108),Z4901,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1372,(R (R Z5649 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u121 Z2535 121),(R Z7043 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,(R Z5197 u102 102),Z883,Z883⟩,⟨(R u1 Z1672 1),(R Z6716 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2813 126),(R Z7217 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4466 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,Z5324,Z1072,Z1072⟩,⟨Z1977,Z6801,Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R (R Z7448 u28 28) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z472,Z4796,Z472,Z472⟩,⟨(R u84 Z1220 84),Z5488,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2234,Z6908,Z2234,Z2234⟩,⟨Z3428,(R Z7733 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u46 Z667 46),Z4943,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u84 Z1422 84),(R Z5702 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7068 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4014,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R Z5235 u100 100),Z908,Z908⟩,⟨(R u106 Z1758 106),(R Z6738 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2854,(R Z7249 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z326 71),Z4602,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R Z5368 u102 102),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z6830,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3301 126),(R Z7491 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z497,(R (R Z4837 u63 63) u127 127),Z497,Z497⟩,⟨(R u121 Z1271 121),(R (R Z5587 u100 100) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z6933 u80 80),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3489,(R Z7760 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),(R Z4980 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5739 u102 102),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R Z2637 u52 52),Z7100,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4118 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),(R Z5261 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1814 u100 100),Z6756,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2905 116),Z7275,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4707 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R (R Z5411 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2049,Z6856,Z2049,Z2049⟩,⟨Z3333,(R Z7589 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z543,Z4883,Z543,Z543⟩,⟨Z1331,Z5620,Z1331,Z1331⟩,⟨(R Z2452 u127 127),(R Z6992 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3530⟩,⟨⟨Z773,(R Z5006 u102 102),Z773,Z773⟩,⟨Z1559,Z5803,Z1559,Z1559⟩,⟨Z2665,Z7140,Z2665,Z2665⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z5046 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1641,Z5857,Z1641,Z1641⟩,⟨Z2758,(R (R Z7192 u28 28) u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4362,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5302 u63 63) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1920 u102 102),(R Z6785 u80 80),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2962 121),(R Z7416 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4773 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,(R Z5457 u102 102),Z1198,Z1198⟩,⟨Z2209,Z6893,Z2209,Z2209⟩,⟨Z3386,(R Z7689 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z621 u45 45),(R Z4925 u100 100),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1378,(R (R Z5659 u100 100) u102 102),Z1378,Z1378⟩,⟨(R u121 Z2544 121),Z7047,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3927 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z5205,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),(R Z6721 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2826,Z7222,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,Z5343,Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6810,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7455 u80 80),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z478,Z4807,Z478,Z478⟩,⟨(R u84 Z1225 84),Z5492,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6916,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3437,(R Z7740 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z686,Z4949,Z686,Z686⟩,⟨Z1426,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1426,Z1426⟩,⟨(R u116 Z2598 116),(R (R Z7072 u28 28) u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z5242,Z917,Z917⟩,⟨Z1768,Z6742,Z1768,Z1768⟩,⟨(R Z2872 u127 127),(R Z7254 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4651,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,Z5384,Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z6836,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3306 126),(R Z7522 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z509,(R Z4846 u100 100),Z509,Z509⟩,⟨Z1288,(R Z5594 u100 100),Z1288,Z1288⟩,⟨(R u46 (R (R Z2370 u42 42) u45 45) 46),(R Z6939 u80 80),(R u46 (R (R Z2370 u42 42) u45 45) 46),(R u46 (R (R Z2370 u42 42) u45 45) 46)⟩,⟨Z3498,Z7777,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),Z4986,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1539 126),(R Z5743 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 Z2644 116),(R Z7108 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3742⟩⟩,⟨⟨⟨Z156,Z4230,Z156,Z156⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5266 u102 102),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1819,Z6761,Z1819,Z1819⟩,⟨(R u116 Z2916 116),(R (R Z7297 u28 28) u80 80),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4732 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z5431 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,Z6862,Z2055,Z2055⟩,⟨Z3341,(R Z7594 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z547,Z4887,Z547,Z547⟩,⟨(R Z1339 u122 122),Z5632,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6996 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3547⟩,⟨⟨Z777,(R Z5010 u102 102),Z777,Z777⟩,⟨Z1585,Z5808,Z1585,Z1585⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7149,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z5051,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1654,(R (R Z5867 u63 63) u127 127),Z1654,Z1654⟩,⟨(R Z2767 u125 125),(R Z7196 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z270,Z4442,Z270,Z270⟩,⟨(R u29 Z1032 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u46 Z1929 46),(R Z6790 u80 80),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3021 57),(R Z7429 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z436 u105 105),Z4780,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1206,(R Z5461 u102 102),Z1206,Z1206⟩,⟨(R Z2214 u44 44),Z6898,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3413,(R Z7696 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u109 Z638 109),Z4932,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1386,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1386,Z1386⟩,⟨(R u121 Z2551 121),Z7054,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,(R Z5210 u100 100),Z899,Z899⟩,⟨(R u65 Z1704 65),Z6728,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2832,(R Z7228 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z317 7),(R Z4531 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,Z5349,Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6815,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3103 108),(R Z7463 u80 80),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4812 u63 63) u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1235,Z5496,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6920,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3446,(R Z7745 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4957,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1432,(R Z5723 u102 102),Z1432,Z1432⟩,⟨(R Z2611 u122 122),(R Z7077 u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4078 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R (R Z5246 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,Z6748,Z1779,Z1779⟩,⟨(R Z2876 u127 127),Z7259,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z334,(R (R Z4670 u63 63) u127 127),Z334,Z334⟩,⟨Z1127,Z5397,Z1127,Z1127⟩,⟨Z2036,(R Z6842 u28 28),Z2036,Z2036⟩,⟨Z3319,Z7541,Z3319,Z3319⟩⟩,⟨⟨Z519,(R Z4853 u102 102),Z519,Z519⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5601 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2426 u63 63),(R Z6949 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3505,Z7798,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4990 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1545 126),(R (R (R Z5749 u63 63) u102 102) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2649 116),Z7121,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3756⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4246,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),Z5281,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6769 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2922 116),(R Z7310 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4740 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5438,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6875,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3355,Z7607,Z3355,Z3355⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4891,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1358,Z5636,Z1358,Z1358⟩,⟨(R (R Z2504 u80 80) u110 110),Z7011,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3564⟩,⟨⟨Z782,Z5025,Z782,Z782⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5815 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7157,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z5038,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5842 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7175,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4286,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5293,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1893 u45 45),Z6778,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2941 57),(R Z7356 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4747,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1174 71),(R Z5447 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),(R Z6886 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3375,(R Z7644 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4897 u63 63) u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1368,(R (R Z5642 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u57 Z2516 57),Z7039,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z5193,Z873,Z873⟩,⟨Z1659,Z6713,Z1659,Z1659⟩,⟨(R u126 Z2803 126),(R Z7205 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4459,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1056,Z5318,Z1056,Z1056⟩,⟨(R u46 Z1939 46),Z6797,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z3046 121),(R (R Z7445 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4790,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1213 84),Z5476,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2224 108),Z6905,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3424,Z7709,Z3424,Z3424⟩⟩,⟨⟨(R u46 Z656 46),Z4937,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1392,(R Z5696 u100 100),Z1392,Z1392⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7061,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3986,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z905 84),Z5218,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1728,Z6735,Z1728,Z1728⟩,⟨(R Z2850 u63 63),Z7241,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4550 u63 63) u102 102) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,(R Z5364 u102 102),Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z6824,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),(R Z7473 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z487,Z4834,Z487,Z487⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5506,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6927,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3473,(R Z7753 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z710 7),Z4963,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1438 84),(R Z5735 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2633,Z7096,Z2633,Z2633⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4102,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),(R Z5256 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,Z6753,Z1791,Z1791⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7269,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4692 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R (R Z5407 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,Z6849,Z2044,Z2044⟩,⟨Z3326,Z7579,Z3326,Z3326⟩⟩,⟨⟨Z538,(R (R (R Z4858 u63 63) u102 102) u127 127),Z538,Z538⟩,⟨Z1322,(R Z5606 u102 102),Z1322,Z1322⟩,⟨Z2432,(R Z6972 u28 28),Z2432,Z2432⟩,Z3522⟩,⟨⟨Z768,(R Z4998 u100 100),Z768,Z768⟩,⟨(R u29 Z1555 29),Z5800,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2657,(R Z7132 u28 28),Z2657,Z2657⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3831,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5042,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1634,(R (R Z5851 u63 63) u127 127),Z1634,Z1634⟩,⟨Z2748,(R Z7188 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4342,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5297 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1909,(R Z6782 u80 80),Z1909,Z1909⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7413 u28 28) u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z4768,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1186,(R Z5451 u100 100),Z1186,Z1186⟩,⟨Z2189,Z6890,Z2189,Z2189⟩,⟨Z3382,Z7652,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4902 u63 63) u127 127),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1373,(R (R Z5651 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u121 Z2538 121),Z7044,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3895,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z884,Z5199,Z884,Z884⟩,⟨(R u1 Z1674 1),Z6717,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2816 126),Z7218,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4467 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1073 u93 93),(R (R Z5326 u63 63) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1981 7),Z6807,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),(R (R Z7450 u28 28) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4798 u63 63) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1221 84),Z5489,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2241 u105 105),Z6909,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3430,(R Z7734 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u46 Z670 46),Z4945,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1423,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1423,Z1423⟩,⟨(R u116 Z2589 116),(R Z7069 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4022,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R Z5236 u102 102),Z909,Z909⟩,⟨(R (R Z1761 u100 100) u102 102),Z6739,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2855,(R Z7250 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z327 71),Z4610,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1110,(R Z5370 u102 102),Z1110,Z1110⟩,⟨(R u71 Z2019 71),Z6831,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),Z7494,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z499,(R (R Z4838 u100 100) u102 102),Z499,Z499⟩,⟨(R u121 Z1276 121),(R Z5591 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6934 u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3491,(R Z7762 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z719 7),Z4982,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5740 u102 102),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u116 Z2640 116),Z7102,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4210 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z5262 u102 102),Z969,Z969⟩,⟨(R Z1815 u100 100),Z6757,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2909 116),(R Z7293 u80 80),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4712,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R Z5414 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z6857,Z2052,Z2052⟩,⟨Z3335,(R Z7590 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z544,Z4884,Z544,Z544⟩,⟨(R Z1336 u122 122),Z5621,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2454,(R Z6993 u28 28),Z2454,Z2454⟩,Z3531⟩,⟨⟨Z774,(R Z5007 u102 102),Z774,Z774⟩,⟨(R u29 Z1564 29),Z5804,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u116 Z2693 116),Z7142,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z5047,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1643,(R (R Z5859 u63 63) u127 127),Z1643,Z1643⟩,⟨Z2761,(R Z7193 u80 80),Z2761,Z2761⟩⟩,⟨⟨Z247,(R (R Z4366 u63 63) u127 127),Z247,Z247⟩,⟨(R u84 Z1017 84),Z5303,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1925,(R Z6786 u80 80),Z1925,Z1925⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7418 u80 80),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4777,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1202,(R Z5458 u102 102),Z1202,Z1202⟩,⟨(R Z2210 u44 44),Z6894,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3388,(R Z7690 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z626,(R Z4926 u102 102),Z626,Z626⟩,⟨Z1379,(R (R Z5661 u100 100) u102 102),Z1379,Z1379⟩,⟨(R u121 Z2547 121),Z7048,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3931 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),Z5206,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1695 65),Z6723,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2828,Z7224,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4512 u63 63) u100 100) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,Z5345,Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6811,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7456 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z479 106),Z4808,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u84 Z1226 84),(R (R Z5493 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2274 108),(R Z6917 u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3441,(R Z7741 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z695,Z4950,Z695,Z695⟩,⟨(R u84 Z1428 84),(R Z5719 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u116 Z2599 116),(R Z7073 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,Z5243,Z928,Z928⟩,⟨Z1770,Z6743,Z1770,Z1770⟩,⟨(R Z2873 u127 127),(R Z7256 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4654,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,Z5385,Z1124,Z1124⟩,⟨Z2030,(R Z6839 u28 28),Z2030,Z2030⟩,⟨(R Z3315 u127 127),(R Z7526 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z514,(R (R (R Z4848 u63 63) u100 100) u127 127),Z514,Z514⟩,⟨Z1296,(R Z5595 u100 100),Z1296,Z1296⟩,⟨Z2401,(R Z6940 u80 80),Z2401,Z2401⟩,⟨Z3500,Z7781,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),Z4987,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),(R Z5745 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2645 116),Z7111,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3750⟩⟩,⟨⟨⟨Z159,Z4234,Z159,Z159⟩,⟨(R u84 Z1001 84),(R (R (R Z5267 u63 63) u102 102) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,Z6763,Z1822,Z1822⟩,⟨(R u116 Z2917 116),(R Z7298 u80 80),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4734,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z5432 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2064,Z6864,Z2064,Z2064⟩,⟨Z3351,(R Z7596 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z548,(R (R Z4888 u63 63) u127 127),Z548,Z548⟩,⟨(R Z1340 u122 122),Z5633,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 Z2485 108),(R Z7000 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3548⟩,⟨⟨Z779,(R (R (R Z5011 u63 63) u102 102) u127 127),Z779,Z779⟩,⟨(R Z1600 u93 93),(R (R Z5810 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7152,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,Z5052,Z859,Z859⟩,⟨(R Z1655 u80 80),(R (R Z5868 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2769 u125 125),(R Z7197 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z271,Z4444,Z271,Z271⟩,⟨(R u29 Z1038 29),Z5310,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1931,(R Z6792 u80 80),Z1931,Z1931⟩,⟨(R u57 Z3022 57),(R Z7433 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,Z4781,Z440,Z440⟩,⟨(R Z1207 u20 20),(R Z5462 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2220 108),Z6900,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3415,Z7698,Z3415,Z3415⟩⟩,⟨⟨(R Z646 u93 93),Z4933,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1388,(R Z5687 u100 100),Z1388,Z1388⟩,⟨Z2556,Z7055,Z2556,Z2556⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3971 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),(R Z5211 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1706 u105 105),Z6731,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2837,Z7229,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z318 71),(R Z4540 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5351 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6817,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7465 u80 80),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z483,(R Z4827 u102 102),Z483,Z483⟩,⟨(R u57 Z1239 57),(R (R Z5498 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6921,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3469,(R Z7747 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z703 u110 110),Z4959,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1433,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1433,Z1433⟩,⟨Z2613,(R Z7079 u80 80),Z2613,Z2613⟩,Z3665⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,⟨(R Z940 u20 20),(R (R Z5247 u100 100) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1787,(R Z6749 u80 80),Z1787,Z1787⟩,⟨(R Z2877 u127 127),Z7260,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4671 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,Z5398,Z1128,Z1128⟩,⟨Z2038,(R Z6843 u28 28),Z2038,Z2038⟩,⟨Z3320,Z7547,Z3320,Z3320⟩⟩,⟨⟨Z522,(R Z4854 u102 102),Z522,Z522⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5602 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2427 u45 45) u63 63),Z6954,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3506,Z7800,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4991 u100 100) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1546 126),(R Z5750 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2651,Z7123,Z2651,Z2651⟩,Z3757⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4248,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5282,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6770,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2923 116),(R Z7322 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z386 u80 80),Z4742,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1167 71),Z5439,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6877,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3357,Z7609,Z3357,Z3357⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4892,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1361,(R (R Z5637 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2507,Z7017,Z2507,Z2507⟩,Z3566⟩,⟨⟨Z783,Z5026,Z783,Z783⟩,⟨(R Z1604 u127 127),(R (R Z5816 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7158,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36344 ok36344)
