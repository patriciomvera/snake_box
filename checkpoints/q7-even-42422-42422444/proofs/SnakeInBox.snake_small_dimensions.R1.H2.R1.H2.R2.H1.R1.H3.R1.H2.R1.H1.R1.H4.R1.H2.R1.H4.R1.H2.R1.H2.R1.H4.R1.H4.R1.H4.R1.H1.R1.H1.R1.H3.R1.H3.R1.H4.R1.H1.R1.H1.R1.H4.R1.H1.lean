import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s29944 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035911484024651800) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 900819988146356278) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512009) (lf 1130514567479771162) (lf 13490512009) (lf 13490512009)) (node (lf 2056411) (lf 1071957877793341482) (lf 2056411) (lf 2056411))) (node (node (lf 94568470126724) (lf 100066027552796) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449485359) (lf 8855401031261475225664) (lf 7449485359) (lf 7449485359)) (node (lf 1728709) (lf 1130517868430622782) (lf 1728709) (lf 1728709)) (lf 3244321)) (node (node (lf 18143619768341) (lf 7896017206044386557996) (lf 18143619768341) (lf 18143619768341)) (node (lf 100617327796375) (lf 15033172044) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321425) (lf 7674701293364533772296) (lf 15101321425) (lf 15101321425)) (lf 3318163)) (node (node (lf 53328528777241) (lf 7896026217641687826484) (lf 53328528777241) (lf 53328528777241)) (node (lf 7121298999747529801888) (lf 1130480481410842632) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129856929839) (lf 130851816718356) (lf 62129856929839) (lf 62129856929839)) (lf 16643981323))) (node (node (node (lf 1089541) (lf 9150593950447406153752) (lf 1089541) (lf 1089541)) (node (lf 12416589989) (lf 963870382929657910) (lf 12416589989) (lf 12416589989)) (node (lf 14631395522) (lf 1130534359092019232) (lf 14631395522) (lf 14631395522)) (node (lf 3187075) (lf 12752191550) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 8486403079600620503068) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 8855464081656258527296) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16577650887) (lf 16846028880) (lf 16577650887) (lf 16577650887)) (lf 3457325)) (node (node (lf 12416393365) (lf 864785691555921964) (lf 12416393365) (lf 12416393365)) (node (lf 16711622839) (lf 8412724221582542372950) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 7231799293808627335180) (lf 15369789603) (lf 15369789603)) (lf 3457393)) (node (node (lf 106113677893785) (lf 864790091615698996) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235342531) (lf 16845438984) (lf 15235342531) (lf 15235342531)) (node (lf 132507192107185) (lf 107762206408726) (lf 132507192107185) (lf 132507192107185)) (lf 6641602569237720039448))) (node (node (node (lf 13221601413) (lf 7084324429206577840156) (lf 13221601413) (lf 13221601413)) (node (lf 7181000739) (lf 8855464076158700388406) (lf 7181000739) (lf 7181000739)) (node (lf 7449731147) (lf 1130512369261789222) (lf 7449731147) (lf 7449731147)) (node (lf 3227913) (lf 14899675230) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465171) (lf 8855401011470265925660) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 117661166649416) (lf 12282388627) (lf 12282388627)) (node (lf 6376087627) (lf 8191020976244990836744) (lf 6376087627) (lf 6376087627)) (lf 3359035)) (node (node (lf 2214830107) (lf 1008900880974053420) (lf 2214830107) (lf 2214830107)) (node (lf 12953559221) (lf 8412724223781565628506) (lf 12953559221) (lf 12953559221)) (node (lf 129757741613220) (lf 909828289194442764) (lf 129757741613220) (lf 129757741613220)) (lf 774704900767711243)) (node (node (lf 15235080355) (lf 8412679166894570913844) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 1130491477332590612) (lf 15369543813) (lf 15369543813)) (node (lf 2023651) (lf 891813892027105312) (lf 2023651) (lf 2023651)) (lf 8412526029114077249560))) (node (node (node (lf 13490135177) (lf 8264952078723155656732) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292621) (lf 8855337980866691924032) (lf 97318390292621) (lf 97318390292621)) (node (lf 16107839688) (lf 1130507971886301232) (lf 16107839688) (lf 16107839688)) (node (lf 3277077) (lf 114362363281476) (lf 3277077) (lf 3277077))) (node (node (lf 6641530511650192507012) (lf 8855464061865049227292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846777897163571348) (lf 1035945568885194828) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1826911) (lf 8191047997842755108872) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 846763051944411276) (lf 1008900881645305900) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356162593) (lf 15033253984) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071983720075411622) (lf 7674539170375017906196) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1026926274868150283)) (node (node (lf 99517413499043) (lf 9150666023434607001652) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575462789314) (lf 1130511268676403222) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986667575) (lf 999900283352629284) (lf 7986667575) (lf 7986667575)) (lf 8043645190834743672856)))) (node (node (node (node (lf 286727) (lf 10201169944) (lf 286727) (lf 286727)) (node (lf 10847144912193109417990) (lf 981884780365316150) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 936859236700815496) (lf 1130534358689366042) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2105581) (lf 107763548586026) (lf 2105581) (lf 2105581))) (node (node (lf 9961593105863934033926) (lf 8043645193033766928412) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 4228243495) (lf 8412697187890150195264) (lf 4228243495) (lf 4228243495)) (node (lf 14094467220) (lf 1130525565414785092) (lf 14094467220) (lf 14094467220)) (lf 3260709)) (node (node (lf 1261025489527685140) (lf 98967589650476) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7010591510958326464662) (lf 15301640268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206689) (lf 7453376393276635529224) (lf 15101206689) (lf 15101206689)) (lf 3457381)) (node (node (lf 53330676293657) (lf 8486322028001467220020) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 1130491476527284232) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61030076833839) (lf 87970996813846) (lf 61030076833839) (lf 61030076833839)) (lf 7084252369413516525592))) (node (node (node (lf 4630585349) (lf 8855464059666025971736) (lf 4630585349) (lf 4630585349)) (node (lf 828759099600830600) (lf 8412697182392592056374) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 138001058660388) (lf 44535388921869) (lf 44535388921869)) (node (lf 3252619) (lf 999906881764573252) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 1080969471202246720) (lf 16174817457) (lf 16174817457)) (node (lf 1761481) (lf 16846274670) (lf 1761481) (lf 1761481)) (lf 3244337)) (node (node (lf 1269787) (lf 8486367059599694495788) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 8486529212276024311894) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 1335331) (lf 8412616116499787612212) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1130491476795719692) (lf 1613893) (lf 1613893)) (node (lf 141303419117745) (lf 7010483408616565243930) (lf 141303419117745) (lf 141303419117745)) (lf 8264916047727113371672))) (node (node (node (lf 73735) (lf 8043555121041219354652) (lf 73735) (lf 73735)) (node (lf 1409195) (lf 8855473083357955145782) (lf 1409195) (lf 1409195)) (node (lf 1712209) (lf 1130534359494672422) (lf 1712209) (lf 1712209)) (node (lf 3195149) (lf 7674728344649111994430) (lf 3195149) (lf 3195149))) (node (node (lf 10182728842672787832836) (lf 981870487788011548) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 169328347856916) (lf 123158724870216) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 828744803935240200) (lf 52232909840411) (lf 52232909840411)) (lf 3244351)) (node (node (lf 18143888187405) (lf 11543347244) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058205) (lf 123159932829786) (lf 12685058205) (lf 12685058205)) (node (lf 13208400242012121219142) (lf 7231979437793722482700) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 85769020735499)) (node (node (lf 1351717) (lf 8265123228703135580212) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 1130500273425743892) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056403) (lf 1071957877122252832) (lf 2056403) (lf 2056403)) (lf 98966247473176))) (node (node (node (lf 352267) (lf 9150395794262824747036) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 1008911876090331200) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 16845766704) (lf 6107619411) (lf 6107619411)) (node (lf 3277079) (lf 114362497499206) (lf 3277079) (lf 3277079))) (node (node (lf 47832446984211) (lf 9150620974244193681436) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 14362001484) (lf 1499191) (lf 1499191)) (node (lf 1576312652513886286) (lf 87970057289736) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3424585)) (node (node (lf 1564833) (lf 8855464070661142249516) (lf 1564833) (lf 1564833)) (node (lf 106115691421881) (lf 126459138850916) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030076604459) (lf 7674566191972782178324) (lf 61030076604459) (lf 61030076604459)) (lf 1080969471201902603)) (node (node (lf 11611185285) (lf 864791189114060854) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 1130525562327777302) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781975) (lf 114360215797796) (lf 16577781975) (lf 16577781975)) (lf 864774698452910104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981868288764755992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 100062672289846) (lf 15503646887) (lf 15503646887)) (node (lf 58829979639883) (lf 1130500274231050272) (lf 58829979639883) (lf 58829979639883)) (node (lf 17249018097) (lf 12349472816) (lf 17249018097) (lf 17249018097))) (node (node (lf 5435957261) (lf 864776897476165660) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446959) (lf 8412724209487914467392) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248672326) (lf 1130525565549002822) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260711)) (node (node (lf 84122774184073) (lf 8264961094718503436332) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 136347495776332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 8191264170624869285896) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 10625756967207516209168) (lf 100067638165556) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033730115) (lf 1130500272620437512) (lf 5033730115) (lf 5033730115)) (node (lf 16108085478) (lf 891813891356016662) (lf 16108085478) (lf 16108085478)) (lf 8043483061248158040088))) (node (node (node (lf 2483200005) (lf 8855473066865280729112) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275464) (lf 8412724203990356328502) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388872717) (lf 1130514568150859812) (lf 44535388872717) (lf 44535388872717)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 85769021128732) (lf 12013723795) (lf 12013723795)) (node (lf 434227) (lf 981894675969966152) (lf 434227) (lf 434227)) (node (lf 2040033) (lf 5534689829625983565832) (lf 2040033) (lf 2040033)) (lf 3391797)) (node (node (lf 10404368996933625331722) (lf 900814488574951468) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9150449853405433594008) (lf 1035945569153761366) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1603336999258325028) (lf 90169349013516) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3449251)) (node (node (lf 2886000675) (lf 981883680853688372) (lf 2886000675) (lf 2886000675)) (node (lf 11953832472922519257092) (lf 1130500272888872972) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1153054011731607728) (lf 12349292570) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 9150359763266782461976))) (node (node (node (lf 1122313) (lf 9150359765465805717532) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 131953610063926) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 1130511270018580522) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162383) (lf 108864402407486) (lf 3162383) (lf 3162383))) (node (node (lf 12147925139) (lf 8412724189696705167388) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995749) (lf 126457259802696) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126020317460381850) (lf 7674521149379438624776) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3408193)) (node (node (lf 88521223397525) (lf 963864885371519020) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592311) (lf 14630600794) (lf 4362592311) (lf 4362592311)) (node (lf 131407143526567) (lf 7674737324360576057356) (lf 131407143526567) (lf 131407143526567)) (lf 963869282075574279)) (node (node (lf 29140078338053) (lf 8412724202890844700724) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 1130488178931875862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1728691) (lf 114359947362336) (lf 1728691) (lf 1728691)) (lf 8264961083723387158552))) (node (node (node (lf 80999653353768227677749252) (lf 819740899189112860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 1080969471202000960) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794259) (lf 138002266783818) (lf 1794259) (lf 1794259)) (node (lf 3162395) (lf 122059750096976) (lf 3162395) (lf 3162395))) (node (node (lf 10256777044238889312262) (lf 10469851164) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11437512784544503578646) (lf 1080983764853276748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321435) (lf 855785093397463048) (lf 15101321435) (lf 15101321435)) (lf 3195211)) (node (node (lf 1826971) (lf 8855473077860397006892) (lf 1826971) (lf 1826971)) (node (lf 106115691389089) (lf 136354743648356) (lf 106115691389089) (lf 106115691389089)) (node (lf 1630361895557480490) (lf 999900282278887444) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 125351037075467)) (node (node (lf 15369281669) (lf 8486367065097252634678) (lf 15369281669) (lf 15369281669)) (node (lf 1477224663142154308) (lf 1130493676758532122) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2039929) (lf 104464745218086) (lf 2039929) (lf 2039929)) (lf 900803493458673688)))) (node (node (node (node (lf 1335443) (lf 8412724187497681911832) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 8043744286519220420662) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385788735498) (lf 1130514567882424352) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952513) (lf 130853695766576) (lf 17248952513) (lf 17248952513))) (node (node (lf 3288604689) (lf 900805692481929244) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446929) (lf 9150593972437638709312) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134471) (lf 1130525565817438282) (lf 14430134471) (lf 14430134471)) (lf 3244331)) (node (node (lf 10268893321) (lf 8855256905078282829868) (lf 10268893321) (lf 10268893321)) (node (lf 12953526455) (lf 16643981388) (lf 12953526455) (lf 12953526455)) (node (lf 7181492323) (lf 130851011411976) (lf 7181492323) (lf 7181492323)) (lf 3244399)) (node (node (lf 12953329821) (lf 8043645206227906461748) (lf 12953329821) (lf 12953329821)) (node (lf 14161584323) (lf 1130512367248523272) (lf 14161584323) (lf 14161584323)) (node (lf 202317723713616) (lf 1071957876451164182) (lf 202317723713616) (lf 202317723713616)) (lf 702645111867277336))) (node (node (node (lf 11074084997) (lf 9150666008041444212760) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 9150593966940080570422) (lf 3154485291) (lf 3154485291)) (node (lf 6376005711) (lf 1130496976098770982) (lf 6376005711) (lf 6376005711)) (node (lf 3547567) (lf 13557497930) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 8265105201110486532124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 1117002666804346952) (lf 12282405043) (lf 12282405043)) (node (lf 2039961) (lf 828743704423596040) (lf 2039961) (lf 2039961)) (lf 3359031)) (node (node (lf 119857237680274) (lf 9150485875051465343020) (lf 119857237680274) (lf 119857237680274)) (node (lf 172627486720042) (lf 1117010363385987158) (lf 172627486720042) (lf 172627486720042)) (node (lf 129757741859012) (lf 93467883945996) (lf 129757741859012) (lf 129757741859012)) (lf 3187075)) (node (node (lf 12013838499) (lf 1080962874132234292) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 1130525561656688652) (lf 15369543875) (lf 15369543875)) (node (lf 811059) (lf 93469226123296) (lf 811059) (lf 811059)) (lf 7379508360984463310872))) (node (node (node (lf 79791760533807327459983364) (lf 7379508363183486566428) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279510458404) (lf 8265042170506912530496) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553310987325458780586000) (lf 1130525563669954602) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293455) (lf 130854635290686) (lf 3293455) (lf 3293455))) (node (node (lf 99516339626117) (lf 9150593952646429409308) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447573) (lf 136352864600136) (lf 103916265447573) (lf 103916265447573)) (node (lf 794701) (lf 6272586614173472079880) (lf 794701) (lf 794701)) (lf 3178821)) (node (node (lf 88521223348365) (lf 981879283881033772) (lf 88521223348365) (lf 88521223348365)) (node (lf 1432179870104207406) (lf 8855464099248444571744) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 131407143297191) (lf 7305586274501646270484) (lf 131407143297191) (lf 131407143297191)) (lf 963870381587218443)) (node (node (lf 10773348923200854310916) (lf 125356405981236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007083520195) (lf 1130496975025029142) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121147479) (lf 93469494558756) (lf 8121147479) (lf 8121147479)) (lf 8855256894083166552088))) (node (node (node (lf 94568470126724) (lf 8412535038512355262492) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488437388) (lf 8265105220901695832128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 138004682702958) (lf 14430134467) (lf 14430134467)) (lf 3293467)) (node (node (lf 118209782145171) (lf 6715425585324827770924) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 1035951066443415628) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 12349145096) (lf 1843297) (lf 1843297)) (lf 3178845)) (node (node (lf 999903581619568790) (lf 136350985551916) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 106115557105825) (lf 136354877866086) (lf 106115557105825) (lf 106115557105825)) (node (lf 131957302001836) (lf 108861583835156) (lf 131957302001836) (lf 131957302001836)) (lf 1026943867054456843)) (node (node (lf 125906229436549) (lf 900819986133090358) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614661) (lf 138001058578458) (lf 114912455614661) (lf 114912455614661)) (node (lf 3080313) (lf 96768432144426) (lf 3080313) (lf 3080313)) (lf 109961363914776))))) (node (node (node (node (node (lf 155653) (lf 83569997873176) (lf 155653) (lf 155653)) (node (lf 10846928735012479320070) (lf 8855337975369133785142) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455598217) (lf 1130517866014703642) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105595) (lf 7231979454286396899370) (lf 2105595) (lf 2105595))) (node (node (lf 139271) (lf 7379562406379015110684) (lf 139271) (lf 139271)) (node (lf 3154468903) (lf 9150548936441364922432) (lf 3154468903) (lf 3154468903)) (node (lf 1728661) (lf 1130525565012131902) (lf 1728661) (lf 1728661)) (lf 3277089)) (node (node (lf 13745439023113) (lf 8264952087519248678956) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 1035953265466703948) (lf 105015642742935) (lf 105015642742935)) (node (lf 17248821471) (lf 8191210127429340741640) (lf 17248821471) (lf 17248821471)) (lf 3514795)) (node (node (lf 53330676293661) (lf 8043600170231632674868) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595545776) (lf 1130484879457419272) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129856897103) (lf 6272586621870053474326) (lf 62129856897103) (lf 62129856897103)) (lf 6346382606463792283672))) (node (node (node (lf 872488965) (lf 123155503644696) (lf 872488965) (lf 872488965)) (node (lf 11879620745) (lf 8855401025763917086774) (lf 11879620745) (lf 11879620745)) (node (lf 14631395522) (lf 1130494776941264932) (lf 14631395522) (lf 14631395522)) (node (lf 3195139) (lf 1071961177267748926) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 900805694495195164) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 125357211287616) (lf 12953460909) (lf 12953460909)) (node (lf 14430036119) (lf 1130534362313244752) (lf 14430036119) (lf 14430036119)) (lf 3522861)) (node (node (lf 10805780617) (lf 7896071249239915102252) (lf 10805780617) (lf 10805780617)) (node (lf 12953526453) (lf 1008923971389489238) (lf 12953526453) (lf 12953526453)) (node (lf 15504007363) (lf 7453160222693544607756) (lf 15504007363) (lf 15504007363)) (lf 3482023)) (node (node (lf 123708011454621) (lf 8855301945472603127860) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 1130534357481406472) (lf 14161633475) (lf 14161633475)) (node (lf 141303419363505) (lf 7674755344256643710998) (lf 141303419363505) (lf 141303419363505)) (lf 6715389545532692463640))) (node (node (node (lf 11074183301) (lf 7379472334386467536924) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 9150611981338590085174) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 1130514568285077542) (lf 6375989319) (lf 6375989319)) (node (lf 3260681) (lf 1071978769453793374) (lf 3260681) (lf 3260681))) (node (node (lf 29139004497941) (lf 117658213859356) (lf 29139004497941) (lf 29139004497941)) (node (lf 819754100241744018) (lf 9150566955237920948296) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6376087579) (lf 81372987424776) (lf 6376087579) (lf 6376087579)) (lf 3391803)) (node (node (lf 15944730714125) (lf 1026915279751970860) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 8486511200076538052698) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 936849886958714892) (lf 1892455) (lf 1892455)) (lf 864776894657298439)) (node (node (lf 12013887651) (lf 8486466143189543338036) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 1130493676355878932) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023635) (lf 936849888300892192) (lf 2023635) (lf 2023635)) (lf 8486313005409049673752))) (node (node (node (lf 109961364447364) (lf 8412526031313100505116) (lf 109961364447364) (lf 109961364447364)) (node (lf 103915460059301) (lf 109964048269376) (lf 103915460059301) (lf 103915460059301)) (node (lf 16107962577) (lf 1130512369932877872) (lf 16107962577) (lf 16107962577)) (node (lf 3162391) (lf 122058944790596) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 125354795368476) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 117654858416204) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332690034775) (lf 84671522357256) (lf 53332690034775) (lf 53332690034775)) (lf 3260743)) (node (node (lf 846764701413179532) (lf 9150593961442522431532) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 175926223028272) (lf 9150666047623862812768) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108012517094375590) (lf 84672327663636) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1035933474257108999)) (node (node (lf 125905692565667) (lf 131953475846196) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200129735) (lf 1130512368188047382) (lf 126458200129735) (lf 126458200129735)) (node (lf 16712130791) (lf 12349374500) (lf 16712130791) (lf 16712130791)) (lf 8265006119719660945432)))) (node (node (node (node (lf 286731) (lf 8486466127796380549144) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1008906378532192310) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1130493677161185312) (lf 1663051) (lf 1663051)) (node (lf 2105533) (lf 108863060230186) (lf 2105533) (lf 2105533))) (node (node (lf 1140957193) (lf 8265006121918684200988) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 981890278997311552) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 1130534361507938372) (lf 1761367) (lf 1761367)) (lf 3162407)) (node (node (lf 1261021641035644936) (lf 7379517379178834346028) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925158) (lf 126450951569484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821409) (lf 7674737322161552801800) (lf 17248821409) (lf 17248821409)) (lf 3539301)) (node (node (lf 53330676293649) (lf 819754095341912116) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602263833815416992) (lf 1130493675550572552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13503516619794991923246) (lf 828755799991205910) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 7379400274593406222360))) (node (node (node (lf 1409392645) (lf 9150611964845915668504) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275492) (lf 8486484158687564480566) (lf 101166882275492) (lf 101166882275492)) (node (lf 5167996997) (lf 1130507971080994852) (lf 5167996997) (lf 5167996997)) (node (lf 3260675) (lf 13154844740) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 963856087936237596) (lf 10403094675) (lf 10403094675)) (node (lf 131954281685164) (lf 12885770304) (lf 131954281685164) (lf 131954281685164)) (node (lf 2040023) (lf 5460866824533992112136) (lf 2040023) (lf 2040023)) (lf 3260721)) (node (node (lf 1946378259) (lf 864785693569187884) (lf 1946378259) (lf 1946378259)) (node (lf 16711622837) (lf 1026938369899003990) (lf 16711622837) (lf 16711622837)) (node (lf 55531981545509) (lf 7010483400919983849484) (lf 55531981545509) (lf 55531981545509)) (lf 3375481)) (node (node (lf 2617548835) (lf 8855337974269622157364) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 1130493675819008012) (lf 55530236715075) (lf 55530236715075)) (node (lf 1153054011731837136) (lf 7674566195271317061658) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 8412490000317058220056))) (node (node (node (lf 188423) (lf 8412490002516081475612) (lf 188423) (lf 188423)) (node (lf 11544125602) (lf 126456051843126) (lf 11544125602) (lf 11544125602)) (node (lf 62127843434573) (lf 1130500274902138922) (lf 62127843434573) (lf 62127843434573)) (node (lf 3244301) (lf 8191237178713918963774) (lf 3244301) (lf 3244301))) (node (node (lf 10182836931262867980292) (lf 8855419025868775440412) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387137825643986964) (lf 8855464086054305038408) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 7010438362724686807048) (lf 122610245001371) (lf 122610245001371)) (lf 3277119)) (node (node (lf 2214830101) (lf 8043744281021662281772) (lf 2214830101) (lf 2214830101)) (node (lf 12684992669) (lf 125358956118106) (lf 12684992669) (lf 12684992669)) (node (lf 13208400242012121219110) (lf 104463000387596) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 11543085063)) (node (node (lf 29140078338083) (lf 8412697181293080428596) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687899719) (lf 1130507970007253012) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056371) (lf 8191210140623480274976) (lf 2056371) (lf 2056371)) (lf 7084369463003828371480))) (node (node (node (lf 614411) (lf 98966515908636) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 1026926274868248640) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151171) (lf 1130534360165761072) (lf 5839151171) (lf 5839151171)) (node (lf 3293463) (lf 130855172161606) (lf 3293463) (lf 3293463))) (node (node (lf 10256632912558071889926) (lf 126454307012636) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 30239992635415) (lf 1026940568519524428) (lf 30239992635415) (lf 30239992635415)) (node (lf 1576312652513853518) (lf 6494019600652427411464) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3457353)) (node (node (lf 1826977) (lf 9150611975841031946284) (lf 1826977) (lf 1826977)) (node (lf 106115691421873) (lf 1080989262411546724) (lf 106115691421873) (lf 106115691421873)) (node (lf 1630363545429098570) (lf 87970862596116) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 12885426183)) (node (node (lf 15369347237) (lf 7896071254737473241142) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 16845553686) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781943) (lf 130852890460196) (lf 16577781943) (lf 16577781943)) (lf 8855301930079440338968)))) (node (node (node (node (lf 1204357) (lf 8855419023669752184856) (lf 1204357) (lf 1204357)) (node (lf 126456052375714) (lf 1080963973643862070) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979607107) (lf 138001058627616) (lf 58829979607107) (lf 58829979607107)) (node (lf 17249018081) (lf 1071957878195994672) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214731785) (lf 8855301932278463594524) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605713) (lf 8486511185782886891584) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856248672278) (lf 16845946950) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309863)) (node (node (lf 101715094462613) (lf 8412535047308448284716) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 868428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 111059801817096) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 10625756967207516176400) (lf 7379562419573154644020) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 5033746499) (lf 138001058430984) (lf 5033746499) (lf 5033746499)) (node (lf 1958118) (lf 936849887629803542) (lf 1958118) (lf 1958118)) (lf 8264843990133075312664))) (node (node (node (lf 4630814725) (lf 126454038577176) (lf 4630814725) (lf 4630814725)) (node (lf 101166882259080) (lf 8486511180285328752694) (lf 101166882259080) (lf 101166882259080)) (node (lf 5167947789) (lf 1130525563267301412) (lf 5167947789) (lf 5167947789)) (node (lf 3449251) (lf 13289062470) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 1080949679992700956) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 1008916274136842312) (lf 3557187603) (lf 3557187603)) (node (lf 1843353) (lf 5682263782215928414216) (lf 1843353) (lf 1843353)) (lf 3424565)) (node (node (lf 10537361555) (lf 7896107278036934131756) (lf 10537361555) (lf 10537361555)) (node (lf 4228276267) (lf 8855473100950141190230) (lf 4228276267) (lf 4228276267)) (node (lf 195719848296484) (lf 828755799320117260) (lf 195719848296484) (lf 195719848296484)) (lf 3473785)) (node (node (lf 3422871587) (lf 1008905279020564532) (lf 3422871587) (lf 3422871587)) (node (lf 11953940559313576148996) (lf 138001058463756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153054011597390000) (lf 107762474844186) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 94568200896536))) (node (node (node (lf 13745036271621) (lf 94568469331996) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055131661) (lf 136351656640566) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388905489) (lf 1130512369530224682) (lf 44535388905489) (lf 44535388905489)) (node (lf 3211535) (lf 8191291221909447508030) (lf 3211535) (lf 3211535))) (node (node (lf 99516339658901) (lf 8486511165991677591580) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996995733) (lf 13422641224) (lf 103915996995733) (lf 103915996995733)) (node (lf 794715) (lf 8191029983444245594120) (lf 794715) (lf 794715)) (lf 3440961)) (node (node (lf 88521223397517) (lf 8855401020266358947884) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592303) (lf 131956025983066) (lf 4362592303) (lf 4362592303)) (node (lf 127008828350631) (lf 130851279847436) (lf 127008828350631) (lf 127008828350631)) (lf 12080021511)) (node (node (lf 55528894341157) (lf 8486511179185817124916) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 1130491477466808342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1126035161941164210) (lf 8781650066171335786528) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 8412535036313332006936))) (node (node (node (lf 81000833945388945089052676) (lf 7896026204447548293148) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 1116998268757835840) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 138002669437008) (lf 1728707) (lf 1728707)) (node (lf 3195163) (lf 130855843250256) (lf 3195163) (lf 3195163))) (node (node (lf 10256777044238822162438) (lf 9150666010240467468316) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512780695877238806) (lf 1117012562409111628) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321431) (lf 909828288926007304) (lf 15101321431) (lf 15101321431)) (lf 3342667)) (node (node (lf 1564823) (lf 126455380754476) (lf 1564823) (lf 1564823)) (node (lf 141300197744817) (lf 1117019159479009382) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175177957) (lf 12349243412) (lf 16175177957) (lf 16175177957)) (lf 622603)) (node (node (lf 99517413499013) (lf 864791191127326774) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477220814650114056) (lf 1130494776270176282) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 25233924214) (lf 114360350015526) (lf 25233924214) (lf 25233924214)) (lf 8265042148516679974936)))) (node (node (node (node (lf 1597587) (lf 8486511163792654336024) (lf 1597587) (lf 1597587)) (node (lf 12416589991) (lf 8265105215404137693238) (lf 12416589991) (lf 12416589991)) (node (lf 14631395522) (lf 1130517866417356832) (lf 14631395522) (lf 14631395522)) (node (lf 17248821441) (lf 882809992917844030) (lf 17248821441) (lf 17248821441))) (node (node (lf 5436088337) (lf 7896107269240841109532) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 123158187999296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134423) (lf 16845979722) (lf 14430134423) (lf 14430134423)) (lf 3309867)) (node (node (lf 88520954912905) (lf 9150404810258172526636) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719513) (lf 981902373625217110) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181459523) (lf 7010429357724455305228) (lf 7181459523) (lf 7181459523)) (lf 3285391)) (node (node (lf 15100813469) (lf 8265006135112823734324) (lf 15100813469) (lf 15100813469)) (node (lf 15235326147) (lf 1130514566271811592) (lf 15235326147) (lf 15235326147)) (node (lf 202317723713584) (lf 104463671476246) (lf 202317723713584) (lf 202317723713584)) (lf 8855139800492854706200))) (node (node (node (lf 13221568645) (lf 131951596797976) (lf 13221568645) (lf 13221568645)) (node (lf 58827026571307) (lf 123157516910646) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449747535) (lf 1130500274633703462) (lf 7449747535) (lf 7449747535)) (node (lf 3383707) (lf 999913478834339920) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 8412679153700431380508) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 13422395464) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867253129368) (lf 7305577260705321746440) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3408183)) (node (node (lf 1286173) (lf 109962706092076) (lf 1286173) (lf 1286173)) (node (lf 172627486720026) (lf 14362165334) (lf 172627486720026) (lf 172627486720026)) (node (lf 129757741858980) (lf 828759097855049740) (lf 129757741858980) (lf 129757741858980)) (lf 3219847)) (node (node (lf 15235063971) (lf 1116991671688069172) (lf 15235063971) (lf 15235063971)) (node (lf 15369576645) (lf 1130534357749841932) (lf 15369576645) (lf 15369576645)) (node (lf 679987) (lf 96767761055776) (lf 679987) (lf 679987)) (lf 810731500911099928))) (node (node (node (lf 9740205138888510980100) (lf 810733699934355484) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510458380) (lf 8412616123096857378880) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 132506252353737) (lf 16845717546) (lf 132506252353737) (lf 132506252353737)) (node (lf 3178773) (lf 7674737355146901635140) (lf 3178773) (lf 3178773))) (node (node (lf 10537312389) (lf 123155772080156) (lf 10537312389) (lf 10537312389)) (node (lf 101716973625493) (lf 981902372551442508) (lf 101716973625493) (lf 101716973625493)) (node (lf 794653) (lf 828747002958528520) (lf 794653) (lf 794653)) (lf 3195205)) (node (node (lf 720662262378037388) (lf 9150566939844758159404) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575607) (lf 125359358771296) (lf 12953575607) (lf 12953575607)) (node (lf 135805189808295) (lf 7674521155976508391444) (lf 135805189808295) (lf 135805189808295)) (lf 1026920777309929483)) (node (node (lf 11611185315) (lf 8855473082258443518004) (lf 11611185315) (lf 11611185315)) (node (lf 127008023044291) (lf 1130500273559961622) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121147447) (lf 828759099465662500) (lf 8121147447) (lf 8121147447)) (lf 100065759117336))) (node (node (node (lf 10470137988) (lf 8486322014807327686684) (lf 10470137988) (lf 10470137988)) (node (lf 3288719403) (lf 8412679173491640680512) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 1130511271360757822) (lf 14430134419) (lf 14430134419)) (lf 3326235)) (node (node (lf 14429905047) (lf 7084360466799689891884) (lf 14429905047) (lf 14429905047)) (node (lf 101717107859607) (lf 123152416637004) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338081) (lf 1071957875511640072) (lf 6510338081) (lf 6510338081)) (lf 3162463)) (node (node (lf 1318945) (lf 7084369478396991160372) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 16107044970) (lf 106115288670369) (lf 106115288670369)) (node (lf 1957999) (lf 111060607123476) (lf 1957999) (lf 1957999)) (lf 15033171979)) (node (node (lf 8412526040113556504708) (lf 8265042165009354391606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 1130507970409906202) (lf 13490512069) (lf 13490512069)) (node (lf 17249018103) (lf 891813892698193962) (lf 17249018103) (lf 17249018103)) (lf 981868287690899480))))) (node (node (node (node (node (lf 286725) (lf 1080947480969445400) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 109963377180726) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 1130525562596212762) (lf 13490495625) (lf 13490495625)) (node (lf 2056429) (lf 8191210146121038413866) (lf 2056429) (lf 2056429))) (node (node (lf 385035) (lf 864776895462899740) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 117660629778496) (lf 4228243499) (lf 4228243499)) (node (lf 14161584277) (lf 16845881406) (lf 14161584277) (lf 14161584277)) (lf 3195173)) (node (node (lf 18143619768329) (lf 8486313016404165951532) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322663) (lf 125351439925324) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321377) (lf 104462731952136) (lf 15101321377) (lf 15101321377)) (lf 3391845)) (node (node (lf 35736342700049) (lf 8264961099116549947444) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595545760) (lf 1130485978969063432) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129856897071) (lf 828750302432985110) (lf 62129856897071) (lf 62129856897071)) (lf 6641530511643681980440))) (node (node (node (lf 1409359877) (lf 8486529178191163850776) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 117659958689846) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 1130496975964553252) (lf 44535388921925) (lf 44535388921925)) (node (lf 3219847) (lf 909834889216999492) (lf 3219847) (lf 3219847))) (node (node (lf 3422724115) (lf 8855337961075482624028) (lf 3422724115) (lf 3422724115)) (node (lf 16174686381) (lf 1035933474525855808) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 16846143582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178801)) (node (node (lf 12416458905) (lf 8043645201829859950636) (lf 12416458905) (lf 12416458905)) (node (lf 106115288703129) (lf 8855446079352376918102) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007331) (lf 7674521151578461880332) (lf 15504007331) (lf 15504007331)) (lf 3359091)) (node (node (lf 123708011454617) (lf 105565196386356) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235375299) (lf 1130485979237498892) (lf 15235375299) (lf 15235375299)) (node (lf 132507191877809) (lf 114359276273686) (lf 132507191877809) (lf 132507191877809)) (lf 7379472332187444281368))) (node (node (node (lf 13221666949) (lf 774704902915325980) (lf 13221666949) (lf 13221666949)) (node (lf 11544125602) (lf 125356540198966) (lf 11544125602) (lf 11544125602)) (node (lf 7449731143) (lf 1130525563401519142) (lf 7449731143) (lf 7449731143)) (node (lf 3293449) (lf 15973417070) (lf 3293449) (lf 3293449))) (node (node (lf 29138736029701) (lf 8412697168098940895260) (lf 29138736029701) (lf 29138736029701)) (node (lf 29140480991253) (lf 119860189937736) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586587) (lf 5682272789415183171592) (lf 6107586587) (lf 6107586587)) (lf 3440955)) (node (node (lf 1946378261) (lf 1035922479140929580) (lf 1946378261) (lf 1946378261)) (node (lf 12953559197) (lf 1008926170412744794) (lf 12953559197) (lf 12953559197)) (node (lf 65428391780391) (lf 12349177868) (lf 65428391780391) (lf 65428391780391)) (lf 864776894657298443)) (node (node (lf 15235113123) (lf 8855401024664405458996) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1130494775867523092) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 999900283084193824) (lf 2023603) (lf 2023603)) (lf 810731502924365848))) (node (node (node (lf 106507) (lf 8486313007608072929308) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 963875879145537600) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430984) (lf 1130514568956166192) (lf 131956429430984) (lf 131956429430984)) (node (lf 3211543) (lf 130855037943876) (lf 3211543) (lf 3211543))) (node (node (lf 47830433718291) (lf 1035913683316555804) (lf 47830433718291) (lf 47830433718291)) (node (lf 846776247694688404) (lf 1080981565829988428) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332690034767) (lf 828750301493461000) (lf 53332690034767) (lf 53332690034767)) (lf 3293511)) (node (node (lf 1319067) (lf 123156845821996) (lf 1319067) (lf 1319067)) (node (lf 175926223028256) (lf 131956428636256) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720617126) (lf 828750302298767380) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 105560230330375)) (node (node (lf 125906229436579) (lf 136351522422836) (lf 125906229436579) (lf 125906229436579)) (node (lf 126458200121538) (lf 1130514567211335702) (lf 126458200121538) (lf 126458200121538)) (node (lf 16712130775) (lf 7231979450987862016036) (lf 16712130775) (lf 16712130775)) (lf 8412580072309605793816)))) (node (node (node (node (lf 286739) (lf 963853890255241240) (lf 286739) (lf 286739)) (node (lf 12282290339) (lf 1026920777310109750) (lf 12282290339) (lf 12282290339)) (node (lf 50033081294923) (lf 1130494776672829472) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941693) (lf 114360618450986) (lf 1941693) (lf 1941693))) (node (node (lf 2214731789) (lf 8412580074508629049372) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 8855419045659984740416) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 1130514570432561222) (lf 47834326425623) (lf 47834326425623)) (lf 3211559)) (node (node (lf 1261025489527668744) (lf 819749695282135084) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653869361651925142) (lf 1117019159478976588) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345375905) (lf 8191246156226359771144) (lf 141302345375905) (lf 141302345375905)) (lf 3359079)) (node (node (lf 10625612834976674545680) (lf 8855256909476329340980) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1597507) (lf 1130494775062216712) (lf 1597507) (lf 1597507)) (node (lf 16108085478) (lf 828759098526138390) (lf 16108085478) (lf 16108085478)) (lf 702645109854011416))) (node (node (node (lf 2483134469) (lf 125354526933016) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 981884781439172662) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 1130511269615927332) (lf 42336231399437) (lf 42336231399437)) (node (lf 3285391) (lf 1071964475802632260) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 1026906483658948636) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 131954281152576) (lf 1466419) (lf 1466419)) (node (lf 1761433) (lf 5682227753418909384712) (lf 1761433) (lf 1761433)) (lf 3309873)) (node (node (lf 6107144219) (lf 8855301941074556616748) (lf 6107144219) (lf 6107144219)) (node (lf 12953526425) (lf 8855464093750886432854) (lf 12953526425) (lf 12953526425)) (node (lf 195719848542276) (lf 7674566187574735667212) (lf 195719848542276) (lf 195719848542276)) (lf 3408249)) (node (node (lf 2885984291) (lf 109963242962996) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 1130494775330652172) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153054011731837104) (lf 87971265249306) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 8486276976612030644248))) (node (node (node (lf 319495) (lf 8486276978811053899804) (lf 319495) (lf 319495)) (node (lf 1400994) (lf 1080963973644107830) (lf 1400994) (lf 1400994)) (node (lf 62127843434569) (lf 138001058709546) (lf 62127843434569) (lf 62127843434569)) (node (lf 3260685) (lf 107764890763326) (lf 3260685) (lf 3260685))) (node (node (lf 99516339626131) (lf 9150566931048665137180) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347742228) (lf 9150611991234194735176) (lf 169328347742228) (lf 169328347742228)) (node (lf 1126021967331868874) (lf 7305586267904576503816) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3350935)) (node (node (lf 2214830093) (lf 8412679162496524402732) (lf 2214830093) (lf 2214830093)) (node (lf 864795044384964764) (lf 126458467762266) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 13208400238163494748198) (lf 7453367388276404027404) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 819754091852234759)) (node (node (lf 55528357404707) (lf 981883681927544884) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687948871) (lf 1130525562193559572) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859795) (lf 104464342564896) (lf 1859795) (lf 1859795)) (lf 7379517368183718068248))) (node (node (node (lf 1155085) (lf 7084369465202851627036) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1035933474257207360) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151123) (lf 138001461477438) (lf 5839151123) (lf 5839151123)) (node (lf 3408153) (lf 114362765934666) (lf 3408153) (lf 3408153))) (node (node (lf 10256777027746147745798) (lf 1080949679992946716) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638307581975) (lf 1035947767908483148) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576312102422495310) (lf 7453250292487068925960) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3490121)) (node (node (lf 1269911) (lf 125355869110316) (lf 1269911) (lf 1269911)) (node (lf 106115691421857) (lf 15301689444) (lf 106115691421857) (lf 106115691421857)) (node (lf 1630363545429098538) (lf 855785094202769428) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 12885426187)) (node (node (lf 12148056197) (lf 8043645207327418089526) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 1130534358420930582) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577650871) (lf 999900283486847014) (lf 16577650871) (lf 16577650871)) (lf 9150449835259330035736)))) (node (node (node (node (lf 1335429) (lf 9150566928849641881624) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 1116992771199696950) (lf 11879637157) (lf 11879637157)) (node (lf 99739700883462732043010058) (lf 1130507970812559392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17249018049) (lf 104465416306736) (lf 17249018049) (lf 17249018049))) (node (node (lf 3288473609) (lf 9150449837458353291292) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 1008911876761583680) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104419007622332438) (lf 1130534361642156102) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162411)) (node (node (lf 88520954929289) (lf 8486322023603420708908) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288719541) (lf 1117024657037197388) (lf 106115288719541) (lf 106115288719541)) (node (lf 7181475939) (lf 114358336749576) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 87046201075363972785569808) (lf 864790089602433076) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13356277955) (lf 1130507969201946632) (lf 13356277955) (lf 13356277955)) (node (lf 1974385) (lf 999900282413105174) (lf 1974385) (lf 1974385)) (lf 8412417942723020161048))) (node (node (node (lf 9463472261) (lf 1080947480969691160) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1008906379203444790) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 16845668388) (lf 5436465227) (lf 5436465227)) (node (lf 3482023) (lf 1071965575314260038) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 1116978477548535836) (lf 12013756563) (lf 12013756563)) (node (lf 450611) (lf 109958276939848) (lf 450611) (lf 450611)) (node (lf 2040009) (lf 5903624711100845686792) (lf 2040009) (lf 2040009)) (lf 3473717)) (node (node (lf 14698127515) (lf 8412616112101741101100) (lf 14698127515) (lf 14698127515)) (node (lf 4228210715) (lf 126458199326806) (lf 4228210715) (lf 4228210715)) (node (lf 125909316706469) (lf 7010528436916257636364) (lf 125909316706469) (lf 125909316706469)) (lf 3506553)) (node (node (lf 11208532131) (lf 1026919677798481972) (lf 11208532131) (lf 11208532131)) (node (lf 13490495683) (lf 1130507969470382092) (lf 13490495683) (lf 13490495683)) (node (lf 974947) (lf 114359544709146) (lf 974947) (lf 974947)) (lf 6715425574329711493144))) (node (node (node (lf 40133852274697) (lf 6715425576528734748700) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741897609229) (lf 900825483691229248) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1130514568553513002) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244303) (lf 114361960628286) (lf 3244303) (lf 3244303))) (node (node (lf 10537345173) (lf 1008892085552283676) (lf 10537345173) (lf 10537345173)) (node (lf 99517816152213) (lf 9150666034429723279432) (lf 99517816152213) (lf 99517816152213)) (node (lf 745549) (lf 82472499068936) (lf 745549) (lf 745549)) (lf 3522881)) (node (node (lf 86322065875085) (lf 117659287601196) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211759) (lf 136354072559706) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805726941383) (lf 6493929535256949604372) (lf 135805726941383) (lf 135805726941383)) (lf 12080021515)) (node (node (lf 55528357404677) (lf 123157382692916) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217821735768226848774) (lf 1130493676490096662) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023543) (lf 130852622024736) (lf 2023543) (lf 2023543)) (lf 8486322012608304431128))) (node (node (node (lf 81000834017446539126980612) (lf 8043600157037493141532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 12885524544) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 138003608961118) (lf 1728659) (lf 1728659)) (node (lf 3244315) (lf 130856782774366) (lf 3244315) (lf 3244315))) (node (node (lf 12282175639) (lf 131951865233436) (lf 12282175639) (lf 12282175639)) (node (lf 101717107957911) (lf 14630469708) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967070935) (lf 936849886690279432) (lf 14967070935) (lf 14967070935)) (lf 3244369)) (node (node (lf 1826967) (lf 11543593004) (lf 1826967) (lf 1826967)) (node (lf 141300197744801) (lf 15435907174) (lf 141300197744801) (lf 141300197744801)) (node (lf 16175177901) (lf 104463537258516) (lf 16175177901) (lf 16175177901)) (lf 14630469639)) (node (node (lf 125906229502117) (lf 8855301946572114755638) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477224663142154248) (lf 1130496975293464602) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 25233924214) (lf 130853024677926) (lf 25233924214) (lf 25233924214)) (lf 900803495471939608)))) (node (node (node (node (lf 1597603) (lf 1008889886529028120) (lf 1597603) (lf 1597603)) (node (lf 11879637129) (lf 8412679167994082541622) (lf 11879637129) (lf 11879637129)) (node (lf 1663170) (lf 1130525562998865952) (lf 1663170) (lf 1663170)) (node (lf 1157561459784024256) (lf 891817192172601406) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 5436219409) (lf 8043681221830785957916) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 8486529200181396406336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967038151) (lf 1130534361910591562) (lf 14967038151) (lf 14967038151)) (lf 3391789)) (node (node (lf 101715094446217) (lf 100067101294636) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184567) (lf 9150566962934502342742) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023779) (lf 81373255860236) (lf 15504023779) (lf 15504023779)) (lf 3408241)) (node (node (lf 12953329817) (lf 8412580087702768582708) (lf 12953329817) (lf 12953329817)) (node (lf 13624729795) (lf 1130517864806744072) (lf 13624729795) (lf 13624729795)) (node (lf 202317723467824) (lf 7453367393773962166294) (lf 202317723467824) (lf 202317723467824)) (lf 9150287705672744402968))) (node (node (node (lf 10000375941) (lf 136349643374616) (lf 10000375941) (lf 10000375941)) (node (lf 7181017131) (lf 8486529194683838267446) (lf 7181017131) (lf 7181017131)) (node (lf 5302214727) (lf 138001058676774) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 13960151120) (lf 3178761) (lf 3178761))) (node (node (lf 15944596496403) (lf 8486466129995403804700) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170899) (lf 8265105225299742343240) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 7453151213295266594824) (lf 1794139) (lf 1794139)) (lf 3424567)) (node (node (lf 18143888236565) (lf 963864884029259820) (lf 18143888236565) (lf 18143888236565)) (node (lf 172627486654490) (lf 131955757547606) (lf 172627486654490) (lf 172627486654490)) (node (lf 125909249589412) (lf 96766418878476) (lf 125909249589412) (lf 125909249589412)) (lf 3416479)) (node (node (lf 11476983971) (lf 12080218164) (lf 11476983971) (lf 11476983971)) (node (lf 13490495621) (lf 1130485979774369812) (lf 13490495621) (lf 13490495621)) (node (lf 1666396739890462770) (lf 855785095008075808) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 7896017195049270280216))) (node (node (node (lf 9740205143287027277830) (lf 7896017197248293535772) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351104630041640972) (lf 8486403099391829803072) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 131956429430984) (lf 1130534359763107882) (lf 131956429430984) (lf 131956429430984)) (node (lf 3195157) (lf 108864805060676) (lf 3195157) (lf 3195157))) (node (node (lf 12147990677) (lf 8486529180390187106332) (lf 12147990677) (lf 12147990677)) (node (lf 103915996881045) (lf 1008923970718318668) (lf 103915996881045) (lf 103915996881045)) (node (lf 630813) (lf 7305604282303086018568) (lf 630813) (lf 630813)) (lf 3162439)) (node (node (lf 846764701413228692) (lf 119858310889516) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12886466742) (lf 1035951066711900256) (lf 12886466742) (lf 12886466742)) (node (lf 1108016365720846534) (lf 82473304375316) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 12214255627)) (node (node (lf 12148056227) (lf 126455917625396) (lf 12148056227) (lf 12148056227)) (node (lf 117661167575234) (lf 138001058545686) (lf 117661167575234) (lf 117661167575234)) (node (lf 7986798679) (lf 96768029491236) (lf 7986798679) (lf 7986798679)) (lf 7379562404179991855128))) (node (node (node (lf 11543879812) (lf 819740901202378780) (lf 11543879812) (lf 11543879812)) (node (lf 3288719399) (lf 8486466149786613104704) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1130512370872401982) (lf 14698569923) (lf 14698569923)) (lf 3178785)) (node (node (lf 963870386017198226) (lf 7379508371979579588652) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802102669463) (lf 1080987063388209228) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332689952801) (lf 7231979435594699227144) (lf 53332689952801) (lf 53332689952801)) (lf 3211615)) (node (node (lf 18143888220177) (lf 7379517383576880857140) (lf 18143888220177) (lf 18143888220177)) (node (lf 141300197695649) (lf 16643981418) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129856929895) (lf 114359142055956) (lf 62129856929895) (lf 62129856929895)) (lf 125351439925259)) (node (node (lf 1368103) (lf 8412616117599299239990) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1130511268944838682) (lf 14027399367) (lf 14027399367)) (node (lf 16712130745) (lf 936849888971980842) (lf 16712130745) (lf 16712130745)) (lf 1008889885857775640))))) (node (node (node (node (node (lf 548869) (lf 1116976278525280280) (lf 548869) (lf 548869)) (node (lf 10847144912192639614982) (lf 963870381587398710) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027399305) (lf 16845586458) (lf 14027399305) (lf 14027399305)) (node (lf 2056381) (lf 7674728333653995716650) (lf 2056381) (lf 2056381))) (node (node (lf 647175) (lf 7896071240443822080028) (lf 647175) (lf 647175)) (node (lf 7449468971) (lf 8265123235300205346880) (lf 7449468971) (lf 7449468971)) (node (lf 1613973) (lf 1130534361105285182) (lf 1613973) (lf 1613973)) (lf 3227941)) (node (node (lf 18143619751945) (lf 9150395803058917769260) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968320663) (lf 1080989262411497548) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821457) (lf 107761266884616) (lf 17248821457) (lf 17248821457)) (lf 3424613)) (node (node (lf 53328528744465) (lf 8412535051706494795828) (lf 53328528744465) (lf 53328528744465)) (node (lf 9445602264933595480224) (lf 1130488177992351752) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61030076833871) (lf 7674566193072293806102) (lf 61030076833871) (lf 61030076833871)) (lf 6715317487938654404632))) (node (node (node (lf 2483101701) (lf 1026904285038542872) (lf 2483101701) (lf 2483101701)) (node (lf 12416589961) (lf 8265123229802647207990) (lf 12416589961) (lf 12416589961)) (node (lf 5436448843) (lf 1130500274499485732) (lf 5436448843) (lf 5436448843)) (node (lf 3227907) (lf 936856486981271620) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 9150485866255372320796) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 126456722931776) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843415) (lf 1130534363252768862) (lf 1843415) (lf 1843415)) (lf 3211569)) (node (node (lf 6789122479188201341064) (lf 8265006130714777223212) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184565) (lf 123159664394326) (lf 136902151184565) (lf 136902151184565)) (node (lf 1035953273856082082) (lf 7010456379322219577356) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391859)) (node (node (lf 1008911880453062808) (lf 900818886621462580) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8338874188302428700867) (lf 1130488178260787212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132507057660081) (lf 130851950936086) (lf 132507057660081) (lf 132507057660081)) (lf 8043555118842196099096))) (node (node (node (lf 13221798021) (lf 7895981168451274506268) (lf 13221798021) (lf 13221798021)) (node (lf 11544125602) (lf 1035927976967716918) (lf 11544125602) (lf 11544125602)) (node (lf 7449862223) (lf 16845684774) (lf 7449862223) (lf 7449862223)) (node (lf 3178765) (lf 7305793463174249873470) (lf 3178765) (lf 3178765))) (node (node (lf 83417800140907063963435012) (lf 8486484144393913319452) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 169328347856932) (lf 9150593976835685220424) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107521051) (lf 6493929528659879837704) (lf 6107521051) (lf 6107521051)) (lf 3473723)) (node (node (lf 1946378253) (lf 1116987273641558060) (lf 1946378253) (lf 1946378253)) (node (lf 12685058221) (lf 9150593986731289870426) (lf 12685058221) (lf 12685058221)) (node (lf 61029808136231) (lf 1071957875780075532) (lf 61029808136231) (lf 61029808136231)) (lf 1026906483658555403)) (node (node (lf 8338730055520019054755) (lf 117659824472116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 1130496974890811412) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056419) (lf 12349341728) (lf 2056419) (lf 2056419)) (lf 8855247886883911794712))) (node (node (node (lf 221195) (lf 8855247889082935050268) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 981890277923455040) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1130525564072607792) (lf 1728595) (lf 1728595)) (node (lf 3227927) (lf 7674755370644922777670) (lf 3227927) (lf 3227927))) (node (node (lf 47832447000599) (lf 8855473069064303984668) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 1117010363385823308) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52232909938767) (lf 7674566185375712411656) (lf 52232909938767) (lf 52232909938767)) (lf 3408201)) (node (node (lf 1319063) (lf 1026915280154820652) (lf 1319063) (lf 1319063)) (node (lf 175926222913568) (lf 136354475212896) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 7010483405318030360596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 105560230330379)) (node (node (lf 12148121765) (lf 7379562420672666271798) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 1130517865746268182) (lf 1646665) (lf 1646665)) (node (lf 16712130743) (lf 104464611000356) (lf 16712130743) (lf 16712130743)) (lf 8486367048604578218008)))) (node (node (node (node (lf 548883) (lf 117657945423896) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 1035927976699068470) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 1130496975696117792) (lf 58829979623499) (lf 58829979623499)) (node (lf 140754267504828) (lf 130853293113386) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 3288473613) (lf 8486367050803601473564) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 119859653066816) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1130517868967493702) (lf 52232641372183) (lf 52232641372183)) (lf 3227943)) (node (node (lf 88520954929301) (lf 7896026213243641315372) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076626847213796245654) (lf 15435874380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1153045214564843680) (lf 108860778528776) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457383)) (node (node (lf 10625756950164750401552) (lf 9150404814656219037748) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4765294659) (lf 1130496974085505032) (lf 4765294659) (lf 4765294659)) (node (lf 1966319) (lf 855785094336987158) (lf 1966319) (lf 1966319)) (lf 7895909108658213191704))) (node (node (node (lf 4630618117) (lf 1035911484293300248) (lf 4630618117) (lf 4630618117)) (node (lf 101166211170440) (lf 119858981978166) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436448837) (lf 1130512369127571492) (lf 5436448837) (lf 5436448837)) (node (lf 3293443) (lf 936857586492899398) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 1035913683047907356) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 136352327729216) (lf 3691421747) (lf 3691421747)) (node (lf 1843401) (lf 5903588682303826657288) (lf 1843401) (lf 1843401)) (lf 3375413)) (node (node (lf 6107127827) (lf 105564659515436) (lf 6107127827) (lf 6107127827)) (node (lf 16711688377) (lf 125358687682646) (lf 16711688377) (lf 16711688377)) (node (lf 195719848542244) (lf 828752500785184780) (lf 195719848542244) (lf 195719848542244)) (lf 3424633)) (node (node (lf 3422855203) (lf 963869282075770932) (lf 3422855203) (lf 3422855203)) (node (lf 55530236715013) (lf 1130496974353940492) (lf 55530236715013) (lf 55530236715013)) (node (lf 1085498367919390896) (lf 96767358402586) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 774702705905336344))) (node (node (node (lf 581639) (lf 8855211860285916020764) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 12214681654) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1130507971483648042) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293453) (lf 7674737351848366751806) (lf 3293453) (lf 3293453))) (node (node (lf 10537312403) (lf 119857237147676) (lf 10537312403) (lf 10537312403)) (node (lf 101716973740181) (lf 125357748158536) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868826) (lf 7453160220494521352200) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3375425)) (node (node (lf 1946329101) (lf 8486466138791496826924) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 1117012562409242714) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 8781532961585907662860) (lf 131407143526599) (lf 131407143526599)) (lf 819754091852234763)) (node (node (lf 55528894275619) (lf 119858847760436) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 1130534358286712852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859763) (lf 108862389141536) (lf 1859763) (lf 1859763)) (lf 819738700165857304))) (node (node (node (lf 42334217805837) (lf 7379517370382741323804) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 105560230428736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761491) (lf 138001998348358) (lf 1761491) (lf 1761491)) (node (lf 3490073) (lf 130855440597066) (lf 3490073) (lf 3490073))) (node (node (lf 10256777044238889312274) (lf 1116978477548781596) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 11437512784544503578662) (lf 119853881704524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195735) (lf 8191120055436793167880) (lf 123710025195735) (lf 123710025195735)) (lf 3162443)) (node (node (lf 1564827) (lf 1035922479409578028) (lf 1564827) (lf 1564827)) (node (lf 106115691389105) (lf 131956697071716) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630363545428901930) (lf 936849887495585812) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 125351037075463)) (node (node (lf 15369412773) (lf 8265006136212335362102) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 1130491477735243802) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117028512710705334) (lf 12349390886) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 119856968712216) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 12214435894) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385855918090) (lf 1130512368859136032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17248952545) (lf 114361021104176) (lf 17248952545) (lf 17248952545))) (node (node (lf 5435957257) (lf 105563585773596) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 8855446067257749012544) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104422856248573974) (lf 1130517869235929162) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3195179)) (node (node (lf 101715094462601) (lf 819749697295401004) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 16107044940) (lf 12416639157) (lf 12416639157)) (node (lf 6778806339) (lf 122054918258696) (lf 6778806339) (lf 6778806339)) (lf 3539307)) (node (node (lf 10805813401) (lf 7896071253637961613364) (lf 10805813401) (lf 10805813401)) (node (lf 13624713411) (lf 1130511267736879112) (lf 13624713411) (lf 13624713411)) (node (lf 62129856716849) (lf 12349259798) (lf 62129856716849) (lf 62129856716849)) (lf 8486204919017992585240))) (node (node (node (lf 10000343173) (lf 10201415704) (lf 10000343173) (lf 10000343173)) (node (lf 25841543503907) (lf 8855446061760190873654) (lf 25841543503907) (lf 25841543503907)) (node (lf 5436465223) (lf 1130534359360454692) (lf 5436465223) (lf 5436465223)) (node (lf 3514795) (lf 936859785516154954) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 10469605404) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 1080973869248512072) (lf 417811) (lf 417811)) (node (lf 1646745) (lf 6493920521460625080328) (lf 1646745) (lf 1646745)) (lf 3522869)) (node (node (lf 120407060603027) (lf 8486403088396713525292) (lf 120407060603027) (lf 120407060603027)) (node (lf 3422904347) (lf 1080981565830152278) (lf 3422904347) (lf 3422904347)) (node (lf 130307497435301) (lf 7231889365801174908940) (lf 130307497435301) (lf 130307497435301)) (lf 3539321)) (node (node (lf 11476967587) (lf 1035926877187440692) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 1130514566540247052) (lf 125907571876035) (lf 125907571876035)) (node (lf 811091) (lf 130852219371546) (lf 811091) (lf 811091)) (lf 7084360455804573614104))) (node (node (node (lf 9739988966106397196292) (lf 7084360458003596869660) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 7896107289032050409536) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 1130517867088445482) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260687) (lf 122058542137406) (lf 3260687) (lf 3260687))) (node (node (lf 12147957909) (lf 8855446047466539712540) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447589) (lf 131954818023496) (lf 103916265447589) (lf 103916265447589)) (node (lf 745501) (lf 5903651732698609958920) (lf 745501) (lf 745501)) (lf 3547567)) (node (node (lf 103914386186389) (lf 8265123224305089069100) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228309039) (lf 1026943867457142880) (lf 4228309039) (lf 4228309039)) (node (lf 135805726941351) (lf 828744804740546580) (lf 135805726941351) (lf 135805726941351)) (lf 864791188308672523)) (node (node (lf 55528894275589) (lf 8486529193584326639668) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 1130494776001740822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147495) (lf 828755800930730020) (lf 8121147495) (lf 8121147495)) (lf 819738702179123224))) (node (node (node (lf 95118293049477) (lf 8264961085922410414108) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 8043744292016778559552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 2056376) (lf 14698602707) (lf 14698602707)) (lf 3277083)) (node (node (lf 14429659287) (lf 136349911810076) (lf 14429659287) (lf 14429659287)) (node (lf 105015777091751) (lf 1026943867054456908) (lf 105015777091751) (lf 105015777091751)) (node (lf 123160269373654) (lf 999900281473581064) (lf 123160269373654) (lf 123160269373654)) (lf 3359063)) (node (node (lf 1827007) (lf 131952938975276) (lf 1827007) (lf 1827007)) (node (lf 106115557171377) (lf 131956831289446) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676909) (lf 7674737328758622568468) (lf 15906676909) (lf 15906676909)) (lf 1026943867054456839)) (node (node (lf 125905692565637) (lf 105565330604086) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477224663142137864) (lf 1130500273828397082) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 25233924214) (lf 828759099868315690) (lf 25233924214) (lf 25233924214)) (lf 8855337958876459368472)))) (node (node (node (node (lf 106663500726404) (lf 8855446045267516456984) (lf 106663500726404) (lf 106663500726404)) (node (lf 12416508041) (lf 8486466144289054965814) (lf 12416508041) (lf 12416508041)) (node (lf 1786059) (lf 16845635616) (lf 1786059) (lf 1786059)) (node (lf 3162371) (lf 936853188446388286) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 8265042150715703230492) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 1026926275271098432) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14967038103) (lf 1130525566220091472) (lf 14967038103) (lf 14967038103)) (lf 3440941)) (node (node (lf 10268876937) (lf 7379562415175108132908) (lf 10268876937) (lf 10268876937)) (node (lf 12416639129) (lf 119861129461846) (lf 12416639129) (lf 12416639129)) (node (lf 15369789635) (lf 828744804203675660) (lf 15369789635) (lf 15369789635)) (lf 3441009)) (node (node (lf 15101075617) (lf 8486367063997741006900) (lf 15101075617) (lf 15101075617)) (node (lf 14161600707) (lf 1130525561388253192) (lf 14161600707) (lf 14161600707)) (node (lf 132507192107217) (lf 7674728322658879438870) (lf 132507192107217) (lf 132507192107217)) (lf 85772107743256))) (node (node (node (lf 11074117765) (lf 6715389547731715719196) (lf 11074117765) (lf 11074117765)) (node (lf 7181033515) (lf 1026920777712959542) (lf 7181033515) (lf 7181033515)) (node (lf 6375989323) (lf 1130507971215212582) (lf 6375989323) (lf 6375989323)) (node (lf 3211529) (lf 1071971072872398928) (lf 3211529) (lf 3211529))) (node (node (lf 29138736029715) (lf 963856089278496796) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282388643) (lf 963880278534307912) (lf 12282388643) (lf 12282388643)) (node (lf 6376087635) (lf 7674512142180183867400) (lf 6376087635) (lf 6376087635)) (lf 3522871)) (node (node (lf 18143888236557) (lf 981879282807177260) (lf 18143888236557) (lf 18143888236557)) (node (lf 172626681348122) (lf 136353804124246) (lf 172626681348122) (lf 172626681348122)) (node (lf 1062975421309026468) (lf 882806691430170636) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3383707)) (node (node (lf 12013854883) (lf 8265105214304626065460) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 1130488178797658132) (lf 125907571875973) (lf 125907571875973)) (node (lf 2056439) (lf 882806692772347936) (lf 2056439) (lf 2056439)) (lf 8264952076524132401176))) (node (node (node (lf 13490004101) (lf 8043591149838238384156) (lf 13490004101) (lf 13490004101)) (node (lf 97318390292645) (lf 900825485704495168) (lf 97318390292645) (lf 97318390292645)) (node (lf 15034097864) (lf 138001058758704) (lf 15034097864) (lf 15034097864)) (node (lf 3227925) (lf 111063828348996) (lf 3227925) (lf 3227925))) (node (node (lf 12147925125) (lf 1026906484061798428) (lf 12147925125) (lf 12147925125)) (node (lf 846777897163571364) (lf 1026938369496236108) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1567305452923486236) (lf 7453178234893030866952) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3211591)) (node (node (lf 846764701413228684) (lf 8412724198492798189612) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581121) (lf 126458870415456) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 7010456383720266088468) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981890277923356679)) (node (node (lf 15369281699) (lf 12080463924) (lf 15369281699) (lf 15369281699)) (node (lf 126457260597442) (lf 1130507970141470742) (lf 126457260597442) (lf 126457260597442)) (node (lf 7986798647) (lf 855785095276511268) (lf 7986798647) (lf 7986798647)) (lf 864774696439644184))) (node (node (node (lf 11544002701) (lf 8855256896282189807644) (lf 11544002701) (lf 11544002701)) (node (lf 4228259887) (lf 963875880487796800) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1130514569895690302) (lf 14698569875) (lf 14698569875)) (lf 3211553)) (node (node (lf 1253401) (lf 810742496027377708) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 1117015860944044108) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510223393) (lf 7305766411889671651336) (lf 6510223393) (lf 6510223393)) (lf 3277151)) (node (node (lf 35736342732825) (lf 819754093328646196) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197630113) (lf 136355548954736) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129856929871) (lf 122055723565076) (lf 62129856929871) (lf 62129856929871)) (lf 15435874315)) (node (node (lf 56628540137507) (lf 8486403093894271664182) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455614601) (lf 1130512368456482842) (lf 114912455614601) (lf 114912455614601)) (node (lf 140754200477880) (lf 12349423658) (lf 140754200477880) (lf 140754200477880)) (lf 1026904284635693080))))))
set_option maxRecDepth 524288 in
private def p29944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cdc041816918ee0a1c0348f150492085c17b821f06ba0d7c0bb8173010e3cec7708ba9174a2eac7778b809e7730446138b911dde2f6a770c06904a6023c00440878c02021c2208447088a3b8479cceb919213cde0418f151e6b092462d4f338cce03aa798c44702d63162318c057000603aa14fc29f0111020e0418217010606f426186070c0605dc0b9816f02d20e2c1ae82e904322f743188c5e9e571ab404446319e5e18c2754c7290ccd1ab633386958e521952318cb9300960a0404a8c1317f23cac08280a70cae3aa4075429f8cb20a7c310c6310d590026140860105363bcc35280090096013c3108bd917c61a5475c82430ad22f92797c06700d22fd2793cf2718513cb60ac8ee69e4f09446264f018e72198a041c6070c0a06f413884c302ee05cc0b7816918b601a41438083184e2f545f88c0b186602642238f011d320414614821f17153c0609d813d00f200f45e14083898606f462d828700d205a40b98177010630445ed8c67088e3bbc7808b909d33012c74c4f01843e317a777c04b004e024c082895980ae0224777863c8107130c0de8f0118b606b4143806902d205bc0b981770c0e181413886010b8e16fc12880831e4e0bdc1ae821306be0a6c2ae86a51d72188434a82430ad22f940258ee081071804041809912b2107c60c4f2b97ba31d4025844701113c9e3008bdd0096256420f8c708cef1c6c33b4959850e01a430084410ad2256412186970c4a194c044809917de132460e4f01802a181c30281bd04e201f2616cc2d17160fac6174ee1850e01a46328c31183232641288099088e3bca261c6070c0a130c7708f011e4e3ca613881bd837a0932793cf011e4631e2792c54307ad3c8e1b78f2185ee0d7278bceaf05353c066248f2118d63c8c2618f1704c231741418069009a05dc6538ee501121954314868f1dea0ba47804f239e4231ac0b48c2101262e8c0b98f231e033c041ae4f238b9616fc113830e9e433b8461b8c490356130c127816f1812019c7908f1f013205a46104f219dca05dc6534f1f84fa01340448ef30caa0d7c314835d0d1e0ba41014ee19e2e130c127826504ce3174635806904f605dc0b98169194e2fb46108ee50096026404486550c521a3c7708c491de63bd478ec35f05d20d72770cf170986099462e806904ce31ac13d8177194e3b940b98bed009605a461080990112194431086a5049e0a6c1af8ee106b93bde7798ee51ded3c6e39c868a9e2f2eec2618f1502d2308404680650c0e181478b8c5d04ee05dc0b9816f194e2fb4604813f1e3a041478d4f1d80963b946458089050608546244f1b84462e8a78cc73b0ce53c5e5dd84c31e2a05a4610808d00ca093c300825f049a30dc00e802d02de302409f80710c8e1884338817702e6108c6538bed193a029c26481309e2b181c3028f1384ea3c4613c8f0f836e0932786c7390db93c2e39d86528987130c63c4c8b814e012c64544c3849231740b48c21098631ac1b7835d05d20be417b8bed1892012c0d882830442089c1018c3717461a2c0138093020a3c26310863d00ad130e1248c5d0986094461b8253177600fc610822517463c2409d80789e13012404c827b00d205dc0b9816f194e2fb46048ee5020a3a6605380891917194432986550c421894314867d0ce6199c0c7813109c603b2316c099009a063433e86810d061884314862d0ca21a2c32086ab0112081402e80570542150c1e4844d005232546518e9919153c1e1018f058cd23c0e38d8690979f03ac02b86630e7218f24a5c67f0e761972261c4c30c0217242df817702e605bc0b48ca717da2f3c64e8eb9192a1294247894a9e030dbc63c4eff806a01f277ec6310d253bee0d1850e8e231cf43884ef98d26022431886589def05ac6534ef58362080a779c29b1de302243528eef8e721942776c3970a712f3e6048c21179e181c30084c910923bae0af8ee982ba00f403e4bcf827604f409f8bcf17763b9e01e80789dcb1804221843f1dc7325475c8c9c8e430c842ff46358c6a1c82770c2f718f1130e0bb816f194e130c60446bf8b2616b231cc6390d7d3b1e76386c0837f06fc0e085d29dbf0f1428885669d873b0c3604edd85623b6e2fb82c91db31cb476bc73d0d6118ce39786330da60d8a37bc6f70c7718ec39585f69dab0ae41704ed381760b22768c6110bfd3b3e753801e9d9b06241b24ecb8c761b3c1b24ec98d9e1ae639f86b89d8f1cfc3574ec5855e0b224a1c0e705e1212e4af84d9128519be26d884a8c6f18dc3374ec38e7e1caa760c73f0ded1ace39886b29d7f006400d85268927178407384929d7b0a640c2836684c706dc13182449d770b5405680e09d730e742114eb786463ad61a082de9d6702a40704eb1853a3abe34587390d493ab61a1860e8237046c0314eab8dc63aa638d86689d4f06e40dd85d29d4b048c751c40700c53a860918e9f880a018a37dc7390df51436286860e9d3b2e6c2648b9e9d3707bc2a0441b872e106a74cc3f9072a0f7a74bc3ff07bd3a5620180629d270ffc1ee41e583f2079400f4e918696183a747c3450c1d3a360de82449d1717d42978e898e5a1c1639e87049d0f17442e1816d02de0c32742c5db0bed3a0e2398475003d3a0614a859c9cff0ad41a883389cfb06f41094e7b852a096273cc45108ae2bfa73bc3cb07e1) (ReplayFast.packedGroup 6 0x2fec2e585bf06263e427bac6cf17ee262c5fd83611555262e36780c7052605bc5fb898b17e6013413e8f7506ba164c17481690a86163c5f782090b2a02647584f758d9e031c0b78bf713160a4c1af8f749f2b1a3c1014f7597e609f4026860102d205dc5f78f7f180a026475c8c0100d610fc779498b9eb2181c30281bd1eea085c13846cf818e1b3c0b78c068d9f301c2e585bf02da1b3c10d8313190a262c7c8ca4f06a22aaa367c16d0d9e262e15189748d9f2aac2e585bf061a31b432ec351149d0cf60b2838686673b6416340c7818e05bc5fc80c7049e09242a2816902e605bc5f78bd117ea3e445c38105106d031e0638333067a1b0439f86cf0cba31847ca822118560d8c4c54f95866631b232ec0c706662fec0b68bdf049e09246278239067a1b0439f86af04a2094c5da8f8d1796028432e87c585620b1a063c333067a1b0439f86af049e0ad43e2816f0492313c11c80c7187e3e4e6368217043630ac1288c60818f05bc1278249189e01a40b68bdf18da031c1288c61044e2e540b88165190630547778f8b887e3e1e79e8c7e9e7731fc2208c86818f31b41278c2b058e08941108b9518c2031c5da8253189e30d60db824a818f02547c7816d17be3e345e580a102063cec7c380c68f8b0ad41748333067a1b0439f86af049e2fec124835d17ea05cc0b48bd117de2fe42a2832306de3e445fb8b8704a2041416387c48667093c1998f8b056a0d4455589a1069e093c2e58f931d6e277c12485c70c0a30d46124f8b86660d3c7c5433d867a0d3c199833f056a3e2e7ca816d1f153e5612789a184922fd2199c3331f2e3e524c5c5c70c0a14ec4d089f3147e074c4c549a186320c5c4d081d3153d3e562e38605149e3e645f88f9b062e3e527cdc6070b96171c30282df1f293e665fc824f1f313e5e199824f06a22aac7cb8bf91f3308845fb82531ea62e9a7cbc5cb0b8e18145f88eb71f2b277c61ac1d30a762db2199c333069e172c2e386051f2a0d445558f931d6e277c29d8b6d03a630d27c9c6070c063e4c0e4832f06462df44ef82c70d6e1b5c39b8e849f2b05b41a78f8a9f2705941c24f8b8b96171c2df8605149e0c341898321062e085c1088b7d13be14ec5ba85d716da074c2898e8a867b0cec19e82b7056a0ac411c865d8cba3e2c0b78b8717f23e46113822517ee09445f84f8b849e2fec5ca816d17be3e2c5da8f4d1f1a054c5e58c15020205b45ef8f8d1796012c07586630cd21ce438d865b0d22031c77a8031187e08646154f8b84aa094c615822318c119767c58bfb0cba059460a465d82da2f7c04981051f1e012412780570c7a18fc39c873b0d16197477a8c3f018e2ed412a82531856085463040c78c023e345e580c7027604e400980789f1b18047c64f8f8c02008c0128bb517963e36055815502713e2e024806902de05cc0bb816917a230145f78093020a03ac334871b0cae02247c4c43f1e7a30024c5c3190646262a7c3c65d0e7618fa31dc2b1067618ec3604f8597ea15a46004f839d3a2e1a7accf59051e181c3018f831eee0d727c1cf591eea172c2df8f8182e60c3a7bfc5c70b7e158c2c94f7d84f609f461c4f75851e0a4c30386031eea3dde0b4838a9eeb0d7410885929eb309241478f59052605a40b9816f02ee164c2c78f2f0b2a3dd410f8559052e3df45ec8b8517d209ec0248f7705393df614b8f7b8096316c13d829d1ef332947bbc443087e3cf46464f758c02171c2df8bd7187230346228563009609ec04c8eb9053a10fc6214f1f888610fc78f4f598a8a3ddc7b6816903fa09242e385bf1eea023c04e80990b262ea460d8f590ac52f0e5e1810117a93dde7b6816904920a5c7bac27d03fa01342e385bf02ee164c2c7859502de158c79783c51eea0a747b8843f18b13dd613e804d0b26163c2a185951d623cfa7b6c28f05253d9e7b68f67175d3dce08280569ee3180462a8eb918a53dbe394868e9edb095c1298c249ed31a047b2c7290c813d8e3008b9b1d722e6279dc04d1ec93cd63008441088a3c7e6218eb918811ab602580890d5a03ca149c2930c533cf464d42eb8c020baa312c24918a90bae126801d08450a5e04c809517110a4e6348f3b05d602641498371183d0a4e1758f631e6a06c42618569009a01ac63482810c0a180c1ae82e91dea1a34312869704860a4c14b85ad15510bae2618f350ad23da479d8f63088201ac1758c688a8b0cb418f835c85d706c402682811e3e022412886550c521a3c79f8ef50a8a0ba4175835d065e0c8c4ef8b7d058e3dae76c85f49e6b3cd462d824f1ec6130c220806b18d209340b481a91e3e026460f4f6982e62faa79dc08302e605a479d4f6784a22eaa08dc03702353d9601280569ec7020c6234f619886151c6464ef18e76192214ecef105393d7e2a38c929ebb18045f98c010a8e3ae45ff4f5b807e01e27acc03507fe018a34ac6950d1d3d5e0d1838a9eab013479f4f53807e01f27a8c13f011201cc7a7c6510e72191a7a6c03500f104563038f4b00c60454088815c9e97181c01a803702c13d26220844519193d1e32a80888dcb1a4c38086e49e8b01340278c409e8708147a0c1a904993cfe0d882049e7b180420f4f3b8c0e180c2e585bf061e0e2c1ae4f378726123c1eb4ee18c0211042228c651d72318a043c5690726132420c40838986)) (q (ReplayFast.packedGroup 6 0x5940b8816f00921804174823b188a320c60e81bd0126041462c8c7500d20a1410b8c33004e06b477780570c7a1ce436e861f1f72326475c8423192200741c6839704260044644854301d20fac1e94fb9887a11046488ca70c9315642c9423b8eae02140b2816f0092180411d8fb3187e30340828c8d1e3e3dcc61c8249049a093c00c801d0272108c09d8c4300d63ee439d864900e22eb41308c3b06c209fc7794fb98ca619fc044835503193dce0428f1f191a1d5c0b28c0d020a05bc61f8fb3009201a414289589e3f008c0128bad1f1a2f12646c6011e3d08ee300823b185b10fc22384431dca164c2ac841f191908ee3ab816502de012461686dd0e7218f411d80271f723dcc60a4fb98476009c61686dd0e7218f40de875702ca01247dc8c0f1ee7024c7b94fbf851a31727dccc2d0dc21ca432a81650092014403482851f7e022404982971f47086c6084f7b8ad23dd4610423b985a1b84394865502ca05bc024823b042e30946158c0b00d20a147d1423b985a1b843948655037a05940b78c4d047601a47df8c2a847705bc3ab81bd189a30b4371871b0cd21b84394865505d204a4063816502e206d410982151e7a31c4035856918f2163c2ac85951f7e30547dc8c61012608ec7bd4fbf80920a146098fa381260222617c361054130b63ab8fa31f7e30b410b8c76985b0124028860118623ae42118c2f071a0e5c2478c2d079d30960de8c4d042e30927dfc757009205bc1748fa31e4a06f47df8c5a9e4b180463f8eb9084631f400e838d091e3c941094fbf80d21d5c0b282851dde307a7d1c1bd0eae04a4063816502de01ac7d18569189e303c1468c4d042e3ef67778c249f470ba43ab80491f463ef42a18f3718f21564617821718dd31e661b821718f13ef61098593036a30da7d1c06b037a1d5c0b2816f1f7a164c03581bd0092150c79b855918fa305c7d18c529f7b321c6108c5d1f470a147774f4187d60f423abc16d17d502160b2817102de05b402480851f462f4c5ef8be901260a247de87571f7e022432a87290d1e3bd41018f4117b11d5e0b6816f1f462f7c144816517a6024c04285cb0b7e07f41898129018e01243038603070e2f6c1b087571f813e8e0b280511f923e8c7e3c093052e30427d1c08502ca05c40b680491f8e0a245e78fa1020a2f0460e8f8d175201947e886930e023e8a7e8cef504063f367a08c0e979f012431887010d26080c0068005179d3f26042816502e201247e382891f9a3f2460e81050c621c043498ef504063f3e7a08c588c630124322866b0c613f367e38289010a0594024809301162ea47c682611782303c08180a11dea3c140754fc99f8e0a2404280491f921c6c32b86910406082400585430112164c7e5c4471dc93f260428fc901e23f2a34ac69504113f2e0b28c1e9f9302140b6816f0b9616fc0fe83131f893f1e042816d02de172c2df81fd062605940b880490c023e3c60a8c830126041402b86430e3603c45174fc58c0228ba7e1cc191d72305a078c6830cd20124300810501d603c404f84e3027204ec0c746cb81120d6432b871b0d953eee607825f18152ef60248601020a03ac0c6809f1f7502160428129018e05940b7816d0092181c3018bd317be024c1448bbd070e3edc1b0876d1f8305b40b28bd302de2f7c1b0817117d23ef4779824f049208f45ec4bbd82da05c45f48fbd02de2f7c144816517a6024c09480c7009218047df80890ca21ce43238fc1174a008c7e18fa1177a02ac09c813b00e601c4127841f04922f945ec84290ad22f9c7ba8bec9f8705b47e08ba5004605c45f48fbd02de2f7c144816517a6024c0248fbf12b13c2678486509f8305b40b88be91f7a05bc5ef828902ca2f4c04980491f7e022432887390c7a3e345de8025020e015a7dfc06900ca2f641308ba49f7b180421f844317ca3ae45f1408582ca05bc024860105da3e3c60a8093020a015c31e863f0e721cec32886630c923ee4042827d05063184627824904c209341278bb5003201c47ddc13b02713ee60b78165182a04140498171190601243008fb917960284076848f18fa3ae463f806b087e02227dcc16f02ca30540498171190601247c68bb500ca3e2c0444fb798c20bb45ed4f0b8022022478586228d371c0434d4f0f984e3c3c62542f985f23b2a7dacfb51811097e0db825e9f6b0cd462e426184c209227a7cf4f01113ece049816518193ec605180a117e605b45eb4faf98960cd46304fad8da60d9a5d9c13b027e3e7c5d9425f84be092a7d0c1031f413eae7b4818c9f53024c0458c1118163e7c5d44fa7814e03aa7d2c16502c53e8e32c8089087e3cf460c46c38e7a1b0a754c049012606340758ea90d013e860838bd28c9f1c043274f9f84ce3d6a369c72f0da53e761f58bfc9f371c0431741138e36195a087c6070c06044c08783849eeb16942c74ecb86de0d72360cecb0d811cbe398872e93172fec0b68bde8d9f0404164433d85620b22063c0c70d9e262c7ba833d19093e662118c7e9f230934627433d82da181c3018f99067a3e427ccc6070b9616fc3028313061a06f410b827112e93dd64c58bfb0d9e031c30386031f362fcc7ba8383070e0c647cc4f9b837a181c302897504e2085c5fc4f9982ce2f441768a4e9f2f013477a82031e822fd27bac98b1f2e3dd40b38bee9f2f) (ReplayFast.packedGroup 6 0x12400180ed09160414049804900ba0f9c0008f0f18ce0a0c79f848f0a860f8c63140018046001400080210126012413e86dd05420224102813b0b2a160c2c7862c824319d408280930092063409d81210cc619a439c871b0c7a1a9432b869100ae008400080050046081c36ec27d05360a840448205049e16542c180790b1e2eea103c07b176104860498105031a04ec0c987570c06081c174835d0c0e05ec33a838b02ee02140248121014e04fc07686dd177230cc4d0c03f00f504865f88c050dba03b404f80a1177e010c16d812101c11d5e301820705d20d74303817b0cea0e2c0828093010a0124326863d0c821ce439486630d021aa40c9818d0eae2fdc13e829b049e09444d04757827605dc053813d027e03b436e8c6717722f3413e829b049e3b9a36ec60109c6151440b4675840e0ba40bb8105012602140248ecb17f231d403380a70cea30a401381ab0c9a18f432087390e52187c3318681002203b40c9838d0916123c27e8c6f18e60ff41ee4675810a2fe403381050126012412f8bb3189a322c1418089087e3cf4638464d809219d21abc0f1020a024c042804906ae193436e875717f631840538fa71d52198c09d813f0e723bbc5da863d00b23e7c0138c2a8eaf0d5c326810501260a245e7464d86ae0214078810501262fcc61f80a70c9a3aa45e28bac86af0214078810501261d5c5f98c3f0c9a2eb41ab8bc5827604f45e28ee71e6a3e3e19a8c389e6b093c024826104ca30ec611827f004e0a6c02b8c899eca1aa21abc64d175a02145f980f1020a024c0c6868306ae0cd438d8c390d560924130824f053630ea326c08517e6019c0788105012604fc0c68683066a1c6c61c864d0492093c01180708eaf05ec042810501260124303860305da2fec6368f2b00ce029c3ab813b02be32240c683870d021a0c13087290e36313c31386410cce195c14180ed0112122c79a805900220f9c1e3838d07ba31f279ac027044230aa3abc2ed1e6903c61af80f105d20d743ab82ed19123cd27b9c3fb07b93cd6777808517f6029c0bd80e302f2041404980490c023dcc02c863d0e72198c076848b09ee13e479a4f738042008c03d8bb49e6b02145fd80930092016432087290d023ccc0c74f2b835206c47c84eef82f6038c042817907ce3cac7778c809e570fb4795849d18f93bbe0428bfb014e05ec0718179020a024c0248eef01da198c39c867d1e66063c27c845e9e6704f409f8bcb04762ed2777c6010916140427b4c89810a0ba41ae82ed17f6029c0bd80e302f2041404980490c0204ec777818f0d021ca43208667191203b424584f71e5614046404f2b87ce0fb41f78c7d18f63c7e1ca83dc9ddf05ec04282e906ba0bb45fd80a701c605e408280490c0213e427b848b01da198c39c863d19120f9c24e8c7d07da117c6404c89820a024c024805c986f063c24584f909ed1d5e1af80f105d20d741a88c3e8c6304840ae423b807a01ea078c1050126038c042804901e2081c5f980671f4e198c33487390e3618f432b823b011218c46118675804e015a318c0930092015c0108023175a3e7c03c8c3b04ca3df21e9c0230ead08ee30085cb0b8e16fc79a8c8d189231142c98177062630fc7e2865d0822310c75c8562840f041404980850dba08ec5fb820717e2097c1e98bf4840f04140498085009206ac5e7863105161c046048693040d08ee36e823b020a024c0248fa70cc61ce431e86751762008c02b46dd820a024c13e8bce8ceb01240828fa70cd21c6c34886630e7218f40498675179e015c1458005004e1b74103c207185b150c2c94757827e01c236ecc5d04be30da33ac10501260f4e1418bce81e303c4303817b010a057c11dc049020a08ec7d386630e7218f4334871b0d2204140498049179e015c13e8283051600140138f0f040e09842a1859318b908ee0828093010a2f3c13e828317ee09845fa40f1810a04ec082809301c601243008bf300ce029c7d386690cce1c6c39486570cea04c4078841f188503c603385cb0b7e13246228177062630fc32e835308220222042c6010b9616fc0b6816f02e20594042875704760f4c1898fb3187e31146068f1f1ee630e4124824d049e006400e8139084604ec621806b0dba0d847e28c3b01e2098438d8bad0c9a01c236ec1051e3e3ecc0c68ea90d063ec438d8bc50c9a3e340388bac87a718040de83d3191230b436e4c8980d201ac5e0cf3d18a91b761e981bd04761d5c0b2817102de05b402486dd189e303c04981051912022432a8bc10e52000c7994c89837a303c2df86030b920a3413f8c5d1896164c2c785a50ab2143c62b84a518a613f42478b2697831d5c0b281bd181e04140498c888dbb1d5c0b2816f02da012430086dd1dde3e840828c13182a2ef45e08285004602ac04481390ca204ec39c864700e2094c7d14eef8dba08ec3ab816f00923bbc0018f8f01d60a1479546dd82ca014404982970dba3042777c16500a23bbc7e3816f1dde3c247bdc04912b13c26142827b18c13bbe09480c700921b74644823f011132260248f08977b2ea47c68bc08dbb04a406381650126025c60d8f3d1ef630621e9c1bd04761d5c0b2817102de01246418c1d18b2024c034828507a6022432886550e721ca433e8667177a0d8463a821b18cd0f4e0b88fb91e7a326211dc757010a))) (q (q (ReplayFast.packedGroup 6 0x93400e81a9036e108c6198c99004e110410480890a86151c3288c910e72160a02ac62d06ae059c0b980490c0e1804301844707a60e1c02a86c900ce022432a87290dc21a4433a8c0d187e310c3658c3a8ceb19d4301860702e6059c1c38601035206ac795824d1e1e303c62a86cb86c213245474675888e012403380890cae1c6c37f86550e521a3c301860702e6059c1c382090406151c17487270d9619d460c84c900411c9e2a1844718fe31f462784c9049a00741f2848b09d91b2e33a83610d96008233ac067088e180454786750d97132463246c98c06181c1ab817302ce0e1c223808517e62fec5f78bf717ea0d84126876d035219d202ac6030c0e0d5c0b9816707a60e1c223808500d201545f98bfb17de2fdc0d883610ce90f4e223862d010a012430083d3018e2fcc3648f2f17ea3e1404485691d72108c32a8f5d17fe0e341cb872917fa1b847a046c9810a01241268261003a06a45d380650046022410486510a86151c39c8bff0b0718f42c143d3888e18b41ab81670092019c04486510caa195c39c87290e3618f4370868f0dfe015434883d3181a30646078fbb0992093432684ed00323f4407f848b05d203f21e9c4470c5a012403380890caa1ca437080550d22195c38d86ff0ca21ce431e86470d921b2c2648c550492098412783d3176d1b2e316835702ce171c2df84ed09d2122c27e86cb18a6315c1fe86dd8abe0f8a365c0850c0e1804130825f02be233c0c0813f0c9a2eaa364c4470c5a012403380890caa1ca437080550d22195c38d86ff0b8e16fc1e285670d92310c27dc4c909f613a2364c4470092019c04486550e521a3c2a38f430d57180462a84c916991a4602486010816108c00e838d072e09346288c390d223dc202ac4470c5a012403380890ca61cec378867306ae059c0b98601083e0152348c5471e81015603384470cf20cd463f84c90ad2015233cc335182918b61ab816702e60214049809501162fbc60a862d18210d5e0008bea84133be410240558832003c0a0813080a700040ba8bea80070cd45ec40018b9616fc0718001000601541ab834f0626014c104462d975209841bdc335181d0826176867905120d3c0718085009208240bc837b0356080c1acc68f0e521b241ac420982d6307a090c601088211147e140538002000c02a835705da038c2e585bf069e0c4c33c828900920a3c04a820900a604843168ca682430bb433c834f0c0e180c0b5838700ba04844f9462d80ce0a243168683866a3162316c601049a092400e824f08463bcc2208c9880a7012414482ed012a082433c8067010a014c31684470d9518b677b8fb5049e0922104c5930b1e150c2ca862d041119e60428c0686f70cd4787867906f627da33ccc4d04be30a21abc357190919d61458049012a022432886550e721ca4352868f054208142be8aaa8cc709f42c9858f0a861654102862d9d5e0a821abc0010c82081c02a8003010a05a45f783570c5a09f4141828b1822303c6108249054e163a316c04918260dbc60880950c5a30842c9858f0a86165415086a90e521a3c1028f3f1f99193e1268c0e8c5b15ec14940558002021402a86410c5a2fec0b48bee8c8305ac0bb8c148c5b000402a820706be0d5c642458387be0f9c02d44e781ba1222272c73d0e4e16f21abc003000205a41ae82e900a609f4141828b1822303c6108249054a163a029c049014e0d5c60c84c9087e019c0288fd10d261c0432c862f0cd619e40448fa701e604c414b809700a6122c247813b1836305c7d483fd03560f741c6801086af180475c8423182e0074247824d01e6303c33482831e063bd2103cc8302d2307202ac0030002038c04286070b9616fc302834f05120bb41898fc50cba0154078812102f2081c6338095179e040c5e68335025a3164440824d049205640db8278840f0bb4033828900920cd40968c59049a092413081a9049e2ee4101808b004601c4327869282430bb4144816b014e019c0248601040e305c0908c1b0a0213dc24580f30cd21c6c3488fd0824305ac0248097086e0482103c16b00ce01243008eb9093a306427b84110a02306c04b812181121954394868f1fa103c6602816b17dd015632e82ed1f8a0a241a780e3010a13840bc8055010a01243ae8121091e139c5ff80f101121954394868f1f2d04863ae84e101c6021402486010b7e172451284a51d72300421f80f101121ab432a800d0e523e52078c6011d72021404a808b012e2fdc5d38c0304c214241fe8f8508ca16946044055869e038c04284e102f23f1430085bf0b92019c05384c9025a22040cb819b0fb628ec27184e5144a1ab4252809700aa3ae450283fd192d000e00080e3010a18042e585bf17e630340b4816b062630fc6228003004213246218423003a09347c7402186a23f12001c001181a05ac6228c8d02d230fc0428bf300ce012430080031892163c2ca802118720934124801d049e108c62184c900ba0a9c61d809504fe0a7a02ec601151d00860008c0d02d230fc042833517e5000e0008c0d02d230fc0428bf31f1e0004606816b188a05a461f828d191a02145f98067009218041268249003a093c2118c4309922a3c61e837b18760254779400186ae03c46238177020a024c02486750eae048434086830e521c6c32086670d1e195c3558057020a) (ReplayFast.packedGroup 6 0x21e1eb82070012021400081bd1e5e012407181730cea313c64382870112194c39d86f10d22021c63f4691810a00040de8f2f040e01241eb8009190e313c14380890c02108c1bd839718f504ae1eb8009078a021400081bd1e5e012430085bf0b9204b4095869102f6059c0b4816b01e22f7c2528c4f190e123c1438b1b0ad21b22348c69102ee002434884c302e60f1400081bd0c0216fc2e484a50d2e2ece1438bab97b231642478b1e8d2f1a440b9800500023c8c1038085037a3cbc02480890caa1ca43338c1317ba13ec2478c748d2304ec1eb8207001200140428001037a3cbc0248c4f190e3054143813d027e02245e58bb50ca63e7c773873b1856093c31186970d212ea604486510e7218f402d498b80120214300872708460dec1cb8bfc8edb303c09e8bc689f7012408280ec87af021400081bd1e5e081c024800907aa022432b871b0dfe195439486670ca21ce433e8f3d0e4e1db462a83d7181e197427d8001037a04ec09e823b178d1db60048f3d066a1c9e00081bd010a1b860638f85181110662b484188d9701f40af44fb8b0613ec62c4583810a00040de8bf50092160a32ec001037a303c0428bf50092181c5d7815f027e13b462c858382ea2f640828fa706a20632276c6010992233a1ebc16702d62f6462c848f099213b21eac2851f7d0dee32887390c7a012401483eb00b5081e00483c502433cf43414009800a18042c785a5001210f421b841f192d0026002858f0b4a164c2a18001010a06f479780490c02002462d8ca1050a0fb404486550e521b8420f83d10726326a004c005000202140048bfb1e462fe2004c0050b1e16942c98543190a32840b4817302ee0fb460f8beb00123292078c641040d0026053800881073c8c5ee4009809204140044005800a31a2004c48f01da3aac1ea4005810a00040de8f2f0092180400485930a861564041827f000a059c0b58f790112195439486e101e232945f58f37091e326c1eb838d084503c60428001037a2ffc19a8c52800b001460f4083800a307c0b48c84801300140428001037a3cbc024808306ae1b2c0788001037a020c1ab8005010a160c090800906f62fba090c441024100260428001037a059c0048bd9066a2f42004c085000206f4797808306ae012404480f10ca21ce4352863d02ce00142c186070c0a00246268c25042e009c138829b00ae3d9c0818f2d178d00260428001037a3cbc19a80c7047a00222c1c085000206f47978049184231740b58ca71dca022432887390d4a31e4128829a81e300040de808306ae001404280490e4e3ed402480850002001404181bd06ae1c9c79786010cba1db42b481210112195439486e1066a2fbc0788c0102ce3ae42118bd117fe0e341cb848f1f3a0f3a090c6010242111c2c1476d9e5e303c5fa8f3102ce05ac0448bd918b2194c32a8657014e1cec394871b0ce6199c37f875d1ee2123c1a880f28ebb029c264813109b613a232ecf2f0c02031c32e82e9066a303c798816702d62f6462c80a70d5a123c5a884c91ee1160e222816b0b051d5e75c8c988e4f06f479786cb8c8230545fd8c87189e320c0b38f8b17be022405386530e7619cc37886c90ad21324098841789ba105a364cf8b0112195439486e10c0231fc7928eb905d231f424786ac8d2300040de8c4f010a3cbc0248601004e06b40088243071a15a47cc4005800200142c780830d220d846424691800a00042c780830c06181c0bd83870d221b240de8357010a1c9c7da8085000206f479780490d951c9e0428001037a3cbc0248c870d973bcc2bf8aaa8d930a545558001037a08f462d46918c06181c0bd8001000a163c04183870d222ab40de83611f26313a348c001037a00142c7808306ae180c303817b070e2ab41b08c870d2211047c34691810a00040de8f2f00920a72002c6030c0a00142d646839e92325421e8c9c8ceb320c0ba8bde8c53194404440058002164c2ac8595010a06f479780491926001421e862886af3c2413f8c4e80ab0004029c1bd18b500160de8c5b04f6022432887390d4a30bc1508c8506be3c8463b4001988e19d402a85930a860d5c0b38053010a01240008005180a307403380930d221b2463383610cc606a40d886828d93163c2c986010b8e16fc2d28563193e3ae421a8c988d23022432a87290d1e082479f8fce8d07093462c40058cea01542c9854306ae059c04280490c0200145f780931f12193c126801d0352108c104806b1801193e7978bf503620822002c67500aa164c2a1858f06ae059c024860100ce0014006864f041210fc2218fc28c9f025404b8c110b4a306a006c1a90362193a002c067000219d402a85930a86163c02486010b8e16fc0498563078a3ae434181a9001a00140d8824d1ee210fc26480890ca2194c32b87390e761c6c31e86730dfe015c098818109d11a0e2ca8209040a10e421f868b192e1ce42d286a5185e3192000c67500aa164c2a1835702ce05cc02980010092262c60a8f2b1906019c0498f8b041119d602a858f06ae05cc33a828904fa0a0c627862d18c119d602a858f06ae05cc61f828504fe30e461d862d854a092202ac35702e601541e9c3d305160a3461f43d398920a246434055995218b41ab817300a6021402a8c45190630141e986828b073ce464c43d3810a301403380490c02)) (q (ReplayFast.packedGroup 6 0x10a4504466980022e8c2208b8d009a19ca32ec6011456291c2078a0e81e303c432e866881e316fc2e38567188e17242df84a50c02131c5158a191ebe03c464a41218b7e171c2b380010c022e345d18b991f060482334c2a300b9192e334864a8ceb180433a8be7174a10a457a467380022e345ce8b8b17020a240168429012219867a780748cbb132433a82ed1889194e3298b948caf18040418a2e87af18042e385bf18a6159c1eb84c71455194e1138c6c8c83089c185458380022e2404d8b9c89f7171c2df8c530ace0f5c35543d587aa0a141418c3e87ab0f5462744ed85d2000402e8f83044e31c420cc4c918e9105e38d866087fb0ff45f643579e120d5c62543fd8ad22f621ebcc5d0a8e30e21eac28918710dee786863c80bb008402e428786c20172095cee118d504862a38b4c821f18045a940e38d2a0222043c2831de9021609f84ec80ab1cec378400f987209845d6400998ba09845dd400784fe0a2461d40058c02108a000c085000a025404b800117ee300c79e8f750e4d00060038169000a025c0008055066a320463e83fd0a12117a000c00702d605a40b38001037a00240078087066a038a078cca7091e2fb2071c5c90b7e0f14252860119062f7c643848f1e7a03c458d40878b9216fc1e284a50c022eaa007c00702d605a400081bd001e0cd464184c91f0d003e62c84c9178100260038169000a025c04a8001037a163c004800f0b4a3eba007c3351901002662585a518ad001e00280950126000460880071e46304a003c005012600040de8679181d001600080850c0200240028bff1d7219243934005801200140428001037a3cbc0248087000e059c0b4816b07aa0f5c04486530cae1cec38d86730de21bfc34b8649001e04c409580e2801f180434b8eb9001e0dec19a8c7f0ad2105a007cf7117b21d7462c4007810e00240428001037a3cbc0248601001e05dc0ba83d5021e001c3718eb9024204ac339873b0ca61d5c044412b8262029c1434121800200240bb83d5010a06f479780490cba160c0444007821e003c0bb8601027604ac00381211d721d5a003c13b0256043c0008009001e05dc1ea8175010e02140de8f2f0092180404486510ca61ce439d863d0de20dec3488eb9050e0cd460a8c7f1dde041420c800700b10a1e19a8bde8257043c0008009001e05dc1ea8175037a1974320410f8002003c32486e2801f00040de800f025600241ea84c3050e00147918c4c801f04ac000800500120f5c0438085037a3cbc0248089021e3c8c0b984c3010a00040de8f2f00920224329873b0de2021c300876d13163ae427d800f014e10645f244fb93161db460986011d72021400081bd1e5e012404486550e52199c329873b0de2194439c863d010e2f7427d810509162ecc20c8c70976701241c6800707ba0f9c02c498b801231ba3b6c001037a3132087c6570e361bfc329873b0de219cc797860102f2043c098800f0eda0cd463e8c871d72106463f476d8cae1c6c37f8c53181e316427484f909fa315c1fe845e821f04ec08783351e6630521bdc335190d043e3008c0f0eda3164274818303022a3c0878816810f002400081bd06f605a40b580870d930cd4041467597d213245f24207994e1324103437b80120004300837b02ee0f5433a86c90dc63ae43248757866a3cea371c177001200040de86968d9306f462986490cb90f561ea8285050e31f43248c8687ab06f46278c530c920f5233ac085000206f4797804901120dec26b85830caa1ca433386510e7219f40bb84e10c0204bc19a86751829160e32a87290cce194439c867d02ee00040de8c4f0b06303a34bcc530d230cd463e46698e52189a32ecf7108823172320c085000206f479780490112195439486670ca21ce433e8009000a313c7b88c0f17b219747cf8fbc86f700240028085000206f4797804901060f5c32081790cd2130c14380890ca2195439c87290cfa199c096869117d20dec60e4691825a00040de80090106021432081790cd2130c143800507ae3cbc30084c90d2e3ae460c869117c91a5e0048085000206f47978c1717c61a460828e988cd30014000808502f23c8c004864918dd19060008009037a020c0b98335010d0f5e30083d71f9632447dc875687af163c32485a5192210e464742078c023b8a095c0090002192464940878c0231f46418eb9099231fa041cf7109923162004c085000206f479780490012081c0418c0917ea262c14380888107021c04140f18ad231fa071c0a717b1021e04383d700120f1400081bd0c0216fc2e4817b02d205ac0788c4f190e1a445ef84a5091e31fc2b484c91635020e095808707ae081c0048085000206f4797804901c6020c0448669078a18042df85c9094a05e45d984c28107021c1eb8005010a00040de8f2f0ca61cec3398131014e020c5ef40e38256021c1eb82070012021400081bd1e5e012409780e301121904334c177189e0a1c6434641800206f404280490c0205e42618287181e2f6462c848f099213ec62a866908461c6c1c683970dc60f3c1f58c5081c70f5c30086510caa1ce4394867d0cce038c27081770c8219d633a8105186e13ea071c6550e52199c32887390cfa021c0028001010a01240bc8f231826038c1bdc105031a3c747d340e3810e18045f484c917ca108c1bd839717c1) (ReplayFast.packedGroup 6 0x3bcc127825104922f62075c06b0252031c0b680010c0e180c5ca8b91170a059413f804b070e0a5c5c480eb06c209241278ef308220a1a08bc1bd009e1d945f1864907f903ae035816d00022e4414b8b851712012c1b08117170602840808171173e10fc04486510caa1ce4394867d0cce064c07580ed05d2138c02e411780022e3c5c886070c0218147c68b8104ea094c492817109822e7a08ac0a1020203aa071c00101c6086c10e8b92822700c400840e38006059407140f780022e4a071c00101c6194a078c0f100b9038e001816d0b9616fc18980e3044e181c3018385000605b42e585bf062631c402e816d0252031c078c40f17ba285c1768c3c81df012c0268bd681c704a4063816d000218045c68b9b17122e14026828900d60bb40298ba3088215a45c7824904be09841278b8b170202340168661081e28ba029c06b009a00047ba8b9d0b0610d404486550e521a3c616820b035206c41268b8e800700040018053170e087c5fc405380060004071833500a6000a071cb95043e31b2048c099011a2ec2001c003180d003e00a8062801300ec74a4003990a00240b58c9b0006003c65485c70b7e180c30285ad0abe329430084c9021e2d44042c57d169900260078003000e181c2e585bf0c060e1c0048c4318ca306402683610132038c64c817506262f9417689f68013000c00481750b9616fc18986030c0e0e1c04840098c06181c0018387001e00040428b91187630440958c67009a0022071c0011736306403386011f9602245478651025a1ce444b867d1e9606440c684fd01fe3a8c64b4091898e0172042c003183e180c30383870c020d842638a8e8107013410240218c0e181478882488013001c03386010b9616fc264800900ba2a3c1898117102e06240c284e90112044c37f400f8c0a000c071824d010606a400a80070b9616fc30181670b26163c1898543001e05ac0b38001171a3e0c5c2804d0042081417683588107038c12681a9000602140418c42810b180c001860501c6092412681a9003a093c2e385bf0b26163c0428175012203bc2d9856307fe3a4c279845e81df00045c68b89052e01341b086628123150c0d4801d002a001c00085c70b7e180c3028b9118762f6c7db804d014e082c2d985630d260ffc749870100c6122c33580ff01dd02163018607070e007400a800700ce171c2df860502f2024404285b30ac60ffc74980f700c502160008b9f087e0212048c01d0002171c2df86030c0a2e4463384c90b66158c02e80fb1d2502160008b8d17120a5c02683611de5020e0268c6518320d8404c8662801f3a942d940098c0e172c2df860306160e0c02e40038002000c5fd8c01170e2fcc035804d051200243708c0904be0984124824d08822fc45d3824f002a00b40078661012202346018ea517dd003e0008b87085a10a45fe8c0308060a94230400997e60a240268c0100d63dd42c98c030a8610d40078261049a2e9c0d48008801f30047ba8c03086a164c2a18f7f17e600045c385cb0b8e1724007809101362e9c5f780350106059c042400f8512013432740038006003a042c19702b2018c11180b907b2071c00f408387ae163a004c0910411000e00180011736089c638400381060f4c00186070b96171c2df8085062600240b580e304be0984126815f003a03c408a8067000218045c68b8517462e245c58b81009a0bb4220802d027e023443e8f51081e21d2078c0e3049a0074124824f04c2097c2df80830006019c2e386690abe10041ef40e3866a316a004c5cb0b7e0214189808300060f142e380e3046a0984126801d001203c408ac55f1d2d03c60008601171a2e147c182ed145d00261e285c70b7e157c00440e3866a30e45ec82ed0cad0216041800302ce05d407180f107fe04540908015006a093404241218b8e16fc03180f70db9021619a8baf181e021462c40f18002181c5cf8b89066a2e3c130815f010a2e02071c17502ce000c1e286070c0603c4103812104c2057c113838509da038a103c5cb0b7e1902078c6030a1e00043008f83173e2e740788b888107163c04183350c5a3152041c58f0c5a020a071c05d025a2202041c2070b26150c7ba83d501060cd407143d7854a01fa071c16b00ce315c6078c3917b210d404d804d05da038a041c5cb0b7e081c1898f7500060f140bc808307ae1b2402e43d78b1e0664153807e810719d419a860118ae30e45d7808308520bb450442078b1e18b40ba8f7502ce000c1e28121866a180c287860118ae303c0418c5901e313f45a440038006003e0008652800716fc7bf85c70ace172c0018c43193a3d8427d8f7f193a3d842df85c70ace181c3008167169a0cd40968c5511d609840af40039efe0f4c2df85c70ace1a0c7a280670c0e172c090831301e205ac6548003046a097c1308249049a057c12781a9040e0f5c6208bd7181a003c6118393014e04fc016808d0022192c03843d785da2f8c5e98ba50a8e02341044207988e3d7c3008a2b025a21ea001c3d700063e3a078c5cb0b7e04841898f7f066a081c0788248824316fc7bf86070b96180c0b381750242089c18583850832017227dc31317ca0bb4525400385da000a1ebc33507ad081e27d8c588013180c30285ab0cea002410382ed188d081e32e8a4f0afa2942004cc4905da18046518009040e)))) (q (q (q (ReplayFast.packedGroup 6 0x7a58dc04101012a2e7168cfb07d638d2515c5e30ead286628a852f0d9f1b3c38549cd83ce09ba4c5c1e705cd250e6ff8d4504a63842492c2571a65204622885988edb1db469284251a411db6214842d1b3d1d762f185fe8eaf18542ff41a5834a0e2a39fc5730c1d1cf63968ed706791cee297873989861ad2398c2af01860b22359c6b30f891cbe3968ed70f891ca628a852e8e4f17844a147258a2a08f420785708e4718d42cc4713847a0cfc2b684cf0d8d1c3e38787128c73176c31c470f8e1e359c0a18d2a8e271c4c6d4463985e217dc31c87368e3711dc1c445bd8bb60ad416485bd05e11c560a4813d1a511b5e1a186d68e27357c0a48d268e1f04f409f8d1a8387070c0e285d28e1b01ac21f85448e130a247a3470787a6106a01cc03900c51c0e28a8e8a8e0314cc37fce890be91be628a85308de7166c378c6350e651bbe3428e848ddb144c28c8a3e8dd7132420a45598ab2084a374c047003d048e09180628dcb148c371c5eb0ba51b8613d81ad04a2090a2cbc59705411b7615c834905c11b6e289852e8daf0a8c1c546d583ce0b7a369c0d7064a0b82311c52d0c461c4a368c5730b651b3e27682c68d9b173c29f46c988e2122235ec32505cd1ade2f684a48d63186415485ac8d570aa402946a58c2e183a351c3410c1d1a8615c82e28d3b0d04170469983460e1234bc60d0c1616aa34ac61905520e2a349c6190c1d1a4606d84888d1f148428f801e8d1711c41c0456f80d601a42b746878336143a342c6d306c91a0e06e82e48cf30a5412d425d89be097233ac2b1067d19ce03580690ccd19c619182e68cd71cbc389466985460e0a333c5150ae1198e1ca8f728cc3010403d437b86f6016a32fcf010c8d13be23b84ef07011556020807c8a9f153c2aa85d28cbb149c2e9465987420e7c2e9437f86920b7a1bcc37f06f2183a32bc26900f916a615c82de8b4f16a42d3860e84cf00fc133807c862306b4121831103b119561c783ce831f3da40c7465385620ce2136c143019109ae136826b0c1d194600e83c28c9f00640fd464b9d4e07ea139cf6500b509be139860d04dd192600c80b105c207ea1cdcf6500ad0e661cd83990ba516f635c86ae862316f434c40f1807a03c2184c3090b8a0c421e8c6e507a1008602680208c8301943304209809a082231dc04d0cc518be2ed863a8c5b00dc751462b80023e0a314c0011d39016e024805a80af012402b405980920162101c04d040501d60328074848701a4121413180ce04c21e8c04f07a101c60328070879f013c1e7420b809a082a079c04b01e503b602580ec882b01ac20a407380ca01ca313c7310dd1189639886bc8c471cc4383461f8e7a1a721ffc72907fd16f639486868b071ca432f45458e7218a21ebc73907ad13ee39c86ee89e71b5c36a44ed8dae1ada26fc6d70d45134638186ec899f1c8c38a44cd8e461c3a263c7230dd5130e391870888271cfc20944c18e7e1c321fec73b07f9110639d86da88331cec34244138e4a16f2208c6f909bd00463178010880718ac00843ff8c4e00421fec62300210f5e30f801081d7024c02480ea810f013404343d580863aea1e9c601099d0e2630084d08703180426640078816001a1b0c0011ec50d661ce83dc86af00ec750433780022e7a17cc00117390bb60008b9a850f00045cb426180022e42103c001171d08160008b8c825700045c5412180022e1208bc001170104560008b86822700045ca410f80022e82078c15900f503ae7d5805681c71ad4063c7230d4102661a18270812300d403d40538712182c1c04007800605bc300805316a2014c0638003000e0242029c003000e3b2c5fc8003000e0d7430085c70b7e0264154858f00a50266001809182ee3b2c20c40078006172c2df80071f01021636686f280a7157c2618085021d001e001816900d605dc0038091044e0ba402980c7000e000c1b7817702d20a3c1a780010c022e247c18b8f15160cdc1b186d10e7a1ac42a2831710221b3c4e64053800e000c0bb816900d6014c048c25f04c20924127822700022e1c5c48f8317162e04053802d027e023403881310c8e022639c867080a7000c0b4822700022e345c782830ad2014c5d1400780060be400082271709000e003800318e1008677a823d1e2d000e0108165000500860038c6d0006038c00380f700d604a42e585bf02da0c3406386030c0e0e0c02e8411004206f410c835701120d5c62f8c13009602641b08f271de50226035816d17a62f6c0908361022d008600181290b9616fc0b68007061a031c30180e30c0e0e0c078400780060594003400d80ca023c12b802d00e1001e00180e3001a00045cd821f1886089461881ab18fe001c0b68be500960bb4101868b0e721a946328129018e306404c8361053608f41278624801b03ac10f822502ca32143018607070e05b407785cb0b7e0c4c075806b0252031c003805d0822104c2078121004230446068c0b05da00347e886930e0219643178089011e2ef405081128043001c0b680ef00423e3408a809906c202247798651049e1ce41248f4d0cfa04ec09540218122008410283611ece3bca102cbb1184e312c12a802d0cc106c6101819780223e6c349412b831a04045e18251178d04560778c3b1792309c7db81ab1e0e0452090c16d17a62f6c5ea809906c2) (ReplayFast.packedGroup 6 0x3a5c5b24ed982520572769c32f14553b2e06e82e09d93136449f4ec7875214c22b6c5150ad93aee4ab84e49433074c50c466d9dae19b2757c65907c93ab62bc860e9b0b17646c24eab816603f2754c1ef0a793a9606c81f905c93a8e202822e9d4301040b0449388d2138c2494e9d852a166a74cc3bf0a7918c609286309d2f15f45af4e95841e158a749c1c91d17147429e4e898ae62f026d4c5730a81367e03e81608dc714743714d9583e215026c2c5190afa315a6b3c3dd0ac135962ed85d71495357e29081df0a7d356e22a8457134d355e2aa81609a6714642be856c9a57176c2ec8980994332842444d298b1e15724e4c9c909b2134c4d84a7389b229ca693c5db0bb227aa692c4571d01348626c84d31411346e0f8853c99d70e9c00f4cd789b22c62664c4d9162932fe1cb841c838b071420e4cb5842e17fa62ec0d518b932be2f582110a3a157a4abc4670b76255a391c73308a21c8a656c3dd0ac5255e76984889283255c26a8940944f289c26a8a0a92df2e4c4b74cab962630e626e88f0968b30e41664afb95f613642698aee95f72d1426a8afa98b732ac26d8c5a99572d1426b88d4994b329446a4ca98af616b2651cca3194f136c652c4d91161328e57d84dd11a92d1e26c84d315d52bfe5a384d509a62bfa5a3cb4709b22bca650c0d50975327e64f8b4709ae236264fc4d309b623324e4c9b309aa272264ec9cb09a6274264bcc9709a6326626c8af4945328c42698a28992f2c0426a8b48992b325453484d5150d325626984d914cd2d0657b84d51681324e44484d3111532461d48488991f01141e14c8d89662022645c52103be14ea643c51918ad32162f485d2990702ec2444c818e760b3263fc85709b6266a63dcc7b18fb22d426c88d898f7137426d8afe98e331c426c84db115931e66398a6909ba222a639c4d909b62212638caf709ba2342635cc6b1602137446d4c6b89b2136c45b4c6996b6319e26c8b0898cb31944d984dd10c1319626c84db10b5218e4da84dd10c5318e2388c61808e317e0218488838b15cc0e246338c6617d237fc6ff171531760d0816298b7134c4644bf597ea10825e1c2af1785316648e895501ce1eca62bc3cb18ae17da260c4c10e55315e39984cd0a91177e15785df08253156154838298a717ac1874c478bd6311a628c1d306670ccc7424c4f8c221c82626c18302fe1efa390c5e70e41312e0e985b1855e0b1a1d1c3a30b6131261478270988f08442b14c45854a30fa621c5d915090e961d2852698830e7420e4bf5874a2fd261fc1eb04e12fd61cb8bf486670abc1994c3d830605fc40c4c3b854608ac116832d00c530061a18c00984330842fb4c399db217e261bc5f3186717642ed8a248e931d24446479983061e62618c319061130be1a886ee985b0a3c1b34c2b9f5a17da614c2a504f1309e28c85d7178507161d28eec836f07140db853a984b0ccc2fc4c238e221c742cc4be785462f9a610c5650e59307e23d85d2983b185c2874c198cea3b1c3e24c1787961522600c2a304f12f165e28e8497fb07dc29f4bf583d614fa5f5c1eb0a812f9e0f582788e9306043f2474783121e123a0c5db1321116604b84588c9302a43244597813a165a384c04d0e1109b62248bea80eb028c136402d805a01d221ac43517f91b4e0158be685d70d04369406780ce01ac600806905d62fd212ec06500d21d243a0825d0e8d305601f81fa9827107c20e8471072e1222608c06700d219d2607c49d0cc51c5e05d82cc84bb19cc0e9825d0e2d30362ce86f10bf1302e2ee85d916f1302636d852f0a2a2c2a5f5c3ed17d5301e568857d15a530160d582890405300e23883d297ff149400f4bfd8722109420a46cd868e1b325fdc34b179f185c5e74bf9836a084a5fbc4190d192e4e2eb8513172617d237ac5470de92fce2648cce97e30f4c2114bef9dfa020a0c7c093004a063a5f6c29506cd2fae72e83ef1cd11bde110853a8923176437b849097d3024c0c7439b87361a02283c5070c1d2f9e0a4808d00e509b6015826c97cb0ea43644be38b9a12225f0c46f09110a0e13e828319d5063e082818f00ad01d612b807497bb15cc5c24bdb8e6617e25ecc4a708bd2f5e0a9807a97ab08f473f44d189a20fc25e9c1d3059a1ce42994bd185063d525e7c5750c1d2f367b58ec49797001c1764bc99b860fb46e04bc7831e19325e2c72d1dae3b125e1c5f308261caa5e0c51d0a75134626887348acb3b5c16645618aca17042b04bbf804625625decb930bf12eee289852c8e7b1cf42fc4bb9977232d4655813f19652ee65dc8caf0286335a5dcc149027a32b25dbc1d30a652ed62b98538976718f478683ce863b179c18e8756976315dc3074baf820233225d6cbad020a041c6ab4bad9aca040c6c24bab99a2040465f4ba799ee36540818d70974b3b5c1644ba3820a041c6ad46cd8aee07d436682de974314742b14b9f9d920d925cec1ab0deb0a2c041445988b209cc37a4035806a018a5cdc0a3028604c2079c0a701e516c61d285d28b5f16bc30485b097330f04021853e972f0624342c6850bf12e561d2841c97271cb4382852c9723175c2f94b8f88de17b42e94b8d8c363ab25c5c5150a592e261d6852c970f0cbc3ab4b858a3a14e2311c5150c4615aa5c1c2bd01a20b925c0c57d0a3215aa1dbc3b7077e)) (q (ReplayFast.packedGroup 6 0x403646987970312223a805c16702b93ace01b8eb2a01303f40098062a00f0e741f2479f8f3e2a6c3f78181112d1e7e3cf88db02fe208a3cfc18903061e7a802cb95071232fc29e500380960134179500184de3ffe01a8228813315d404c4ffd815203f27fdc0d705cd3fe60e487c49dc306841a28ee09fef011c0fd4fe586823be41918fe49feb0c5c15c85eb1fe708447ae4ff18a460f6c2b14fef8ae60eec2a04fed81ba1b725cac5cd172a0e227f5cfe50d2915b611e856c9fd310942cc4fe78a3a0eec29e4fe582d231520cec19d1fc70d6c02944d189a217ca7eec3411fb93f86108822a8d7f0aa430c8e890d7d3dde7bb83829fbf0c5476a4fdd862a16a27e6c5150986133c7e6852e9847308c2b54ba9808e3e3a2a3c5471c650f3e0248ba886eb10f41c983ce8147028c098436d86ea0db43074d55820e04146aa4edd8bb23b721a9c35306c52e161dd857717093f6e094818c9fb30d440c642018402152a7ebc44503560f427b4c2af1f3d0636158833a80b3024c0c68f6900b13f561f58e608de31bc42fa4fd3820604046744fd18562104a7e7ced70562255c2094fc18e5a0ea47e042ef856a0d441774fcd8ada072411a82709f9701ec13c4bb587762ed25f1c57717c614fa7e4c3bb170930160e1824c832f06ac0cb8c0497cf0d0c5f345978502165a076c10101d9034e1a480d29df30d0477c4ea586923a9277dc61b1df53e862bb8bea805b023c0164bc78aee3e82010c23f00411bd60498bc687a3151c1e886f49f8f0a940f382329f8b030c19e4fc3806e018a7e0c7050a651b561a386d49f7f14e464583b69f7715cc29d4fab85623e7e0618eda9ec313745084d1b85820afc28e83d9076e346c7b141258ae604941a481ef0a76173c34141b7861a085c18941258ae604941a581b718893d262f58211195916be28f83b90a7104ce1a281a30d2904962b98c8b024a3e742d78bdd07723d2430b85b300fa121c284815b0266007a7a4cf490b5f04947b085ae998f041c0808cc69ec315cc7b045af824a16ba7cec5730782365259cc5930d6104962b981251782088411181c917ba15542438b39024a3d265ee85731782077c1e083b91f3a325a092c249024a3d2429081df041a0afc0e34f498ae604947cf84870ae604947cf8fab0aaa0f041dc801f03363d227cfc5410a7208541108f9e9f573eec2438faa9f7b086c1894fbb8b26117c34b4fb98612085429d8fb58b9e17041864fab87823ed2092c573024a07c40ef8fb9024a088c1108fab03e20724243807d167312cc0cd8b389f5704940ef81f10ae63eac7dcc5390b9a147c2448fb7819e007a7d5c12503e2121c03e85931f553ed603e8fa51b3d049615485730a8214ec1e0852104263ed425981249f6b0cc47d9c063045d04962b9853b0a42084c2a08555024a182c7c3412581aa04940b18357045d3ec678c863e9673056c0b68b389f5f155c2e94fad868a068c0b14b3982b62eb409488370f662ce43e44fab88be1a5c7d4cfa502c13de630c8f789f4f0e040b883889f4717ac2b14f5f87823d7a7d0c52103c614ea7cfc5cf0b823d722d7c45f0b5d3e767c2801e9f0f117c799c5930b5532e67c38aae9833128432c4c0b98163cca0fcc24d04ed03360fc80cc84b308f412c4baf9bc6351412a8dfe975b2eb46728baf1971256e4ad894682af11c41c481570911252e4a580c8822f098460c81169f37107c0014f9987962cfa7cbc25106c53e561dc8473091137de49084d9124d307e2f48c1e9baf182c0b149259bee24946eb4f938c1616b27c8c9dd13be242428c8f59847a15c279ac1371e69359e7978d669e0302ec5a24c1984923d641298206967308f460c4b1d963a3c0459c4f8f872e007a7c5c4210a3e0e5c29f40ed814203b2002c005000506d624485c30ba23a0c0da8f5c819b0d240664f89826605740b380b89ee33dc44bc4f8786a2294a5e4cbc919c93e1623f81371f0710741c44f81883a0e027bfc13507a53de622f85b2819b07947b280cc9eeb17ac7b185d2819b03341704f73872a3d927b8c23d16f93dae29d85cf0a3e14841728f67819a007a7b2c2bb057a007a7afc34907723d7a7b1c2bf0582007a2d7c5930b5d3d8630b86be9ebf03747a64f5d9f020c2a7aac0031ea305a47a7c16f02b93d365c182e50576007a7a5c0dd05cd06de0db824c9e9304cc0ad4f458bda11ec16085d281a7034c1734f438ba20c2a7a0c4511ced3cfe40b84e3101d3cee09a83889e7303ec35b40af95ae113c58b40ad815a02bc2e94125824a058a79bc16b02b93cd623f83d29e67175c59a49ab9372113c4d54c8183a63202798c70517153cbe2f4855e9e57295c4f380e70fb93c9e4f987e901ce29fa792c51517113c8e58b84d516a53c862ed8a509e3b273c26a89bc9e2f15540b14815902a1354403495b89aa256a787c55509113c26106830e9e0f0e541f04f03846200e41154f01881e2b9a77ecd650be53be619186949def186c2bc86a29deb074c612cc250b722f6a60bc57d182d3bce19383849ddf13644da4ec989a63b22776c5cd08e632b2772c5e90ba62ffe2918bfe9d2b149474a4bdb97b614ba62ac61918a91b3e36786f89d8f3b1c2444ee383ba07b400f43d98bd6084429183d90ac53b8619686948c8f11e437244fb89f6191a5edc4c317b52f0e2ed8bc29d2f) (ReplayFast.packedGroup 6 0x3afc00a80e09de718541a08ef28b5316a409c4d9d8eda3672036c06d04a624925d9c65907b91bae1a88a6286eb0fac1ba455b887e1baa1bdc55b086e2eca1bac37b06e9407e024827d12b1407611e8d32a0370d0c2ba839283eb1a3c0fa8e94a0330d1c0fa8f4c8cdb030c084866d1d89405e32c83e0a02b313c51d501393de13644f4501189e23dfa08fc11f1f85034e19480d29fd31a3c29e4c298aea07a46144fdf86a205fc3774fbf88de11cc7a44d959f7e322c34783b71b293ebe30c8575054e16ca7a1c53d0a82173c30682e48d7b0d0435e4e998a3a3a62342c17f0d093cfe1a5815c9e3f17e408486370e693c6629183db0ab93c367108f059bfe0cd46d84d7b8bb2129c58f4d39868e079c1394d318036005c07049e19af634f469882511a7123ce47980c313c1364e304860d070535be6c98d6f020633d2763c4e316793b0e26984d711b537ee41084d9100d0c362e185d106191a6611e83cb1bf50a7630d83450d3109ee032827b04a60a72071c0e3058d3a7e2be85989d2b15dc29f468386921a0a6fcc70517162d826eec1f301be0b926ecc57703d62f02349c3450d2535fe1a283869af735ec6fc82551bb935ee12b82531bb116962d282aa9aab0d047ef455b87da35522a9c5530ab6174a22cc5511f5d10ee0148458851b10ec1468f469ac70fa432a4d598cc60e7c1ee420b84163c1407946e987321ba26aac09700b52bae26b8aea8d0311bc34042b38aea0a941594d11954e0d445254d09948a0d445514499894212642e94cf3925e33be1a8891c99db1f6c1a887ee97f32fe411947a98a2615323d3c7a709a61ea21cfc39f09111a2620b868899c328941a88a8499bf281c26e887299bb2b2426c8aba99b72eb43f884d90fe533664fc84dd10dd334e1f683e91a0d33462378c84999f08441184ccd83de2f02665ce851d8639fa662c1ef1d112f9e2bb8be6998314742538f48997b086c1374cb79b7a04146c74cb3820635b235fc5730d7d324e24085d28cd30d0c3344c83803a006c16145b788ce16dc7634c4984220a94115822d063e00d4007c26f001e0932607c1e701a52ff62ec86fe97e7233c26d8b489737324c26d84d7150d21262bb83c117f90ace1a381e704e1030615980c1059106ce0d581b3058d1e3e2dc82c68e1b09f404147079e1a1b62378cf3f10451aae2f583128d03129425483de8cff0ac433ec23d067d19462be8fe9170119361a88e7f06c608d462446298a2a17d4396872b0dfe0ea47e745bb891202ec39e45a982e20e022d3c0150ca1160e04a864c8a8b00f400f80cf01010b2e64182ca89d715dc29d44cb88a21672206c5730b550186115822d00c20cc21e8c4af07850e6e2d3864c872718043074377800a0e5c00142fd89ba00b2139c3170b5108e62e18f42846f17a474a8ff1003d06a6045805a832b16ec24a4191888a0f42051c6f10b3900ae243802a81430064070409f89aa212203ac0a7026101c61a2815e805709cc0468e9f029a13e41af80a1073601c4280817506be13e4668802b011a064433f8f191de201cc2148ccf083612f42658b9b198901c624084af04e601d40468e9f029a13e41af80a1073605ec25380650c36143c78f807119a604846668bad009e110c0c8867f0cfa3c642a2809f198a05bc665827f06ee32da04fccd30252028c3838bf280e312bc2538f1f090209cc0468e9f029a00ac27c835f073612cc032816d0e0e027c0c8867f0cfa3c6477880a300e601c40d48237009e15140ca8cf3099233da11bcd0d099234220d4c40d1a22110c6844195849e18a411c819519de13246764195848e00640e182fd01f9027e0468e9f0966129c0b6827300ea0e6c015806d1f5a0534032835f09f2338466e8cdb19be013c1c981910d0219fc33e8ef10e1a01c4127809f07fe06a411b824719b1027e04f80bf01fa0c544354075811a3a7c0a6806d1f5a09cc01584f906be02841cd817b0966129c30d81950d02160c0648075013e12bc275850f1e3e1e3c07e817308c20c64355478f86be02340ca867d0df6334c6628ccd088604e425e84e889d705d40b88cc4873713e41af808d04e600ac0a6810707360652139ce9f0966129c0a684eb095e09cc3c780230c3605ec2878c0f196605d46aa4cbb897a106a659c35f01d532c66be83ed1af11e3e74f8cc284e7186c0bd850f00da3eb41af878b113609cc0ba8cb12022039c18c886e84e7023427c802304e513ae0468e9f029a01b47d684eb0f1e008c1af84f904e7064413986808f1f14042538cc1095e120478f889b1976123c658816d1966300c3838cbd113913ae0468e9f096601b47d684a7029a0d7c27c8d6302da14046ac81910f1e19f46588cc10df6110c24784ea8f1f05b46bd878f1abb04146ae4d7b82da0f9c78f90131ab935660b683e71e3e32ec6ac802317d1358e0a68d6300da3eb42808c03083635ec4674cbd899232f26bdcd7f099235ea809cd7f091e35e214dc25304f60a6a122c1c30489169e644829a86ef0ddc2d3846087f30fe478f4d55820a2e8c1f68d589297004c4a54cc7856a0cea65bcd55198e32da808c17b17590bee023801f07723fda0a4c30305f6014a050c0a10291252e00d83c283270f0c00e801b2021052608081490056252c0c9501185860e6243ac87509aa21c274fc4b300763a7a807c5770a71))) (q (q (ReplayFast.packedGroup 6 0x18ca663c2a91afd1c6e3758a05159e298c38d8ac91d0a30bc396817b03121b0c3fc8cc701aa04a40ae8f3f069224ec62889ac8e3712cc3fc82b50c72039c731462f8c5e2b62377c471202118be317871b140a0ad42ed88a9135a3b6c26d80c3159212cc3fc462f8e3618bc5678a05135a350c77a872b12761ae41518abb09b22b242598d7f094e1fe41a79035158118be38d86eb0c5e350c39686c3140a0ad466381290bb626b45318edb1dea1bbc05d893b1f8b05ec79f471b8e363bee45484dd1575398e2538ac08e37281477d85db0be61cb439586c30d720bac3fc871b069e398c66e471b81ba0d24663903502522b040b0846f094e1224564837309a61c6c5624efb940a03741a486eb0bb617cc39686c3198e04a40ae817b185e298a71bc4611df538961518fff180135fe30d81a31afd19c60e48670834b186c0d24d438bea176c50246eb9a861bac4f34be9804e2fa26a1c35114092ac682b841c8cdb05fc33648999562226255fc51320552ade26d87f2926740ec73f8933047a2afa452cab711490bae06b82ea9a8311bc772489d8f9a3f144be4899913a135444c465386c6194c1478235200134fe11e8666913f227c26e84db1565227e44f84d9113107ce1a38489204611d423981f303c2007a55bc4dd156d229e55c84dd114d295626e8a548853350c6a08429084a34fa6a0ce25086235026a1cd431c6e10b4713506d82de35fa561cab909aa2b0a835c3a920d3255c5e1506789b229525cfc35103122e7c81a4acd9ec60c3a565c31b194127f655c84d9158d18be5668acb14b627f431789a8a0cb08bc805c03b00c53f6e0b6900a8dbb037436e4bb399062eca7dfc5cd1f7d24d61ab803502c5016601180588d0f0724394436588c21a1a044c2b51b120d4431c8365014e05040988089082118ce3618fdb02b918be1a885db05623b6c31786330dde02ec094829502f63cfc49a4e5f86460d0415181e71cbd398e191829c9cbf2564119811b07152ac626e84d7156136ce7318e5f099236ca5ccc3c117321222831c081163600f4244491f8bd212ea47ec91f0f4a23f40bf88429ecf03647b347238e4617ca60bc519182d41861c783b09faf0e3c7eb505f8c321b427abc61b068a3d5a811cea105c93e5e06e8f96a04304a46c44fd58afa3a727e0c4bd08453e5e3418ea18ba21222733c5771d21396e0f386828c47109c3114e5986a23e5c73f4dbb82fe40e2379c5d70afa1bca6d7c57b1d39368e2bb864c9b3b03741a48cdf8912174417046bd808a3a82192cc910a650bae19689590d7a07b419284b9096631ec35e81ed065a256419284ad06823b5417585d90bb6337a175c6bd03da0cb44ac8325096607241758c710be63f0457e4d5184da34547ea8e6899a7372472c426d84da334c68743258682035c1928d9f0342058c69ec16d20410bae15d82ea985706146158095021902de05b8d9e9a5b15fc22685988ad715f42b58598828708f45ab413f9a5a050c09f8d689a5b347409e8d2c823304648044d2f84a234ba691cd511cce10b472d4cb39b7634f409f8dae95fb3a0c244447f8c02174c23ec47f08fa007a3b6c76d1b3a348c2188da2931732cc6784959868e262a032c10300c9235e46b88b309b62bf2024c09500920a0422289589723138c560456b884a15aa397c72f0be519ae5c8866b1a6538267328e090ad2397a47ec9330f4a242c47e90231085417672285471bdd299e2bb8a67178e0eda36ec3170db904ce1918132a0b7174423984751dc61a0a82cc5c50b9e157a82bcd3118252fae1a588f6919b13544664661854a0d2c30681eb0cc22faa82ac3510d823622766c3511d99414e0e1826ea0a31364457501b83d60a946d48661978e19848134a67a03614e205cc0f901712216533888909aa2212533c4d709ba299a80dc68f03ee15027f8c1db03d2007a6b5cd6b112d23ce253834b18d520e6479883891af136426e88d69b130d446634d6b86a2220246acd6b1fa636223ccc799152a23540bf881c9e3317142e585d118090a6e047829a8f53175c3d44f158c32406a6b1c4371ac53ace2f48f189bbb0d1c6ee41179e2a045a607c329181d04460888eb281330a9c04c41a9804606a218dc5e91fe1067618d819c981717c4605504f880e047a7b5c3491ed5413623b8fa6a0970d0c0fc50498aea07e2823c5d918ad19260098648988b15dc622439f872a0e7a5fccbf904613b3e0218ece86e701041cb83c286d70dac1b9860ea08b17042e785c7202d410e06d80cf17fd1e663cc8181031222423ccc7990fd14106620868aa07f0d74710503d8aea3a4281dc351206940e60738f1ea06f178c5e08217174140d615a87268de71bcc2fa4ed981763b62816c3e9205930c61088c30996b178c28e8bc1196a32b2819c0e51e1540c62898b88a05f077c7f4502d8a26152261fc57706860a8c61f502b8bae2e4c1d48b911c271cb47e7872a9a8f38046a382531c2537265bc8b7f0afa2df265bccb719e12efe6e48d99020a33ea032c0650092022c5df42fd8d1a3bc417e800c89eb13d47bf50298a4a0932813c24d04dd3a2674485929fd70d0c7f546a38c361a8a642c51d190940966418658a047039c33650219dfe049a675c2b509c91e3e0e987051dae1e3c29745a381b6121c67540eb820a03aa2d0c5a30b42183a75fcd310a4e) (ReplayFast.packedGroup 6 0x2fca11fd0f90be218bc191861d06ba11bc11f80dd09120ddc1a48eac847f17e439687110e0a0d7423785e90a86329486c8c9119a241e40018c5b1736102c28a823f122215c2648c5110a4614942968ee51921440e0f6804505cd1f8664a85db0be61cb4361823f06923674120d0211aad08fe2ed85f30e6e13cc39586b90e6618d462d8ccb06a20bbc6968069047e09041b1829904111d7e2ed8a770fc21d7c880c2b519d611b428d50ff9dca3b8c1734911847a20fc26d8910994b0b3c6528488a1fb1874756492f925e1ecc81d8954a1f70a541a88362832b039c0ca8726a1f343bc36e834901ba416c25490db095e122425b83a9076a0ef42fc8f4d0e5a1cac0e48ee30e0a1ae42998f8514522d1c5ab8b20a1ef22b45c590f595de232426a88b095df135c26e8aeea1e72fb448b50f1875242a463885db0dfe328a877c4af18d5329e84f8d8906a230bc0a08847206a1e0a652c3a9103b17e43968705215231c463c8b8b194e32947ef881ca00307ac15182329f0314047c040b78c0a174c05680b69cb7035479f418b96d62d640c58aa098a3396c7cb8b8305760ef48004b57903240ec5484b419466136450749b5968e2d023bbc76f18a220623b7c5db0bee1cac3bb84d915be2c144da87710ede43ba3bbc5db0bee1cac4e887770ef22d5c59090ef855e0ccc5e2803121db02fc28d50e7a1ce22ea28dc6b901ce1c9c17981ab0512020c34683fd0a3611ac209467d856a19f2758c6090c1609c251bceb1146d43ae5e283330176072424485cd0a793aa63ec83330f8d0ede2e782bb057a0edc75450e989ba2012575c3230682079c15186d51e3209c2427c87f11da213c5ea8892915b22b426e8aea9d3307c474c50e789ba2b7a872c2b5067d238658384dd11c106961a182a30349438e26d88c0a1c30eec7d049a181ba07cc1de83b503ce3d32320c27d0c8102661a182a50aea02644d0824c89db1f1427687370bee176c2eb8a3c80c3018473e827098530d2c03b8c289e533ca41164fcb84ea076c12649a1802a076c7e54099868615d44d08098a1bf277c4cb890117aa2602389c5190e2543761a6873e9617175c58550db86464352856d0ad215143668508a44a1af0aa45fc50d581ba0d246ce82e121a70ef41da8f64a1a3252426c89648d2715cc34950cf901240ec57450cd86a229d27b3c0d903da07747b350cb93be074c3e2437f82ee129206cc34906fe0b9c06c8f649ecf0d247b38f6505c143268648990a15342a486547d182fe1f42865c87109b221da864c91d03a62912863ca6b09ba2232862c1ef1ebd430e1a385750566079c1528e7d04f208b4115832900692c2e2ec85db143d25165858945141d2d0e26a84d9168525164a2909f14d9425684a8796a18321ec26e8a0e9d271204749833297a30cb45e84fd98be204ca09ecc2f027a3f62578d0651d15232e57888b309aa232a578c4dd09ae2bc285fc4dd162d42f653884dd1125421e28e81ef210e2f0485dc3c1077218347a68f651dca083c0e3c249038d25a65b58a4112d2427c55050b99426137443f4f5f9ebe421a85bc3b905763b92758c4d9142534f60f78ffa97a30d1406a81a102c634f40ae418b9d0a1cdc279872b0d72176c1a88ccb185e0bbc1b1823f17a2062c75850b59612137447150b3866242c601a823290bf216c26a885ea15f137426b8a08a153136c85450ad86663192855ccbf20f542a626e8a0aa14f285c26e8880a14b13745354ab188e22ac41c44a319462136450650a38bb63da426e87fe8b5721e426e8a0c87f316b410a85ab07f21582850caa316da25b484fc23d1995427610c8225061d266e4cd84d91329426e24380cf1fd1324e2f884ba8a6b14d46494c458cc2311201fc03f0086058a5d0c51d17420e54656509993a613644db508783de421a84bcae109ba22f284ac4dd1001206e26d881aa1271cb4848c72b0a323f3a6cac0cf1b29423e2598ca088fb11f41c0508d83de09ca845c1f103be007a844c58f195d421e29e8f430a3e14847724cc18ae616bc66049a789ae13745764859934e137442c5077a0ee000a828c1bd04594036806817f0306206a469d05111a526864d08274a10b0f04347505f8552417a841c88f09ba29b2581c8dd09ba2c0a840c4d51699234e46984dd15f1414626d905098bb0d1462e507f88de129283ec167061113d60cc8345026a16da23bc47709e941ee2388fa6a0f3180423885d2a0ef2f2c08b5075937a41ce26c89d4a0e300dc2444f938c1a3e4a13bc8f304ed3b9606f8ee4a0df101457e5057956a2a42325c4710c9540ae26d889a81eb0c7c10885eb01e93bbe77789d0a0030ed400f40f5857203d41874ee9815604e218ac3151fd91a461de86909dcb034400f48c58b1e1582456c8c509aa22b2731c34503460c6430d835b0709350e26a8b0898c71014244464b8c02318c3254cc7819e2bf2628c4d90ffd2ad626c8a6a926302a418748439dc63f7223cc4791dc91c6e55a84dd114519c668c80351aa5069619681a48c67210c26e89308c5f04cc56c45bd883a3e9a099c1331df516de774807082671c6c3178133159e28145648ad30bb614542fb872d0e0a33ac2db89ad18a224ec2698f15158916de1a280dd0ce216da099c71b0c5e28142598cc7069e0d143fc81a3026626b473182b501ce1c9c2de86bb0176)) (q (ReplayFast.packedGroup 6 0x3a2c0e48c650b6242a2187c799061e0c96638869d064a1f2c436818113dd0c9619284db0fa10c9643b81890f0d0c3e63f825d989a1d1c430414b8be212ec069830f0be20cc412e8c770296185c86e414b81a60c3c12e814b0a3a17c419885f90e6618d419290b919b21e0c431885b10d9218e26e80c30f9d216e41f887110b311447404783968a35cc0e484870a790c962fc872b0d721cb476b85db055e16c45e28e93039202ec2448b1b20ca35140fe8e8d029e0bcc5d7878301ce211a0a5cd2b0be617c419883251ae6052c42b84dd1329052e39b84f310d613740a589b917da23fa192c5f10662121c7458e2b03e202046a2843313790976655830f0a860c942fc872d0e0a097466c85ab1dea3c94486425d8d3a0ccc5e285db0bf21cac851825c864b034c69585f30e5a1c14655832519b220b64c38f2512fd0c96069830f195634ac2f9872d0e0a20b419289a8905b21644e68f250176216c4ca87bb1b7626ba12ec0310d720abc801879511760974876469d8bf21cb476b87050a2a41ac5c5430f8d3a20b44318dd90be218bc5148d09061d2bbe06188bf20762242431c0d31bb217c4317886313bd1a7605d873d01a602ec5758dd90bf21cb438285f10d3a18ba575c73d13bd1a7634e89d8945314542fc872d0e0a3b5c7928b8b07521b244ab8bc3215e21c2431cd2b0be61cb43828863139b3c945c5885b07521b244b4c4d7136120767158e3307d238f234ecf2513790bae1918d3d05d512167fe80fd057a1a7207ac32312b2037c151881d037a1212069c0d301ea24be194834703ce3fea488c4dd10f9213e7288d0507d63932416c83711e2293c7ef8aaa903b079c03182288ebf2bec5c589b48abb2bbc4584133883a41ea07ac0d301ea04cc1b1caeb0c12397a099c0d3068e079c07a81330aea0a94167cf29031700d413c413381a6079c0c58f971a7203d409986d51e321214147823b186617cc39b84f306c61f6a099c0d303ce062c7cb81330477129c635413381a6079c0c58f9718d613e42f880d31a7230cc2fa873709e61cb438887050e5637640f3834703160b3c1728ddd1f2e03d409985430906429c2ae823b188241ec87b88ad075e0eb458987290ce614543af881389ae22da3afc6c301121d7a11dc561037a086c11d89cc8abb018c087854f08c235420c5c0f501a637642d3818b049a0aca0c5c0d3102617c40698dd901ea0ea469c8133068e079c40e80dd0d0617142e78f190bf21cb4382855d0af620b4253818b18261a2c24e8d288abb173c2e2855f0aba086c7b98077139920b62fc872d0e0a20b45bd8b8b16dd20b6619872316262e2c584481d875220741d484a7186617d43968705215643da167c5d1059e12220c5c3a90be204cc12785431f522bec03b8b8b078628a45a38eb30bb6062c57b857b0e45204e2438958890b079c85889cc81eb034c0f380f51f2e43ba07ac3bd076a0ea40698dd9068e079c69c8c511e9a12142548c330bea1cb438285bd21ed034e8438ff501ea12cc06941478ba211d42398ee305c5034e07a8c6b095a30cc2f885f30e5a1c1425b80d320b6423c0e483a90a6631a207ac0f51fca051c2f884a7186612bc099832501ba416c24483a91026291437f8a4e90270ea461985f30e561ae486c86ff106e2cec81d8aaa864b0c94853436386ce204c1b14325864a1f6e44b84dd14e90c9661985f30e561ae486c90cf09ba0eb437f88f0828f051c2f883250fb631aa192c147186617cc39687050be231ac06e905b091212ec8698683064a31a20a3c14701ba11bc24483a9069217e439687050d86355c094882d13ee42845c58aaa905b31a45c58d89149d051e0a38c79034e0d747108dc7102724bc676414788de17a465285f90e5a1c1486c8c9120f20dda07ac81301ea051a409c14705d6204a0a3cff5028d096e41d8aad20762cf20a3c82d1026051c79085f10be61cb4361884f04b602ec06e88f5217220ec4bb8b3d16f640e415a823d0283050419f425b8646096c34e484f96ca136c47a90db097520b64098323028e3c842538b6509b2136c47a8d9d0c8e0ea40e48701160d204e0a38f210bea1cb438289691026037482d848907522e2c5bd48139e4217d439686c3217e213a3f0c81309a6207a3edd0d509751dae7cb90d30d05191e1a48f4a828f3fd40a3430f905a2a8c34288e2847f0ae42f5831704220c3c07c86471dc5051e87c85430be218bc11f814705d630cc86c84b30be61ccc31a83290fb6035c3b547db9476247469289f68ed717cc39b84f30fc21b241d486ff1221051e11f90f90a86051c649432583920b6c19243839e1611b424a41478be218bc619876b028e293c52286ff075a285a0a3c3230be61cac35c8147106e2cec15a8727069e0a74655414786460d042f9872d0d86187c0a3870303923adc12dc5cb1ded051e30d8b2f105a25b407382b5047a18e419f834f053a0e0c471828f028e096a3b5cc330be61cdc27990d90ed6293c3ed891d13ee1bfc3818295075207241b18bed1f2e24be0bf8d6a8ed717cc39586b90e5a1c444978c5b0dfe1c0c28a8673075e427c3f7876b22022a12649c23f21f2324a761c4db1529316e555873709e61cac35c90fb125d08fe253823e922325d487d8aaa847f12b423785e9047e31ac1a480dd1b3a3d9c1ed8d5702da05c425243779d86) (q (ReplayFast.packedGroup 6 0x38ac78387470e930f2c719474791ca030c417452b86660ea429590688cb722fc061880c88333f640058b0b0be61ccc26684190cb61c9e5208a3d147e032c50e465b9fb22c2c2f987330c6a13343968705149e17765c58f251426168c507430f861e30f43a48a9088333f6400584190c721772329ca9d1542032c53d4639961617cc39984cd21ce23840658b028bbb237c4138fdf153d10660f383471fb2002c58585f30e661334396870508322e2c79283a9204602ec2ee8a6514e2032c53645dd8be61cb43828f250bba2b944598dbb100917762f9872d0e0a2e2c79287330c6a13342d18ae1100240e40bf88ae8b4715f48168e9e88333f6458585f30e5a1c1420c8aa50adf40c453744198e5a1c1420c882f089b40c440144198e561ae481d872d0e0a2cc48188ae285d70d04175441380363e121cdc6070c0a07e21bdc04b206509ee24185a2832f01340cb408f811e09ea1bac095203d0a261f6837a829700a41ba40d98bb63da2036c28f00d9033604a839a8197177460b4083819a0362005c00b01a617e43968ed70296020c07280cb07763fe474540cb81a6052c005808301ca0a2406544058e0a3bd428a8b8b121e0ea42024289895e28c425785f90e5a1c1428a8b8b075217e4396872b051210162ec8fce8513281c26c8a1a8197034c0a5800b010603942f88331095e0f9c4f987d7147e288451a8189184a134c0e480cb051103962f88331095e0f9c4ef8d2b12f626043da89850312134c4c18471019612241d483bb0dfe261a065cdc70bf21cd431b813b017605640a88f1f021a35146d880e503523ec409840838016034c25785f90e5a1b0c0658dd9077643ac04190de8197032c00580d3095e150c202869d0eed101619981c9178a02ec00580d30be20cc4144814a85df17e439586b91dea18e44954289895e2bec36483b5077a10147c2801f041e08ba0d7cffd1fb5032e069800b095e032c0d7420997aa1e82041c5f1066227243648ffd137a365c26c8082835f034c00584af0a861dbc3e040cb93be17e439687050be20cc45c583a913921b247fe89bd1b2e13644df808381ce1efa005c14b01a617c419880830976049400585f118ee2fec09285f90e5a1c1406980cb041206bc2f88125148906be2f8862f035e1cf2104ca3f1dea245a065cc7717f6277c4c390c90e51002e2a185f90e56176c0658bc50666082434e82ef01a6052c34e8333178a176c2f88331010612ec63b8bfb001617e2104c7cb16d9032e041814b0be2034c19884bb18ee17e439686c30e0a277c7ec80cb132a2fec5ea88fe81973c9426a86ef1395020e069814b01060a242098a050296020c06985f106621474144878301763e5420984bb041227d44f4845109aa032c71e89ed09023e02104c0d30296020c1448413142e052c04180d30be20cc428e82890f0602ec25d85f90e6e13cc3968ed7019608243e244138be20cc46ec90eb0666121c0e48bc10c1a24d41aac2ab04650a260418dd901a617e43998635051225ec4c6897d12fe216447c428981a6020c2f88331137a37642fc872b0d721cb436184d501960ee424082890f7224cc4c942898be2034c19884bb02960a244d1899908a23e0471e428981a6121c2f884bb1bb217e439b84f30e561ae4399863504120a2481d87a110b23aa2144c9c510b22402104c4f903922f0430689350e8e30b411940cb9bb23a2c71584331ea63512041c5f10c5e020c10480cb035e291406980830be218bc10480cb035e17e439585430bb60ccc144800b05df1d843f282c514f5002e2a1800b0e5a1b0c5ea42c580621ae4157900321d9002e3d5800b12990a2619985db0be218bc0d785f9049e0a243f2800b14f50a2619981c90bb617c42fc873709e61cac35c872d0d860cc4177835103fa194a005c0310e561ae415790030e5a1c4405f80e70a360bcc005856f173a2fdc0ec41af8bf21cb476b87050e5614545c587291e4a1a741d482c512ae104c2ec8a0681971cf410440a581761cac760872d0e221c1409d851517161ca43398517075200cc2448467082606bc05280cb0cb60f5c025804f092a1d42104c0d3134a17c4317820901a617e439586b9130e1f0481d89c0841317e4396870501063c9406989bc8107034c2fc872d1dae052c2f8833113be020c28e8dd909761e0c05d87c5039208245e0853d1e4e18346ab816d1b2d082627c873709e61cb436181c91782183442d874721e62932041c5f10c5e034c4ef85f90e6e13cc39586b90e6618d43968ed70a861f441448a9f16561df451f882716d61764157833301ce3af4062872705e60d540d9808304121a3422684191d020762144c0d3029617c431787d113be17e439586b90e5a1c142a18ef5184a075c0e782c50a2e0a2443186398f5e245c81d8950851317e439586b91a4e3c9c3f489f30ece1d9431c82f3017e00441448bee8a2f0eac28b852c90c70d2c05d85f90e5a1b0c527885b90b605ec617486189aa2d4242dd02102b91f464ef85f90e5a3b5c3828bc5059228fc2dc8b8914211f2e05d80d313be17e439586b91dea309416287cb12561ebc48b895106a21c9a3e5c5f101a60cc425d84f902960d2c3a3819b1b8d1d1e09d817b02c6057401a816d19f22fa46cb430f911a1e540c488d08297034c0a585f1066212bc0d38dc70bf21cb476b830f0776) (ReplayFast.packedGroup 6 0x1cac35c87330c6a11442ce828f028207ac2bb813c8793002c59a4311a0b603740f3865b09123d7c1d48b8b02820c4406583cb10520d440ca4311965a2b7c2be88108283209481d8b2881d304241a5800b161617cc3968ed70be203a42ba82a50cb60cc44ef85b1039204f613882791cfa3ffa074c109069604ec0058b0b0be61cac35c87330c6a131c39686c31dae1c142f8813d0662277c2d88ec5017600c408681410796072c07380e90192200c41a841708a2190c2ce858307e9072e3958ec10e5a3b5c24a846712ae3c1c6c880fd01623e220a0c24f166e2b8c40890310b0a0c4473f413d8e561ae439984c70016416c06e81e709123d7c1d4810d17262c145958f4116d50436598903b105d04260058b0b0be61ccc26685f1027a050419881cb082213744f4800b028204f40e58b0b0be61ccc26685f1066210443968ed7113a002c0a0813d03962c2c2f98733099a17c419884110efa17c419881090fa61e8c77a87b482132c2c2f9872d09ba1cdc27987350c6e1ccc2668ed702fe1a141b3828f04fe25fc06080c31f3e0b34615810d021216e40e48051045207f42b7854d07960f243ac86ac8adf245477a8a3c88232c2c41f885510e621ec43e886f08223bd41e5851910f215342a485730a8e16bc1f041cb8282072c26e856f132a03643ef46fd932e267c06589a28adf17c42b784ba89d31f1c06587bc889b1f0c34e88248397050409e800b161617cc3958ec111e21d8428c844d1106215c42088870e8a1e243a18333178a177c0e881cb0796315c234846b01ce02fc1fe84970b0e1bf463984e8889b17c425d800b161617cc0a088f1027a1cb4361844d17aa23f23b2c72d1dae1cac4ab85de8ec31dfc43288bd0f2e12fe19982c51789113625f800b161617cc39585f102820cc4478813d0e661cb4226861718ee4372226c6351dae1d8428c844d0f36230443388cb01ce0f2c2ef8ab112ae05b47838d908ec31d9c42644bf80162c2c2f9872b028223c435c87648283002c0a084bf0ec21df426e89e88efb2c2c2f9873709e61ccc2668f6109ba27e43e78a07141e136c0bf80cb0a32282c1b390b9208e185c147857319511d8644084bf8be212ec3b08141027a002c58585f30efa12fc52a81ef00162c2c3c185731f76322c82284dd128a092c4908a65047a0f2c70547838be61ccc26684dd217a29b40658a648ec317c43b084ba8efb225c2b7c13d0ec2002c2b7476791ce21644574761955623c427c800b161617cc39b84f30e5a1b0c044c4dd09ae022237dcb31105e40ec55241418be2050425d466181fa006412341418282429a208c87f10e6032c43d4197a06228420a0c13d0016065c7ec856f0822429458585f30e5a1c1479287df0be61cb43828b8b07523c9428a86c319d6119c24480bb056a2484532823d028240e22b7cb0b09db17cc25fc72d0e561ae43618ca688232c2c2f9872d09da3f642f9872d0e0a10443ca8f250f1910462f9872b1d821ae43968705082240c43b344118a3213e445583cb01ce411c24b84950b0e12fc27486fb082113b638288a111ba3c94457444d8c6a13342be80cb1d3a211a0cbc00b161617cc3968705032e297c552856f153d065e58585f3032e1cb43828fdf105e1fd4226882686f702ec81c41978e5a1c1445188e511be40c4458413d801617c40cb8575054a04f433081eb04f2430c859413d8ec2002c58585f30e5a1c142f8862f027a0dec276882d0efa1f4c55f87d48efb2c2c7d544ed90aa21ec55f887886f7277c43e8fab0fad04f62f881970c5e1d84198800b161617cc39586b906f61d9409e81c90e0613b44e0899d0edf40ec3e0413d8be61cb4361876f178a036434e813d0fc91dbe2f984dd054a1ccc266876f0a321df40fe8229006a09bc11a8ccb13291df62a683cb135d1dde2ba82790d4a00d407b476f933e3f7c3e147658eca1a743b3c795117640ec446476590ba215c81d87848e8f219434e88dc86f717cc39586b90e5a3b5c38289df06f62f143a38aef08991d860cb85f10cb712ec31cc575068e1a941ae81f59e7a000a0cbc5f103ea0cc40cb81eb00162c2c2f98733099a18e432d90c10ea2263443f8fab0fb1196e2f9872b0d721cb476b865b0ec21d9439890e88ecb2304449903b0f351d864d188671fbe1f1a32dc1eb0be61cac39984cd0ea21dfc32d8333178a425c16290948ea31464335857d0de608d42a5828f04de07f47ff465b933e1f0c7ef88648c732c2c2f989df149e2f1405d865b0e8e2f8c1d486390ea220d406c88ec8ea31ccc2638f410e3518e640180d9116107d60cb81eb03ea10661dc83c1090e40620fac347170607d406f9022832f002c58585f30e6613343968ed71fb210640cb87270c720dee46f88270e62277a0cbc5f1001610641988fd9161617cc39984cd0e5a1c4476b87050ea2293c28b8729171619cc1d7837b13ea263443f8a2314921f6406083cb0d0a065c3d4437b961617cc396870517160ebc38886730e52145c39b84f30e6a18dc3998635099a34b42d189890faa21ec4f88a1f039e05fc75e868501860d9c084827f06f51d462f98733099a1cb476b87050ea21ca45c581c90ec21d943b383cb0f5238cc0fe83e1002e3eca3b3c52b13891d9629589da8ec317cc39687051e4a2e2c3998635099a168c34e89b68ea3277c5e2865b0a56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e2c0198109017602f417282ad0a35042681c8181095e2a4a074c00b161617cc39687050e561ae437d909703ce0d1c026814117160ea481180bb095e0296806903910361e5a026c10900162c2c2f987330c6a13342f880a5009a279c4ff8a011fb2431419880e912163f540928a0281d317c40f581250ea2280a026c0a50212002c58585f30e6613342f880e90662072c0e8804d03e627ac06583cb03fe27d20f9c00b161617cc39984cd021202942f880e90662072c0e8804d03e618d410183cb03fe02940e581d100162c2c2f98733099a17c431a810901d20cc402681f30406032c5284203921e3f540928a2283ff15cc2d783e11c6507ce58585f103d604943a88a50809b2c2c2f981f303fe146458585f30e66133410483cb0a9a0134263872d1dae1cac82385870b1206cc1018f6f080a1d6c12d83a91cee0fcc04b8f4684b7384c2f94209943a3bd448741ff8a321ccc266872d0e0a26043a7874d130e23e41e590470e52145c0e681d50a9a1624101868d07fa11b415b84e483e717c41988b0b0be61ccc31a84cd0e5a1c140f981fd21260ea47838b8b143a0f2c6378bfb097507f6382882c83e72c2c2ee872683a3029452741cb814a002c52541978aee07ac74a8be31abe147c06d8fb681d304240058b0b0be61ccc26684c70e5a1c4438285f120b603748628489075203a43768197171628743938e770cb6244c50684271eb1065e3968705032e28fa074ca3d1716291a052c10900162c2c2f9872b0d7217c405281cb066203a44c98a5f14ba3cac15783330a320bcc0e4876503fa4192074c00b01d2029458585f303a21cac35c872d0d86427c49987a483a32c2c2f9872b0d721cb436189330fe9072e8628fd8814b03a4084800b161617cc39585f1014a2aac0e582c503e6082409285190be61ccc26683cb0a9a07fc0268c570b0e032c3958ec10d72131c37e87eb0ed224b42ef8195066607443b2846d08d60ffc1d487091cee114c53842099556269428c8b0b0be61cac2ef846908ce17c434e8a89202212ea0f9c5190e5a1c443618923132e1134199876514f607241e08a6509aa29dc209868f1f76407454041cb8be61cb4382905b01ba431424483a917162a8a052c1090be2029409281cb03e603a40058b0b0be61cac35c8733099a0824065825a84132c2c2f987330c6a1cb436182090afa1c8c74e893c84132f544a940a58be2105c19881cb03e6146407481090276002c58585f30e6e13cc39586b90e661334263872d1dae12541e590470a9a161c2c4804d03fa07fc052876f0b623b143b281c907520fcc25d805109f208a41478367020e1bd2052c5f30e563b0439687110d861c145c586730a2e1a740528209075e40e407381850705125639686c30822113634e90de882f072c074810900162c2c2f9872d0e0a416c06e90c509120ea45c590a088232f544a641f3839603a4084800b161617cc2f881f3079204943bf85f30e6618d43958411082e12fc41887ad1d02114440044178e6618d44ed89051d0211444db44118e6618d44a78b331d02114457043c98be61cac35c872d0d860fd4120869d062340ec10442418efe209425f89d683e71cac35c872d0e0a416c06e90c509120ea45c58140839703a4084800b161617cc39586b90e5a1b0c2f881910662277c5e282ef017604340e581250e561ae4413903b1655072e15787330c6a07cc7ca83e104820f2c25d81cb01ce1ebc40188591069072e6c881cb02ea182c1b2424192a22cdc42c8ae283e71cac35c87330c6a209c595896716d6039c74e841105e5064682d80dd0692090424440e98212002c58585f30e561ae439984cd0be20d2c07481f314be297452b8f2b0fba1464188833113260abc2ef82f308d607fc1e48575054a049424a8a5b03223f321e4cfd914c207ac3a8431183ce3d7c7ec41f381d204240058b0b0be60d2c39b84f30e5a1b0c7ec81eb1b4503a6084834b00162c2c2f9872d0e0a1cac2f880e9155607cc1888575024a0f2420b83cb092a1fba20bca7b1e4a29921e4cb0b0be61cac162c77f058a267a188c5f100162c2c2f9810901d22aac0f983310e563b0439984cd0dfa0abc1888c2708ce0f2406583cb08d21fac54680e7092e13847bf43c987922a02188c00b161617cc39984cd021203a455585f103e61bf4395877f058b1f9c25f8a7c83e71ccc266872d0e0a03740f3865b03e63d7c1d48b8b0ca503a6084834b00162c2c2f9872b1d821ae43998635099a1cb438285f101d20c4419882c50aea0a94092841709d211341e587c9092b3b0435c85f101ce12540ca846900ba1a9425d44e98e5a3b5c2d881c90eee12ea226c9c11e4a26ba20bc5f1024a11342f88125161617cc39586b920760fd64e1869d16510b162f8800b161617cc39687050e66133431a872b0d723b0408480e906220cc476b82c507ea13a42d881c90ea220ea1fac2c50be2002c58585f30e5a1c1439984cd0c6a1cac35c8ec1021203a41888331161617cc39586b920760fd2208cd970a8e3ff41cf83e087eb2cf41e4c5190be61ccc31a84cd0afa3a7c3a885490e4607240f583e90e022b7a162c00b10660f24005877f0be22c2c2f9872d0e0a1ccc26686350e561ae4760810901d20c4419882c513b60fd44db42c58e5a3b5c39585b1058a3b121facb0b0be61cb43828f250696) (ReplayFast.packedGroup 6 0x2fb467741859a42289a09ec5f100160614005846f017a29144c885f90e5a1c145c583a90b75018603080e9894e002a030c00b11e602f403085f90e6618d42f88331030e07ac2bb8dd901d204f41478a370de616744ff8a33089e283a0c3c00b017a28c423785f90e5a3b5c3828b8b0752122425480bb1fb20cf40fe406191e617c403085f90e5a1c1425481cb03921ca452240bd8016129c05e8201030e07fa0c8c8f10e6220da0c3c2010bb617cc39686c3058a06441628201017a176c2f9873709e61cb43618ed70016277c0c385b0858b08042ed85f30e5a1b0c16280dd1b1230bc0948fc4858b002c4798201017a176c2f9872d1dae277c76280bb0bb617cc39686c310b5080605e800b094e2a5426c8a6e830f129c72c89611d9a1eba05ec0bd0476002a05ec0bd218a061c0058201094e176c2f9872d0d862f54868425d89b22c5a0c3c0bd218a002c25385f1030e0804198800b095211bc1ae825d0bd231dc710824519e608f46ff425d8bb629d426c8a971d2e1c8c52c42018be20cc400580bd0aee31dc0c38e91094e18720c3c00b017a17c40c2c4a9024901860f58dd9030a23cc19882a50aea01840c340bd8016129c05e8c6b1d0a1cb4382820103a20ea45c590d88403080400584a718d108062ed85f30e6618d4266872d0e0a002c0698b8b0752074425384a904023f6446b85a311a5080610085db0be61cb439b84f30d86079c1a385750c9908062ed800b0402129c82b42018be61cb4382800b17160ea40e8820083e70a4c00140bd801607cc12e82c5017a1ffc25384d9103102f600581f304ba0b1425380bd16b50bbe1778b0708ae2bda177c4d908a22d62162c5db0be61cb476b8705171614ac2538fd91e4a1eec05e89b284bb12a4005425b9f8609061f58cf88403129c63c41f3801612a42ed85f31fb207cc4ca869d14d507ce39687051e4a2a8a0e5c2a50aea42cc13c4187854a15d409e41858aee14ec2e7804c81d337640f58fa1178e084c75140e583de15dc1db804c814b15cc74d404d9d4a3daa005c0a5009a002c58585f30e6e13cc07483bb095e3e8407287d713e628d448b818909a62fb45168a4d09b61b242b98d9510f9039602684af014a42a400580a501d2013425790c501ca2c2c5a085f30e5a0eec84840e9814a03a402684af146a05f626c8a1081d303a4052804d095e42a20a0d0af10e903a607480a5009a002c58585f30e5a1c1425781d10752042e5c58a3081d303a4052804d095e042c42a84db1309042e0d385f106620c946e340e9809a12bc07441098afa2e04213859881d3029451880a500162d0455f80a501ca0132052c04d00162c2c2f9872b0d721cb436185f1014a03a41dd90c51f420cc487589df21be0c444ef87b711f6039c11e8d970cc237fa074c0a500162c2c2f9872d0e0a03a4084810b02fa05040e8417d8212042c074810d20ad05061d48b8b20ad043634e899a8217042407480a5009a002c58585f30e561ae43968ed7153e2a9453f810b1256061c0e890ca82173c9c2f8834b028206bc1988d96821303a4052804d00162c2c2f9872d0d861c142f8810b021204340c88331079206141d4817d01fa104c3af41858a321cac35c872d0d861d94188410d88222e2c22683a903a1042608580e9014a01340058b0b0be20d2c0d7814106620434084817d8be61cb438283a917161cac12085191dde177c1fd8d97091a38ca084c10d07ce17cc39a86370e66133439687110e0a05f428c810903961d940c287c1193a2744364818906f506163948b8b0ce600cc4e486c9017606143df84d90f7505f62f9872b04821a7484c410d8be61cb4382810d07522e2c56f84d9164104362f983f50a321d944df84d9135d042e07480a500162c2c2f9873709e61cac35c872d0d863b5c0be810d0216061c0e889df05de16c472c896683a3416c273418787522e4c58284d916ad05f607480a5009a002c58585f30e5a3b5c2f8834b035e042c0a0833113be365c073882f104e14ac5c9414186962682085c80d164602f60c48c2e814b013400580bd095e080463c8b0b0be61ccc2668141077612bc05281cb03a214640d383bb0e6a18dc39986350e5a1c442f8876502160cc412e8dc68217039c28c83bb07ce07bc7a18fef01763ff446b9039021636842be85990ad6062421d40a5834e17c48068dc7066207bc7a180bb014902f6026800b161602f4100825b058a431c2f98733099a072c08483e70e6a18dc3958ec10e5a1c443828729171619cc01983a9095e061c0f985f30e6613340e581090e6a18dc0be80bb0d922e6a0c3c1870f110b1644384dd14c9096e026800b02822c2c2f9872b0d7212bc81d81d183a208263c984d90f19080e10184dd09ae1fea101c79109aa1e320a0c4af028222e426c88aa840301341008891095e3b0a100c0e903ff1e6461741f389b61f8a0bec0e72072042c0be83ce830f039c445849311121b2405d90390216061c1e741d189ba136c3fe418581ce40e40858185079d072e28c8587079a15220a0c4dd09b62b72084c5190b120802074c4af009902f6026800b161617cc39586b90df603a405e84ed210503a658585f30e5603a412087470d3a136c25789d281d322f44e180d9101502f60058b0b0be61cb4382872b0d721bec3bf804d068e079c84b80e9111e1f9c3b18a9d0e52)) (q (ReplayFast.packedGroup 6 0x3d2162c48506820c8c16281dd03da0f241ca8fe503de117423542c5858a0c8c20844ed890e3542242c323058a3f9420881ef08ba1212208ceb5045e0fce15d8212858b0c8c07a8341058a0f6c1f98cd1057a0aec87f42c588220c8c07a834107e6334415e82bb21fe005c1628215046d0b161a083231fca117417384871d160b12208cfe5064603d41a084ed05ce0774208834105ce07b41708f650a37163c75944ed89da0c8c16a823289db034406f832301ea0d0416f8d4103ba1042274d1031ee50a26011828889cf35fc130858f1ed9139624e904080af09fc02b44e18992344a260cdd107da373a25fc8d5020e3572236c4bf08da0fac1f78e4e897f392467e83ed1c8d123e2478cd488f3307c23c801e889b30646a8436582ee41fa193c17706c90bce20b8bbe81eb03d41798327089a3672179c0f506820c8c17981a3053a03747a7445595aa2ae422a8ac681eb0c8c07a44979fa6335224ac7f70fe211543f9448f9b4a0fbc6d0446d99fe0fa468040f585d60d041db80f488d311b440f84510ff911361a087570b8a121c170436388aa27ea07ac34106c603d42268eb505ce172c351848f216e11a42bc42f185e223ba247c0f5089a3ad42e586a30682173c30d8363091e0aa429e8578825b1db445a894715e608f40968d82889b113407a819f1df1124e2148b10889b0d8c07a81ef0899123e0cf838a891b147437186050a710b1640e862e854310a450a40f585d612ec07a8a2b054103d617584bb0be203d41624485870618ba1e4cf65079111b62278457100911ae202862e88d30aa411942a1863a435a02bc0950542322402b4467956e1e2a229cd371a9a15a46a7444d821e3bda21dc58f1acd109e5628b911591106601280231a39105e6038ad68823084c11844059c7a33e41f78e2a876f00e403180df05cd0e9e20f83a685fb06ac17e870c85e70bac25d40f5896203d42588ed30b1a0bac18e8ad7180e0bcc8158abc85e70c9c2428d99076e3bcc0b582f2876f05dc179ce4307c6123c71a40f585e603d21c1ccf91c7a0fb471942f39da616341758327063a1214769834107c61d5c2e282df05c200e42438382836f0bcc5b240f581ea438c59240f585d603d47698327080a3bcc0b583e302ca09240b38c03076e3f7415c85e7036d101617580f51da60c9c18e824902de0bac242817718060f8c1dbc3b70fc10fd6228845714150fce2e785230a4a0f2677282e0876f0f240738d8b1b220f2c1db43c994921a6448c43b7847a25c21c1ca8b1b2e15f459a883301ce292a1bdc44f16290c9622e8e3e862315f447542f39d8e2d4a162c2c516f90bc626b8b4e858b12c465142b588321b32100c5e3065617fa0ffc601176107f63478f63171d07de5688b7712e6216458741e58782036c36441e3898217d20ecc13d10262bd20e5cadb09ae22aa0c3cb4315da134c57c413d89aa137446740cd934e22ba04fc0cd09ba027a066c84509ae24fa064c471017b05f41cb838881131b945ff8f7481071764643400b819a002a024c1c91849002e0058a3b09b2285a005c00b0966012458984d916c1012600584ad001612cc00580bd0092022463585db0bea1cb43618083069240843184089817a012400580d701120324497909f0cde257a064c5db0bea1cb428a86ff0752078c24440898bb602f4024808903ee002c607804881131bfc09e870280c3018442f4049819a022402480bd001631942ed85f50e5a1b0c06a8f95139240840be4089817a012400580ff0bb617d4396873709e61b0c06484db0111032629483330bb617d43968ed71d8a00c4157872b0d721b0c84f83511b12332c17880a7035a076434480c8821b1a3c7dd406189ba25a2024c00b0966002c0868eef0016018408683330bb617d43968ed71d8a00c405d87330c6a131c07f89b5096e1b247ec83a9030e2d6457b877910221144606804907e1061e2ed85f50e5a3b5c76280bb0d920ea419980310e6618d426384d9160e1dc422b8c0d07e21664024c04907ed04362ed85f50e5a3b5c37f852b18ca03540c34061801612cc08685db0bea1cb48788c7118ca1454030410d817a002c259810d039607940fbd09f109507962ed85f50e5a17c428a86ff0752423c0f1c46719d5072e0e581c903c5072e2ed81ca83c715d41a585db0bea1cdc279872d0d8619320e5c3330e0627620c3c5db0d3a1bfc5f289c8821b12dc00540bd817a0336259800a817b31e400584b3001612dc08685db0be603540668a590be229a47ca87330c6a1cb436184d5150e104c364817d078204a400f82b5067e08d411e8927069615dc05e81e304e22a5c14784ca819b035407f8f9520ce325420980cd03ca3d7a066cf950d920ea40be81290bb617cc39686c31dae1ccc2f8899b09b216c4066867f124105f62388f82819b18d4263824f017a29c422b83f70b3216742c080cc821b176c2f9872d0e0a002c25b810d14b22a447928a68821b2ad42ed87030dfe043409ec1c907523e5a085c35d18d9020e6ce83b9010503a606d80cf0d1d02f60928fef14ce0eec5e381f7198d018676b82af1d75002e00580bd00c205f42538a3480c303a405e90a90016129c05e806103a20ea486285f90e5a1c14085406181d204f403080bd0016404c25485f90e6e13cc399863514a228ec0c387cd1a4a1e8a0c3c189172e) (ReplayFast.packedGroup 6 0x32e4089860f1296169c2bc8fa900ee146c00f40a5897e125c661408198263e9a003c081000e0d2408b84b3097204e2040c081038202940f78fbb0b9e0b8a052c0a5040212d400381c1095217bc11f83b50c0e434c0a382e30ba607742934201800e183404080a5047e402c1a383490382045c30382010b4e252c0a383c9048e0b445d486e91f4e0a842f284b101fa069c5d682e0854308fc003860d01020294100900b0b4e0f24303894b05a21ba4150853a840307bc7ce8200857b002c65c423f8b0e070624381c08403322c2a341c1800e0b74052860701be070425784b1094e17bc7d980630792120c0df41c1800e0d2408b81c1096a04e20e0c1170016001c04082dd0692069c06f80d11b520b4c052835d0c0e3ecc03183c9003a070425580fd07c2119c2c0884e838307041ae862f197212ec24c884e814b02942578454814b045c003860b040202040058cb906ba115405284872016129c1a3860b0402181c306823f03de0b441fc862f094e045c240866308b20fcc1c1423f894e045c60982e30ba20af407e8fa7047e0b52052c455022e001c30582010102002c65c835d0b0e045c3058201014a18bc253834700160d2430382d305ba037c7fe8fb300c601e4746846d0b0a120c2c1869688db1ec44158807075a124a22ac54d000d020604084b50a7612bc04042b5801625e40058b7d155e2f54529412d8b1a002c1ae8548810315bc258808102590a8625385ee810315bc003860d08aa0204666862e810302042b784b30072001c04082dd028e304c7d380070ade115404082dd03ba07bc0f684b315fa129c4a5800705ba07b40ee8afd075207bc0e48349022e03f415040b382da05d460140818ade115408b8081197e02cc01d84b300c502ce0058cb906ba121c25382e30966174415e8fa701fa0ad2040c0070ade115408b80b308da037c06b8063010111b675082e28103129c0058cb9068e0d741a480df01ae3ff483d80810b0a20f2040c00b01021212059c56f094e045c22a800b19720d741ac84b3016611b42c3c147091111b606f80628167129c236883d0b0a05b407e81750166006c5f845858a1232da2c1c4591f6515be003834918d5153608b800b0692182c1008c7a8a9332e4669453b822e001c1a48138825b163408b800b06ba04b2249ce031bca09546a4418f9a0a37346cd818f1ae9115630982008823352c72a84311c990d4654d83511475001e0038d9d220603744ac8d9f02ca3c5a1f9c5610b4a08c2173cd051caa0fb47284007800e12cc17343c9842608ba1d3cb1900de23da1cece7908a90b9e00382e7097231ea173c00701ae3fec0f781c9095a30cc66f83a90e0231c2170cced06ba069c27b86f10f4e372c702823d0f3108260c0817f1531060e41081830fd9001e00384af096a0822003c3b7000d0b7e26e879c825b32e46e48e22800f04b44ac86d50ba2045c00384b1090e0b7c28481650a0a0f4c078800b083e121216fc117096225642538ffd0a910b560058814825b001c08b84a7096204b417382e119be07240ee81ef03da174415e83a91f1e03f47d382a186ba0a8465c82b5847e2052150cc330e0222b2096c0070962129c08b835d0906121c7fe82b50a1205942828f2d0a1607d41e9800b049232e4096873f03de3a2c15582df07e608a2096c00b0c5e11b41ac82a1102a04b424942b5800e12c4253811700160d747fe8cb9196e104202ec3e3074d001e00389590daa0aec77280df076e3f1c08b835d057a0ad4243805d095603f423382d5103a0e7483d84f707921bc46768e531c960fbc68143c992b2037c15a848700ba12ac36a8117034e0af407e810485ab0edc7e3845c80bb1b5415d81e7097618bc2a383db0a75001e08b805d0016001c17085c51da231ea003c54d03da020422f854d03ba07b41e48e83022e002c1db848705aa006c08b856f08ce20741ce83a1000e174c24c856b07c516060828cec8adf03f42b4c4ab18f5153602e82df0b8a3b44104c117027101761db805c8273002c63d405d841207740f683c900363a0c0f78117034e153402e8bad010204e43648f8f1f4d017608b820903de07740f6854d00ba16fc2b485fb1d5915ae2f1891e80bb121c10482d5022e07bc0ee81ed0a9a119c1e4835d00ba044c32c853a80bb35ac26b84db00ba0e8c83d8b488ad3069c2a4c1050a9115361e4801b06ba03f4255861d03ea3ab22a4c00b107908261db820888cf0d740d386eb196e119a104c233022e0aaa09ccced06ba069c09c870f0411151e1098fb28a77117440e452b9b92390a274cb1909ba23da242c42908d722d426b8af288231e7426e8806822f045c25780f4825b04b421480e715cd0dfe83e8052868305cc1bf432382ca05ac601410599f2371c0828d9685d72d9c5aa84e3167d045e07a90db18d503d6191811705d603d2162c3e91cc903d601c80f4822f03d41a0811f05cd03d607a81170646079c32340f5822e0d041918ecb0b8a045c19180f5068203746ce84e91aae05b4144c17120fd08fe4c58d8e822f045c25380f4822f0c8c07b823e800f000c1768117042a001a11fc2c505120ae407a85ed0cb208fc1ef4289858a08fc7f2845d058a35542768fdd1a723d6c068859101ea122c421838d082e354c7358e730512346211fcfdd047e03d21b1ca0306c627e2162c2c50956))) (q (q (ReplayFast.packedGroup 6 0xea436480bb03de105c217859883df3594003872303de137418841ef93be2f144884083894e3bf43968ed703de020c77d41ef83de22c2041cefd0e6618d43968711161e15f469980830b3626bc49e8a0704a20cca0f7c9df14221cc4259880283db3bf43998635098e1cb43888d6509ba07b438d8109114107b6391845106220fc447283cb117d072e6b284a7019b22640f6855d019a36140e541ed89ba135439188c70afa23220eec45703832b242288b0082ff28244d880d90ff5053e67086eb0796344208bc94914ea2c3c7ea8b12821b185c1c940e58c360e4a06fc399009b3a9c32e4007809a3fd400340d7808207e2069cf9915b10176719825b1c55001e072805d0dba001a04fc16f02d2057a02ec0e5000e027c2f3805d0c020ae416a40d188e208fa04fc0d309d1017602e80d3094e15a202ec0e5000e017462785e7029e0ae47ae809f043212c42ff8603096a3abc22e84ed1131027e072800700ba09cc305872080bb034c0e0811701a604340f7814f01ae03940038d3901be077474180d11dc630d416e81c91dce0ae41718c7b02fe185c1db809f1132121c14383e30c1e01741d184ed0b3e0b6202ec5c100b905fe5b882d10e0a1c746e48208821b034c072800704e605fc08682a118f5043608b80d301ca001c69c814f01a2037c0bf810d05c607b406b82731dce018c13682d7083e080417042e396e222641d6846a85c33a3404f82d996fa0e9c22942d78b261a5a136c14f0906039400382b91a723d742e081c700ba3b920f6c487029d05fe0728007029e037c06b80d31a722bfc2578ee71b9216347d98deb1aa63a34707825512b5053e07280071daa182c39080e5000e1a8476a860b029e09b40698d3903de07b40ee8afd075231ec15084b30392027c45682d10e16137c781828f04b20bc20a7c11701a603940038d390d4222146e4858d1eb607b40ee8afd029e12bc25b82eb09ee069c40a817f1ba5053e20d8dc90b1a22647838e6f1b02354c7358b1d0796053c47442d582660e8c83d42d388d6137446642d18a621be42898b7285772e8c5d542b5894e31ea159c4890b4e0e6429340d381a634e4026411388d21252069c0d3009a42343068e9b01a607bc0268317090e1a82069c0d3009a039408984a70565044e02680e51fda0acc08981c9095e0aec20582b520f622b215acc0b0be61cb438287030569044e072804d05663fb4089827305420aec205907b03b10aee60585f30e5a1c4438290b5056a14542b88efb1e4a08f44a442b58e362c4c26e903111c90ace7f68c6a8543185c30682a084db18342c9826c8543116c799426d842a16b211fc1e701660c22100c5a50465079e0b7817707a5044e06980e5009a09b40f381c91fda044c45641e784da07740e4804d057208fc2ea85f30e5a1c440f3820084db01340728fed03b20134139860701ca1a8406b80df1fda0ae408b907b02660e8c2ea85f30e6618d43ed813320f60e5c620826d11ae12bc230881d114909b6099801d049641ec1cb8c411dce31ac25784611f6609b440e863284db3a7474089e1082e0874136423f88e241e41d28fa68413027c4658e9d110908065b48b6f12da40745b641138226079e2f987030e5a1c1436d8b74822716d45ed40e5862e013602681e70226331407290c2809b045c003832b0226079c0f7800b19723eec2e78573191636a41ae824b009a2c6c4bc88f71ee22c640378d34809b07bc026417f831205fc46c41e7822e079c003832b0579079e0f38117022618e410081e7022e001c194832b107a2dc452989791ee20ad45be8b190d8a1b1c31284cf206a199c3928b3f081613bc5aa41e7822e001c195800b1972044c194820916ce079c11a82b31ee1082608b80070656002c5398a9883cf20f452981890d8239fa0e8c4d914c904b6104812d0312236209cccb1198504b63f68209112903960f783470aee03947d08bc7077e01ec0fc4113822e0d74003832b001632e4089858d19a5044e08981ef178214747458dd92175044e096811303ce0d1c62881d08227045c005812d000e0cac11f822505ae0d7465c8113027108fe096876b03a3045c003832b001604b40e0c4af18f504e625790fc825b001c1958117027204b20c7c58f20b104e60038329031e402c003818f03a204e410f84a7038212220e8c00706523f0c0c7c139000e08fc1a481d1031e079c15d82e50b8a173c2538f1905423dcc69442a1802e01dc65e8cac831f074409c823f069204ec00383290656045c15d84a700160d743178cb902260a840c781ed07a20e54173418f822613e45c180fd0af2183c285818e8577037411f42a18aaa15e4286816283a3074411fc461000e0cac1008ad9027208fc0f383470542121c25382e50b8a173c3318d28854308fc0f383470272408c0038329094e3ff4100832b0306123a11fc23f000e04e408b832b04022b641ae8cb9094e198c173423f800e0cac1008ad90272129c6a88d59022e001c195820106ba32e477384111631080608b800a83072cfc41e80e714a504e6003832b0272045c096414783061e7209cc00706560ca409c821f028e0b6425d846f0636122401d83c28383170c7764147800e0cac1948139044a087c5c18fc305ca174415d84bb0636007c01d84888273001c19581170c3a0ca41ae8c6b069203740e884bb0016) (ReplayFast.packedGroup 6 0xe4c71b841f05bb05dc001417f80920d1430c8ee102fe3c5481e841f00063d447d7862d021d05fe172817f0bb641d431482dc82ff05fc4c842e580923b8430c84af05ca40f46148063021d0b9602482a91afe05bc06642e38a26411a16ecef512e905fe77a891c8093001c024817f04f6072416e872d0e0a0b8639489de85bb3a144bf42d9866642a216bc48905ab010c32780e085a3169c7fb4049809209ee0c88083216909b610885268323001c6358191137a22dc158826d0bb2129c574426d9db6030c6464191800e05fe0ec84dd02fe23c437f85d918d6129c461417f89ba0ea41d68c6b02fe12bc44c417f894e1b2425780bb1dba226a09ec00718c9003e0078c6a810317ac108857b1dbe0fc2007c4b3001e04f47ee8083010222b2048c1751861003e09e8091095e003a048c0911dea05fc4a44091827a3f740408060801f0c64151823305460244007413d8966020c85a826d094e30cc2fa872d1dae001c09e90a71d8a02ec36483a90dfe0642136c083000e277c3a084af0dfe3f641d689bc83ef12b40fb4201802a40ba0cac5e1032907fe06d909a83ef12e484741cb8c120c9a040c471039602020f2c739176d076626e886a838f21ac03789bc822f320c1d14083810602f47f385eb0a3a2f041088e8b0c0a2e847a2812681b318042388f7481973e3c23e40bd817a0eec16a80d8817b032c06c80bd0be2049430e8117038e121c12d41178196325c00380d9022e032c2f880830976104c0f2868f0c0217e439687111dae2e3c09382ad057e1b2405d84e504f60b242058f90838f15dc1a58e6703fe3e2c7aa41178196325c06c80d51f2a04d40be40cb895e03640ec811704b60ea42538c0b0bea1cb43998711098e133431a81c71e4608040fb80ca84032cec5698b751e822c4a0e3c0d9022e096c1e084130d1e13aa08bc1d9017a001c2538c0b0bea1cb439987110c6a071c08b82011e45045e60585f50e6618d439687110d9202ec136811715d6042416b426d967a3b744f1420185a2045c0fbc1092101071e05e81d9094e302c2fa87330c6a131c39687110752071c791826d05a2045c08481f6838f0ee41e0808301b2104c347801f1ec608340e341d981b217c410040d998d612bc0ec85f90e66133425380d9162e2c4c065cae9161e032c55d40d9894e302c0ec85f90e5a1c4439986351872137406c88eb0ca223d20eccc6b017a001c0ec8573021a406c1a6426d84da2ab216bc1f7154d09460d0838a817b094405e83bb05ab14f4074c5cd01d2122212ec209192d094663584af0179049e1e083b903f902f609382a30be202f4128825d192d0a7606d8fa884bb079403e8c5d08ee12ea128c0bd1cc6020a0c3c35b053903360d183450b6d02f66358083017a0c64259821115e102f6635819f017a0d6c04140bd8106129c0c38c0b0c360944093825d070a18340668471017a05b47dc425d870a18342a042518552049a104c1cb0d91049e0418127030e3f820a4c479003e17441ed84a4824f020c1048345024e15dc1388279037a0c64114819d0069049e10485f1010605240c3825d0c12180c093853f0b9a147c2448ca101b6033c0fe412784a20d1406a81a102c63bfc093425d830e08242f8808302920d141c581a104a2325c23884771941082663584a718161afc10480cd819a232a104c0070412061c0e586c904a30f040318232841312cc63541878632020a0a4c3191ead049e18c82290292049a072c1991fc5036647588f51152230c45b845107961342041c083001608242f880e501b2061400380e50be2020c00583450402082406c8577030e28dc12d83bb019217e4094872d0d8619d411a8271051e30341fa836281b3080406c420981ca020c0058a1709aa13d4517418792fe13644c240e581ca325c0c380830826002c1048e95019204a42ed85f50e5a1b0c61f823521c9061e0728083001609441a280070bb6272415785f5179a1cb457d80bb1dae1b0c12e867f0252355c7458957184e061a12ecec91281094604180e50bb6001c12886c901762f3483a42518016180434980c9077604a416a85db0bea1cb4361825109b2252433f8b1284a3176c2fa872d1dae16c4361825104b90b564ef85db0bea1cb436182d509b219f447f42d58cfa240a139c90309b223fa128c9650382094212ec25d16c907ce4de8859135903960f982730aee03940058f8b171a000c2c782a185460a4a072c27301060d2c2bb80e50015094633a8251181909ce2ed808300160d140d18273054212cc2f9872d1dae3b1405d8fad02ba3bfc0b682d5014a202216ac4d5014a205a168c86116250a860038f1c84e7020c27a800a84db2a9c53a8a631e822a120f9c08303e60d14005425b9d2a03a45f142098aee14843478077209508067f7812483e715cc35285c71f7507be2bb827883db26b422889bc839734c409940838016020c2bb8c0101220a8c6ec8c3f1cfa08b206cc2a31bb215dc1a18b8d01ca3e2c2c681f28107002c35f8c6b000e020c0e589b9142622cc06c84b31009072e04184dd11e9020e2578083094e30dc619872d0e6618d42598ed7000e072c45b90a7137a1cc440441cb9d162c6c1d48efb0e4611442bd84d10b3a0f1414785611d1a27840bfc4dd10a504f609e88b709ae12cc0bf4083895e001c0e584a71dfa1ccc31a808303da)) (q (ReplayFast.packedGroup 6 0x11b4032405f8056016425d83d107c6313c2f3823f00be121c698806900fe3fc41ea893080ff13dc22e881d084e164405440698bce0c44627834900cb0aac114405f805612ec1f18c4f00fd016602c8c4f0975016603284bb0bce17fc304860b010e084422e820d00be01642438483080a12fc1f1858d049a105c0f38cfb1c0238d471f8e231c5a00a404b8069050a10dc1e74059842212ec2f385ff08ba0f8c1c1860b1fb601642388cdb02d63dfa02fc45d07c6017a048c81d097d016622e84f700b235bc5d3842703ba06da03fc1a708ba13dc02c807f084e33dc6b881071b89021e10e8219031501fe0d3879f17910196108802b00ca3f0c25d85e708ba402c364848909ee174480b881d084e3902032c4bb00ca179c2ff860b08d20d52032c45d00ca34c46478405113d0196108845d00ca1b2420284be80cb1174783805f8706227a02dc60b1bae05940b0405989ee117408986f11c7500ae0138059005612bc1f3831906be0ba41dd847d1f4203942c68249016602f46f78e451bfe021c7b78f1b0d5218f402d82231c22165c2038e3c80b708c467c81a904ce3512015c31900b2009c01586bf055200e4118402b804e019484480bd00720c6402c8065004e133c2499089017a37bc0f882e9046233e412f8dff010e3c6c31e818700fe35140d4802b036a115402e402b8a6e00ac1bc8dc680b3009c106821100b2086402d805f017a0c7418c84af07763fbc7418afd1fd20cac055900480b7086410e8211006a0c645f380bd099e3d5c35f820880b3009c02c8091063240041f38211041a14a41af84af0776091c05980bd19f237fc71582150052384404a805b0c7e1914220862107660a6c1c685451a89039618c831681670c742428b6681230c64013831d0422019425d80bd042a0c9a032c319099e061c18c8027099e124c03282a9041101962678319064d01660138059042208341dd809100ca02f2048c3bb0d9212bc108831d06320244154832a8123083418c823300cb07c457e4059842208340138319099e3e541f0849300b202f40f882151d062bf47b18535060e0c1402985051eae418c03240598632133c0c38319004e0844106831d0122016417f8305046607c429a8afc81230aa42c68dc91c89016618c8027099e124c74682111f2a0f8430d831d00a601641198f5b0a121b441c188390b1a24e46038d4680b30c646b94027801e12bc048400f8122003c18c802700b20a8c154821d0166053418440b382da059c0888eff00e102a66f68de11c8638c47eb8e2880b30c6402c835b06fd016618c8091001e009c1ad831900a6364c10c816504fe3a3418c8f0c804f017c837820d077e318a007c0910632003c2f58211199e0c44151822f074e07ea007c02701ca01641ad831905460c240b68167016602a4007834501b61b2a007c31d193e0384021800e80b30d6c18c83090166059c26f402789ae039410a82a9054602447468059004e05362bc836a804f0aa415183e7063206642c884f509ee38846e38cf91bfe378c7208e45050a024c0348027088e0f3a02cc35b05463b9c1f3831906be13a427580b31b8e01640a68d4489d70c647748f0c89d30c640b28f0c89af0394151831909ae0d140cc815d02c63a1c78744df863213dc6e38cf91c8235cc08386f089af039410a831d05cd0efe2e183be81cb0d6c07244439dea41d2195c58d09ee0bac29540e58632014c072832306ed09fe0788c0080cb38847088cf91c6639046a28d971ae609fc221806485cf09ec63d409186b6024211cc019002607ea048c4cf0c360c6426b8053055208e4048826388c2143a11cc31900a60aa430d83850cd2371c26f82630072087411c832a84c70c6471082e7061208bc0b682631e09137e1f185911c66111472242e79d1a37fc142806919f208546f1802701260f3c7bd83e3020e0b9c6b944d7833e133e18e84ba897f13dc2c68417084e390a24cc21504e9125e1dd80e90a7104fe09f8dab027e1c546b044959fe209ba249c57703d630fc0de8e248527163414940b9858202e2247c6130e410826844861b0e4212cc16982091b920324094849309ba23bc4748869091e2142249c9bb161a251c588848f85621c4a18bc35b062d121657f84f509b623da23ec5eb1a363fca23dc5eb17ba08445d04479a10a03a2236c5e706220f44235c1fb1fee317a234c5e7062207ec60a829c88cf17ac7ae44599a620e7a186c0fb02d60c3435b44559a620f82229c2a91ef10c5e1548317084331541fcc5931f250e8e1d1842087eb1824306838a87e7036c35e848887a733245b143d18bce0efe2e88f5c876f032457f43a7842217ac02f83bd1eba08bc2e88c5e86c70b040548362873b24ec0e989ac86f70e745b1837b15a9034e0698b788727335c5b343638422314a1a4c04303f50d1e3839060817311ec05c432ba0ca08bc8388fb2865301dc14e4327833e3f8a18bc05302ce30c2188c2bf041a3d72178c271037a08a20c6ced70d860632173c48700b9076e0ed81e9198e3fc20bfc00702fd041630c903c80b3371c67c810500b23512128c2a304a10b962df860e84a30d141968250831b0cf476c818c82ff05fc4de8a170bb618a4589417f89b205fc8398a3b0bb618a45b0417f895e0b94151817f009235fc0bb8e3685cb12bc0bf85290af2012430d83451d1e) (q (ReplayFast.packedGroup 6 0x3442528eb900060bdc0b78205179604540d5826104fa082a068c6010197108c16e40458aee01140f580cb01f2049c2a040cb808a032c0a48127017205bc47980230aee01145c790e1095a07ac0a483c100c603447944149804611bc0228c8503d602f4255825b0569032e02284a711e607ac06584ab090e2ec418c8da90c39032e8708023008a2e3c290857711e611bc0f580cb078212240a3c03d03f1032e0118045171e147c479857703fa129c07c84ad00c612ac5d880cb027f0a140a340cb8aee07ac17840458b8e212425484ad008a018c07b40459bb2171c2bb8045000607ac7dd86f705250116300857717e9008e25584ad004611dc022404780c63ca2022c4a7008a02ec15c82ad05d5008e15c8023094e0972022cbe10047129c01182bf05823e3c0228023057e0b0400f839511e611bc79c8171090e3cda022d04d06ed008e01182c1057e23cc23784a7008a011c1de8041209212ac22e8163182609ec2d4837b027e31f2011c023029201040654149804623cc14e80230196011c25384ab02ca09ec1db40cb8046129c00b846f0912036c2de83768047129c15f82c1003e0e342e582b90b9e0ab4237822f044215d425681a7027612a425580cb05ea048c0b5847702ca163c79c8149083e0e541cf80bb01e2008c1698dc8804734646db8d531cde071c0118e74819708842ba82bf0952118c160816b0b1e0bfc72284170246325c065840485ff0afc1608eb3003d088611785cb04423a44162c4ad034d08be18c82bf0582007c15c84ad033203841174221894e3d8c2e58609058a0db41bc84ad044223cc25482ff061206f413a8bd71e190bfe1808f02858b12b4110860911e6069c16282ff02b203ec0b48f1909320c2217fc221045f0e7c11742c5857e12b40d3860911e611bc16242218c120b0415f88f308de0df400f84ad0442069c162c1f901e205941cf82c484430bd42f6846f04420e7c0b584a484430df425681a702b2182447982211f950bae57f82d38bf21cb476b82c913910b1679b8f38850b0dac0684147854a1872096c12d028d09fe18c836284cf1f144ea425f81f2049a0f2c1e51895096622c83dc84af046c2444247a0a209ba0fbc1f70bf1083600389e2836b083487a408d8592277a017c4a7036a023422f8e65005e39cc0c7843107de346411384a3093a089470c8da71cea087c6f5804b087237d412b8640836b122c732845f1ce606d42188e6b156613f424e8e748053105c2c68e6b1ce6399421b8655071e1b7c22083b1036a00a4338423f800e0cc2106c0b30e5107be2b9861117ba1d740f7820c836b0fa40da40b5816a0b0a117c169061908a61a583288403006410041498bd2052205bc60d016d01761f3805c843b06bc6c7420d8ae618445ee83b91969080e5678a050406123c66e420384062b62104c0e50f89080e101814d15ae24ec5699089047a19ac5684203989e049402b889e838b040c6d240738ae601ca0cdcf010d9105e61f18e3280bf017c48d40b3839209ea045c035023601c202bc05708e20714278838080af12c4104812505a6020c0f58229045e08740418209024a15cc61a820d021e001c259808b03362f741d486a5094e30746198449090e17cc39984c711320fdc0e48f5b186617cc3968ed701661654154805702da0294101405786be08fc02b817906d2250c3d94057839205cc02b423f847e0292059cd1d059a02ca02bc0570f0a16c43c3423f82e6041c6dc8dcd066a36b2117c209198208a610e8573167108760038209024a185c106810f21b9083625982090116066c30b80391b520024287406f91ee25e40378b188413022c30b819b08b6143a045c4af0962185c28085730b660a9482f8007024a05dc1a6808a83ef1cb476b82cd00c1066e0cd86170ae614242d981f70442088c07b873f04be31141548007069907ee28f853e83ef142430b8e890819017e02f8a4283c7175c0f1854a83df0fec81b41e7896e07da0eec8f303dd071e7328d53085a39ba0dbc6110eb906d66b1802f08620d1a056c0ad1d9d06a612c86b30d3d022e7cd860e80e7125c09240238046022c2ad84fb00e5028600a80a0831f39ac1628e72831712f427b4187803e3d8c7844161976a12ea0abc0e5066505360f5808282230cbc7f540e58392020a06bc4c119d103462e085cf1f7a3ed2059c1c71211015e3878bb91966106402b4097812a17ac04b40a9808e035a04bc0950a5217c410880a91f46157c05980d10912036c06a8111003a0f64072824d0912035406d80bb1882084400380970a9e2fec15681fb029a055c2fc872d174a3c720a6cbfb000e1684116803513c21cf448440978c0e043c04b8002822308447d18f750c0e043c0028401012d039610883d91595034604a84711f7e12bc64b40b38902025405482111f46310479d83a90cc62ef4253851515f502a62e6904309120ea42888bbc813f410c2444097806a027a04ac17f00150246175817f1369021e19686d680bf074c02f407f86ba000a034cbb307b9017e003898e80b735a467381031b0d016602c84bb189e016c0c7846680b7017c0348fc3006a12ec2f3805b0bfd01a602f84bb0bce01640348111006e34c4566406989760f44032d00b0911017e015805909760f8c627805f00ca121c068845d01210196032834b1fb63d441844065989e) (ReplayFast.packedGroup 6 0x10619e89d4805300a400f84a7058900a601180291b8e007c01184a7095a0112018c4a917b100be20d8488805312b411f401f805223cc00f815d033211bc00f84890052032425384ab0046019200fc48711e612a4256802908de0fcc031802f01ba033c255802300620d74082801f08c218242bb82a3009a17a40208d4104d60b0c0df822c809b18bc6a884a1204a0f7a018c487094e23cc25484ad005211bc1f98063005e037406784ab004600c4082801f0c1215dc22e862f05460e1c0ac8d51048e12848128ece8083008c23785e900ba350200fc4a9094e00bc08284870052117447984ad08de0fcc03180dd019e12ac011801f0b9e1704347862f1aa240940688ecf1875007e0118487095612a429c862f0952129c0178105090e00a422e88f3095a11bc1f9806301ba033c0118d510942409400f8ecf037e30ea018c487094e23cc25484ad005211bc1f980630956008c11f800b1972386c6788ad907de117c70f402f895600a425684a9004611bc2538487005e08fc0058cb9021500be30085bf011600bc1a08f9a805f0a1c08a860102760f14251849d1d720d84090862b00ea117c33d82f9010a10d2014c4ab005203740aa80cf01b612b4254802308de00bc01885e917fe013403180f719a20b0c0dc81c304ee15dc3178193094e010440e82a309ca01960058afe809b008c0148151005e00c4026800b06ba019465c8c6c80cb00a406d80cf17fe17a406e8155004611bc668805d858606e4829404d82de014a018c02901b612b42548063008200bc018802902a212b40b684a9009a0172020c4a700620102026c04d005e101202ec58d05e61fe2026c487005100be25384ad004608fc014815509520a8c01880dd02a2033c479804d092a09d4137845d003a181410b8225063602d4243858d005e113420b404d895a008c11f802902aa0a8c0a888f302de0e1c3048f1080630a94014857502aa23cc7894029809a00c430c82a7005100c6237848900ba0e5425484a7095a05b403380650952129c02e84ad08de122400b8063072a0ee402684ab004605b409d862f0062054c151826f1cfa30ea018c45d02720d7c06b80a5022637a468a8da5006203aa032c46f091201741ca83b9072e12a402684ab094e12b4011816d054600e403240678ad60a22032c45d0c5e04e4032817f0706085c1778e6d1cd2345470b8da51be601ac21e802502060dd2032c45d06f634546d281031bf50176254804d08de122425584a7095a0a8c02e83c3024a07ac22e816d03ba020c031815306f637ec02dc2bb00b5017602682a308de122403b8c610076091a026c023095223cc255800b095a08fc253816d1f4a054c01a8bad1bf501160968049061d0106254845c805305948364023895201040148045004617b4237804d0096037a026c0290096019c2f6802309560114014804d03b6129c11281c9171e19642888bd91aa22b3c5ed89fc809b010425680290392011425580230bda11bc02e8b8f1d4e013406f8511074a0e84253848900ca03c408d845f0852354455c8bdb159d01960338029008a11bc2f68023095a0174753804101be2e3c1d2804d074223cc2458065006a08640af816f0615019e02084ad0052011401185ed08de012c5c780df000e3afc24440659b8e33e47198e39019638aa02ec03901ed012e63b8225021d010601481e908de008c02086e50bda00a402283c309123b3c237802300821b9425380ab019e012a020c02908de3184020805d0036019407b821700820c6c02e4065843208da02ec5c70bda00140bb907f0606158a020c0010c0200a401185ed05d2122c1e283db1d7200140bb816f0946019c84e812106c203dc19b811505ee10fc0539077040a2f2c13281690506098414b86ac805312b425480288067093475840298066011425588f3004600a4253846f00ba18143728489078601047d482e680bb11bc014848911e60b3c479804500ba00d41b980650c1e03dc5e582f70005019601980450082008c23786030dca0f0a02ec46f008a17b413b8c050b4e0e6a025c17d06ed00ce0148045004617b4237803308de0194087403385662e3a014c045004617b4237848b006618142ba8b8f009603cc0df80fb0a4e0e941cc84a708ba00a402e821f1aa100a601484170b1a39bc73284251ce503ee10880f3806615d4079804b118903ce0228023006618145c780071d7e036c0798063045903ce0228023006618145c785ed0aea012c0038ebf01b609a407984a7172a11740a8858d1f66089c2438d51082e00ba079c58d09160e8c7d98227094e121c22e8d510052105c0e340d18cb206fc2a98526809717b401180330c0a2e3c253865909ca012c07980d0805f37540178d5281a3007c06783768097036c1bb403391e600cc00a81468067011401185ed08de00cc5c7804b01a206fc13640d18096034400f80cf094e12ac17340d181a2008c0198b8f009603ce29283de81a303ec2f6802306ca0c4a025c02300662e3c07d85ed074241fc02581770625012e019802301f62e3c25384ab0095032e049814a809723cc30781bd027e3ac2019c0fb11e6018c24382e9091604ac14381210066012c065801d071a07e47c68067022a03cc053866507fa06ac0d68205037a081a065c60108de034406585ed0d01034609080f70c0217b4174848b0a86))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc03381770c5501d60d18345054635fc037810b09ce072c5c6406f8c360942021c4d500cd00b60168a650962136453c402d9506010c0168a7a8087002c2fc872d1dae001c4cb808f017900b62f8802d150629fc2fc872d0e0a2e2c08d8a64807f001c015c31918ee00aa010c5190bf21ccc31a82e90cd615f474f86f30042078a01cc03f0966010c01c813e807f04fc01f81c9000e42b2021c03f027e072400390ad027e028c0ef81f100de00fc00385f100fa129c03a804315f901d604e825900e901f609f80a3077200fc00381c9026603ea037c03f0966002c086845d027e0724003832d1c7a0b64037403f814605340058bd10146001c09f800b028200fc4ef87c90bf21ccc31a81ed1d3e16742cc89dd051e15ec28e89910bf21cac76086b920ea3d5c6bf8217069e158479783c5032a271a01fc0a302ae028c09f800b03922d1405d8f95007e0614209908a807f0d140d1803f00fa3eb20a0c10d000e04fc0e489e31e421cba09fc0830145043600580a30ae6015c22940a3801605fc0518d4300cd028e0bf8c690146043423880f5202211c413d82d105ad04360518bd10281028e051817f18d1028e0a0813f02fe02740868b6f161205fc52285db0bea1cb40d1834308a2028c1478d7f069e0632086cb6d068615d40868bfb00ce107c584840f1935050609f817f04f6072419985aa827f03d40bf89d88273179c2ff4121903a027208dc3ad02210456228809c822312bc04e40ed800e2762049c0ed0cbe1b4a022c0930089043e5b6857d16dd027604e8cdc82130c8402c409d89620422010c09d004101be03789d48213001c4d68109021e2b3c61281c904f62b3c2fc872d0e0a2b4c5c583a90a2a001c612839d1dae1cac00f8957158217647e8410f8212043c29481570405043e00389ac821700d47e1816282132b0c4fe86ef114d0176492805d1a5e34ea081c1c51a2903ee0308333028101c60b7807081e712ac25a81ef0c22015c2b98f86817b1f140e480bc81d70ee40fd40b7842205b4355408f8bf21cb476b808f016e020c0e487170a3a3e547a440df8ba20ab416540b78bf21cb476b80830392023c16382ad0776123423984752115023e00380df170a023c2578272811f147406f8bb513c6020c04783bb08fa07242fc80eb063214747e48b85010617ac4ca84dd10ae346c74c83d9016e422a075c9df0e6618d4396861f1d3a3a0473d857b046a26f42178e0881cb07cc4d240e39d02269206fc00701be11ec4f140df8b2a422206bcb5b001a2592022c0451ef50346022828c8197011478540c5808a100a060c04507f902d602283d68023011400840ad808a0ffa053c045053d0246588823d128d023e28e8c41188d022e39685f8810b008c25d40759c560904719406f9ab626aa036c1d30e7616c2035c0e31cf5019e0338ac5095e01b2033c06716aa12e4037406780de17e4396870500d60c7c03a8b53010a25741528067169a08446ec8b5104561a1c5a5408580ea2d4c00389cf0be20f9c77a8b4b024a015c5f94067808a01ac1748007139e17e439984cd0e5a3b5c0378775010a233c06084ad029a2c7c5a583cb05c6019c3d4828b075e0eac0d981b0810b01d45a985f90e5a1c142f883e7024a2d2c8188af480eb17e439986350e5a1c445a88075169a042457a407580d617e4399863500ea2a3c0428b4b1bb232bc6d7895c810b17e43968b510e0a3c9457a406b800e273c2f88a2f00d60ccc0728b4a80eb01bc00389cf0bf21cb476b80750392020c5a581d312ba069464b4075800e1f144e7406f80da001c4e7806f16aa205c6bd80751f56233a03ac06f16aa001c6bd85f70e5a3b5c4e7807504122d2a03ac045000e273c40b8075017e03140378b551af617dc39687050eea2bd46129031075a3c9428b81cf169a0ffc04b871916a611443918c0d09a20a04222858a80eb01bc5aa80071af617dc3968705139e308476d81c90b72020c5a58b8915e901be258806d99322d22035c09516a9019e51784b916aa3bd44ae8023163e2ff45a8406589363aaa02ec92500da09546ed4027800e009a029c6150dae18540b48668809f1cbc4ea404d9bf6201c16f86ef1029010e02182db095e015c698851d042e10ea021c0bb03920b6c02180e1015634c40be81eb03ee015c0508e8320c616346e4806f1aa5011602285f9000e1cb4361804c804f008c013404d98221d52022c04509621e02022c77b09b21dca016c1d114f10036003844280130aa4027861901fe01142d98009080e3c0a004c02d009e03fc0048bdd1fd6092402682a906be086420380350019013e0168feb009a0aa41198231199e083c02286b10aae15442ac804f00a605ac0b3819f01fe41fc1918161069202445d3404f81ee03fc0b981690d2a2eb41a28d31090602b2016c2a9084205a415483f90d2900367088d451bfe250c14d86a71de2378c027896b005a0034483893901860eb46b984871c55013e6f1800d027609ea026c2a90b2a03fc6278a2b1da204442f290d7049201341f180352012017403280e71b1a36446c58d1f009e019c1e6808e80cf094c0278937078e023a032c0ff0492255401a894280bb00d41f1824900ca01744a1890e80cb00d45238915047a00e4492405d806a09244a18749121501365158c4f21ae0aa430c84070b6601161fa81691b25) (ReplayFast.packedGroup 6 0x17e439686c30e7a02ec017812916da19fc4b6400d8016004400b85f90e6618d404e800d00062dbc584896d10b22a8a00bc011003a17e43968ed70006009c15680170d9202ec16480ec802f009c2e78011003e00a400b80270b9e002c01c8011003e00a410885eb07860e542b14017801600e400f80171e91009e00e8011003e104c013802b826a0322014c00b013a000c2c683e30052043c73583cb165d00a60018b68804f11c4300800b0072027400185f10d92328405d80db011216341f1802708161a2c280818f021e2da2013c0030bf21cb438880070e7a278c4ef8b8113ad004600e84130016001c2f8814d010601cc0e481df05f6066c00685f90e6618d404e800713c6004422880e312110076033801d0bf21cb476b84d504120042005c4af0016000c8708c688017002c00184af18d1007603380031a85002e003800d001617e439986350e5a3b5c254808f010607c40ef81c9077617c403984af15fa099c05d82cd09b2278c4ef909913363f5447f400d803a003401380d70006319c006c00d004e00a42fc872d0e223b5c00e85f100e64224003820913c6277c84c901d121100a60148027027900a600e85f90e5a009c3618ed700060824158833d0052136c0a2895f02860cfa014c00311c5009e00680070966129c015400d807212bc01c8007001a020c1dd81c903be07c42548c330be61cb457e8ed701760b3483a401d8006053400e806f18d1007600e8039095230cc001814d000e09ec0e488e309b612bc027401d85460674011803e801f07644de400d98d2000e00e800308e2010a001c00d0a52001c014827b003e0254019806f0006003c25b81e70b4e009a019c5f90e5a1c14006802904f60d2c00e8033002a01dc06d8c290d22058c04e817b1e4a01241479026809317e439b84f30e6618d41b384cb155100ce2fc872d1dae001c00e8033091202ec024809d095e136402040498bf21cb476b8705000e00745c48f250b720232019c02904f617e43968705003a14a41d48b8b172614b42888033096612dc06a83c3073e13646238b5c80670ea400685f1006602141da85f90e5a1c1400e852d0a222e4c5c584d915f603645ae4033803a00a413d84d52022019a014c01d0392001c2fc872d0e0a14cc1d483ad0912027425780bb0aca41ca00ec00d0a5200a40bf85f90e5a1c1476b8191062a000c00e8049004e07242998c0905c20ea42f580df00a9009e1518003004e06840198086809300740c8800d04523a0a00ec02902fe064400685290092170c00e8019002a000c0138319030e06840b68e5a809300a40068191000605fc2948027096e169c0f34029801a00a4024827b0bf207243968c250e0a14bc2888c0905c206d42f582b91bba078423f4029812a17e439687051dae00a42e882b916262e2c1d4848901760cf44de4029962617e439687050e52072434189bd0bf21cb43828b8b075214542fc872d0e5614a42f8800d00523f3c2ec8ae880ab027c2e9402180060412008c00713790036030801112ee0154006801102fe0d7c010897480ab0154006817f063200442fc872d1dae1c1419e80bb12e625d41088b8b07520efc24440758702019a02ac00712120046006817f0bf21cb438886c30e0a1e3c0088075000e0c644ef82e1171615fc2be81d5039a1d4c4ee82111bde2e7469f823d0d1a10ac1c880550182105415b812f067d01d62fc872d0f1e0832008c0070bf21cb43c787110ada277a006c011001a018477a807c80e3300c0334011802237dc008892100c2004400388fb012a17e43968733098e1c144968abf094e046c2578929188614b404e80750e45004603090d100fa17e439b84f30e6618d4030897700220a641b3809b0b39004603085f90e5a1b0c39b84f321a213e40388ed7067a0204382808b184a075c0e7874b12ee025c05687330c6a04ec06580a3014e00442cc844b1291004603084f900e217e43968ed7067a02043a58c2503ae073c382808b00221a6c062867712ee1b0c09d84470afe111437086750262131424884a712a9029e2cd80d10b39028e04b874b0562032c008869b018a19dc05a86d906760ce4098824309aa2e2c69683b0812f0a441a9408b8a2e0442040c0bf09661eca030c007010201c426c80608103025c0458ed70e0a020405380b30752019c36480bb01ba02f419e80a2817b022c38280970102029c08d89488103022c006878f010102ce26a8948814f2e2c4b740a3801a2422040c007012e26f44ee811b172501f600385f90e6618d44f18909095e039203ac451010101c603880070bf21cb4382827b0392018408d853280c3012413d81c90bf21cb476b87050a5214bc36d85b9058e26dc2f5864b00c101c600385f90e5a3b5c0598266805f03243644003868a180c30080670546000c0d08387071605bc0bb841f02ba0474315400380e218141a282a304e206f413c8075045603c430085c906e200bc0014075868a0a8c03a8603070e0a842c78faf0c5a3d4203ac0710c0a0d141518271037a180c1af826101ee04ac10281ab00ea0e1c14b863b1ed901d630083711f3501c6301834500e2088c1128f7680e303dc0fa8601049e0d7c1b8807106de085c0b9826504c203bc7be8f6d052e05dc19b858f0b2a107c053843f05d901be25782a31afe068c0378345021601d45fd8f15083e)) (q (ReplayFast.packedGroup 6 0x1ac01c40038086022c00380110066135401982b10006009c09d80c9010a030400b40038042000c01980390166045404e86e70e0a2e2c00e4029807600fa010c08b004e01041a584b3004200ec00482bd06ba021c11f821c804300cc26a8009004e01040248029095e023410880bd000612241d48033056200f401c83c50bd6252c01785670af6008400e402f8696173c2918bff001e02a40e580b68053002401384b3005e00ec01f804d017a0f1400180bb067a1ad435784c30d7240ec014803302362eec0479043188d0126087800a808712bc0454041817a0ac40018041002d00f662481c9017d00ee037808a806313640194015801600540074023819a0272010c51500421664611871d08563cc2010c42f0c45007e0728cf8801f107403340098956015c25384ad0952008c00384ab001e002400f823f0006010c26c80b300790026255804d003e003c00482bd207d007e00380230956007c00184a908de117404482d108d612240dd81b90176012c25580230006030c04780810192334200fc01f006212ac25484a70111007e256801f00de12ac0038023003e008401880030952003c01d8043895600840118003001e01dc0308055055e010650c801c807702640208042803f003c255823f0046001c018800309520af41ae8ddf0076007c02f84a701460106059809913aa0794024403b8956003c11f82bd06ba129c0d380951b7900c6018803a807b275405a8048807737a402084ad0956008c00184a908de013401d803d009e02cc03a8e6102ea36942438d7d020604041ab8dd0807712a4255800f009a38f411f80f50046000c01d8e610166028c02bc01f004d013e2558023000612a41cb803d009702cc7304041895a12ac0078e3d047e01bc040403d8952003c255804d1c7a08fc07a80230006028c00f804f1a6235f201dc487078635f401d8d150206041c0b38dd0804712b401140379b6a39c42648e6c804711bc01184a9006e12241e08062806f12ac2548023094e00dc044845d1afa12a4253803708ba12ac044804d020612ac25484a7006e022422e849f094605b40388e711b6a345473484c901ae39b465d8e60806f12ac25480ee804712a4255800f095a008c24385730b5e015c0928bdd08a60f7c01b4023895612a4253808908ba38f425584a9090e129c044845d08de08ec06780dd0046003c11282011cc2012c68a80d7058639a423c84a10ba500de11f81a7012a36fc6e080d901ae00dc8278ce4806f08fc0d380951b85008e25581ff004d0056055841d0b51003e25584ad0136003c1dd804d0082029c844808301e1003e00a804d0082001c2378037014e1224070827f00820c64253809b0952008c007403780820c64254809b018a129c0118caf001f020c0074023a112163200ac4a9013e025c2538023013600f401b801504960f04020845d01120c6403e8dfd188210a4048409f9f3a026a020c041013e036c013409f8082025e04d83c117c1010604d85ed004611bc2548041094e009c092848908ba022404b812305f2049c05c8245182603ec04f40978136010425384a9004e0494044845d095a11bc244804d012e018c17c825f0575025e04d84ad0082129c013846f091212a4092808908ba013460d812701f203dc02d40418082033c013407d9c4e33d406b8e2e8083026c25484ad000e038409280bb094e007401184a90136001c2f6846f006611740448081012e1364064807d0092010412281270d6a08f470380c7086619e204dc007095612a40118003013602ec2538033016613640248bd313a9029e18c80088137029c255846f09120ea4253809b000604144ea409b8956029c23784890752026c001810583a60ac405f40a78956129c01180a681f70074044845d1c1a39b4207809081e30c642c6806f001d030e289806119020152037c0fb01e212c4037810505520442037c17100de009a027c0550186013a088c4af0c36098a087c4d50065043668b84e119c5042e6e88dcf01aa33a2082c1a301f712c401340f78776402a078c06f02de35fa077c125004d03b61dd845c81cb035471e40e3801601d204ec3f10139037e1fb809c81b30fa404e40d787d6027206ac3ed0139034e1f7809c81a3115c04e40cd87960272033c38900cd032e09a80668193180403340a9802a02a2037c06f0199031607981248013001c004407381e601ca060c0570006074c08d80bf8d9e007205ec0070021009e01384dd006502d60f2804281670eb404e40ad823e1222053c04909b20182042c085179d028e02a81d300c10266227809c810312f404040218042026204fc13700cd026e26c80548007000c5b8409180060242026c0030099017e001805e812f000c1e94095800604b2047c00316f1023600180d28117000c1c9408980060dea043c003030502160018bea8107000c6e4408180062bfa03ec003153101de0018a1480c3000c4a34055800626ea027c0031169012600189628087000c51c403f80062aba01cc00316fd00ce0018b18805f000c59f402b80062d9a014c00314a5009e00188f6803b000c5be4017800625e2008c00313c9003e001837b0649000e2fc872d1dae000c13d81c90f8a000c003800e801b3cd4033400b88e2019a001c00d003a11c4300800b0be2000c00f8bfb00563282001c011000603b40018011003a) (ReplayFast.packedGroup 5 0xa40308027149600ac0048b3480572e7c00040298052002401640298052007c0184029805200aa033c0d100cd00a6030802880cf117471e402981ce122c014801d019a018e1f18d9080c300740138051004711740118e3c80bf009c00e800080bb007c00e845d022638f2023c05d008e3882006c00d142d008e011800080b7138c000402180423982006c00d2199000e09c800280af00340a7405581e6000a029c00d00fd01460db8002809f3b44001404d801a35aa025c00d1a2101260068cec808f003467940438bfa000a020c5fb000500fe2f28002807b178c001403b8c22000a016c00d005900e6006835c806f00341554033801a069a018c00d0fdd00be2ff8002805700344fb4029801a2a9a011c0d1015d0006001800101e62d6c0148003000e2754000801f202a000c006882300122c9c0798b5b0c222a6c17481e501ce2594336857511b63a441a5835106ba06bc5ef401f8972000a000c0070006008c00f8b5b16ca12e41d481c1001237e4006800310462c9c54d86bb0dce40ec06f8a3b00020422011c01f16b62d9422e81c100962c0200fc01f07523e84635801f07522d9401180e90056275200fcc6b13aa2d9400f80e90046065c015c9650a7a2d840e481a88047003454d8295032e259200fc00d000631ac5b28a9b078212e400f828f052a25941a5857703d6011a00fc00300122d940e080ed164e167438f86270046027406f8b5f00a2178c5d0801f0436385a014c0b31601009e2588002803b12d400140158642000a007c003036e05e2006c003065e003c0064011803208e41e4400d80062e1c2e184b5097200347e18488801b000c5c385c30912000c014831d004e0cbc7698011096a03d425c84b11a6202841e482d5211602ac00680151f8205dc00e4029800600a40138b870b82170c769832f063a004425a80f5097218541c2860d091214e405082d5079100a6001832f1da612d4258800907c600a41548465024100a60018b870b863b4c197831d096a095c5fc402780060cbc029401180060cbc0084017802e341c06c8d0e804339a406b8d14803b04346d980d3006d005e06980d51cb9004600180110c2a17fc2e1848901b60d141728199070a0e2c0b7865702bd0046001832f001f000c25884b5063a28ac25c900b21ae11740048f07003e38ca006c003096a03cc22e4003804e00c40018033005612bc0398039022a135400584b3009a000c00780c91cce12bc1a585770a0e140c285800d00e211e40b68b99201e121c031805a801f001c0148027021e032c08780110006002c038800f01d618340b58eea8023000c0e48073003a004400b82b1047a))) (q (q (ReplayFast.packedGroup 4 0x352c6f382fd1c2900467268e5501a63412002c0150001000e00b80208003009c004801f003a000c00285290002001c02c40038002180c0014005803a008c00e8001000e0044002805918ea016c59740058002001c00240118002001c0c5800581920162000c01d003e001402880550002001c027803f023203f400882a517f10016004801f000203f4009802b0c1606bc03d800101fa006c00c802b0c1602c40b9800500ca01042e98025205206bc28e858f005218240fc8275042a158400e83dc8053006c0098001000a019401b8079048a19240234025800203f400d8019005601040b980050162059c7fe80290426164475780248057000407e801b0032059c0b98ffd005200bc01e82130b220f94012cdef20ba012c7118cf11ada38746de844505160094083804480530024000801d0231008e02a8022800300740008055004e008a007c02708bd000600e802b00c2000424580cd02f10006013801d001e002400080671679003e0148027003a0004007818901fe00c4015803b009e16fc01f8a25165e144c0368d971b8e316481e8032801f003c00f8009101d003e013801d0056122c066800f00b900c600e802b00c2001c4c88031000e018c00489c680c7122c06680e700c500ae00e802a8063007c3e4402b8056018400f88328057) (ReplayFast.packedGroup 3 0x46568fc1001a405c02b80991a45004600880351a96104472b8dcd1b3635d402d80928027007c02f8015002e004c024801b0216000c0c08487009a02940b6815b1e7e155200dc01f0033402c05640138a86007c02f8039004a006c01a80190002004a012c0270215005e0108009000e0d640298068802b00840048007002a401c1f080532049005600f805f0072002400b8489004a042c01380570092005468581071aed005627e8015020e3432013ce5509fa395a012c01f2015005e24380ad002d008e26c800c8003087c00040218086000200dc227000100661128000802f10240014015998603546bc40139be2)) (q (ReplayFast.packedGroup 2 0x7c02f84f9001200040c5800b00320024010800100be13e40c580c90022007c0ba80390006042c243800d009213fc72a4011800e01a2006c00b0912402c0524001803e017c27c80390026120424180650016004402480a5001200e402f84f90042007c00985c90b9a1744240848300ca002c2398011006a) (q (ReplayFast.packedGroup 1 0x1c01c80090042395c27180028013017c000800902d605ec0168a2520aa04a4269807080030074000400b8046017a001c0c901c6045c20e4001801e) (ReplayFast.packedGroup 0 0xa000402f816b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29944 : (runProg 6 (evenMask 217) (s29944,get4 s29944 0) p29944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h63 h64 h79 h84 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s29944 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4854 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,(R Z5450 u117 117),Z935,Z935⟩,⟨(R u108 Z1853 108),Z6272,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7651 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4965 u63 63) u127 127),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u7 Z1139 7),Z5622,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6584,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3471⟩,⟨⟨Z547,Z5199,Z547,Z547⟩,⟨Z1381,(R (R (R Z5737 u63 63) u102 102) u127 127),Z1381,Z1381⟩,⟨(R u108 Z2485 108),Z6851,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3756⟩,⟨⟨Z771,Z5318,Z771,Z771⟩,⟨Z1653,Z5956,Z1653,Z1653⟩,⟨Z2829,(R (R Z7172 u52 52) u116 116),Z2829,Z2829⟩,(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,Z4887,Z35,Z35⟩,⟨(R u84 Z1007 84),(R Z5477 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6348,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨Z3318,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),Z4997,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),Z5640,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2223 108),(R (R Z6684 u52 52) u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3531⟩,⟨⟨(R u108 Z588 108),(R Z5236 u102 102),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1429 84),Z5796,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2542 121),Z6909,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3829⟩,⟨⟨Z796,(R Z5348 u117 117),Z796,Z796⟩,⟨(R u65 Z1701 65),(R (R Z6024 u52 52) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2908,(R (R Z7270 u52 52) u116 116),Z2908,Z2908⟩,Z4768⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4924,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1041 29),Z5496,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u7 Z1993 7),Z6424,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3353,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z446,Z5026,Z446,Z446⟩,⟨(R u121 Z1277 121),(R (R Z5679 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2297 46),Z6745,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3589⟩,⟨⟨(R u46 Z656 46),(R Z5261 u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1539 126),Z5817,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6995 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z4055⟩,⟨⟨(R u65 Z853 65),Z5384,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1758 106),Z6112,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z2955 121),(R Z7446 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4793⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4945,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1105,Z5595,Z1105,Z1105⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z6500,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z3417,(R (R Z7810 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z487,Z5044,Z487,Z487⟩,⟨(R Z1337 u122 122),(R Z5720 u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2401,Z6776,Z2401,Z2401⟩,Z3645⟩,⟨⟨(R Z703 u110 110),(R Z5294 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1614,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1614,Z1614⟩,⟨(R Z2662 u116 116),Z7063,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4447⟩,⟨⟨Z895,Z5415,Z895,Z895⟩,⟨(R Z1815 u67 67),Z6204,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 Z3034 57),(R Z7528 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4858 u63 63) u102 102) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z942 u20 20),(R Z5456 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1867 u116 116),Z6292,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z3201 126),(R (R Z7665 u52 52) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4983,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1146 7),Z5626,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6620,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3493⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5207 u63 63) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1388,(R (R (R Z5742 u63 63) u102 102) u127 127),Z1388,Z1388⟩,⟨(R u108 Z2498 108),Z6863,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3780⟩,⟨⟨Z777,Z5322,Z777,Z777⟩,⟨Z1657,Z5972,Z1657,Z1657⟩,⟨Z2838,(R (R Z7200 u52 52) u116 116),Z2838,Z2838⟩,Z4738⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4891,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1017 84),Z5482,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,(R Z6364 u28 28),Z1928,Z1928⟩,⟨Z3322,(R Z7745 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5001 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1226 84),(R Z5647 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6712 u52 52) u116 116),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3547⟩,⟨⟨Z599,Z5242,Z599,Z599⟩,⟨(R u84 Z1434 84),Z5802,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2560,Z6927,Z2560,Z2560⟩,Z3854⟩,⟨⟨Z811,Z5357,Z811,Z811⟩,⟨Z1712,Z6044,Z1712,Z1712⟩,⟨Z2924,Z7298,Z2924,Z2924⟩,Z4777⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4929,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5500,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2030,Z6448,Z2030,Z2030⟩,⟨Z3373,Z7771,Z3373,Z3373⟩⟩,⟨⟨(R Z462 u42 42),(R Z5032 u117 117),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5692 u63 63) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z6754 u28 28),Z2310,Z2310⟩,Z3609⟩,⟨⟨Z663,(R (R (R Z5267 u63 63) u102 102) u127 127),Z663,Z663⟩,⟨(R u126 Z1545 126),(R (R Z5822 u63 63) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2634 u52 52),Z7001,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4107 u117 117)⟩,⟨⟨Z864,Z5390,Z864,Z864⟩,⟨Z1771,Z6128,Z1771,Z1771⟩,⟨(R u121 Z2959 121),(R Z7452 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4950,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5601 u102 102),Z1118,Z1118⟩,⟨(R u57 Z2095 57),(R (R Z6528 u52 52) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3427,(R (R Z7825 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z509,Z5049,Z509,Z509⟩,⟨Z1341,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1341,Z1341⟩,⟨(R (R Z2425 u15 15) u63 63),(R (R Z6791 u52 52) u116 116),(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,Z3654⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5300,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1633,(R (R Z5856 u63 63) u127 127),Z1633,Z1633⟩,⟨Z2735,Z7077,Z2735,Z2735⟩,Z4459⟩,⟨⟨(R u84 Z902 84),(R Z5432 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1819,Z6224,Z1819,Z1819⟩,⟨(R u121 Z3058 121),(R (R Z7559 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4834 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4879 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),(R (R Z5460 u102 102) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1885,Z6308,Z1885,Z1885⟩,⟨(R u126 Z3301 126),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4987 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1191,Z5632,Z1191,Z1191⟩,⟨(R Z2210 u44 44),Z6644,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3503⟩,⟨⟨Z574,Z5215,Z574,Z574⟩,⟨Z1392,(R (R Z5748 u102 102) u117 117),Z1392,Z1392⟩,⟨Z2507,Z6871,Z2507,Z2507⟩,Z3803⟩,⟨⟨(R Z782 u15 15),(R (R Z5326 u63 63) u127 127),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u1 Z1666 1),Z5988,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7250 u28 28),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4743⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4895,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5488,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1937,Z6380,Z1937,Z1937⟩,⟨Z3326,(R Z7751 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5008 u102 102) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5655 u102 102),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6731,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3564⟩,⟨⟨(R Z621 u15 15),(R Z5247 u102 102),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1443,(R Z5807 u117 117),Z1443,Z1443⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6957 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3861⟩,⟨⟨(R u1 Z823 1),(R Z5365 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u42 42),Z6060,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2929 u116 116),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4782⟩⟩,⟨⟨⟨Z141,Z4935,Z141,Z141⟩,⟨Z1077,(R (R Z5507 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2042,Z6464,Z2042,Z2042⟩,⟨Z3382,(R (R Z7780 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u106 Z476 106),Z5036,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1319,(R (R Z5701 u63 63) u127 127),Z1319,Z1319⟩,⟨(R Z2346 u110 110),Z6759,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3615⟩,⟨⟨Z679,(R Z5281 u117 117),Z679,Z679⟩,⟨(R u29 Z1554 29),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2652,Z7017,Z2652,Z2652⟩,Z4277⟩,⟨⟨Z881,Z5397,Z881,Z881⟩,⟨Z1788,Z6172,Z1788,Z1788⟩,⟨(R u121 Z2963 121),(R (R Z7481 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4806⟩⟩,⟨⟨⟨Z268,(R Z4955 u102 102),Z268,Z268⟩,⟨Z1124,(R Z5605 u102 102),Z1124,Z1124⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6548 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3441,(R (R Z7846 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1364 u28 28),(R Z5729 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u79 Z2431 79),(R Z6839 u28 28),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3663⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5304,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1638,(R (R Z5862 u63 63) u127 127),Z1638,Z1638⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7134 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4531 u102 102)⟩,⟨⟨(R u84 Z906 84),Z5438,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6240,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3071,(R (R Z7603 u52 52) u116 116),Z3071,Z3071⟩,(R Z4838 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),Z5473,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1897,Z6328,Z1897,Z1897⟩,⟨(R u126 Z3305 126),(R (R Z7732 u52 52) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4991 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1202,Z5636,Z1202,Z1202⟩,⟨(R u108 Z2217 108),Z6664,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3521⟩,⟨⟨(R u108 Z581 108),Z5219,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1425 84),(R (R (R Z5752 u63 63) u102 102) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2518 57),(R (R Z6883 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3821⟩,⟨⟨(R u79 Z787 79),Z5344,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u65 Z1694 65),Z6004,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7256 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4901,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1025 29),Z5492,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u7 Z1986 7),Z6404,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3339,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z436,Z5022,Z436,Z436⟩,⟨(R u121 Z1265 121),(R Z5661 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6738 u28 28),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3572⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5256,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5812 u117 117),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z6980 u52 52) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3866⟩,⟨⟨(R u65 Z845 65),(R Z5370 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),Z6092,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z2946 57),(R (R Z7432 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4787⟩⟩,⟨⟨⟨Z163,Z4940,Z163,Z163⟩,⟨(R (R Z1098 u30 30) u54 54),Z5591,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2052,Z6484,Z2052,Z2052⟩,⟨Z3388,(R (R Z7796 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z483,Z5040,Z483,Z483⟩,⟨Z1326,(R (R Z5707 u63 63) u127 127),Z1326,Z1326⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6767,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3632⟩,⟨⟨Z689,(R Z5288 u117 117),Z689,Z689⟩,⟨(R (R Z1578 u15 15) u63 63),Z5840,(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2658,Z7046,Z2658,Z2658⟩,Z4335⟩,⟨⟨(R Z887 u20 20),(R (R Z5407 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1794,Z6188,Z1794,Z1794⟩,⟨(R u57 Z3021 57),(R (R Z7510 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4810⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4960,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1128,Z5618,Z1128,Z1128⟩,⟨(R u121 Z2123 121),(R Z6568 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3447⟩,⟨⟨Z535,Z5193,Z535,Z535⟩,⟨Z1373,(R Z5733 u102 102),Z1373,Z1373⟩,⟨Z2454,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2454,Z2454⟩,Z3742⟩,⟨⟨(R u79 Z754 79),(R (R Z5312 u63 63) u127 127),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1646,(R (R Z5868 u63 63) u127 127),Z1646,Z1646⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z7156 u52 52) u116 116),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z4651⟩,⟨⟨Z910,(R Z5443 u102 102),Z910,Z910⟩,⟨Z1845,(R Z6256 u28 28),Z1845,Z1845⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7641 u52 52) u116 116),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R (R Z4848 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4855 u102 102) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),Z5451,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1857,Z6276,Z1857,Z1857⟩,⟨(R u126 Z3195 126),Z7652,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4979,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),Z5623,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6592,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3472⟩,⟨⟨Z548,Z5201,Z548,Z548⟩,⟨Z1384,(R Z5738 u102 102),Z1384,Z1384⟩,⟨(R u108 Z2486 108),Z6853,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3763⟩,⟨⟨Z774,Z5319,Z774,Z774⟩,⟨Z1654,Z5960,Z1654,Z1654⟩,⟨Z2831,Z7176,Z2831,Z2831⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4888 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1008 84),Z5478,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6352,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z3319,(R Z7740 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z4998 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2224 108),Z6688,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3534⟩,⟨⟨(R u108 Z590 108),Z5238,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u84 Z1431 84),(R Z5798 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2547 121),Z6911,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3830⟩,⟨⟨Z800,Z5349,Z800,Z800⟩,⟨(R u65 Z1703 65),Z6028,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2913,Z7278,Z2913,Z2913⟩,Z4769⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4925,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,Z5497,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6428,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3355,(R Z7767 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z452,(R (R Z5028 u63 63) u127 127),Z452,Z452⟩,⟨(R Z1282 u93 93),Z5685,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2299 46),(R (R Z6746 u52 52) u116 116),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3591⟩,⟨⟨Z657,(R Z5262 u102 102),Z657,Z657⟩,⟨(R u126 Z1541 126),Z5818,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,(R Z6996 u28 28),Z2613,Z2613⟩,Z4069⟩,⟨⟨(R u65 Z854 65),Z5385,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u102 102),Z6116,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2956 121),(R Z7448 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4794⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4946,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1107,(R (R Z5597 u63 63) u127 127),Z1107,Z1107⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z6508,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z3422,(R (R Z7815 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z493,(R (R Z5046 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1338 u122 122),(R (R Z5721 u102 102) u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2402,(R (R Z6777 u52 52) u116 116),Z2402,Z2402⟩,Z3647⟩,⟨⟨(R Z704 u110 110),Z5296,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5850,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),(R (R Z7066 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4449⟩,⟨⟨Z897,(R (R Z5416 u63 63) u127 127),Z897,Z897⟩,⟨(R (R Z1816 u67 67) u103 103),Z6208,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z3046 121),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4871,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R Z5457 u102 102),Z943,Z943⟩,⟨Z1871,Z6296,Z1871,Z1871⟩,⟨(R u126 Z3203 126),(R (R Z7671 u52 52) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4984,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5628 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6628,Z2189,Z2189⟩,Z3498⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5210,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1389,(R (R Z5743 u102 102) u117 117),Z1389,Z1389⟩,⟨(R u108 Z2499 108),Z6864,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3783⟩,⟨⟨Z778,(R Z5323 u117 117),Z778,Z778⟩,⟨Z1658,Z5976,Z1658,Z1658⟩,⟨(R Z2851 u63 63),(R Z7228 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4739⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4892,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5483,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u46 Z1929 46),Z6368,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3323,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R Z5003 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6713,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3548⟩,⟨⟨(R u29 Z605 29),(R Z5243 u117 117),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R u84 Z1435 84),(R Z5803 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2570,Z6937,Z2570,Z2570⟩,Z3858⟩,⟨⟨(R u1 Z814 1),Z5360,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,Z6048,Z1715,Z1715⟩,⟨(R Z2925 u116 116),Z7302,(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4931,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5502 u63 63) u127 127),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2033,Z6452,Z2033,Z2033⟩,⟨Z3375,Z7773,Z3375,Z3375⟩⟩,⟨⟨(R Z465 u42 42),Z5033,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5695,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,Z6755,Z2336,Z2336⟩,Z3610⟩,⟨⟨(R u46 Z665 46),Z5277,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1546 126),(R (R Z5827 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2635 u52 52),(R (R Z7007 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨Z869,Z5391,Z869,Z869⟩,⟨Z1773,Z6136,Z1773,Z1773⟩,⟨(R u121 Z2960 121),Z7458,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4800⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4951 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R Z5602 u102 102),Z1119,Z1119⟩,⟨(R u57 Z2097 57),Z6532,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3428,(R (R Z7832 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z5050 u63 63) u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1355,(R Z5726 u102 102),Z1355,Z1355⟩,⟨(R (R Z2426 u15 15) u63 63),Z6818,(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,Z3656⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5301,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1634,(R Z5857 u117 117),Z1634,Z1634⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7080 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4465 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),Z5434,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,(R (R Z6228 u52 52) u116 116),Z1822,Z1822⟩,⟨(R u121 Z3059 121),(R (R Z7566 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5461 u102 102),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1888,(R Z6312 u28 28),Z1888,Z1888⟩,⟨(R u126 Z3302 126),(R Z7696 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4988,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1196,Z5633,Z1196,Z1196⟩,⟨(R Z2212 u44 44),(R (R Z6648 u52 52) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3505⟩,⟨⟨Z575,Z5216,Z575,Z575⟩,⟨Z1393,(R (R (R (R Z5749 u63 63) u102 102) u117 117) u127 127),Z1393,Z1393⟩,⟨(R u57 Z2509 57),(R (R Z6872 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨(R Z783 u15 15),Z5340,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u1 Z1672 1),(R Z5992 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z7252 u28 28),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4744⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4897 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5489,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u46 Z1942 46),Z6392,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3333,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),(R Z5009 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R Z5656 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6732,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3566⟩,⟨⟨(R u79 Z626 79),Z5249,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u29 Z1458 29),Z5808,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6972 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3862⟩,⟨⟨(R u1 Z825 1),(R Z5366 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1736 u42 42),(R Z6064 u28 28),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2930 u116 116),(R (R Z7375 u52 52) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨Z152,(R (R Z4936 u63 63) u127 127),Z152,Z152⟩,⟨Z1079,(R (R Z5508 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2043,Z6468,Z2043,Z2043⟩,⟨Z3384,Z7788,Z3384,Z3384⟩⟩,⟨⟨Z478,Z5037,Z478,Z478⟩,⟨Z1320,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1320,Z1320⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6761,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3616⟩,⟨⟨Z680,Z5282,Z680,Z680⟩,⟨(R u29 Z1555 29),(R (R Z5836 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2655,(R (R Z7036 u52 52) u116 116),Z2655,Z2655⟩,(R (R Z4309 u63 63) u127 127)⟩,⟨⟨Z882,Z5398,Z882,Z882⟩,⟨Z1789,Z6176,Z1789,Z1789⟩,⟨(R (R u121 Z2964 121) u122 122),Z7487,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4807⟩⟩,⟨⟨⟨Z269,Z4957,Z269,Z269⟩,⟨Z1125,(R Z5606 u102 102),Z1125,Z1125⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6552 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3443,(R (R Z7848 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z519 u15 15),Z5054,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1365 u28 28),(R Z5730 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u79 Z2434 79),(R Z6842 u28 28),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3670⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5306 u63 63) u127 127),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1641,(R Z5864 u117 117),Z1641,Z1641⟩,⟨(R u126 Z2809 126),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R (R Z4551 u63 63) u102 102) u127 127)⟩,⟨⟨Z907,(R Z5439 u117 117),Z907,Z907⟩,⟨(R (R Z1842 u44 44) u52 52),Z6244,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7625 u52 52) u116 116),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),Z5474,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z6332,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u126 Z3306 126),(R Z7733 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4993,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u20 20),(R (R Z5637 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2219 108),(R (R Z6668 u52 52) u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3524⟩,⟨⟨Z583,Z5220,Z583,Z583⟩,⟨Z1426,(R Z5792 u117 117),Z1426,Z1426⟩,⟨(R u57 Z2524 57),Z6892,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3823⟩,⟨⟨(R u79 Z788 79),Z5345,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u65 Z1695 65),Z6008,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7263 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4748⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4902 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R (R Z5493 u63 63) u127 127),Z1027,Z1027⟩,⟨(R u7 Z1987 7),Z6408,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3341,(R Z7760 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z440,Z5023,Z440,Z440⟩,⟨(R u121 Z1270 121),(R (R (R Z5662 u63 63) u102 102) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2293 108),Z6741,(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3574⟩,⟨⟨Z652,(R (R Z5257 u63 63) u127 127),Z652,Z652⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R Z5813 u63 63) u117 117) u127 127),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6982 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3868⟩,⟨⟨(R u65 Z847 65),(R Z5371 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1752 106),Z6100,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 Z2947 57),(R (R Z7442 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4788 u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4941 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5592,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2073,(R (R Z6488 u52 52) u116 116),Z2073,Z2073⟩,⟨Z3412,Z7798,Z3412,Z3412⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z5041 u63 63) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1328,(R Z5717 u102 102),Z1328,Z1328⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6769 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3633⟩,⟨⟨(R Z700 u110 110),Z5290,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u79 Z1585 79),(R (R Z5842 u63 63) u127 127),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2659,Z7048,Z2659,Z2659⟩,Z4347⟩,⟨⟨(R u84 Z891 84),Z5409,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1805,Z6192,Z1805,Z1805⟩,⟨(R u57 Z3022 57),(R Z7512 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4961,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1132 7),Z5619,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z6572,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3449⟩,⟨⟨(R u79 Z538 79),Z5195,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1375,(R (R Z5734 u102 102) u117 117),Z1375,Z1375⟩,⟨(R u46 Z2458 46),(R Z6847 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3750⟩,⟨⟨Z758,Z5314,Z758,Z758⟩,⟨Z1649,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1649,Z1649⟩,⟨Z2825,(R (R Z7161 u52 52) u116 116),Z2825,Z2825⟩,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z915,Z5447,Z915,Z915⟩,⟨(R u108 Z1846 108),Z6260,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u108 Z3103 108),(R Z7645 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩,(R Z4851 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4856 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R (R Z5453 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1859 108),Z6284,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z3197 126),Z7657,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4980 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R (R Z5624 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u106 Z2171 106),(R (R Z6596 u52 52) u116 116),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3489⟩,⟨⟨Z551,Z5203,Z551,Z551⟩,⟨Z1385,(R (R Z5739 u102 102) u117 117),Z1385,Z1385⟩,⟨(R u108 Z2487 108),(R (R Z6854 u52 52) u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3776⟩,⟨⟨Z775,Z5320,Z775,Z775⟩,⟨Z1655,Z5964,Z1655,Z1655⟩,⟨Z2832,(R Z7192 u28 28),Z2832,Z2832⟩,Z4735⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4889,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1010 84),(R (R Z5480 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,Z6356,Z1925,Z1925⟩,⟨Z3320,(R Z7742 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z395 1),Z4999,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1221 84),(R Z5643 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2241,(R (R Z6704 u52 52) u116 116),Z2241,Z2241⟩,Z3545⟩,⟨⟨(R u108 Z591 108),Z5239,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1432,Z5799,Z1432,Z1432⟩,⟨(R u121 Z2548 121),Z6912,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3833⟩,⟨⟨Z803,(R (R Z5351 u63 63) u127 127),Z803,Z803⟩,⟨(R u65 Z1704 65),Z6036,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2914,(R (R Z7285 u52 52) u116 116),Z2914,Z2914⟩,Z4772⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4926 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R Z5498 u63 63) u127 127),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u7 Z1996 7),Z6440,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3357,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z454,Z5030,Z454,Z454⟩,⟨Z1296,(R (R Z5686 u63 63) u127 127),Z1296,Z1296⟩,⟨(R u46 Z2302 46),Z6748,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3593⟩,⟨⟨(R u46 Z659 46),(R Z5263 u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u126 Z1542 126),(R Z5819 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2631,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2631,Z2631⟩,Z4071⟩,⟨⟨(R u65 Z856 65),Z5387,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z6120,Z1765,Z1765⟩,⟨(R u121 Z2957 121),(R Z7450 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4795 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4947,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5599 u102 102),Z1108,Z1108⟩,⟨(R (R Z2081 u72 72) u103 103),Z6512,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z3424,(R (R Z7817 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z497,(R Z5047 u117 117),Z497,Z497⟩,⟨(R Z1339 u122 122),(R Z5722 u102 102),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2403,(R Z6783 u28 28),Z2403,Z2403⟩,Z3649⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5297 u63 63) u127 127),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5851 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),(R Z7072 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4453 u117 117)⟩,⟨⟨Z899,(R (R Z5417 u63 63) u127 127),Z899,Z899⟩,⟨(R (R Z1817 u67 67) u103 103),Z6212,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z3047 121),Z7531,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4872 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z945 84),(R Z5458 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1873,Z6300,Z1873,Z1873⟩,⟨(R u126 Z3208 126),(R (R Z7680 u52 52) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4985,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5629,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,Z6632,Z2204,Z2204⟩,Z3500⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5211 u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1390,(R Z5745 u102 102),Z1390,Z1390⟩,⟨Z2500,Z6866,Z2500,Z2500⟩,Z3784⟩,⟨⟨(R Z779 u15 15),Z5324,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1659,Z5980,Z1659,Z1659⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7238 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4740 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4893 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5484 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,Z6372,Z1931,Z1931⟩,⟨Z3324,(R Z7747 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z421 65),(R Z5006 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R (R Z5651 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6715,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3550⟩,⟨⟨(R u29 Z609 29),Z5244,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u84 Z1437 84),Z5804,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6941,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R u1 Z817 1),(R (R Z5362 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z6052,Z1724,Z1724⟩,⟨(R Z2926 u116 116),(R (R Z7305 u52 52) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4779⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4932,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5503 u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2036,(R Z6456 u28 28),Z2036,Z2036⟩,⟨Z3376,(R (R Z7774 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z472,Z5034,Z472,Z472⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5696,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u110 110),Z6757,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3613⟩,⟨⟨(R u46 Z667 46),Z5279,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1547 u93 93),(R (R Z5831 u63 63) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2637 u52 52),Z7010,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4253⟩,⟨⟨Z871,(R Z5393 u117 117),Z871,Z871⟩,⟨Z1782,Z6160,Z1782,Z1782⟩,⟨(R u121 Z2961 121),(R (R Z7459 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4801⟩⟩,⟨⟨⟨Z247,Z4953,Z247,Z247⟩,⟨Z1121,(R Z5603 u102 102),Z1121,Z1121⟩,⟨(R u57 Z2099 57),(R Z6536 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3433,(R (R Z7835 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R Z515 u15 15),(R Z5051 u117 117),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1358,(R Z5727 u102 102),Z1358,Z1358⟩,⟨(R (R Z2427 u15 15) u63 63),Z6823,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,Z3658⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5302 u63 63) u127 127),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1635,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1635,Z1635⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7128 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u84 Z904 84),Z5435,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1825,Z6232,Z1825,Z1825⟩,⟨(R u121 Z3060 121),(R Z7594 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R Z5462 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1893,Z6316,Z1893,Z1893⟩,⟨(R u126 Z3303 126),(R (R Z7703 u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4989,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z5634 u117 117),Z1197,Z1197⟩,⟨(R Z2213 u44 44),Z6652,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3517⟩,⟨⟨Z577,Z5217,Z577,Z577⟩,⟨Z1421,(R Z5750 u102 102),Z1421,Z1421⟩,⟨(R u57 Z2512 57),(R (R Z6876 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨Z784,(R Z5341 u102 102),Z784,Z784⟩,⟨(R u65 Z1689 65),Z5996,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2878,(R Z7254 u28 28),Z2878,Z2878⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4898 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5490 u117 117),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R (R Z6396 u52 52) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3335,(R Z7753 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R Z5010 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5659 u102 102) u117 117),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6733,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3568⟩,⟨⟨(R u79 Z629 79),Z5252,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u29 Z1461 29),(R (R Z5810 u63 63) u127 127),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2596,Z6973,Z2596,Z2596⟩,Z3863⟩,⟨⟨(R u65 Z840 65),(R Z5367 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1740 106),Z6068,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 Z2939 57),(R (R Z7390 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4784⟩⟩,⟨⟨⟨Z159,Z4937,Z159,Z159⟩,⟨Z1082,(R Z5587 u102 102),Z1082,Z1082⟩,⟨Z2044,Z6472,Z2044,Z2044⟩,⟨Z3385,(R (R Z7789 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u106 Z479 106),(R Z5038 u117 117),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1322,Z5705,Z1322,Z1322⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z6762 u52 52) u116 116),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3619⟩,⟨⟨Z683,(R (R Z5284 u63 63) u127 127),Z683,Z683⟩,⟨Z1558,(R (R Z5837 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2656,Z7042,Z2656,Z2656⟩,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z883,(R (R Z5402 u63 63) u127 127),Z883,Z883⟩,⟨Z1790,Z6180,Z1790,Z1790⟩,⟨Z3018,(R (R Z7488 u52 52) u116 116),Z3018,Z3018⟩,Z4808⟩⟩,⟨⟨⟨Z270,Z4958,Z270,Z270⟩,⟨Z1126,(R (R (R Z5607 u63 63) u102 102) u127 127),Z1126,Z1126⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6560 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3445,(R (R Z7852 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z5055 u63 63) u127 127),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1370,(R (R (R Z5731 u63 63) u102 102) u127 127),Z1370,Z1370⟩,⟨(R u79 Z2440 79),(R Z6843 u28 28),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3691⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1642,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1642,Z1642⟩,⟨(R u126 Z2813 126),(R (R Z7143 u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4645 u63 63) u127 127)⟩,⟨⟨Z908,Z5440,Z908,Z908⟩,⟨(R (R Z1843 u44 44) u52 52),Z6248,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7632 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4845 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4885 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),Z5475,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z6340,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R Z3315 u127 127),(R Z7734 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4994,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),Z5638,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2220 108),Z6672,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3528⟩,⟨⟨Z586,(R (R Z5221 u63 63) u127 127),Z586,Z586⟩,⟨Z1427,Z5794,Z1427,Z1427⟩,⟨(R u121 Z2535 121),(R (R Z6899 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3827⟩,⟨⟨(R u79 Z790 79),Z5346,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u65 Z1698 65),Z6012,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7266,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4749⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4903 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1032 29),Z5494,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u7 Z1990 7),(R Z6412 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z441,Z5024,Z441,Z441⟩,⟨(R u121 Z1271 121),Z5673,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,Z6742,Z2295,Z2295⟩,Z3575⟩,⟨⟨Z653,(R Z5259 u102 102),Z653,Z653⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z5815 u63 63) u127 127),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z6990 u52 52) u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3875⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5372 u63 63) u102 102) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1753 106),Z6104,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7444 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4790⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4943,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5593,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6492,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z3413,(R (R Z7801 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u106 Z485 106),Z5042,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1331,(R Z5718 u102 102),Z1331,Z1331⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6772,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3642⟩,⟨⟨(R Z701 u110 110),(R (R Z5291 u63 63) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5843 u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2660 u116 116),(R (R Z7051 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),(R (R Z5411 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z6196 u28 28),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u57 Z3032 57),(R (R Z7520 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4826⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4962 u117 117),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1135 7),Z5620,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6576,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3469⟩,⟨⟨(R Z543 u67 67),Z5196,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1377,(R Z5735 u102 102),Z1377,Z1377⟩,⟨Z2463,Z6848,Z2463,Z2463⟩,Z3752⟩,⟨⟨Z769,Z5315,Z769,Z769⟩,⟨Z1651,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1651,Z1651⟩,⟨Z2826,(R (R Z7165 u52 52) u116 116),Z2826,Z2826⟩,(R Z4679 u117 117)⟩,⟨⟨Z917,Z5448,Z917,Z917⟩,⟨(R u108 Z1849 108),Z6264,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u108 Z3107 108),(R Z7647 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4852 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4857 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z941 u20 20),(R Z5455 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1862 108),(R (R Z6288 u52 52) u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 Z3199 126),Z7662,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z313 7),Z4982,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1145 7),Z5625,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6600,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3491⟩,⟨⟨Z557,Z5206,Z557,Z557⟩,⟨Z1387,(R Z5740 u102 102),Z1387,Z1387⟩,⟨(R u108 Z2497 108),(R (R Z6861 u52 52) u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3778⟩,⟨⟨Z776,Z5321,Z776,Z776⟩,⟨Z1656,Z5968,Z1656,Z1656⟩,⟨Z2837,Z7197,Z2837,Z2837⟩,Z4736⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4890 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),Z5481,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u46 Z1926 46),Z6360,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3321,(R Z7743 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),Z5000,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,(R (R Z5646 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6708,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3546⟩,⟨⟨Z593,Z5240,Z593,Z593⟩,⟨Z1433,(R (R Z5801 u63 63) u127 127),Z1433,Z1433⟩,⟨(R Z2556 u117 117),Z6923,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3835⟩,⟨⟨(R Z810 u72 72),(R Z5352 u102 102),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1706,Z6040,Z1706,Z1706⟩,⟨Z2920,(R (R Z7292 u52 52) u116 116),Z2920,Z2920⟩,Z4776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4928,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5499 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z6444 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3372,Z7769,Z3372,Z3372⟩⟩,⟨⟨Z461,Z5031,Z461,Z461⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5691,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),Z6753,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3594⟩,⟨⟨(R u46 Z661 46),(R Z5266 u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u126 Z1544 126),Z5821,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2632,(R Z7000 u28 28),Z2632,Z2632⟩,Z4099⟩,⟨⟨Z859,(R (R Z5389 u63 63) u127 127),Z859,Z859⟩,⟨Z1770,Z6124,Z1770,Z1770⟩,⟨(R u121 Z2958 121),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4796⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4949,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5600 u102 102),Z1114,Z1114⟩,⟨Z2083,Z6524,Z2083,Z2083⟩,⟨Z3425,Z7818,Z3425,Z3425⟩⟩,⟨⟨Z503,Z5048,Z503,Z503⟩,⟨(R Z1340 u122 122),(R Z5723 u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2412,Z6788,Z2412,Z2412⟩,Z3653⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5299 u117 117),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5852 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z7073,Z2665,Z2665⟩,(R Z4455 u117 117)⟩,⟨⟨(R u84 Z901 84),Z5431,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1818,Z6216,Z1818,Z1818⟩,⟨(R u121 Z3048 121),(R (R Z7537 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4875 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z947 84),(R Z5459 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1879,Z6304,Z1879,Z1879⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z7687 u52 52) u116 116),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4986,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R (R Z5631 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2207,Z6636,Z2207,Z2207⟩,Z3501⟩,⟨⟨Z573,Z5213,Z573,Z573⟩,⟨Z1391,(R (R (R Z5746 u63 63) u102 102) u127 127),Z1391,Z1391⟩,⟨(R Z2504 u110 110),(R (R Z6867 u52 52) u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3789⟩,⟨⟨(R Z780 u15 15),Z5325,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u1 Z1663 1),Z5984,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z7248 u28 28),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,Z4742⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4894 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5487 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u46 Z1935 46),Z6376,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3325,(R Z7749 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z422 65),(R Z5007 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R Z5652 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6716,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3563⟩,⟨⟨(R u29 Z618 29),(R (R Z5246 u63 63) u127 127),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u84 Z1438 84),(R (R Z5806 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6949 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3860⟩,⟨⟨(R u1 Z819 1),(R Z5364 u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1728,Z6056,Z1728,Z1728⟩,⟨(R Z2927 u116 116),(R (R Z7351 u52 52) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4934,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1076,Z1076⟩,⟨Z2041,Z6460,Z2041,Z2041⟩,⟨Z3378,Z7777,Z3378,Z3378⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z5035 u63 63) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1317,(R (R Z5697 u63 63) u127 127),Z1317,Z1317⟩,⟨(R Z2344 u110 110),Z6758,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3614⟩,⟨⟨(R u46 Z670 46),Z5280,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1553,(R Z5833 u117 117),Z1553,Z1553⟩,⟨Z2651,Z7015,Z2651,Z2651⟩,Z4255⟩,⟨⟨Z873,(R (R Z5396 u63 63) u127 127),Z873,Z873⟩,⟨Z1787,Z6168,Z1787,Z1787⟩,⟨(R u121 Z2962 121),(R (R Z7472 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4802 u102 102)⟩⟩,⟨⟨⟨Z267,Z4954,Z267,Z267⟩,⟨Z1123,(R (R Z5604 u102 102) u117 117),Z1123,Z1123⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6544 u28 28),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3437,(R (R Z7842 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z516 u15 15),(R Z5052 u117 117),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R Z1363 u28 28),(R (R Z5728 u102 102) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2428,Z6826,Z2428,Z2428⟩,Z3661⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5303 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1637,(R (R Z5861 u63 63) u127 127),Z1637,Z1637⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7132 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4529 u102 102)⟩,⟨⟨(R u84 Z905 84),Z5436,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,Z6236,Z1831,Z1831⟩,⟨(R Z3069 u127 127),(R (R (R Z7595 u28 28) u52 52) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R Z4837 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4882 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5463 u63 63) u102 102) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1895,Z6324,Z1895,Z1895⟩,⟨(R u126 Z3304 126),(R (R Z7725 u52 52) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4990 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,Z5635,Z1198,Z1198⟩,⟨(R Z2214 u44 44),Z6656,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3519⟩,⟨⟨Z580,(R Z5218 u117 117),Z580,Z580⟩,⟨(R u84 Z1422 84),(R (R (R Z5751 u63 63) u102 102) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2515 57),(R (R Z6881 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3809⟩,⟨⟨(R u79 Z785 79),Z5343,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u65 Z1692 65),Z6000,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2888,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2888,Z2888⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,Z5491,Z1024,Z1024⟩,⟨(R u7 Z1984 7),Z6400,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3337,(R Z7754 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5011 u63 63) u102 102) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5660 u102 102),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6737,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3570⟩,⟨⟨Z632,Z5253,Z632,Z632⟩,⟨(R u29 Z1464 29),(R Z5811 u117 117),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2605,Z6974,Z2605,Z2605⟩,Z3864⟩,⟨⟨(R u65 Z843 65),(R Z5368 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,Z6080,Z1741,Z1741⟩,⟨(R u57 Z2945 57),(R (R Z7397 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4786⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4939,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,Z5589,Z1088,Z1088⟩,⟨Z2047,Z6476,Z2047,Z2047⟩,⟨Z3386,(R (R Z7794 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u106 Z482 106),Z5039,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1325,(R (R Z5706 u63 63) u127 127),Z1325,Z1325⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6764,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3620⟩,⟨⟨Z684,Z5285,Z684,Z684⟩,⟨(R u29 Z1564 29),(R Z5839 u117 117),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2657,(R Z7043 u28 28),Z2657,Z2657⟩,Z4319⟩,⟨⟨Z884,Z5403,Z884,Z884⟩,⟨Z1791,Z6184,Z1791,Z1791⟩,⟨(R u57 Z3020 57),(R Z7502 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4809 u117 117)⟩⟩,⟨⟨⟨Z290,Z4959,Z290,Z290⟩,⟨Z1127,Z5617,Z1127,Z1127⟩,⟨(R u121 Z2121 121),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3446⟩,⟨⟨(R u79 Z526 79),(R (R Z5056 u63 63) u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1372,(R Z5732 u102 102),Z1372,Z1372⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z6845 u28 28),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3716⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5311 u63 63) u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1643,(R (R Z5867 u63 63) u127 127),Z1643,Z1643⟩,⟨(R u126 Z2816 126),Z7153,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4649⟩,⟨⟨Z909,(R (R Z5442 u63 63) u127 127),Z909,Z909⟩,⟨(R (R Z1844 u44 44) u52 52),Z6252,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7633 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4846⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4886,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1004 84),Z5476,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R Z6344 u52 52) u116 116),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨Z3317,(R Z7736 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z387,Z4995,Z387,Z387⟩,⟨Z1206,(R Z5639 u117 117),Z1206,Z1206⟩,⟨(R u108 Z2222 108),Z6680,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3530⟩,⟨⟨(R u108 Z587 108),Z5235,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u84 Z1428 84),(R (R Z5795 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2541 121),(R Z6907 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3828⟩,⟨⟨(R u79 Z794 79),Z5347,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u65 Z1700 65),Z6020,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2907,Z7267,Z2907,Z2907⟩,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4922,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1038 29),(R Z5495 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u7 Z1992 7),Z6416,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3352,(R Z7762 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z443,(R Z5025 u117 117),Z443,Z443⟩,⟨(R u121 Z1276 121),(R Z5676 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2296 46),Z6743,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3579⟩,⟨⟨Z654,(R Z5260 u102 102),Z654,Z654⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R Z5816 u63 63) u127 127),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R Z2611 u122 122),(R Z6993 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3881⟩,⟨⟨(R u65 Z851 65),Z5383,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,Z6108,Z1754,Z1754⟩,⟨(R u121 Z2954 121),(R Z7445 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4792⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4944,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1103,(R Z5594 u117 117),Z1103,Z1103⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z6496 u28 28),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3415,(R (R Z7806 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u106 Z486 106),(R Z5043 u117 117),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1336 u122 122),(R Z5719 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6773,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3644⟩,⟨⟨(R Z702 u110 110),Z5292,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1606,(R (R Z5846 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2661 u116 116),Z7059,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4437⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6200,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z3033 57),(R Z7522 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4827 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4963,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1137 7),(R Z5621 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6580,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3470⟩,⟨⟨Z546,(R Z5197 u102 102),Z546,Z546⟩,⟨Z1378,(R Z5736 u102 102),Z1378,Z1378⟩,⟨(R u46 Z2469 46),Z6849,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3754⟩,⟨⟨Z770,(R Z5316 u102 102),Z770,Z770⟩,⟨Z1652,(R (R Z5872 u63 63) u127 127),Z1652,Z1652⟩,⟨Z2828,(R (R Z7170 u52 52) u116 116),Z2828,Z2828⟩,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z932,Z5449,Z932,Z932⟩,⟨Z1851,Z6268,Z1851,Z1851⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R (R Z7650 u28 28) u52 52) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R Z4853 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29944 ok29944)
