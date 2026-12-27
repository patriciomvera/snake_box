import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s37120 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244351) (lf 909815090625675296) (lf 90117)) (node (lf 10805829787) (lf 136354072559627) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184567) (lf 7379562419573154644020) (lf 136902151184567) (lf 136902151184567)) (node (lf 56631493189671) (lf 7010501413119470108680) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 13490069641) (lf 3424627) (lf 8781559999676346351658) (lf 13490069641)) (node (lf 12148056197) (lf 810731504266543128) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744801) (lf 1116992771199778870) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906676909) (lf 6493929530858903093260) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 14631010315) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131685) (lf 94568470003756) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 1035947774485250120) (lf 14698537163) (lf 14698537163)) (node (lf 1859795) (lf 936849887495585812) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 1080963975187660854) (lf 1253401) (lf 1253401)) (node (lf 132503030833297) (lf 131951865348208) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470535) (lf 9150639029324633423974) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260681) (lf 1071939182068793366) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597573) (lf 3227975) (lf 1044931881579446308) (lf 1597573)) (node (lf 2214797329) (lf 1117019159478976523) (lf 2214797329) (lf 2214797329)) (node (lf 12685041819) (lf 119858847727668) (lf 12685041819) (lf 12685041819)) (node (lf 8781695141208057757862) (lf 7674611221371986198536) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1206988890464952330) (lf 3473791) (lf 8191291214212866113584) (lf 1206988890464952330)) (node (lf 11745419427) (lf 8855301930079440338968) (lf 11745419427) (lf 11745419427)) (node (lf 5033746499) (lf 8855491097756464660534) (lf 5033746499) (lf 5033746499)) (node (lf 110620845065368920025317422) (lf 1044923083875680268) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 864785690750451723) (lf 14161191059) (lf 14161191059)) (node (lf 6936768500368374268044) (lf 1026920781068402742) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756332376204) (lf 1053952272424058952) (lf 129756332376204) (lf 129756332376204)) (node (lf 16712130743) (lf 7453178242589612261398) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393367) (lf 1035933474257108999) (lf 12416393367) (lf 12416393367)) (node (lf 12282388643) (lf 864785692227010604) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244874) (lf 8781280757807751200776) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195157) (lf 7674593216869081333786) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 792724798446108710) (lf 4630585349)) (node (lf 2617548835) (lf 774704908015599640) (lf 2617548835) (lf 2617548835)) (node (lf 12953559213) (lf 9150611980239078457396) (lf 12953559213) (lf 12953559213)) (node (lf 16175145189) (lf 127555697967112) (lf 16175145189) (lf 16175145189))) (node (node (lf 647215) (lf 819738704125280280) (lf 1071965575314260038) (lf 647215)) (node (lf 12416508041) (lf 83571340132376) (lf 12416508041) (lf 12416508041)) (node (lf 56630687899719) (lf 1035933474257289280) (lf 56630687899719) (lf 56630687899719)) (node (lf 202317723713616) (lf 1071957875780075532) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 99516339626131) (lf 900818890580885556) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 119860190478408) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1117019159478976598) (lf 14966989007) (lf 14966989007)) (node (lf 2105581) (lf 8191093041535610290198) (lf 2105581) (lf 2105581))) (node (node (lf 120407194837147) (lf 109960491614280) (lf 120407194837147) (lf 120407194837147)) (node (lf 828761849185206420) (lf 1035922479141011500) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6376005665) (lf 6272568599774962565128) (lf 6376005665) (lf 6376005665)) (node (lf 3211553) (lf 8781587012478017601562) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3391851) (lf 1071947978161815590) (lf 188423)) (node (lf 55528894275619) (lf 981879286967664664) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575599) (lf 8633941017687197483062) (lf 12953575599) (lf 12953575599)) (node (lf 131407411962027) (lf 1044943974328483848) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7600842271574581133446) (lf 1116976279800709144) (lf 127557308121156) (lf 7600842271574581133446)) (node (lf 1044936279761125512) (lf 9150638986443679940632) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 40136939708425) (lf 8855473088855513284672) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419117745) (lf 7305649324896429572116) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 47830433718291) (lf 1080962875944468532) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446929) (lf 128657491460202) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174948553) (lf 1080992568060018794) (lf 16174948553) (lf 16174948553)) (node (lf 3219847) (lf 1044931880639922198) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638221) (lf 126453166162006) (lf 103914654638221) (lf 103914654638221)) (node (lf 135802102669479) (lf 1035922480751755308) (lf 135802102669479) (lf 135802102669479)) (node (lf 15772442819) (lf 7674539163777948139528) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 828755800662294560) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 1071944679626932256) (lf 548871)) (node (lf 10671579287) (lf 14630871166) (lf 10671579287) (lf 10671579287)) (node (lf 12953526453) (lf 8486367063997741006900) (lf 12953526453) (lf 12953526453)) (node (lf 13208400238163494748198) (lf 6494001586253917896712) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 106507) (lf 3424633) (lf 936849889374634032) (lf 106507)) (node (lf 125905692565637) (lf 8412535036313332006936) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197695649) (lf 1053962171786805302) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826572574827) (lf 6125012663782550487052) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14027071633) (lf 125354795688036) (lf 14027071633) (lf 14027071633)) (node (lf 1351106279510458404) (lf 98966516187188) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15772377291) (lf 119860190232648) (lf 15772377291) (lf 15772377291)) (node (lf 2023543) (lf 936830091722784788) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 100064618856502) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607889) (lf 7379508371979579588652) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104422856248672326) (lf 9150666053121420951658) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195149) (lf 1044949472826228758) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3424585) (lf 936849888569327652) (lf 1597575)) (node (lf 88521357631641) (lf 1080992560946429959) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819194011) (lf 1080962874132316212) (lf 12819194011) (lf 12819194011)) (node (lf 132506789404901) (lf 7010555456314998652936) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11611021453) (lf 10470088715) (lf 936853188446388286) (lf 11611021453)) (node (lf 15503581351) (lf 8412616101106624823320) (lf 15503581351) (lf 15503581351)) (node (lf 15235342531) (lf 1080963974583681078) (lf 15235342531) (lf 15235342531)) (node (lf 132507192090799) (lf 828755799320117260) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013756563) (lf 119858310512651) (lf 12013756563) (lf 12013756563)) (node (lf 8707709974640019669132) (lf 1116992773615976502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 125358956118102) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 6125039690877872898070) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715094446217) (lf 1053947873035026443) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482805) (lf 8633941012189639344172) (lf 1482805) (lf 1482805)) (node (lf 999919527894007962) (lf 6493920521460625080328) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 7453250302382673575962) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 891813892429758502) (lf 2483200005)) (node (lf 6644097059) (lf 900805697582202904) (lf 6644097059) (lf 6644097059)) (node (lf 12684992669) (lf 9150620987438333214772) (lf 12684992669) (lf 12684992669)) (node (lf 16712081641) (lf 7453340364479616499720) (lf 16712081641) (lf 16712081641))) (node (node (lf 1302673) (lf 900803493189845003) (lf 127557308973136) (lf 1302673)) (node (lf 11879620745) (lf 1080983767537811480) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 105561572687936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192107217) (lf 1044943974596919308) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99516339658901) (lf 98961818288139) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 1080973872201597000) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1117024657037197398) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 747680006079299606) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671579283) (lf 1026930675532202056) (lf 10671579283) (lf 10671579283)) (node (lf 34638307680295) (lf 94566456410156) (lf 34638307680295) (lf 34638307680295)) (node (lf 6913040483) (lf 7305586267904576503816) (lf 6913040483) (lf 6913040483)) (node (lf 3195173) (lf 738678304382681120) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1237127) (lf 3162479) (lf 1044943976341749798) (lf 1237127)) (node (lf 10773132750418740527108) (lf 8855211858086892765208) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 864796144030826654) (lf 900819986804178998) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1071986469458690218) (lf 8191291192222633558024) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288473613) (lf 98966516588596) (lf 1044946177512521798) (lf 3288473613)) (node (lf 10994466657705893576714) (lf 1116976278928293912) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027399367) (lf 9150639008433912496192) (lf 14027399367) (lf 14027399367)) (node (lf 9445818464107209818288) (lf 747678906567671828) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47832447049751) (lf 98964502642699) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124835161333678096) (lf 1035953269090599012) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080978823360086160) (lf 131956026097776) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3293443) (lf 891813891356016662) (lf 3293443) (lf 3293443))) (node (node (lf 846763051944411276) (lf 8456421387) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 135802505322647) (lf 1080958477025542188) (lf 135802505322647) (lf 135802505322647)) (node (lf 55531981545509) (lf 6125039683181291503624) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244337) (lf 7305703374689027883040) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 1044957170078826528) (lf 286739)) (node (lf 14966579351) (lf 1080989262411497483) (lf 14966579351) (lf 14966579351)) (node (lf 16711622837) (lf 900818887292551220) (lf 16711622837) (lf 16711622837)) (node (lf 135805324288199) (lf 7305658325498614562824) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155211) (lf 3539321) (lf 891809487940780080) (lf 1155211)) (node (lf 30239724199971) (lf 9150404799263056248856) (lf 30239724199971) (lf 30239724199971)) (node (lf 9445602264933595545760) (lf 8486529194683838267446) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69826572574767) (lf 7305604284502109274124) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1812111379) (lf 131951865421936) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292621) (lf 1053941279321047092) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314768067) (lf 9150611991234194735176) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121147447) (lf 7674737328758622568468) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261025489527668744) (lf 900825487919087680) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3557187619) (lf 810742499382820908) (lf 3557187619) (lf 3557187619)) (node (lf 1646745) (lf 5682227753418909384712) (lf 1646745) (lf 1646745)) (node (lf 3326221) (lf 828750302701420570) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3244363) (lf 936838887815807012) (lf 1335443)) (node (lf 106113677893777) (lf 1117021359777448042) (lf 106113677893777) (lf 106113677893777)) (node (lf 104466222497946) (lf 1035947773143072820) (lf 104466222497946) (lf 104466222497946)) (node (lf 136905372803303) (lf 1044931879700398088) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11611119757) (lf 125353386082315) (lf 114361557975108) (lf 11611119757)) (node (lf 8486322024707295297670) (lf 9150485864056349065240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55530236715075) (lf 8412616123096857378880) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407411994799) (lf 8191147079233580695564) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 29138736029715) (lf 1035922479140667403) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 119859653607488) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 136354072559702) (lf 5302214727) (lf 5302214727)) (node (lf 141303956300009) (lf 7305631311597431685142) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416458905) (lf 1116998268757737479) (lf 12416458905) (lf 12416458905)) (node (lf 169328347742228) (lf 8412616112101741101100) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967062734) (lf 7674512142180183867400) (lf 14967062734) (lf 14967062734)) (node (lf 3326231) (lf 7453277323980437848090) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3424613) (lf 127555698212902) (lf 10000343173)) (node (lf 15235063971) (lf 1035913686403563544) (lf 15235063971) (lf 15235063971)) (node (lf 69823350956087) (lf 1053941277307781172) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925227) (lf 8781505937789120135176) (lf 1925227) (lf 1925227))) (node (node (lf 1433739) (lf 119856968171531) (lf 130857454469230) (lf 1433739)) (node (lf 15637717129) (lf 8634103130781108699160) (lf 15637717129) (lf 15637717129)) (node (lf 127007083520195) (lf 1080983770222166080) (lf 127007083520195) (lf 127007083520195)) (node (lf 141303419363537) (lf 7305586274501646270484) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147957909) (lf 1026919677798285319) (lf 12147957909) (lf 12147957909)) (node (lf 12819226791) (lf 125354795368534) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 1053967671760863332) (lf 1712209) (lf 1712209)) (node (lf 1720444884026638398) (lf 1044926383081701398) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88521223397525) (lf 1080973871060746312) (lf 88521223397525) (lf 88521223397525)) (node (lf 11437512784544503578662) (lf 1080983768879988780) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181459523) (lf 1044917586049024008) (lf 7181459523) (lf 7181459523)) (node (lf 3260711) (lf 6494001599448057430048) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 1071984265803972646) (lf 9739988966106397196292)) (node (lf 12148056227) (lf 7379508360984463310872) (lf 12148056227) (lf 12148056227)) (node (lf 175926223028256) (lf 8633977046484216512566) (lf 175926223028256) (lf 175926223028256)) (node (lf 16175177963) (lf 1071984263790706696) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957257) (lf 100066027552779) (lf 1044957172628963398) (lf 5435957257)) (node (lf 11611234467) (lf 900814493943660588) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 119860189904968) (lf 15638077641) (lf 15638077641)) (node (lf 974899) (lf 765693305077186580) (lf 974899) (lf 974899))) (node (node (lf 100615582834835) (lf 900819990360948790) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953460911) (lf 125354795581540) (lf 12953460911) (lf 12953460911)) (node (lf 1522263958621798418) (lf 9150621013826612281444) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3449251) (lf 1071957876451164182) (lf 3449251) (lf 3449251))) (node (node (lf 2214846487) (lf 126458468032614) (lf 2214846487) (lf 2214846487)) (node (lf 9076626847213796245654) (lf 819754093999734836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 129757943210210) (lf 720650711733633032) (lf 129757943210210) (lf 129757943210210)) (node (lf 3424565) (lf 891813892027105312) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 8781397866791225835556) (lf 1106053)) (node (lf 35736342749209) (lf 1053968763756265483) (lf 35736342749209) (lf 35736342749209)) (node (lf 9150449853405433594008) (lf 8633977045384704884788) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 135805726941383) (lf 1044926382142177288) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 3359103) (lf 1071953475719954480) (lf 1155085)) (node (lf 10847144907794593103878) (lf 981890282084106264) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1597507) (lf 8634112154473037873206) (lf 1597507) (lf 1597507)) (node (lf 69826438324303) (lf 6125039685380314759180) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5570224147) (lf 10470088830) (lf 5570224147) (lf 5570224147)) (node (lf 97318390243469) (lf 864791194482769974) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906463885) (lf 9150620998433449492552) (lf 15906463885) (lf 15906463885)) (node (lf 7986798679) (lf 6125012669280108625942) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893333) (lf 119859653435456) (lf 10268893333) (lf 10268893333)) (node (lf 1482931) (lf 8633895976193365557292) (lf 1482931) (lf 1482931)) (node (lf 122610245066955) (lf 6493884492663606050824) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 1044925283838492698) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3211601) (lf 8191291207615796346916) (lf 1089541)) (node (lf 864779649745649808) (lf 131950456062064) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1548469) (lf 119858848055348) (lf 1548469) (lf 1548469)) (node (lf 16712016103) (lf 891813890416492552) (lf 16712016103) (lf 16712016103))) (node (node (lf 253963) (lf 9060728843) (lf 909835988728627270) (lf 253963)) (node (lf 15637733541) (lf 1035911484024733720) (lf 15637733541) (lf 15637733541)) (node (lf 47833655337027) (lf 9150485886046581620800) (lf 47833655337027) (lf 47833655337027)) (node (lf 1080995317645164718) (lf 909828289194442764) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1243022085866012676) (lf 1116987273641295883) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4228243499) (lf 1080969474155085888) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1117018059967332438) (lf 7449731143) (lf 7449731143)) (node (lf 17249018089) (lf 8781370837496880168982) (lf 17249018089) (lf 17249018089))) (node (node (lf 1270031589404983306) (lf 105561572507659) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 103916265447573) (lf 9150485875051465343020) (lf 103916265447573) (lf 103916265447573)) (node (lf 14966964382) (lf 5682272789415183171592) (lf 14966964382) (lf 14966964382)) (node (lf 3195163) (lf 999900282681540634) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 3408231) (lf 891803990382641190) (lf 11074183301)) (node (lf 12013887651) (lf 85772108546072) (lf 12013887651) (lf 12013887651)) (node (lf 69823216672799) (lf 7379562420672666271798) (lf 69823216672799) (lf 69823216672799)) (node (lf 1630363545428901930) (lf 127552476184584) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695879) (lf 1035911484024225803) (lf 1044943977952362558) (lf 1695879)) (node (lf 15637880969) (lf 8634112137980363456536) (lf 15637880969) (lf 15637880969)) (node (lf 1035941177416278150) (lf 8634103152771341254720) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507057660081) (lf 828750302298767380) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147925125) (lf 1053941277911760948) (lf 12147925125) (lf 12147925125)) (node (lf 62125695688749) (lf 136349911810134) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583965201) (lf 1053968771272491110) (lf 7583965201) (lf 7583965201)) (node (lf 141303889133760) (lf 8781415873493153955862) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 103914386186389) (lf 109960491941960) (lf 103914386186389) (lf 103914386186389)) (node (lf 101717107957927) (lf 8855464070661142249516) (lf 101717107957927) (lf 101717107957927)) (node (lf 15369789603) (lf 6272586614173472079880) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 7674593220167616217120) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9731907717) (lf 3482023) (lf 936849888971980842) (lf 9731907717)) (node (lf 125906229436579) (lf 8486313005409049673752) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421873) (lf 119858981945398) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175177957) (lf 7305577262904345001996) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940489) (lf 109961632866376) (lf 1071984269562069086) (lf 9731940489)) (node (lf 15772016811) (lf 1035922482765021228) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 1080973869248593992) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 1044931880505704468) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 711652314142883974) (lf 1026920777309929483) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879686289) (lf 1080992563899269226) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1053967665586847844) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 1044939577221431318) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 131956026171504) (lf 6375596059) (lf 6375596059)) (node (lf 12416639157) (lf 8633895980591412068404) (lf 12416639157) (lf 12416639157)) (node (lf 129757943210148) (lf 8191075019440519381000) (lf 129757943210148) (lf 129757943210148)) (node (lf 3408183) (lf 1071957877122252832) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 936836688792551456) (lf 155653)) (node (lf 10805829783) (lf 136354072715384) (lf 10805829783) (lf 10805829783)) (node (lf 12416639129) (lf 864790090273521716) (lf 12416639129) (lf 12416639129)) (node (lf 61029808136231) (lf 8191093033839028895752) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13490135177) (lf 3252619) (lf 1071984266072408106) (lf 13490135177)) (node (lf 15369412773) (lf 7379517368183718068248) (lf 15369412773) (lf 15369412773)) (node (lf 106115557171361) (lf 100064014549046) (lf 106115557171361) (lf 106115557171361)) (node (lf 1941677) (lf 828744804203675660) (lf 1941677) (lf 1941677))) (node (node (lf 11879456905) (lf 14631010443) (lf 11879456905) (lf 11879456905)) (node (lf 26941055131661) (lf 819754098697355316) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 1053962172994764872) (lf 15772278987) (lf 15772278987)) (node (lf 1859763) (lf 999900282278887444) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 1080963973643681803) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460881) (lf 136349911859320) (lf 12953460881) (lf 12953460881)) (node (lf 52232641470487) (lf 9150666050922397696102) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138823) (lf 3260743) (lf 8781442902787499622436) (lf 1138823)) (node (lf 4362346521) (lf 1117019160754192486) (lf 4362346521) (lf 4362346521)) (node (lf 12684976283) (lf 1026919677798563892) (lf 12684976283) (lf 12684976283)) (node (lf 9076843046387410583718) (lf 1044928581165465608) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9731940485) (lf 3506559) (lf 1071984266475061296) (lf 9731940485)) (node (lf 12282290339) (lf 9150449835259330035736) (lf 12282290339) (lf 12282290339)) (node (lf 5570650179) (lf 9150639002936354357302) (lf 5570650179) (lf 5570650179)) (node (lf 110621361578709332567638062) (lf 1044925282898968588) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403111059) (lf 900814488306286599) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 1035927980323160118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15839346828) (lf 9150666034429723279432) (lf 15839346828) (lf 15839346828)) (node (lf 16577781943) (lf 7674539171474529533974) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954912905) (lf 1035933476472012864) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388627) (lf 981890283426283564) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244826) (lf 5534689829625983565832) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227925) (lf 8191102050933888303130) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 7305703377987562766374) (lf 1409392645)) (node (lf 2885984291) (lf 810733705034629144) (lf 2885984291) (lf 2885984291)) (node (lf 12953559197) (lf 1026919679543509044) (lf 12953559197) (lf 12953559197)) (node (lf 16712016101) (lf 1071957875511640072) (lf 16712016101) (lf 16712016101))) (node (node (lf 81605370723245044590002182) (lf 864774700399067160) (lf 999910180299456586) (lf 81605370723245044590002182)) (node (lf 15637880999) (lf 1026940572009267224) (lf 15637880999) (lf 15637880999)) (node (lf 56630687883331) (lf 1053947873035206720) (lf 56630687883331) (lf 56630687883331)) (node (lf 202317723713584) (lf 7305766414088694906892) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10537312403) (lf 900818886352863243) (lf 10537312403) (lf 10537312403)) (node (lf 11879702699) (lf 1026930676673052744) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 126452293746774) (lf 16040730831) (lf 16040730831)) (node (lf 2105533) (lf 1044925283570057238) (lf 2105533) (lf 2105533))) (node (node (lf 10537361555) (lf 119860190306376) (lf 10537361555) (lf 10537361555)) (node (lf 846776247694688404) (lf 1053936877918928940) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 663585) (lf 6493929528659879837704) (lf 663585) (lf 663585)) (node (lf 3244321) (lf 8781650062872800903194) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3441003) (lf 7453376409769309945894) (lf 319495)) (node (lf 29140078338053) (lf 8412490000317058220056) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575583) (lf 8855301946572114755638) (lf 12953575583) (lf 12953575583)) (node (lf 131407411765419) (lf 8781541966586139164680) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 83571944439832) (lf 130857453862980) (lf 1187857)) (node (lf 1044936280432230536) (lf 1053925884144992280) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535120453641) (lf 9150620994035402981440) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445818464107210014928) (lf 8191093040436098662420) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 30238650343447) (lf 1116991672695062580) (lf 30238650343447) (lf 30238650343447)) (node (lf 11215908654132681342992) (lf 131956026343536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027399313) (lf 1117021365079048298) (lf 14027399313) (lf 14027399313)) (node (lf 3227907) (lf 8781442895090918227990) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 131950455947350) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015642841239) (lf 8855491092258906521644) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772442787) (lf 1044919785072312328) (lf 15772442787) (lf 15772442787)) (node (lf 3522861) (lf 1044928582776078368) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 8191246169420499304480) (lf 155659)) (node (lf 12819095707) (lf 1035953265466703883) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703129) (lf 8633941016587685855284) (lf 106115288703129) (lf 106115288703129)) (node (lf 128108608643271) (lf 828753600028393480) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 221195) (lf 3449251) (lf 999900284157935664) (lf 221195)) (node (lf 125906229436549) (lf 8486322012608304431128) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197630113) (lf 1080983769551077430) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826572574823) (lf 6272586616372495335436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14027202705) (lf 126454307283046) (lf 14027202705) (lf 14027202705)) (node (lf 1351106279510458380) (lf 119858848301108) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410416439491) (lf 8486529204579442917448) (lf 120410416439491) (lf 120410416439491)) (node (lf 8523817079) (lf 127553281490964) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261025489527685140) (lf 900825483422728199) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8855301943827497320592) (lf 981883686356418604) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12618104422856248672278) (lf 1117021358905032810) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244301) (lf 1044957169407737878) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3457353) (lf 999900283352629284) (lf 1204363)) (node (lf 106113677910173) (lf 1080992560946429963) (lf 106113677910173) (lf 106113677910173)) (node (lf 12013887643) (lf 1116991671688151092) (lf 12013887643) (lf 12013887643)) (node (lf 136904835916005) (lf 792708305771692040) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95118293049477) (lf 100064618266635) (lf 999903583229689918) (lf 95118293049477)) (node (lf 15503646887) (lf 8486403077401597247512) (lf 15503646887) (lf 15503646887)) (node (lf 14161633475) (lf 1116992771602710582) (lf 14161633475) (lf 14161633475)) (node (lf 132507192058063) (lf 1044928581433901068) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161240211) (lf 119858311290924) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 100066028142646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 126458467762262) (lf 5436465223) (lf 5436465223)) (node (lf 25233924214) (lf 6493974572352735019030) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268876937) (lf 1053947875249963072) (lf 10268876937) (lf 10268876937)) (node (lf 169328347856932) (lf 8855301941074556616748) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 828743704423596040) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 8191120065332397817882) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 909828290939273254) (lf 4630683653)) (node (lf 11208532131) (lf 85772108218392) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 1035926878798266420) (lf 1564735) (lf 1564735)) (node (lf 16175145161) (lf 7674701293364533772296) (lf 16175145161) (lf 16175145161))) (node (node (lf 1433745) (lf 900803497686532120) (lf 1071971072872398928) (lf 1433745)) (node (lf 15637815461) (lf 1117012564556840984) (lf 15637815461) (lf 15637815461)) (node (lf 98531217821735768226848774) (lf 1026940574693621824) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141303419363561) (lf 1044957168736649228) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10537345173) (lf 119858848129076) (lf 10537345173) (lf 10537345173)) (node (lf 11745452199) (lf 1117002669220626504) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 131949851967574) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563640414) (lf 7305658333195195957270) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14698143899) (lf 1035937874518523976) (lf 14698143899) (lf 14698143899)) (node (lf 30239992635415) (lf 1026940573351444524) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181475939) (lf 7453160220494521352200) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 8191093047033168429088) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3285391) (lf 8781541983078813581350) (lf 1368199)) (node (lf 10773348927599370608674) (lf 774702707247513624) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1581121) (lf 981894682143948854) (lf 1581121) (lf 1581121)) (node (lf 1071986469458493610) (lf 1044949471886704648) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435957261) (lf 98966515908619) (lf 8191291226307494019142) (lf 5435957261)) (node (lf 90068884478223274941366282) (lf 810742501396086828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 9150666030031676768320) (lf 114912455614601) (lf 114912455614601)) (node (lf 9445818464106941382832) (lf 7305658332095684329492) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84022336846697872777953286) (lf 864791193073483830) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702701) (lf 1053967667600113764) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 136354072608888) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 936849887629803542) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413179532) (lf 125358956118023) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7010591510958326464662) (lf 1116987274044571692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 195719848542276) (lf 6493974564656153624584) (lf 195719848542276) (lf 195719848542276)) (node (lf 3309873) (lf 1044931881311010848) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 1071984265401319456) (lf 548883)) (node (lf 14966841503) (lf 1117018060974129252) (lf 14966841503) (lf 14966841503)) (node (lf 12953526425) (lf 981894682009731124) (lf 12953526425) (lf 12953526425)) (node (lf 135805324288167) (lf 7453232278088559411208) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1269899) (lf 3187075) (lf 909823886718697520) (lf 1269899)) (node (lf 56628540137507) (lf 819738703521300504) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602264933595480224) (lf 8634103147273783115830) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826438324327) (lf 7453178237092054122508) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3422724115) (lf 131951865233419) (lf 3422724115) (lf 3422724115)) (node (lf 95119232770189) (lf 1080962877085319220) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478159274122) (lf 1026930674659786824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523800679) (lf 8191246162823429537812) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929301) (lf 105562176667712) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187603) (lf 7084369473998944649260) (lf 3557187603) (lf 3557187603)) (node (lf 2039961) (lf 5903588682303826657288) (lf 2039961) (lf 2039961)) (node (lf 3162383) (lf 720660607338283034) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3260747) (lf 1071946878650187812) (lf 1597587)) (node (lf 106113677861009) (lf 128651317035019) (lf 106113677861009) (lf 106113677861009)) (node (lf 103366039781530) (lf 1053962171652587572) (lf 103366039781530) (lf 103366039781530)) (node (lf 132506789404873) (lf 8781442887394336833544) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6346382602072256233604) (lf 126452897726475) (lf 122058139484228) (lf 6346382602072256233604)) (node (lf 11879637157) (lf 900803496814116888) (lf 11879637157) (lf 11879637157)) (node (lf 1459205866317692932) (lf 8486403099391829803072) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1080995317913796814) (lf 1044931879968833548) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 29138736029701) (lf 1053936877918584843) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228259887) (lf 1026926278626541632) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 14630764630) (lf 6375989323) (lf 6375989323)) (node (lf 141303956299961) (lf 7674566193072293806102) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12416393353) (lf 1116998269764829248) (lf 12416393353) (lf 12416393353)) (node (lf 101716973740197) (lf 8486403088396713525292) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610177917086) (lf 8191020976244990836744) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408153) (lf 855785094605422618) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3457381) (lf 1071957877524906022) (lf 11074084997)) (node (lf 11476983971) (lf 1053928084913078296) (lf 11476983971) (lf 11476983971)) (node (lf 69823350956079) (lf 9150666023434607001652) (lf 69823350956079) (lf 69823350956079)) (node (lf 61030076604459) (lf 909801896486141960) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 119856969113624) (lf 891817184522174526) (lf 1695883)) (node (lf 12416589961) (lf 8855464059666025971736) (lf 12416589961) (lf 12416589961)) (node (lf 927851487757353094) (lf 1117012567241195584) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 141303419363505) (lf 7674521155976508391444) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516339626117) (lf 1026919677798285323) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040452263) (lf 126454307012694) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434569) (lf 1080989269525135460) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249018097) (lf 6494019608349008805910) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223397517) (lf 1117002667811340360) (lf 88521223397517) (lf 88521223397517)) (node (lf 11437512784544503578646) (lf 1117012565899018284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 8781325793804024987656) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 828753601639006240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760533807327459983364) (lf 3408241) (lf 1044931881982099498) (lf 79791760533807327459983364)) (node (lf 15369281699) (lf 810731501582188568) (lf 15369281699) (lf 15369281699)) (node (lf 1441187619047604256) (lf 8855337975369133785142) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906726117) (lf 5534689831825006821388) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288604689) (lf 100066028249142) (lf 1071984267951456326) (lf 3288604689)) (node (lf 129204227498147) (lf 94568469676076) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027399305) (lf 1026930672914841672) (lf 14027399305) (lf 14027399305)) (node (lf 811091) (lf 1044928581970771988) (lf 811091) (lf 811091))) (node (node (lf 100615985504407) (lf 100064618528822) (lf 100615985504407) (lf 100615985504407)) (node (lf 16174686383) (lf 1053968767111741542) (lf 16174686383) (lf 16174686383)) (node (lf 1794259) (lf 1035953267077333092) (lf 1794259) (lf 1794259)) (node (lf 3482023) (lf 855766397136388118) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 126458467762187) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651826838) (lf 981884786404933684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1062977070778040484) (lf 7305631303900850290696) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473717) (lf 936849888300892192) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 7305676355290286866468) (lf 1138821)) (node (lf 2214846489) (lf 1080990363466727526) (lf 2214846489) (lf 2214846489)) (node (lf 12819341483) (lf 8855337974269622157364) (lf 12819341483) (lf 12819341483)) (node (lf 135805726941351) (lf 8781397851398063046664) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 7453376415266868084784) (lf 9887652990688889487364)) (node (lf 10847144912192639614982) (lf 8412580072309605793816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4765294659) (lf 8855473083357955145782) (lf 4765294659) (lf 4765294659)) (node (lf 69826438324271) (lf 828750301761896460) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 10470014987) (lf 10134659219) (lf 10134659219)) (node (lf 103915728511117) (lf 900819991501799478) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906513037) (lf 1035937873914544200) (lf 15906513037) (lf 15906513037)) (node (lf 7986798647) (lf 6272586621870053474326) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520954929289) (lf 119859652853771) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148170915) (lf 9150404810258172526636) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066907) (lf 828739306377019400) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 6272640667264605274138) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3293521) (lf 1071984265669754916) (lf 872488965)) (node (lf 864779649745617040) (lf 136347898544135) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1548461) (lf 8486529193584326639668) (lf 1548461) (lf 1548461)) (node (lf 15638257865) (lf 909828288926007304) (lf 15638257865) (lf 15638257865))) (node (node (lf 385031) (lf 85772108619800) (lf 936857586492899398) (lf 385031)) (node (lf 12416589991) (lf 1053925882802651160) (lf 12416589991) (lf 12416589991)) (node (lf 56629748359235) (lf 900825487046672448) (lf 56629748359235) (lf 56629748359235)) (node (lf 1076488969238724782) (lf 936849886958714892) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86321931657363) (lf 94567060717612) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468971) (lf 1116998271174115392) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 125352782102614) (lf 7449862223) (lf 7449862223)) (node (lf 17249018041) (lf 6272631657866327261206) (lf 17249018041) (lf 17249018041))) (node (node (lf 1270031589404983306) (lf 109956934729735) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 101716973625493) (lf 900814491930394668) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610177917086) (lf 5903633718300100444168) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244315) (lf 127555698114586) (lf 3244315) (lf 3244315)))) (node (node (node (lf 738671712145571973) (lf 3424615) (lf 909818389160558630) (lf 738671712145571973)) (node (lf 15235113123) (lf 6641602569237720039448) (lf 15235113123) (lf 15235113123)) (node (lf 11732417495893667069982) (lf 981890284097372214) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1630361895557480490) (lf 1071931485487398920) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433759) (lf 1080947482513244184) (lf 999907975236206660) (lf 1433759)) (node (lf 828759099600830600) (lf 8855473066865280729112) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035941177349128326) (lf 8855464081656258527296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 141303419314385) (lf 7305631310497920057364) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6641530511650192507012) (lf 1053941275965161483) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446959) (lf 10470015062) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226540187664) (lf 1080990369036763238) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3162371) (lf 792716002353086486) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 14630838358) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015777091751) (lf 1026915281496997932) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772475619) (lf 828747002958528520) (lf 15772475619) (lf 15772475619)) (node (lf 3260715) (lf 8191102054232423186464) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10268778629) (lf 3539313) (lf 999900283755282474) (lf 10268778629)) (node (lf 12148121765) (lf 8633886957998994522136) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421857) (lf 1026920777310191670) (lf 106115691421857) (lf 106115691421857)) (node (lf 1974509) (lf 5682272791614206427148) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 109961632350219) (lf 10805715085) (lf 10805715085)) (node (lf 15771984035) (lf 1053936881274535980) (lf 15771984035) (lf 15771984035)) (node (lf 1486230763019452426) (lf 1117002666804428872) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023651) (lf 855785094202769428) (lf 2023651) (lf 2023651))) (node (node (lf 819738705199775878) (lf 1026920779927552054) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16174686381) (lf 1117021360918298730) (lf 16174686381) (lf 16174686381)) (node (lf 14698569875) (lf 9150666049822886068324) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 891795194289618966) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 131956025982987) (lf 4228112407) (lf 4228112407)) (node (lf 101717107974297) (lf 8855256909476329340980) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892455) (lf 1044923083607244808) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 8191210140623480274976) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 999887084515262496) (lf 286725)) (node (lf 12819112095) (lf 14630838398) (lf 12819112095) (lf 12819112095)) (node (lf 16711622839) (lf 981890283963154484) (lf 16711622839) (lf 16711622839)) (node (lf 13208400242012121219142) (lf 1044925282630533128) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7379382255801213173892) (lf 3375481) (lf 101166881472560) (lf 7379382255801213173892)) (node (lf 15369281669) (lf 819738700836945944) (lf 15369281669) (lf 15369281669)) (node (lf 106115557105825) (lf 1026940574022533174) (lf 106115557105825) (lf 106115557105825)) (node (lf 1957999) (lf 7674521151578461880332) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 125354795655268) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 864790094971142196) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 1080983770759037000) (lf 14698504387) (lf 14698504387)) (node (lf 1728691) (lf 891794094777991188) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 1116992772206690358) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174817457) (lf 6715425585324827770924) (lf 16174817457) (lf 16174817457)) (node (lf 47834326425623) (lf 1080990362862747750) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 8191246163922941165590) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3293511) (lf 101166076166180) (lf 1204359)) (node (lf 4362346513) (lf 126452897923174) (lf 4362346513) (lf 4362346513)) (node (lf 12819259563) (lf 1035926877187522612) (lf 12819259563) (lf 12819259563)) (node (lf 9076870068535266164902) (lf 8781415865796572561416) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293082253) (lf 3539327) (lf 104465953226814) (lf 95118293082253)) (node (lf 15503515811) (lf 864774699795087384) (lf 15503515811) (lf 15503515811)) (node (lf 13624729795) (lf 1053942376819408950) (lf 13624729795) (lf 13624729795)) (node (lf 132507192090855) (lf 828753600296828940) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013723795) (lf 900814492534374444) (lf 12013723795) (lf 12013723795)) (node (lf 8707655931444491223180) (lf 1053942378832674870) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15839395980) (lf 1080973870188331080) (lf 15839395980) (lf 15839395980)) (node (lf 136356019617974) (lf 8781343815899115896854) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 101715631349909) (lf 1035933474257109003) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466531) (lf 8412580083304722071596) (lf 1466531) (lf 1466531)) (node (lf 122060489179290) (lf 5903624711100845686792) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277077) (lf 6494019610548032061466) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 855785095410728998) (lf 2483134469)) (node (lf 2886000675) (lf 819740904289386520) (lf 2886000675) (lf 2886000675)) (node (lf 12685058221) (lf 8634112153373526245428) (lf 12685058221) (lf 12685058221)) (node (lf 15638241481) (lf 855758700554993672) (lf 15638241481) (lf 15638241481))) (node (node (lf 1187979) (lf 900803493189844999) (lf 1071967774337515594) (lf 1187979)) (node (lf 15637733513) (lf 1035947771264024600) (lf 15637733513) (lf 15637733513)) (node (lf 56630687948871) (lf 1080969471202082880) (lf 56630687948871) (lf 56630687948871)) (node (lf 1657386792661942320) (lf 936825693676273676) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12147925139) (lf 900818890849321012) (lf 12147925139) (lf 12147925139)) (node (lf 11879702695) (lf 1035937875927810120) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 1080992560946430038) (lf 13893198023) (lf 13893198023)) (node (lf 1941693) (lf 8781388851895389683734) (lf 1941693) (lf 1941693))) (node (node (lf 120407060603027) (lf 119860189790219) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 1080958476085805100) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 193520355377184) (lf 828744803935240200) (lf 193520355377184) (lf 193520355377184)) (node (lf 3277089) (lf 6125057710773940551712) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3457387) (lf 7674737338654227218470) (lf 581639)) (node (lf 55528894341157) (lf 8486276976612030644248) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 9150449851752004452406) (lf 12819292335) (lf 12819292335)) (node (lf 129207851638955) (lf 1044946173351772168) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 94568469331975) (lf 7674755370644922777670) (lf 1140957193)) (node (lf 1044936280432214152) (lf 9150666008041444212760) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535120437257) (lf 1035933475868033088) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445818464107210014896) (lf 1044925283435839508) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 47830836387863) (lf 1116991671687872523) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124826914795126800) (lf 136354072854648) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948497) (lf 128657491214442) (lf 16174948497) (lf 16174948497)) (node (lf 3260675) (lf 855785094336987158) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413228692) (lf 136348502523990) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015642742935) (lf 1053936879261270060) (lf 105015642742935) (lf 105015642742935)) (node (lf 8634112179769926238370) (lf 8781343808202534502408) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178801) (lf 8781415878990712094752) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 1044943975939096608) (lf 286731)) (node (lf 14966579355) (lf 1053967664244621323) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184565) (lf 8855301945472603127860) (lf 136902151184565) (lf 136902151184565)) (node (lf 128108608643239) (lf 7010510420318724866056) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 352267) (lf 3473785) (lf 127555698294832) (lf 352267)) (node (lf 8412526040113556504708) (lf 8633895965198249279512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7121298999747529801888) (lf 1117012566570106934) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129856897071) (lf 828747003226963980) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 126454307012619) (lf 1204243) (lf 1204243)) (node (lf 1351104630041640972) (lf 1026919681556774964) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206509461699) (lf 8634103157169387765832) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147495) (lf 1071938082557165588) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261021641035644936) (lf 900825487650652224) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1466419) (lf 8412526040109193527340) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 1117024657439916144) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260685) (lf 6125039693076896153626) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3162443) (lf 127555698196516) (lf 1335435)) (node (lf 88521223381137) (lf 1117021359509012586) (lf 88521223381137) (lf 88521223381137)) (node (lf 104466222563498) (lf 98964502921268) (lf 104466222563498) (lf 104466222563498)) (node (lf 128108608659657) (lf 7453277314084833198088) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10537246853) (lf 105562176487435) (lf 127556101013566) (lf 10537246853)) (node (lf 100617059360931) (lf 8633977029991542095896) (lf 100617059360931) (lf 100617059360931)) (node (lf 15235375299) (lf 900825484362317888) (lf 15235375299) (lf 15235375299)) (node (lf 132507192058031) (lf 828759097855049740) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 1026915279751708679) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 900825489059938368) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 128657491050582) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 828750302432985110) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416393365) (lf 1080969472745799744) (lf 12416393365) (lf 12416393365)) (node (lf 169328347856916) (lf 900814489246040108) (lf 169328347856916) (lf 169328347856916)) (node (lf 8523604055) (lf 666607516205088776) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 828759098794573850) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3375461) (lf 936849888703545382) (lf 4630814725)) (node (lf 11476967587) (lf 119857237655576) (lf 11476967587) (lf 11476967587)) (node (lf 35738356211759) (lf 8855491096656953032756) (lf 35738356211759) (lf 35738356211759)) (node (lf 16712016073) (lf 8191210127429340741640) (lf 16712016073) (lf 16712016073))) (node (node (lf 1695889) (lf 83571944112152) (lf 127558248497246) (lf 1695889)) (node (lf 12416491657) (lf 119856969007128) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 1035947773948379200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192074449) (lf 828744804740546580) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516071190661) (lf 119858847449099) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226795) (lf 109961632792648) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 136347898544214) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563640382) (lf 7674593214670058078230) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14698111123) (lf 1053952273028038728) (lf 14698111123) (lf 14698111123)) (node (lf 34638307581975) (lf 1035947772606201900) (lf 34638307581975) (lf 34638307581975)) (node (lf 6778806339) (lf 7674521149379438624776) (lf 6778806339) (lf 6778806339)) (node (lf 3211559) (lf 1044925284241145888) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3309935) (lf 8781559997477323096102) (lf 1630343)) (node (lf 10773348927599370608644) (lf 6715425574329711493144) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 35738356162593) (lf 8412616117599299239990) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062978719843958954) (lf 1044957168468213768) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 2214731785) (lf 100066027552775) (lf 1044949476047454278) (lf 2214731785)) (node (lf 10994736874783047434250) (lf 819749700650844204) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15638012103) (lf 1080969472141819968) (lf 15638012103) (lf 15638012103)) (node (lf 9445818463007429755056) (lf 8191102047635353419796) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84023517438318590189256710) (lf 864791188308672523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 1080989265364385892) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151171) (lf 8634112179761805312100) (lf 5839151171) (lf 5839151171)) (node (lf 3326211) (lf 999900282413105174) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 125358956118027) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 7084369478396991160372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 195719848542244) (lf 828750301493461000) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375413) (lf 855785095008075808) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3178821) (lf 828753601907441700) (lf 548899)) (node (lf 8191210140627843104918) (lf 125352782102539) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711688377) (lf 8412616116499787612212) (lf 16711688377) (lf 16711688377)) (node (lf 131407143526599) (lf 7674593206973476683784) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 3219847) (lf 936845484885573680) (lf 1400971)) (node (lf 56628540203047) (lf 7379562404179991855128) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602264933327044768) (lf 9150611981338590085174) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61030076833871) (lf 8191048000041778364428) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5570207763) (lf 136349911933048) (lf 5570207763) (lf 5570207763)) (node (lf 130303739125925) (lf 1116991674104348724) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906513099) (lf 8634112164368642523208) (lf 15906513099) (lf 15906513099)) (node (lf 8523800663) (lf 1044943975133790228) (lf 8523800663) (lf 8523800663))) (node (node (lf 84122774184073) (lf 105558888153099) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691405331) (lf 7379517379178834346028) (lf 3691405331) (lf 3691405331)) (node (lf 16711753881) (lf 6124949611188743929864) (lf 16711753881) (lf 16711753881)) (node (lf 3211535) (lf 7305631313796454940698) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3293515) (lf 7674737337554715590692) (lf 1597603)) (node (lf 725166411895472272) (lf 1117024658043895920) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 104465551409306) (lf 1080983769416859700) (lf 104465551409306) (lf 104465551409306)) (node (lf 16175145191) (lf 855785093397463048) (lf 16175145191) (lf 16175145191))) (node (node (lf 385041) (lf 128651921014795) (lf 15570763844) (lf 385041)) (node (lf 12416508069) (lf 119856968679448) (lf 12416508069) (lf 12416508069)) (node (lf 11953940559313576148996) (lf 8633977051981774651456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080995317913796782) (lf 101164465553420) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10182836929063844724740) (lf 1080958476085460999) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7449485359) (lf 1035933477881299008) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1035953265466703958) (lf 7449731147) (lf 7449731147)) (node (lf 16712130793) (lf 8191075027137100775446) (lf 16712130793) (lf 16712130793))) (node (node (lf 6789122479188201341064) (lf 1116998268757737483) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99517816152213) (lf 8633977040986658373676) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967062686) (lf 1044916486537379848) (lf 14967062686) (lf 14967062686)) (node (lf 3490073) (lf 909828290133966874) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3539301) (lf 8191210143922015158310) (lf 10000375941)) (node (lf 12013854883) (lf 1080949682677350424) (lf 12013854883) (lf 12013854883)) (node (lf 69823350956063) (lf 1080962875072053300) (lf 69823350956063) (lf 69823350956063)) (node (lf 1630363545429098570) (lf 936823494653018120) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302663) (lf 1026904286984699928) (lf 936853181466968126) (lf 1302663)) (node (lf 15637881009) (lf 9150611964845915668504) (lf 15637881009) (lf 15637881009)) (node (lf 8486430125394151096454) (lf 119859653361728) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507191877809) (lf 8191029990041315360788) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537312389) (lf 1035926877187244043) (lf 10537312389) (lf 10537312389)) (node (lf 16040583343) (lf 128653330301014) (lf 16040583343) (lf 16040583343)) (node (lf 7583965263) (lf 1117018066544164964) (lf 7583965263) (lf 7583965263)) (node (lf 17249018049) (lf 765694404588814358) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638235) (lf 1117002666804314123) (lf 103914654638235) (lf 103914654638235)) (node (lf 11437512780695877238806) (lf 119858311184428) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772459235) (lf 5903651732698609958920) (lf 15772459235) (lf 15772459235)) (node (lf 3326247) (lf 747685503637438496) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 101166478819370) (lf 9740205138888510980100)) (node (lf 99517413499043) (lf 981883685014241304) (lf 99517413499043) (lf 99517413499043)) (node (lf 175926222913568) (lf 9150485880549023481910) (lf 175926222913568) (lf 175926222913568)) (node (lf 1941739) (lf 5903624713299868942348) (lf 1941739) (lf 1941739))) (node (node (lf 5436088337) (lf 105563586355264) (lf 8191291228506517274698) (lf 5436088337)) (node (lf 15772000427) (lf 119858311430188) (lf 15772000427) (lf 15772000427)) (node (lf 15638012041) (lf 1035937872303800392) (lf 15638012041) (lf 15638012041)) (node (lf 811059) (lf 792714902841458708) (lf 811059) (lf 811059))) (node (node (lf 100615985488019) (lf 119858982346806) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607919) (lf 1117019161895043174) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728707) (lf 8855491123045232099428) (lf 1728707) (lf 1728707)) (node (lf 3514795) (lf 7305766419586253045782) (lf 3514795) (lf 3514795))) (node (node (lf 6375612447) (lf 128657491288170) (lf 6375612447) (lf 6375612447)) (node (lf 9076653868811560468630) (lf 8412535051706494795828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 127558718603428) (lf 7453205256490795139080) (lf 127558718603428) (lf 127558718603428)) (node (lf 3522869) (lf 999900283084193824) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1044928583044513828) (lf 1204357)) (node (lf 4362346527) (lf 1080990361923141643) (lf 4362346527) (lf 4362346527)) (node (lf 12819341467) (lf 9150485879449511854132) (lf 12819341467) (lf 12819341467)) (node (lf 9076870068535266394310) (lf 828755799051681800) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1206973497100812292) (lf 3408255) (lf 7674737344151785357360) (lf 1206973497100812292)) (node (lf 10847144912193109417990) (lf 8486367048604578218008) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5033730115) (lf 9150620988537844842550) (lf 5033730115) (lf 5033730115)) (node (lf 69826438291535) (lf 720652910756888588) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 810742494416699403) (lf 10403094675) (lf 10403094675)) (node (lf 130304007577741) (lf 100066027814966) (lf 130304007577741) (lf 130304007577741)) (node (lf 15839396042) (lf 8855491107652069310536) (lf 15839396042) (lf 15839396042)) (node (lf 7986667575) (lf 828747003898052630) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780631) (lf 119859653468224) (lf 10805780631) (lf 10805780631)) (node (lf 12148170899) (lf 819749698637578284) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 630578719186059272) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 828753601236353050) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 828755801064947750) (lf 1409359877)) (node (lf 864779649611399312) (lf 136348502573176) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1548445) (lf 8634103146174271488052) (lf 1548445) (lf 1548445)) (node (lf 136905372803301) (lf 936849886690279432) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 385055) (lf 810731504870522904) (lf 999907981276201030) (lf 385055)) (node (lf 11879637129) (lf 1080947480969527320) (lf 11879637129) (lf 11879637129)) (node (lf 47834058006599) (lf 119859653034048) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974385) (lf 999900281742016524) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 819754097288069172) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 105563586281536) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1053968763756265558) (lf 14027448523) (lf 14027448523)) (node (lf 16712016057) (lf 6493992586751244533782) (lf 16712016057) (lf 16712016057))) (node (node (lf 87421711769747) (lf 109960223178824) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163571364) (lf 119858310856748) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 778321) (lf 6051207670890045292552) (lf 778321) (lf 778321)) (node (lf 3277083) (lf 8191246166121964421146) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3457383) (lf 936839987327434790) (lf 1105927)) (node (lf 8338730055520019054755) (lf 7379472332187444281368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11732696719070564040734) (lf 8412580088802280210486) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 131407546245347) (lf 7674737322161552801800) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1695903) (lf 1080947482781679640) (lf 127556636950596) (lf 1695903)) (node (lf 1044936280432230564) (lf 1035911485635477528) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1646665) (lf 9150611986836148224064) (lf 1646665) (lf 1646665)) (node (lf 141303419314353) (lf 8191075026037589147668) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 1053941278180196404) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 125358956576868) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448521) (lf 1117019166055792742) (lf 14027448521) (lf 14027448521)) (node (lf 3187075) (lf 7305703369191469744150) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 14630436875) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015777091735) (lf 8634112148975479734316) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007363) (lf 7305604282303086018568) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 1044926383752790048) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13490004101) (lf 3359091) (lf 127554757885994) (lf 13490004101)) (node (lf 11611185285) (lf 8855247886883911794712) (lf 11611185285) (lf 11611185285)) (node (lf 106115691389089) (lf 1035927976699150390) (lf 106115691389089) (lf 106115691389089)) (node (lf 16175177901) (lf 6051207673089068548108) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 10470088790) (lf 11879456909) (lf 11879456909)) (node (lf 8633859947400709554314) (lf 1080958479038808108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175328513094792527882) (lf 109959619199048) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023635) (lf 101165002424340) (lf 2023635) (lf 2023635))) (node (node (lf 819742003801809030) (lf 1035927978913873974) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 106114751766673) (lf 128653330464874) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728661) (lf 1080989263351119972) (lf 1728661) (lf 1728661)) (node (lf 3211529) (lf 936831191234412566) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 131956026204272) (lf 6375596055) (lf 6375596055)) (node (lf 12953526455) (lf 9150404814656219037748) (lf 12953526455) (lf 12953526455)) (node (lf 61029808365639) (lf 8781370829800298774536) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473719) (lf 1044939577892519968) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 127554086797344) (lf 548869)) (node (lf 14966595743) (lf 14630764555) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297241) (lf 8412580087702768582708) (lf 136901614297241) (lf 136901614297241)) (node (lf 13208400242012121219110) (lf 8781388844198808289288) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1138699) (lf 3408249) (lf 891813893100847152) (lf 1138699)) (node (lf 99517413499013) (lf 981884784525885464) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115288670369) (lf 1035947773277290550) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856929895) (lf 8781325796003048243212) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879587985) (lf 125354795368459) (lf 11879587985) (lf 11879587985)) (node (lf 26941055082509) (lf 900818891990171700) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246211) (lf 1117012567778066504) (lf 15772246211) (lf 15772246211)) (node (lf 135255098540210) (lf 909808493555908628) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619768329) (lf 1116992771199516683) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686353) (lf 7084360466799689891884) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1117019159881777254) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 1044943975268007958) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3342663) (lf 891813892295540772) (lf 1335431)) (node (lf 10625612834976808763408) (lf 126452293746699) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12819259547) (lf 1053941275965440052) (lf 12819259547) (lf 12819259547)) (node (lf 9076870067985174806694) (lf 828759097586614280) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10537279629) (lf 83571943604235) (lf 891817192172601406) (lf 10537279629)) (node (lf 12282355879) (lf 981894680130682904) (lf 12282355879) (lf 12282355879)) (node (lf 14161600707) (lf 9150666024534118629430) (lf 14161600707) (lf 14161600707)) (node (lf 132507192090831) (lf 747674508521160716) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161207443) (lf 900814488306286603) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486540) (lf 1080963976596946998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 1117002667207360584) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 6051252714582900473878) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 1053947874981527616) (lf 10805780629) (lf 10805780629)) (node (lf 1466515) (lf 8486367059599694495788) (lf 1466515) (lf 1466515)) (node (lf 120410617757850) (lf 6124985639985762959368) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162391) (lf 828755800259641370) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 101166210383910) (lf 4630618117)) (node (lf 3422871587) (lf 864776900563173400) (lf 3422871587) (lf 3422871587)) (node (lf 12685058205) (lf 8855473082258443518004) (lf 12685058205) (lf 12685058205)) (node (lf 136905372803273) (lf 7305766411889671651336) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187975) (lf 900803497418096664) (lf 999913478834339920) (lf 1187975)) (node (lf 12416589989) (lf 1053962169773539352) (lf 12416589989) (lf 12416589989)) (node (lf 98530627489893313900199942) (lf 1116998268757917760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 202317723467824) (lf 7674737324360576057356) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 86321931657349) (lf 98965106901044) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819243183) (lf 1053952274437324872) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1117021358502264918) (lf 14966972619) (lf 14966972619)) (node (lf 17181802684) (lf 828753600967917590) (lf 17181802684) (lf 17181802684))) (node (node (lf 14698127515) (lf 1026930675263766600) (lf 14698127515) (lf 14698127515)) (node (lf 1499191) (lf 1116987273641639980) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 675614715459846152) (lf 1859683) (lf 1859683)) (node (lf 3178789) (lf 828752502127362080) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122439) (lf 3539307) (lf 8191246172719034187814) (lf 1122439)) (node (lf 55528894275589) (lf 8633850929201975492632) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819292319) (lf 864791192469504054) (lf 12819292319) (lf 12819292319)) (node (lf 1071986469458690250) (lf 8781559980984648679432) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214731789) (lf 94568469331979) (lf 8191264204709729747014) (lf 2214731789)) (node (lf 1400875) (lf 1080947481909264408) (lf 1400875) (lf 1400875)) (node (lf 1477224663142154248) (lf 8855491103254022799424) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8892402629997261095088) (lf 828753600833699860) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 47832447000599) (lf 98965107228724) (lf 47832447000599) (lf 47832447000599)) (node (lf 91882494649641645491191824) (lf 14631010430) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178546321) (lf 1117024663613931632) (lf 132505178546321) (lf 132505178546321)) (node (lf 3285391) (lf 101165136642070) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413228684) (lf 9060728918) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 135802505322663) (lf 9150666019036560490540) (lf 135802505322663) (lf 135802505322663)) (node (lf 1876069) (lf 6051252706886319079432) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 792721499911225376) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 1044949473497317408) (lf 548875)) (node (lf 12819095703) (lf 1080989262411497479) (lf 12819095703) (lf 12819095703)) (node (lf 12416622745) (lf 864790092957876276) (lf 12416622745) (lf 12416622745)) (node (lf 131407277777095) (lf 747672309497905160) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 614411) (lf 3506553) (lf 1071957878195994672) (lf 614411)) (node (lf 1368103) (lf 8855256894083166552088) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 119858982273078) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826572574799) (lf 7010456379322219577356) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1543675923) (lf 128653330300939) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292645) (lf 1035926880811532340) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 8855464086054305038408) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147479) (lf 7453376399873705295892) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261025489527685128) (lf 900825483422728203) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3691421747) (lf 9150395803058917769260) (lf 3691421747) (lf 3691421747)) (node (lf 2040009) (lf 5534653800828964536328) (lf 2040009) (lf 2040009)) (node (lf 3293453) (lf 6272613645666841002010) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3195211) (lf 1071957877390688292) (lf 1597579)) (node (lf 106113677893785) (lf 1117021358502264843) (lf 106113677893785) (lf 106113677893785)) (node (lf 104466222563482) (lf 1026940573888315444) (lf 104466222563482) (lf 104466222563482)) (node (lf 15638257893) (lf 7674638242969750470664) (lf 15638257893) (lf 15638257893))) (node (node (lf 11610988677) (lf 109960223064075) (lf 108863999754308) (lf 11610988677)) (node (lf 127005875298467) (lf 8855337958876459368472) (lf 127005875298467) (lf 127005875298467)) (node (lf 1017928978064261315) (lf 981894682815037504) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407411994831) (lf 7305703363693911605260) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1220629) (lf 1026915279751708683) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 105563585953856) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 131956025983062) (lf 7449747535) (lf 7449747535)) (node (lf 3080313) (lf 720658408315027478) (lf 3080313) (lf 3080313))) (node (node (lf 10805780617) (lf 1080969471201902603) (lf 10805780617) (lf 10805780617)) (node (lf 1387137825643986964) (lf 981894681472860204) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8523603999) (lf 7305577260705321746440) (lf 8523603999) (lf 8523603999)) (node (lf 3293463) (lf 7305703371390492999706) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 999900283486847014) (lf 9463472261)) (node (lf 12013838499) (lf 1026906487148806168) (lf 12013838499) (lf 12013838499)) (node (lf 35738356211743) (lf 9150639001836842729524) (lf 35738356211743) (lf 35738356211743)) (node (lf 9150666052579048063176) (lf 1044939576281907208) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1302667) (lf 119856969080856) (lf 1071978769453793374) (lf 1302667)) (node (lf 15637880997) (lf 8486529178191163850776) (lf 15637880997) (lf 15637880997)) (node (lf 113812943986883) (lf 1053962172457893952) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192074417) (lf 675621312529612820) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268876933) (lf 119858848161844) (lf 10268876933) (lf 10268876933)) (node (lf 16040452267) (lf 14631010390) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 1035953273251348580) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563509310) (lf 8191102048734865047574) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 8043492070650799079562) (lf 1080973870792310856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437260579116744491030) (lf 1053962171115716652) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7181492323) (lf 8191029983444245594120) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 8781388857392947822624) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3342703) (lf 1044957170481479718) (lf 1122313)) (node (lf 11611185315) (lf 7084360455804573614104) (lf 11611185315) (lf 11611185315)) (node (lf 175926223028272) (lf 8486403093894271664182) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071985919098699946) (lf 8781650052977196253192) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473609) (lf 100066028216374) (lf 8781587036667273412678) (lf 3288473609)) (node (lf 11745468587) (lf 864785696924631084) (lf 11745468587) (lf 11745468587)) (node (lf 13490512009) (lf 1116998269160849472) (lf 13490512009) (lf 13490512009)) (node (lf 974947) (lf 8781397857995132813332) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 900819990092513334) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849709) (lf 1117018062383415396) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151123) (lf 8855473108646722584676) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 127555698081814) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 125358956437604) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651925142) (lf 7379517383576880857140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 128108474425509) (lf 7010483398720960593928) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391797) (lf 101165807730720) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 1044926384021225508) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 125353654730852) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 8486403092794760036404) (lf 16711622809) (lf 16711622809)) (node (lf 131407143526567) (lf 8191102041038283653128) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 3416479) (lf 127555160539184) (lf 1663115)) (node (lf 10846928735012479320070) (lf 864774697110732824) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9445602263833815416992) (lf 1026920779055136822) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61030076833839) (lf 8781343810401557757964) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812127763) (lf 136349911810059) (lf 1812127763) (lf 1812127763)) (node (lf 103915460059277) (lf 98966516514868) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027415693) (lf 8855473093253559795784) (lf 14027415693) (lf 14027415693)) (node (lf 8523800631) (lf 8781541973183208931348) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094462613) (lf 105562445103168) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282405043) (lf 981884785868062764) (lf 12282405043) (lf 12282405043)) (node (lf 16644636824) (lf 6272523563778688778248) (lf 16644636824) (lf 16644636824)) (node (lf 3244303) (lf 7453205266386399789082) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 1044943976207532068) (lf 7158066364012550996100)) (node (lf 864779649745649816) (lf 1117024657037197323) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1581245) (lf 1117012566435889204) (lf 1581245) (lf 1581245)) (node (lf 136904835915977) (lf 101164197117960) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647185) (lf 136348502523915) (lf 130854232637508) (lf 647185)) (node (lf 11208532105) (lf 1026904284635775000) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 8855337980866691924032) (lf 1630279) (lf 1630279)) (node (lf 1080995317913600174) (lf 891813890684928012) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1243006692703223812) (lf 1080958476085461003) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3154468903) (lf 1053947876390813760) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1080989262411497558) (lf 6375989319) (lf 6375989319)) (node (lf 16712130745) (lf 1044923084546768918) (lf 16712130745) (lf 16712130745))) (node (node (lf 1270031589404983306) (lf 105562176995392) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 103916265447589) (lf 8855337969871575646252) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610177917086) (lf 8781316786604770230280) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162395) (lf 936849887898239002) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3359079) (lf 1044939578295173158) (lf 11074117765)) (node (lf 15235080355) (lf 1116978479696379928) (lf 15235080355) (lf 15235080355)) (node (lf 69823216672815) (lf 1116991672091082804) (lf 69823216672815) (lf 69823216672815)) (node (lf 1630363545429098538) (lf 999873890375729160) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433735) (lf 1035911486239457304) (lf 7674737351848366751806) (lf 1433735)) (node (lf 15637815433) (lf 1026904286380720152) (lf 15637815433) (lf 15637815433)) (node (lf 1035937878814244998) (lf 8486529200181396406336) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057856721) (lf 6125039689778361270292) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12147990677) (lf 1053941275965161479) (lf 12147990677) (lf 12147990677)) (node (lf 1450033) (lf 131951865233494) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 125358956331108) (lf 7583965257) (lf 7583965257)) (node (lf 17248952513) (lf 1044928582104989718) (lf 17248952513) (lf 17248952513))) (node (node (lf 86322065875085) (lf 109960223506504) (lf 86322065875085) (lf 86322065875085)) (node (lf 11437512784544503480342) (lf 8634103141776224976940) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15369789635) (lf 6125012661583527231496) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 7305658338692754096160) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205143286557491204) (lf 3457393) (lf 909828291207708714) (lf 9740205143286557491204)) (node (lf 125905692565667) (lf 8412526029114077249560) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691421881) (lf 900819989488533558) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906726061) (lf 666609715228344332) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436219409) (lf 105563585773579) (lf 8781650092559614853200) (lf 5436219409)) (node (lf 11745452195) (lf 1026915283510263852) (lf 11745452195) (lf 11745452195)) (node (lf 1044949476249747592) (lf 1053952271081717832) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 679987) (lf 7305703368091958116372) (lf 679987) (lf 679987))) (node (node (lf 6715326495144419672198) (lf 119858981683211) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953460909) (lf 126454307209318) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 9150639028225121796196) (lf 1728659) (lf 1728659)) (node (lf 3547567) (lf 8191210135125922136086) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 128657491050507) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719541) (lf 8486322028001467220020) (lf 106115288719541) (lf 106115288719541)) (node (lf 129757741858980) (lf 7674566185375712411656) (lf 129757741858980) (lf 129757741858980)) (node (lf 3359031) (lf 127555698163744) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 7305703376888051138596) (lf 1335429)) (node (lf 35736342700049) (lf 1117019160485757030) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685041835) (lf 900818889976905780) (lf 12685041835) (lf 12685041835)) (node (lf 9076870068535266394278) (lf 7453250292487068925960) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 1044943977012838448) (lf 9887652990688889487364)) (node (lf 88859811120685952352403462) (lf 8633941001194523066392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5570601027) (lf 1035927978309894198) (lf 5570601027) (lf 5570601027)) (node (lf 69826438291503) (lf 7674566187574735667212) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 819749693805658123) (lf 12013707411) (lf 12013707411)) (node (lf 103915460010125) (lf 119858982518838) (lf 103915460010125) (lf 103915460010125)) (node (lf 13960298636) (lf 9150639012831959007304) (lf 13960298636) (lf 13960298636)) (node (lf 16712130791) (lf 7305604289999667413014) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893321) (lf 1026926274868150283) (lf 10268893321) (lf 10268893321)) (node (lf 1499315) (lf 7379562415175108132908) (lf 1499315) (lf 1499315)) (node (lf 120410684874907) (lf 1044912088490803208) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 747682205102555162) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3342675) (lf 828759099599880230) (lf 2483101701)) (node (lf 1335331) (lf 136347898544139) (lf 1335331) (lf 1335331)) (node (lf 12953559221) (lf 8855464075059188760628) (lf 12953559221) (lf 12953559221)) (node (lf 132506789388489) (lf 999900281473581064) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 647199) (lf 810731505138958360) (lf 127556637884486) (lf 647199)) (node (lf 15637815463) (lf 1116976278525362200) (lf 15637815463) (lf 15637815463)) (node (lf 56630151028807) (lf 1026926274868330560) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856716849) (lf 127555697999884) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268876947) (lf 864790088797028363) (lf 10268876947) (lf 10268876947)) (node (lf 7449468967) (lf 109961632464968) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 1080990361923141718) (lf 14027448519) (lf 14027448519)) (node (lf 1153058410315186360) (lf 7674584207470803320854) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10671595675) (lf 109956934729739) (lf 10671595675) (lf 10671595675)) (node (lf 846777897163571348) (lf 1026915279752052780) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 778273) (lf 6124994647185017716744) (lf 778273) (lf 778273)) (node (lf 3178785) (lf 8781541976481743814682) (lf 3178785) (lf 3178785)))) (node (node (node (lf 73735) (lf 3539303) (lf 127554489450534) (lf 73735)) (node (lf 1351717) (lf 774702704563159064) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 8486367065097252634678) (lf 12953575607) (lf 12953575607)) (node (lf 130307900137643) (lf 8191246156226359771144) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695919) (lf 1116976279532273688) (lf 127556905418820) (lf 1695919)) (node (lf 1044931881714614408) (lf 8855491081263790243864) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120453701) (lf 8634112159970596012096) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789224625) (lf 738671707312914452) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 30238247673875) (lf 1080962874132037643) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695672337) (lf 126458468204646) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948559) (lf 126458467958886) (lf 16174948559) (lf 16174948559)) (node (lf 3195139) (lf 7674638250666331865110) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638229) (lf 126452897726550) (lf 103914654638229) (lf 103914654638229)) (node (lf 135802505339063) (lf 8855473077860397006892) (lf 135802505339063) (lf 135802505339063)) (node (lf 15504007331) (lf 7453178234893030866952) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 8781397864592202580000) (lf 3440941) (lf 3440941)))) (node (node (node (lf 110511187435657) (lf 3391859) (lf 1044943976610185258) (lf 110511187435657)) (node (lf 15369347237) (lf 9150395792063801491480) (lf 15369347237) (lf 15369347237)) (node (lf 106115691323553) (lf 1053942375477067830) (lf 106115691323553) (lf 106115691323553)) (node (lf 1941733) (lf 6272568601973985820684) (lf 1941733) (lf 1941733))) (node (node (lf 14026940557) (lf 14631010439) (lf 14026940557) (lf 14026940557)) (node (lf 1417261) (lf 1116987276057837612) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 1026940575230492744) (lf 13893198019) (lf 13893198019)) (node (lf 2023603) (lf 891813891221798932) (lf 2023603) (lf 2023603))) (node (node (lf 819742003734659206) (lf 1053942375476805643) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132504104607917) (lf 1117024659453182064) (lf 132504104607917) (lf 132504104607917)) (node (lf 1720468) (lf 1117018060370149476) (lf 1720468) (lf 1720468)) (node (lf 3227913) (lf 127553415708694) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 136354072682616) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719513) (lf 819754096684089396) (lf 106115288719513) (lf 106115288719513)) (node (lf 61029808365607) (lf 6493992579054663139336) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522871) (lf 891800691847757856) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p37120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b426b44d980da1362269c06d09a544ae252912aa1fb01ac87e524d86aa4762925c67f0e8d479e8f380708fa3080c03481930fa106de0458111036d49262f08036a48f1d643a351c9807a03bc8e487a18efa22543d08136a48b0c343f987e190f21f82921c0ef23914906341923f88820c8a91ec445235b1a0c19147d7a35a1f5a91dc6830a3948e63668568a46f081c11a44db80da136a402c43b08611f3e4238804892b1f3c4418800891b12543a1848ca31f16b45de47d38ac214723dbc8930f6d0a7e8c7829e8ed3005c3b487d2a33b11b48ce5235821e060c0b5523384060382918c171025948be1a786ba8533018c14c4799834615fa061c7990185470e07391c2a45b042c29f80e0a457042c914c54101c1027e8df809ea44f0dc4070522586e603823d2c86b0f4920de271920e8f27030c41b8792a4471d843bd522190f6204c4088474a43f100c1f6521da276189a3cac0c3105e1e5290dc091012e148290ccd650b5a34b28d2d1a50185463619b918ca42f207c417c895105d485604a834301c1484e1c080e0a423041c11a51a78186469c0b64513812e144a907c6bf0ab548362368b2ca41700ec04f52098efe1f623cec79d0185481e3a4845ca40b030c3c988930ef601d2901c05f030e05b241bc893106e156a900c793018547fe8c78298a3fb055c2bf487f912e21fc37c51fb80b20eec0d6815aa3ef017c8fb51f98efe1fa28fbc03f00e1466e0c380ed0662466a8cbc05f232d47d62368368a337017c8d988470fa60a5c0088005233546ce02f87830f5e46ca8d2d1a50539200e43588028373005c06181b90ebd47ce1a486baa3e3037c2b451ef80d208440bc4819910620628f6c24d064d209e4038826a37f46fc06151eb8f2a030a8f4d1e508e9479e8e98226a36f1dfc3c542e9811a0ba218cc09101fa0c648db51e5911220323b4c8470ed1222644588888f371e6c0614845908a212c45151e383060eb28eec25f23b947868bc83aaa3bf1c542d6874ea3bb0eac3fa88131122441a8edc497234303ec8d051d98a8603828dec0f92379461606480cf2309475e034820f07ba05da8eac8830f9d474e3e1877f91061dfa8e4c0632391474603080c3234e05ba8e7c089060e027a8e6c3ab239745e439541a380a2068a8e4c03d00e11e2644a87888fcb1f941b251c7a21a21328dbc05701650bae0468063048a46dc17587cd112a1f5a8d2d1a50f9d471603191b6a38707bc8e0c0c3013a46fe3c988930f0d46f6048804f01651f2e57c8b0f04ca2da23b7cbe10ed71a245ef475d904e030c3b7879c800f1f2c3e9875d0ed61dec41280068f2f1e5c0614007800e01d2410c883104146ee3e98847104946e62a385baa36f091414c51b5821208ea8d9c071000605aa8d8c09b06c646be3c491ad912a1f9a8d5c097235314f407051a3a346030a3d5c8830f55469e3d591a591061e5a8d1c799225e05aa3f5c76b0fd5001e00384c8a34302440ee91848f4f224c3d3519f80c200fc0768187232f01c48c3c0c3230e1dea3dec86b0f7920768cb87ca8f73224c3e54767912a1ee23b0c893103906e644a8794801306e43dc87bd0ec21d9c3ca88330186002427d519d844e030c8c387be8fa3046c0bb47ad8f5a21ac3e8519b82d601c48ccc7a7232f224c3bd5195912a1e82894c0972251464e3b587d2a3232274430c89710c1463e3e980c30ed61e6a8c6c245052d462e32285f0a3130d8c3f2c0c30fca461e4498792a30b01540594877880a1cfa3b9c77310ed460e2a8851ca21f0a0c89c47ff8e16443a3bbc7770ffd095e12a82570e0d453e221914e91331c2c8be87798ef222628c0c0a70a4945fe3868728a2fb1c2c3a7517b8e5a0eb48bcc8870fdf225c3f7477191121dc4406846e908321043bcc779110a1cb28bbc35708dd45d61cb83bea2e71d4c324873ea2e31c2c396516f849e00da8b6c7170e9d45ae1118470a2d320243fbc89b0fed459e06f85b8a2cb191c371516381be11a28afc43922bd1fc63f884710ee220328b0c89911361fb28afc40f22b545761c783aca2b70e640a883bea1df1a2c26090ee9103059c1e947b591021be23bac7750f6945663b887fb07a5455e44d8840a2ab10bc21883a505f9454e8a887068713222c3f8437587120dd40705151806200cc2f2514f8462029c0f3514d8e3a059c2c5514b86c2087c23a434b86960bf28a4c67f0a39451e33a85090a3945163a586c12287226444d8870a2831c5c22883d0a27f10bc2198095049a0d3417e513d876a047c0ad513b812e15142528512a273102421f83bca26f046c0ad5135887610ca899c0c9019a16da898c0cd01ba08d20d1c0670202068c042512f90d61eb2305c60b0c221c1a896c43907320ef2128c0d301b200da127c24f04a21c1a895c06d0a8a134a894c5470a25449e0338109035e13cc04251258dc61bb41a491238a9e038211ec0c701aa08e211bc23d019208da890c5410ad116d614185f88b6316d406e85b0a23f15042db44eb8a7e13ac269511d851609e401b511b88921d1a88cc4430e8d445e39585ed222b221c427c897109d444e3418746a2231c1437e820904160fba887c72b0e9a2214886c89b1131442e387872ca21304ac0e751078e221cb2882c5750aee00da881c72d22031bc41d550ff86ba1b1a87ec25306960ac287dc35d0611) (ReplayFast.packedGroup 6 0x47fe8ff878aa69b19fc2f8534b812a0d3407053498cea19a29a3c75f0ef94d16038877d0f1221728d3c061234d482690482e8a68704040d78084a68317743918706a67f0df4220868301520c9a99ec49d0936426a3ebc32f06c61f5c174533b8cfe17da8d7c307013646bc1b253398412048c0bf53378a96136298bc545262d4cd61cb8447077d4cce32b933188960b9c216532f87122032996c45f073e10b2995c0b103d54ca62e485eca64f181c992c80710994c8e1bb8496944310441df49f384f60ef24d2c15108160efa4aac7550e8d24c6344874c921b112c8ef48d9921a27cc4aa8a21087a24c43a38755134a071c39d9303011615cc0a585a30b4e23642a385b90446081c7c85321869a11a298fc75324f14c763388746a637153c35c53198c8617c298bc4a509a94c564288862a6271d4c3a353118cf21bb2987c7f507554c3621e8746a617071c2d35305873210ca4aac95526094c2620583c4a60f02c40e381e8a5ff1c2c2ea85090b424bfc333530593e64c0e2b9857ea6031d5c1c286e4a5ff1a142d5874aa5fb0e3c22883d2a5f710fc1df4a27838e286628485a692ab24340ab895513e615cc097808f011a289c44387ef10c20eb437a81c70cb628642d352f985ea44d297bc6890cb14bd62ea86669433142450c52f38a121682978c1c70b45289e8b88a26a5df1d5c1c28496a5db1d5c3a352eb82aa15fa974c5d90bae00da973c6f10e594b962b985a0a5c7023c0468658a4270dbc90952e18e5a4b7e8f28470a5bb055c1e152db86ba0c2a96cc68325af10ec3a352d58fc60c32969c44b08e14b4617a8668a59f0bd42164a1d849a0bf2505c08f011a4b12498c745011e0224046890d0cf61a0c33a867f143a24c450c8a0b0b96196c43387e3061a0c2c12f826506ba25544d2815708120f12966c7292597222443152c986ee123a963c8890e594b162e5865a904b018c4128821232600363cb800d05314b0e047853510954b0604880fb01c14afe3a2851ca57b042411c52bb8992488c03a5229840e042491452b9866611b422d52b78bb6199a95ac04109c213249118072a5671a0c29152b18b364422957c707049e00dc2eb828ca55b07ec1e6816aa4d719cc93552ab8ef601d2954c2050475492610985b8a1eb02c40f350e78bc64922872d0e70a5a14dc87250e7a1ea14ac87346158c2a186438352a78ae6169a952c5e50e0d0c768d0831d09094a8e1a3838aa54312a42538706a53f46840ee831d090a08da94ec827098d4a6e0d8823a890b122c2428746a53314fc26a529789d213628ddd1bb05354a561cb83bca52713bc042529180d2083c070528f807613941f980728da719ec3698746a51b19d4336528b8baa17c293fc469087a49fa944c377237948ce03492328db31b8436c8746a50f039401d8070a50b1b7c2b45283822e06ea940c46924ff0e7c219527d88c6038293dc347042648aa93cc67b0e8d49de1099122a4eb1ae435b92738bb619b2938c49b098d1a9e35380e0a49b083c034924ca4df05e401984d2a3cf00ec8f3526d8a9e493a1f4c3e907c61c1a891c355224549ae2ea866ca37746ec26552698bb6188a933c6710cd949962a584d28f3f14fc26941358f3e1efc09a822724c70eac3f7880b08dd1d960b6912f0ec9498636b80fb0ad11b5e36d86d70e8d497e3bd9242a4bb161c0b7525b80620a3292cc14104e200da92bd1b10f2d1a8e40b86a2a4ab04dc3d28764a4a7093c1465251903a4632927c3550d7148d624d84c8a45b19dc1914325841e046c0bb4321864a1d14190520b8ac21bb2901c6750e8d48060188125077e0a328ffc77f00e11e8601e87a100e147d633b8326a3631e8c09b51a5821208d28cfd19900e1466e408847091370d5423448978fee1fb244ac331111703a4022830711150fce3be878901390fae1f586ff07e5224e8dd84c88013023c004488b811246c204fc089013d220e03191fe90fb018c8d2483781ee20da003c065000d21e60f8919e90df0ccc8fa486d83e248d2435c06d245921a60f8920290cb07c48cd485d8112482a175c33705d501d602f807480e3017c038407780be01da039c05f00e50a5e03182968377022c0dd44c980ca132204dc089013513f604784fc898f019426344cd80ca1332265c06509950a6e031829a853b018c14e416f80c205ba0b6c06102d905ae030816a89f7023c27d409d81120272050c08901410bb604682ec8f6b222c3da485b9116216a414c88b10511fee44587fa90a3222c42847dd912e1f723b1c8830ec51e8e44187a29097224c900475b91261d6a416c89310d1204e449882c9023204c40847f590261fd23f1c8130fc52126425884890af21e4432485390f22172415c8791055211e43c88528df3226c37c48079136215a2b8c8070ae120fe403886e907b201c41e481b900e206a40bc84710d91f1643587c48ebf22543af47c9912a205a3b6c8950f911be643e86f88ae320fc2b840178eda005a3b2c765002d1d8e3b180168ebf1d7c00b475b8eb6005a8f3c0ed00be479a8c6c063231906de0f781b6a2b710e48ad434b812a0d2a89ec059227913ae03684ea856301ac15842fd812a0bf226ac06d09a905de034817682fb01a40be417f80d205fa042c067010902ce04880b282f701a40bd417980d205e2884c0932211073e04981ce89af)) (q (ReplayFast.packedGroup 6 0x23063ab867b27a11b3e06a80c7030208ec76c4647a36202720eac06700d237140fb81f11bb637b40ea823c83730cfc1988e430d9e389a0b1c0d5018e019c32381b911821cf40b18593047639b4271937d89be38da736c5930e7a4fe4a18475da87638e20b1c8c102c619342c988c682c7230439a873d00d601a4a0a88c10c9a03540dc80c7030208ec460873d0c8e01b4035806900ce0174457940312de3fc47e98ded1e5a14ac1e680f102c6059c7f6889b1ff20cfc3ae937c918323047369407287e059c2c7896f080a505aa1fce6d287d501e73680d50372031c46081810476501c06c80d500d216e479a52bb802a001495d543f8b1e26f2a03c58f280539b606a864701b216e473641b9882a06e432385930b1e231ca189406a86b11041bf8496a86319343249431118d50ce0338e369b5b01b46d684e309ca3c126d6c06d00ce36bc26f8dac9db301a40338ed8837301a4a1a873d00d606e422f83ea837350d439e8647037250cc27184e500da42baa19c58f286550f61cc83be8373163ca1a943d12de06e44de543da86a1cf4323806d00ce155ca1e81b9130218c44be84c11c7106e60b381b8a87b19244f141b98e7a01a40338dc482bf058c0af81b8a877138c27290aea8731dec3b084c6a86b50dc2c79434a86f1c8420093aca86b50cc20a94069cdb01b40338e6d21e1501e3238067285e501c736c4e31cd950ce4b7943300d21054a178f6ca867059c4de54318aae236a931c38f24c54ad624d92b4a61f4c3c99451f9a3f20d92a17c0d901aa16e2a16c71328571a2c8a2464781b203542dc86469db33b3476c8dab00d2019ca0fc1831b893b660348ecd00ce37b2766ced9030e06247664ed99db206147965351a6a206eaa0ec1851ed5191e323818101aa031ca0f941b0c8e163ca0f942b0e761cf4033941d1cd250943a3542b8e7a060403394271cda5076a0e81872021507e2c78647030203640638069218e15a4a1287530e8e509ca0f8f6d2853061c7fa542781aa031c11d84430469509606c80c70cf615a2a11c0d5018e08ec11a844301b2508636b8568a83f019c71f541d80d23e2aa0cc06900ce373ca0c8df8a837105411d5419830636ca87cce3f1eda0614781506fa0de43de878860321f1191e06c80d701aa2304a0c85fb2836191c27885950d72236c2dc88e30d1643daa0dc8c10e7a036406a806b0b72413c460941901aa03642dc873d00da431c91c90bd0c06433aa0cc8c10e7a036406a80c70b26235c31886370ad216e486348c18b262302a03c06d2179230606c80d5280e505c46093ad0dfa230e2dc88cf25e222ea460c8c111c6036406b80d5118611a422885b92155505e03580690e4250561cf83f0a80f238c39b9406a81b50343a3541388a245b4a08c46f281f2044452540780d6019c20893c5080a22f446188c1071e114438b874f113a22943f788110756501c237540d8032009c33f868305194cae224932aa81710f40e381e4a8131fbc1d6540784be50161ab82dea807231c111898ca8030f347fe4ed3830e062476953ff88721d1a9fec43709254fee1cf83f4a7f301b403480671ed238e40c38ff0a7ef01ac034839707e14fd62e98622a47303640639238a57307cc95c4825866220929f9c3311105001e0038298a7e31c04382825ca7df0e7c9f6c43b085d4fae10493e9833e05e29f3c24127cb0cfc14c53e3809e03e404253e18a524f7e27d84b3103220c29eec54d09a919be2ed866ea7b71abc2ed861c906b0cd40748796902f13f435088171069388698680b29bc302340458e2108523782903c1ff0682481a41fc06103fa1e6a375c4ad0e0d064e0c981788dcf1b9c3a086ea82df07ec0b742eb8c06023c329824511060a6417587d506be20fc35053d984464b7e96f872ea7af05e41fa532d886e4cb29eac06902f200ac07053d3910e213c2f553d1886e1d1a9e7c6f5075d4f362e585eaa7970fec99a52e7a5ce211c2f686ef0dea1cac8bc83aea5cf1fcc44692e7075d4f26102934aa78f19548c8874aa78b10549d653c38a12148a9d3c5d3274d4f061ce814507854efe34385cf0ca94ef6224868301620c9a9ddc45108e149ce04b809524e54ee624793b786ae1b0a9dad0b71c86138486053b39c16411c2709048a76340f4825865320a54ebe38f93ad8eaa1cfa9d5c5cb0bda4c3e9878854a753455c2c553a78c5a17c29d2c097012616928f3c1ef23cd4e8e38f873ea74344343a6539f8cf21d1a9cec2830be54e6e2f69399908e1fca9c8c441012202541bf9390a72f024404981e8a72b172c2f648818e3a22029c9c09701264a9a9c8c67d064d4e3e388938ea2b3456444f538da71a0f4a9c7c3d30e5a4e363bb8890a71715a429053898122024c0f353878f6a227a991c44126454e1612c825b0e0d4e0e3a183a527031c1c12d8432a6ff018c120875aa6fb180c265537b811e14cc4255379867a07fc3cb537781d203cc6c953758ca20bf29b9c7130e994dc6083936f840a03829b6c10726d7081c07053698a9a1362881c88922054d9e0298084a6cb19ec37253638b96445a9b0d1150e554d7e361935d8ee622329add2df220d4d6633f864e87af17242e78c92879f0f3c37883d69ddf0cc419a8eeea6af0fcc03a5355840a4d4e1a38468a6a31ef43c6809ca69f07dc94151af808a46ba8d8d1b10f15) (q (ReplayFast.packedGroup 6 0x11c8e18de29b4701b403580670c4239c402e833f0c06235c45984cd104208843cb4823a84a01a4033873d1b5214646d18da50b0e208c0c0859685d7036406384dd107e15a418a862500da01ac034806700ba36ac71c8e0b1b8a38dc29b8e4103fa161c24d92390dbe06e49da8e270c0613344138dcd1b36145c36b8e3b285e0bac18b8e1c907f0c540368067107e36cc71c483f862a20fc73c4ec780da019c6f88df709be37ca73cc06d00ce39846dbce5909be39aa41fcdb7107d39ce26f8e149c5f38ac26f8e2e9b9b022419880e90f3936c63a085249b5b519ca1748b580d2019c6e388b189be373241fc0671b5a36c2243c2ff1c410c5626e806d00d6121c18a90491dd614648344315907e0c5424384dd01b2031c0368569116222d47398f1528c24032739c06d1b52146476d4da981b2031c2b486db01aa06c411d9119046922d624384dd00da516c77f8ff1034e508a458c83f09ba0c546d48041090e189403682171162516c9fc923921724302458c1f501da01b4034805d11623b4478a81871dee48e478b853b00e21dec9bd884b1e1e022473c48b18b5601b40348025003206b47858f87030e3c3439d857d0e8e0ee40ad88cf03b2168a41fcda909ca121c26e806d21763c448768519835a3c2a18acda909ca121c26e883f116214641228241116a035c0368019004e41fc81b831507760bf4339828c916b035c0368027059e1a0c33a82fd203522c603694251e2120fe6d484e509ba01b4a1294568a3336a4272848709ba01b428c942521d9146639e82cf05aa36a4272848709ba01b4a129035213a36a42728069090e01b426e94251f06010431285ab01de0cc433d93590bf618bc14c87cd23261e24458883f0a66439428c91cf1d8d22c645b88b10e5e221c33a8861141622d26dbc73d035a518a6d4c06d090e42bc78281ad09ba3c2c03690dc904b174c2f84489911a1cba243c8250302138c27084dd00d236a47398487030e3c2c7bf448781aa031c6db8487200640c4a32823b09120eeca064db781b2031c2b494251b6e3c2e39e85969b53060426e806d00d2515ca2d8f6728465172412c4e309c2189429b84dd01b2031c036806b00ce01746d481fd0b0e3c2ca2b945b208e15a491c86df276a421430180ef104a51b2785c4dd09c2138ca3d81ad1ce53c2616a90949ce73c247398f0aa8f7138427184dd0c4a36a4767c587119936a606c80c700d23d9c7be8ecf1efe15a40d6806900d63d243668f810c0636a446b547980d2019c0fa81fd1b7551de12082969def01ac0368eeb06620b5477b54758d161812a39c68b08a24dcaa38c0d5004a51be21e81cea8db03bc198884b234e1dec0018070a8d745744b95469a36e026aa33c02500321114224815a866f0cdc8e25345860e4d12a32c1a5004a00641dc81df02b51f9e3b687e6a85f031c00c942ea3971c448e5915c9fff071c1cf842e9ddf3fcc2718ff09d8b3ffc27190029b6f3bd48034db3a6fa38f26d4c0d9018e509a124c249048e1be26d3c7290df22212312c0d901aa019c3128ec5288a36ca411c06900ce368c0f880d9018e15a40358da700da36bc02e86df247236a46db8eef01e614e43018823099a003c00991a69047208c410912f0f2e002c0b64ec582c6189426e806d00ce3b147868e38a88701b40338e609d8b3b14a21546389ba165a762ce570c4a137406c80c700d6019c0c081ad1c7a382c2b48e4124723b147215461834a3bd276fc5d30be53b1630186351dbd225604591c2890f06b406a80c700d6400c82e8e77046a121c0ee909508d62254762545989f620bc3e654278c6a15a2783cf0711bd4a6e3ab93d08c4b1894a2c84dd02c63c360d685969e0f1ffc4714ef59cee509c9764ee9a84e4bb411d4edf91ae052c48546259dbe18942708f0a9dc31fbc1d846259dbe01b478a46218c4a1bec3104edfa8b2395c26e816301b2031c0368edf1e2215a491c8f171dc201b478886df1dee03bc7748ef18afe15cc4ff4ee9807e01ac0368eeb067e01a47688f1100ba1cbc44788490b8a061c0f891f70ef61df496187891e1e027473cc5171cf13b860368ee09dbf516472b84dd09c239cc7844e7781aa031c94d4e7381b2031c2b486df0db61af491c942500d63ba47868ef50a723bc478385170dae4f4473b843d011208f47398307059e3b7a778c06b1dd2180c19f853901b2031c2b486bd284a035c01384a1102e19443298ef125ae0bf273ac1b1284d39ce034805d01de0cc43f283650fce1e2442e8e7503e239caa2cc06d28b23bfc2708efca8b3395ca2c81a709ba01b4a2b942328b55166034945927f21384a2fcf6728bb061c7f7545980da5164a2dd0b509c242faa2cc06700da137472b945724724ed406c80d5217216e485950b980da01ac034805d09c201048248f691fe20cfc07681f100e21dec3be92c30f1242e428b809d1d6d515e85d944d89c242c2412c825001e1332a17c1e30165436e36b86d905c53b861678ee09caf395ca2684e500da50bc86d545580da01a47989453830a3b6aa28c70b0e95513e2848666a89b395ca25c06700da50bc72f54498b3a16daa23c68301621492a22c57f0ae616caa21c4dd2883058c2cb543f84824fcaa18c12f0afd395e26f84e301b2035403385b91cad501e25084faa3631fbc1d54e6d8b9217aa6edc3cd2345) (ReplayFast.packedGroup 6 0x4d6175800d00ce02f471781b903b208f409a833103623b1c07981b11d8e060420981f1021e017445681e183c2089a11ec00d05d60f2c295823c8797019c00680bd05d638bc0dc81b11d8e076446781b11d8e11b409a833101e607c40c0806700ba3954725804b063e019c6f0431f821e495a11ec06701b2035429b85b91cd107863e187bf0f56212c0eac4bd02d902f600681b905d6076405e82d51cf104d603580671ce6383a05ec06705aa02f436a8e7100d601b43108067021e01ac02e82c71c32396470286030936012c12088b30ed24f9a05ec4dd01b2031c2b4400d837206c40c082eb03b2137427081d5001a02f4803813505aa3f9a09ac06b1faa0364063805d01de490c198877b0ad248e428b86d72012400424392c303ee3e4a05ec00d03b200f40dc81b1030201ac05e8fdd1d320b3c0728fc505aa4d147e840bd801a0bac27081d9007a06e40d88181021e01748038e9d01ca02f41678fc8801b03b40ea82eb09c2076401e818109ba036406b80c700ba009c0f0800d284a15a435e823d0a2e04d436f86d50dc2437c87187470a621284301833f102e0c6c328865305fa41f209ac4dd0a2e07c40ec810f05d6017484b90932472023c29884a121320cfc8d191eb10960f341e5875f048204d211ec0ed007a467c26e80d9018e15a402e800d021e03541b48869097212f414885b91d961b7c75841e183aa0bac27081d9030206e426e81f101da00f40f080d9018e15a4035805d20be3a9c91c86df011220ac83090410f0e14e419a884a83c307c4076803d021e01ac02e851720be416c91c82d5011e14c48309041066a495a0eac2eb03b206e40d8818103aa078427184e100d641720f0c4e109c601740068f0909c61384870400d83e203b4087924306621dec3bf87a70f7221a426084bd001902f604480bc83ab13840368ec4817b090405e91f709724d1a05ec241011203948fb877b0f4e1ee49bf816d097602f414c41b983b204bc0dc8ed90302019c17584dd00d207846e284e303aa50720f0c1d90372061403381d9025e06e476c818105d61374a198e4109be508c71e41d581b2035406394251dd215a20dcc2eb00ce0c7c6d9831f03721ec441382eb00ce38dc24d8e4100d237140358e0b09ba036406a806d24724ed429c86030f4213320dcc2eb00ce01b418f8e4109ba08f491c93b50a72036406385690dbe389c0358e0b037201a46e281d9021e4ab471a8e37009601740f08d9b011203a436b847b03aa470211ec067063e0bac0ec80691b8a043c09784dd036a37b40f8816d0b0e51020f0c0d924c2078423d823c8f43161c2dc8e3e8523010c044810f03e220ac073878b0f0e1eac3b1884b052205aa18fc06d28b60c7c07782eb09c2421426e80d9018e4a1403682eb09c6515a18fc1d9007a01c4036831f28b5120624093d08d43433c861865320f50da60fe858702d90c7e17584e100d6411c27190b10f061fac3bd882d0f72137406c80d7018e01b403380270ad248e435e86df276a421429c8603066a0d948e286a105fe4dd483a42eb83b2137406c80d5018e01b4035806905d600f418f87a120923da40c2943b28b642ec2b492390d7a1b7c8609087066a03bc921877d0f061e243f5836908d608e436b809d03c23ada6d4d1e50e5d1e8618f82eb00da13746d488410f4136a618f84dd0e7a06c42cb4da586ba11d2420c0d9018e06c4a128ef50ad11e8686e84e521d90c7e036831f1fe21e847f4806d05aa40323d0c1d9063e0bac03680691e62043c097945500d647247eb431f919e0c7c17581d900d201b47c1810f031203b43d046258e1e21042c44487818e00640ed8624863f01b4034831f03e207bc0f98f1f1eea107418f81f100d201b426e80d9018e15a436b8f86863f0bac0ec84dd01b2031c2b4831f090e369403686d70db2062401e8ec9213e20ac8db92429b4b036406384dd0ad2509428b806d0e8e1b5c36c86d121e60cfc0c480ed00da0174874909f2586497a243c0d9018e13742b4806d00d61b5c834431f89ba0364063856905d6076418f8da50dbe1af40c480ed007a01b4038877b0efa1e0c3db87890fd620ac757886f1d8610742434da5863e0bac0ec818901da00f40368ec923fe20aa243c1b71d210c7e3a180d9018e13742b4942505d607640c480ed007a006428b80710ef61e0c3f58487063e38826d1c10f026d121e3a180c70032121c1bd8e20890f1af4076803d00da01ac033805d05be1b346d1848720c641ac19a92c2890f1d0c07680c700320cc424383649b4701b484d808f00da01ac03490431eba424480f810f267a4dfa467c5c11cad091604682450ebd20fe021882b81ce0272411c67b0be5191e3d187ba8c4b10ec05945198086039c32342eb80ce01b471c84dd01b2031c17585510ad2510c39e84e71056223436b872f087a24521dcc5f1062b1c042bf42eb80ce01b472e81d91c720bac0d88df30b82512a175c06700da137406a80c70b2e058c1758e5d0b82506c6f942eb80da019c0348dc9025e03640638569284a3bd46f981832606233a0ecc4dd00da019c3128315107e0bac0ec8daf0a32510a0ecc4dd00ce208c72c84dd104614dc06c80c7284a15a4035806900ce01740128019093636d46e881ad0b0e51840fe8dfb1c32368c36a86d11c620cc43a383b91b5a056c6cf81d90112)))) (q (q (ReplayFast.packedGroup 6 0x44347274e658c5e17ca72ec5630a49395e97b86891cab215c729c8a10e99394614485f69c9f1a2c9b94e498402038225dc37f097538ee32085f29c732de45bd8b7d16e62d542d68e2f8d1602fa4a0c00d128138b6965917e9c5709fc2fc4e298e16445a713c27f0655387e1a786e69c3b003447c4e13a5964bda706c5570d8d382631d86209c0319042fc4dff8446290a6fac34f0dc937c627884e90c4137be1bc832a9bd70bbc0e580e09bcf0d3c35b4de38e161c445ff4de18cea4bfa6edc28124b1375608d92009ba71c4ca3a4dd1893a4f8241ac089106937360319378906f14bc41b46b581221ad26e5c6770521011602291ce848b018c1224dc381d602726e0c34726e136f610385b89b7310f49834db78cf6482a6dac0eb251d12e629484b888f7083423d40bd841a02f26d9c7572869064e10181929b5f048c9f549a5887e26926d6c45122d9368610392bc90db0184436485d81ca2172456c3991159367e33992f49b3b05249e54907841a4ac2467c089011a243c47388cf120d366e02b828c9b330b4c16c86e69b2f180c0034d95838e16926c8c1c70b461c1421949698c9613da4b2c54f069e03824a4c2650619250e0e384cc919f282c13292d510cd22d61cf83ec916722cc4a1867b12be155c33f867512a6256c505886110e61b0434489689167163c4b2867f0cea254c4ad894914161c3c96648ad887210b2437c7030c4521a62ea86730be52106363935d0e5d20b6077800690571c141f84817842e17123e1d19900e51efe1cc8439085d001e95d80068f5f153c10985b68f430dac14647838ef2346c3438d208ef31a2c3448d148edb10cc187913e8d6b019c07c91228d67067c27993e28ca7090419e8296899b15cc2d144bd8bbe00da05fc70b017d12ee3ab86e88973127427d44878c1e4f721a5c253069511ee2a39448879719d42f085070ccd0c7e10784688497092c15842eb8d66037c35a429185ea0c8a11ec68b0e9a227c3fd885b07a21bd430341e18b924ca4345932683ab1db43e641b98e1a17249e9872a826b180c9f2400d8372003417581d509ba138403480d9018e04d42b486d71efd075600682eb0372075409a41d983e622620eac06700d2137406c80c70ad21b5c6e841b9801a06e417581d909ba01ac03480671cea0754270804b116a36fc6dd8dd105aa48e46e18dd301e60cc429c81e1090e145c6dc8dcb022207bc00441e180ce01a40358dbf05aa370c1988dbb01e607843a2805d1b1e148c8e1823d1b7251e4a38859d1b9d07560dc806900ce003417581d91b8e39d4034812f007a138c1488f89059e3cfc7998ed301da47dc3bd877d0f1207543dc806900d63d341208331053212ec8e78e85090e3c8c045811126fd0a4626e80d9018e15a435e8069108201ac7978f491efe03b40c482d524723d6c7c083312486180c3bd87830f721fac8e2886f1eaa106c7b9423d80ce01a40358dbf00ba0b546e1833123d61e248e782cf1b7907860348067011a022c6e084231b71075616a8f5e826b01a445a84e109c63df2006c00d03b207540c2813483ab076417581b9001a07840c1946309ba019c39e8db70aa207520f0c00d026b0bac26e81350b2d07560338e6b108237ea09acecf02c502fe3bc874a817b16740e7400d801a06e40d8818103b2043c175806b00ce017405e8135047a0f2c05f81f10a2e07847078e2b1b3a0cc4079883f0f1207520f0c4dd0a2e07c4087806700ba126c02581e1018202dc29c81d50f1220ac6cf92391b41078628b81f100d6019c02e81e11b2a366419880f3063d07860f8806b00ce01740738291063e386470483350f4102fe05f84dd00ce37c402580671bf6078491c85171bfa14e420e847a83c303640639420817f043c26e806703c2126c25c80bf0a7212f40b687af0f9e194c3df84cd1bf648e46fe47bf80ce38c491c8e32899b01ac03384cd1c321e8691c8e1a8ca7019c72792391ca113361e692b883c3043c035806700ba383c6f88e2b1c8a0cc40f880f308da07821e5c2eb001a04d411e80bd037206c40c081d9021e01ac033805d0796133429884a10972383c6f88e2b1c8a0cc40f880f31bb512e6087806b00ce017402584b91bd237ec6f792ad0f521d7c12082cf1bcd12e6025810f00d6019c02e84b91c52382471892ad0f521d7c12082cf1bfd12e6025810f025e036406a806b00ce194c70683330972161ca228e168ca703cc0f8810f00ce0174198879723461d8c1e682411c9e0b3c70044cd89ba01ac033805d1bea384c7168e4903e203cc19883cd1cca468c29c92391ccd0f2e175800d026a08f405e81b9036206040ec810f00d6019c02e83cb1bea384c7298e2d03e2126c02580f3066207543b382451c3e10a49a78dde87970f2c26687430e8a031c00c843b1c4113363a28522897307c407991a687970bac0dc800d026a08f405e81b103020f2c0ec447b80ce01ac02e8de91bd637549bb833103ee0c7a1e5c10f09ba036406380670ad211ec0f884b9079603cc36b8e3089731b5c03580671c620cc470c447b80ce1b5c6fd43cb894214c402e81d5105e13ea11ec3cb047a023c26e80d9018e019c28b851b0e8e15a436d8e64879708f404484dd01b2031c03394211b3d08f60458089011a019c11e8d910846365a11ec08b011e019c24385171bbd07563d481d523d5) (ReplayFast.packedGroup 6 0x496443183892185380633c8e0090fb087484985730afe04bc314894328ca221c396870b10f9519633c87ef21870ec4700c25f1c01424e314894309f22c3c8bf888710c2496458b4ec58bb209cc2f94b598cf2072c21d8deb2185239637d87090bee1cb412f8ec490fb1c345bb421d9286424c10e8b1510fa250c27c857315fe09942e588e50caa21ac43148e58ae6250c2d18fc90a0a025c5c189430d262dd457f8265167647242b99465113a165c48a8b590b5a36b4594839f0e461c1c2ef8037029e15fa43ec94316dd21ae1c4945c843b424c4a1886b043a2ccc57785cb04ca17b4423888d22e22cf210ed09310d6250c46785730b463f2427c821d28da172c2b9884f0fde2184a3292c50caa098413282670676239457882e90fb24f34258857f0ec604bc1c983ac843b250c10e872d0e162dc210ec9430ae62bdc27c888711221fbc430881128ca087437a8699a8620eb210ec6550cb60cec180847516e208942df8223043a515c92c8699149e21f45908b6908060aac827546d910e1cbaa32c57328c9519e2b9872f110e51963f7945da8620ec2474c72305560fd2435c943160a250c2b985a3162e14140e591c9161a172c474867b012e13e48b88e2d28ae221c5878b03109e21841cf87230bda1954383825f0d0a177c31a82ab0afe00dc310805100aa0b7c292837310d5425e15285df04b93f2633d8fc90ac215fc02a8524a12715cc2d181cb2392250c04b867d087614142809097122a424a84bc5730b4647244a185010a0a19f421d81cb0ae6025ca338deb2426425ca2e83230b965192a33c019001a3f2447c546584be093c3849116a12737ac8495461873e1194216545d8cfa10ec04b89052125516e079943ea8af11448838f81110a16fc886916ca8ab15cca25c0590afd512633c91e4a88b192420a838505b9510e349925923224dcaa20c39f0e421c1a73ace7505f912ee33e84ba8ee31dc439554358cf214f48f285128c5319e42e986290be14b369669258a86711a4216542f873e10d2a11c26528431144931541d812e037c06e84ff006e11a41d3842ca6c34d849e652bb86ae4aea716ce2d24b1506e92c919127c9497e33c925ea81b08bc0f553eb8dfe4f9e31a861c9ceb176473a53e58d261c4c3a54da7871e369a921c2ab248544061c49100a7c30dec9de53d385ce0ca292fd1e524be144a9e5cb9d1792059c53553b585fa10b2874c39f086643a40e75179839e45e4218537b873e4cb422f872108020d2c1f653798b5a1d2a9bbc72108020fb29b8c4c126e21cb29bac80711094dc644688530c094d6613293458b921c3488b533d871e1c6c37c53278e1a2fda831c7ef10c2418c1d65177889645da983c385091d4bfe9cc83b0a5eb50447af51f3a3e61bb296ac39f25871c8c1f8509da13a441a95ec265071e4732958c75325614aee10b8474a5730d3c2165225870e48928b2c56122c94ac6390864910ed4ab6155921ea51f0994942c38f0755364621e8d908dd712ac3755281886e2552930c2650761497e29e85490c821b8a92cc5cf0d26195292bc437073e117c21752438e4622d291cc7530a7a152432486e2a46300344b751ff871e47fa905c70f199118ce3198620a40312b42f251ff84be0eaa8f2c4ad23c319042f851cf8ba618a42f951c98af607342d151c58c623b3a8e1c39f26813c367868c50a38347848b8519ba33622928cfc27f06451b7636e83190bf145e60e79280a247323c8838d6aa1d30e7c233842ca1cb10b486fc20b039d42e621d90b8a187484c84b8277064542e628b86d9064d42761c791e0a13709bc1915097a42600dc84ac0af064d424e9098323064e02bc1378036825712ac09582510a25424629e8568a0ff1c7c3134e73888239ca83ed31320eb15842cb50699d8a1cb2831c6f50cb5417e0a18036a0b7070c0f45043989a313c6288f1518893abe8bc872e8c7f0bc404b8029208644142bf843b262618fc2cb813f1d5d18fe2b0863f0a4a0c4c2fc5043804202bc820c5130a7a149281ac13f246140c601080af0a26157c292501f82b615fa80dc0dd08d140262d68d289d5f00dc25685f70be20c4c7575003839e037428950018e164b1a7f4c3fd07d53f9e22089549faf218c42893cc9fab15fc2c98fd1823a056a7e4ce9d023a15fa7e2c00d13ad3e4e00689d2931b00344c64f8188a24d6a7bfc00d1399278e51c85ad13c53a762bf859102b537ae0e682f1087615cc6f58037015214942bf810b1d393dd606f85129eab158c070402980523d527b9c37b06553d7e38b84510e993d7611480e09eb706fc0f34f5581b2144a7a6c0b10892511c757853d0be23d2625685129e7f15443604f2f8b9e1c346d34f23895a17c278bc70d259a4efa729c8570896394a78ac68b0ffd3c461f78f0f8412048c0e74f0d88a22fe2785c1090ad13c268f0872e9e0b18bc2f84ef78a921ada77ac86311121cba775c62b0ba63b3a412c62b10493ba643088730d813b6e39e8dec9da7155c3604e2786ee389a768c7130d161d2a767c71f0c393b2e600845117dd3b1e34486931a2d311e3448693188d36a66d484749d8b3b844434ec3902211ba758c693017d3abe36b85248f2703dc3c94ea788ea47943954e9d80b20caa74cc0db04753a1626086049cf31a2405f4e75849a17da739c37706551de63bc8d1c9cd3)) (q (ReplayFast.packedGroup 6 0x97c472ceaf07610f961f2843489ff19fc29e852509fe033401480971eea15fc097805511ca3884059814303ae4e0c01b4f758cfe14f42928029012e1c042fb805704e64412716c34b243d18fe8b89117110e1bd48d8425780aa02ca10ec38f0cfe17dc12f91c08343095c10e8c3304ae068410e8b608343068412b8f75290a02c433d9031087600a404b910505e209bc19441a18c7e087412b8b611aca3dd46b181a11aa22f3c132870b286241a20d0cf751182358c38585750a2603742bb87050dfa333c69694570e5a322444281a10dbb4434486463f843a095c619867b04ae50d42928629043a3dd446080291c5a10ec818944725ae1b747e4863f0afe0c8c09790e904be09dca0e8513095a1c94383838d075e1fd4448872f1ac53f26014809720060bc48824e2d8cf62304861901f23c9095e4a1821d1622095c2b985a30cf6250c10e88c10ea64b5c71691c916fa2dac57d8265286237ae59b859316aa08dc52985ad04463b747e5945502b52d6634286e4855b19f496b4257843a250c8e485730b46025c282850104ae0ab47e48f7f0cf615fc2928055006e2c442b9857f0cf604bc0e58b7d20c610ec9098deb21350ab62b98fc91efe19ec5ac86290afe149402a80b3019603f435d86410dcd095e2b985a3043a250c7e48f7f055a15fc09782570c522df4588906396d62bec8318b7a855b1404282867b012e37ac85c42578ae615fc10e89430b463f247bf80970a02072c2b280e10a0a19ec8e48597029e06ac0d68199006e0e9417b90b9055a1c94957825706e60b6a156c2ad08ca0faa80fc5d923c11cd60b38f40843b1cd410e8f758ea619ec98692390a2600cc01084ab0b26407a203c3f5116a101c0bc473788a2477a39ac21d128615cc2d18e2d0ea619ec3a384210ae6163c28081cb012e3f542bf801f0032515402a80510a4a44ac2b280e11eea480438387350e6e0dcc1724f758ea618c43568621068a1b92716c67b0ae618f42fc94551fa90876716821d186e19ec10e8029012e51fc7ba903129124f9c8825489a8fe3dd4a42d4470ac24fae2bf814b0b2d3dd6a3f843d118219ec716821d005244ec04b84f91eea1bf438087050aea144c06f80dd0abe1524a3e910527d611a4216834b0c4e5224a32cc8d19a611446b553eb8aea144c2a480dd0aee1c1437e913b09f24faca4581a1887a10b41a583f5116a06840bc4f75918251947ba8d55191a2f4c6698d6b071e1c5c13284512126203444f93bb0b7e1d3a7bad43523ca0e947ba5465887a19ec1cf948528ca00d428980df290610f404b84f90afe14940eb91552917112ca44cd5d288635aaa41c7230bbe1c1a7bac43d0cf63dd42bf852503ae10caa3fce2d043a2d9286fc0551ca703f4059463f8cf618fa716c8c1043a394c01880350a26037c06e8e2d08760bc49f091789e9b30e4a218c309c5b08747298f4d1c5a437a83ec34b085938b601a85130abe230433d8c39261a10f401a85130a92037406f83a52276149483e86fd0e0238b4618862727d60d2ca194e2d89f238b29f5c7010dfa520a83ecc39087a00d428980dd01be025c27c857f03ae38b48aa938308d21c8c6184e53843a19ec01480971ca610ec818910521be02c483e8524a1d30e7c874811d0865394e7a6821d21be479433d843d0052025c6178c3928ca51fc460843d290a519438585cb09f238b4a4492eb087a19ec014913b012e13e4292857f0286075c01b84ad27d61a1435686551ca645529f5d3eb06995226604945717ed521621e867b0052025c1cf9465069a51e4a3fd10528fb02b429254798a4a51d60eb857e869b10cc217834d05f9519633d853d0a2612ac83ec57f029641f28f2c43d118219ec014943523ca3dd4a3285250a260e7c056941ca8cb10f433d943523ca3dd42928513086602b40e18250a1bf3d3410e8b0a9e9b23047a650638e1609948344f4d9e9a087486f906328fa1c2ca3a53e785e24f82831d479227613e4a3290630dfa1c042ba85130a924f9a831c4f90e1619ec21e90630afe0b9ca3f54659c5a1c2c2e59465179951e62e58bd504ca445ca3ac70f1a65437ea3a9478a0071c142bb900321be44d2a3acb670e16172c33d90310052025c27c947505ce0bc48829062a8f3172c5b3870b28ca2bd27a6c21d1e994b3609790689e9b51e49668f4d1aae1c2ca3ec67b09f2511c29e90b90a260b9c25590629e9b19ec7a652cd89f22d745b386290e164b345af547989f251e4a3e8ccb19aa18a438592cd199951f633d913b09f251f4173834b1eea355c38590630dfa1c042ba85131a5215242d686272836353a831c57f025e1cb483188869eeb47947ba8e74a8fb10f4a3e870b290a1c14216844b0e5a2214448910d10221d3ca43c5bf08e15216385843d0cf615fca3fd47f029641f4292547d8cf600a404b8d57286a18a42928d5f015a1c34a3e947ea9070abc31354818e5a15fc4439409825e5022a3fc43d0afe04bc0eb872d0866221c1c69408a8fb1c04882947b84e617daa3cd0c316b9400e38285750aee400c21a547586f619ec21d832328e3097c88b546584ca445a92fc7030859430e33d925f286a47943a185250a26037c06680dd1cea02cc00e9178843b230410e5093871250c41d7487d825e457210ec87d12862c5443e821d0ae615fc097894309f218a45ba86791706) (q (ReplayFast.packedGroup 6 0x16e29ccd3992729538e1c793ab84ca4eaa910d2210d8d288621e839902ae2882997d16b265e0eb2a70c5490dd6144a7aac55d1ea94b4e11192d2a9bf071c95354dd838e3d32a6dc38f261d536606685b8901f1dcc40754d784462982a6ac12702f5534e22582e71159460e27c9182a9a31a2490954cf89f21472a66c887110a21848868e38a08710f41cc947f006e410c06b84691159532e2d68ed0a993105c39f54c78d123d7a990c433264210baa62c71319e9530e1ae86c2a983190c9e24807900e21c2999c34308591bbe439887110c244343a587510dde4ccaa5fc6890e2e1d2a9aed1c126ba45faa5ec2a50c4552ee12187630fb20ba2a5cc24d2911473e33c91cea96f19e42fc54b5844611d2a59c64129630a142fc54af86ba1dc2922d245075552b633f8021015a410224ac49508b508f638b823ca9570e3c38883d0a363033c8d854a98a82140428e538b8122025c06280d32715231e00688c6a94f024c01194a0a94b525c2165043a0865272a51c4d30c4151fe049802d069951ee0849180a8231c2c388870d193d4f9e0bc83eaa55f1764a3d511d828615fa874c5cf0d0e195a014c43d28fe00a280fc5470b7100a680f8028a0bf30e4818c5ad1841407e21e93e70cfe42e480f90312292148c0aa80a70b1e15a439c80d920be17c2821c0d705f93dd61f587249e9b10f4a49842f043b08140f240299eea10f433f90b90eb24abc0148f4d0be217e438185d704393d367ba90b90eb24abc874421da27e075c82040298cfe087421e857f0b2e4e5c38087050aea15dc86185f70be244fc82084f1015a147427c802902564474126842d08963d3482152af8cfe10f40a5822f0afe07ac0f287010bee17c416892af26720b3c0da52af87fe4aba7bac5b10cf210f4a088f75034217dc1cc82790516055c89f812b0afd52862178431012a525aa4fc093012a10c29c4c0c5019e08ec9c4549d887a525c01b949b83860d32a4cc1bf02f1525e1d283a7006d417e33f85d720be024482054958aae43faa49c1e503d203ec11d5041a082148aa48c53d0a25523e291948d81fe15a2a45c35d08dd52261a182fca90b12bc01b421d887a0874a3fc5732726250c0e385a70a8e46c42dc51e18a0a00da801c67923c139d6385917a89ff1a24a28421d843a39d427f867f0a4602b4048867f1ad62814a3f4e758cfe13fc2918727200642e43ac80ad012219fc502905f1cea17dc8ee8c8ea00713fca084e398b9e1a4c9999372843b087427f94110cfe42e48a485230aa202440568e39290a1a24801948902c651faa44c75913fe39d464687172289400e2d684ff0cfe148c0568091217234c44ed905f2005521605680910cfe27e46b3947fa0be4c6271ccd611ac620946968e391ab151e610b848ca81b052ca0654358e460aac2e9862f0c3d087627f94110e4e19fc85c91490a461d642a89435043a51d6385868926be1b0210ec0ad012219fc4fc8e7520be08746455435815a024433f89f51cea417c10e8c88a86315ac37b8698a83b16b465e54118cf210f48a485230dae17c42fc87010e0651d489f53e78cf24c4a956c723255947761c791dca74f50443a6538388be0e7c1fa88b507fe05e282fc7010bb2175c82f857e9ceb024492b932d03ae39d42bf82f7220940c6818857ea6bf4b1c43a52afa4ae4cb422f81d31cea0d0c24652398d121b02909d35f22e13c162e98f04a3831a2c360454d8c46187c2a684d289ff10f404b84ff0a8e11ec2db91b181b6084c8aa44ff875213fa861c67f274d42e633f930c89ff250c27f901f887a42e227fc1a109fe407c4a1843d218635ac8d88c8ea18710f48e0843d0cfe1a2427c92130e2e430c69885ad283645146ae8557274e341a909cc8d18f247962d680bea383322c8618d66a03f250c21e901f217319fc7ba9318a03f42e421e901ea3631c4433f8f75071e17dc12f91cca1d319142cb50c3843a3dd63808f74a17319fc92b932d1cea032c06f8513095612b4a3c85f109e215a2203c721073e10f4216842f069606fc0e18406a1431c142bf50398cfe209280fc759249537ae31c93ae96f30d742ab88408e6b46f427b44ff89fe15cc2bf812f203e1cd42d191c91286068457d8b7d16f62de45b5858f1faa09945a3945516aa37ac2ab85ad086e40e428a8954a03f13fc4a18b7d09fe06844a18735203d418e2608dd2a03f19fc5bd8b790b1e20945a38b7316aa3abe2ab8e398e261a2c2d691448e6b13fc4a185730e6a15fc097872720c62df2421c2650c7f1c2c31f4735834213fc4a185730afe04bc33f87271c72174c75744ff834213fc80f88430afe35846b18bcf1aa235942c7859304ca34b468185ad0e2a155c8a2868b1ab21c7c5b08ac71a5a4bac0a190a1006a470c146817b0e6a3222850c029012e144c01b853d049e40e2421c1a10ad615d428980df019a14f46b18bcf1aa2359469682650b5a42849bd859319122b1c1c7914d07561fbc42150a1979e35841c58ccf06ba42842ab858f1a05426e0b384151ed9407e33f8b611ac610f4986901f20631c04801501f9eea400e39c85f089ff13fc8014ca58e161c446525003979e35441328d2d0e1e18fc6b24fc986ba09949314f758afe19fc38185d9095a0d34289811d01ba14f4a3c81ce9d5f3abc2fb44ff8cfe13fc28984ab095a15fc2fb812f1d5f) (ReplayFast.packedGroup 6 0xebe0408705080e46c45e9840701020e341cc8705236230dc132857f025e4e641d74eb18102356638291b0897b177425e47d38cf61f4a510ca21087a10b4217834b037e4f5a5e7c5df29792116a4180368fe7071c21744898e2a059c6d688450b15057624485ec8103057404090431442539480087f31c064cb492b834b037e4e0c3918eb1179e4d646ac4eb18e164d8c132918f1d622f3288bc3fd1295380e3858e030e1640c48c78e7911822f42818c26526c51fce821808102ba539480087f317a9380e7018bcea00330cc7e5cc3920be39e44608c3492971d5c983463fa3be400444f415d9f960204510843d12961c2ca72815d231e2f3c3968887110a21848868e3922fa2f342258723055610bc1fa921f293105760ae8265129618fc040494ba9ca2f54a72815d01021fce1328d651a66172c387911682bb3f2c0409043087a51fc3f994e5129630cc8188c2102ba4bac8918885221a4f94618934129065272891d10b18410576385856b0dfa448c44f91df089610b41a583f50e5a05749d48884a24722248854fcba24602047e5870b29ca3d045d19457172d3d0613293631e81448e7e5808120865394849cc0528ae2fca7e5c7f3080e53945ea8c8f251e1fd444891229e835434701d2bd19111fce82194f68ea30d7487f85c308e9020604084072086288421e94e517a6358c69885cb2a2630dc13285ad0fe606fc3a88c8d265a0b9c1a593830e46357434994db27c91d4638a85cb071e1d44a5f949b1acd1fce38a9257085e3234225838f23be1d4644e889f212621fa040d513080e1d440e38d31208630dc5e982650b62334c6b181bf2a2200a421e87f30102100c701844b1a5a3b8e37e857e9c0753a48ef4081880e34c42d685b119a62884014843d159605e411180811c06112c216824d051a4bac1a586fd07e9380e8ef940f22d502067e58f411dc608ec0c285970102380a3f9c1c71a6216b461b843d025e052c0aa81d107622b2c3f987ed0446215c8868fcb0afa38e414694831ab91d46a898407208610f4217843329ca112c1738c3717a6358c69891df0b9616b444e87510fba218434489490cb6359c04c84f926f55446a899043080e54440e38c3717a6334c6468d3104ca16b4a795511887a10bca88821d264149161c79244aa27101ca728d6aaa23052c0978407087a10bc22594e5186e334c56594ed1919410e21e8157077e1024821550f8aea15faa86c70f0e2231e2821c43d02ae0efc1fc843d02ae0f0c1388281087a055c1e1913f037e28842bf85752085542e882857eaa1309c41408036aa0f1c8c15585dd09a2188aa82d13f03a20efaa81c25f227154061c787170f6953fe20992eea9f319ec29254f58d1252fca6dd1910cad526e3ab92f4a75b204c3c34489908e12227ebcfd729dd445688a872ea74303dc35f83350fc94dee33d85229b4f1c446d3456785ce1a1432b4387870e159c3735115a22a4e5297ac67b2619426e38f86312759225e44b83aca0fb4e844384d5b88a21a2497a4d2d873e41f445a4a21887a00c4a4d48a3815a07aa203c43d0052101c9bd88a329ca355c80485b10b2653d46428d2921362b0a451c40726f610f4a7c94e50b62228c6968c890b2616b4a7a909b158d228e2038a2129f253942d8937b11462ef463c8265071e4c3c6f58d2a914710f498f85ad26f6356c5cb8c8b04ca53a44514d5b8b5a10f49bd859329ea356c132909b14c1356e2d685cb29b6227c45193e51bd6356aa6dc38f29b6424e2b59092a9f32884203937b29ca2f546478265071e4c3c6f58d5ea9b70e3c38e87b4999f0994a6d4a21887a53e451094e520be4c7c6198c3511461a2445087731da6333aa7cca2129ef539461c4a21880e10f41cc840d144153d699c817b006253ae1d3834c9bd710546f554e9a38e4e52667c58f1825228ea5f88a28ea353bc8c887509443055c1df46ef825e062a362c2eb205d101e21e931f29ca00a43628d530d8a00a4a72843d263e355c6658029201210f45e58d511a520d74344871529d61d2c1cf8407114a1bbc22594e89147228c6968c790d12101c225875091471c548ef874b08961a242038c888d8b164c21e931f29ca53dc3628ba317a2463c5308bbd179e088c38a85cb0d121d2c44e88a3109e218442486550b8a155c9e685ed0dbb01346e846c5a9ee539421e931f199e1b14a7e8ac91a5e088c5108c3504ca53cc64584070896466c8ef46c586ba53e436e8d2d156a1a2436282230e2e31e4203844b0ea2503c23946dda9f20d7438a94f50d8a30cc5638265044653cc23a8c8910121b7420346c58d121d2c45088a50ee6204436285570b8611cc2258451080e163c63554f586ba10f4a7f8ac70446163ca7a8d02a9ff0e641ae86890dde1d2c36288a50b8620446d254f986ba16b42de8d2d0d121b1443d881129f153f62d68d2ea9f30d74a5a94f0999f10f498f941d19a2333ca7c889d109e288460294fb84ca4e52a7cccbd199e1c54344874aa9ef53945ea843d263e33545668d690b1e088c1ae94f51a1153ae8048c8529d6354aa7ac557244153ce6d69161250949161329244a9e316b455a4e559caa53be2e58656a9db0e3c99754eb86ba504a3b5c6930ed5311e623868718954e069c0834ca9d31b1440885c308e5539e2829496a9cb15cc8d8c1c7087a169c97885012362))))) (q (q (q (ReplayFast.packedGroup 6 0x546614a8606a8530d5c16d52ab917223e44c6c591131927e64c9845112e5230e7b694291c7d22e645c80d5118623e4063823b0e12003406c80d50b7201b4035806713ea23d4a8c899893eb226405f834104463f6c8058df91d4e14e4ad1882c91871bf406c80d5118522e64f388f9018e035411d870901b201b4035806900ce27d43918a25136e16e44b388b911c6088c0068f351fb6402c6fc8ea702c2130c0c280ef255623924fac8f9018e035411d872701b210644db85b911c6088c7fa49f1838e23fe21e842e912714e4120889291f323e450288f92b565644036806b017e1a1447f8621001a18ec4e148ff817e27c447f868b0d26110c4fc89f51cdf1d5c98e48f981b203542dc8e6f001a1bf4978859111f139be06c80d50b721bf4ac88727004a00649788e9d0b2d397e03680671cbe180c73748a9a5e222a2ad5d5ab2b3a16ac37e92f111f956ae2d6959d0b561bf448cd2f1123156a62de86c0ab4f16444a045598ab24aaaad2c685017d568e30180beab4301a41e68f6ca3a703b411391d300e5567e384874f0e960f3430189850e46287aaceca050b5a276aacdc8e30b5a2332ac8c00d2b2256660b195978b1e56564de85ad13ad564e033838500d60b7c00c8027260255e433c828cab231bf406c80d50b7227fc2d181c71229563e0358067070a192c171558d92e616b44c4558b8eae49e2ac4c64b05bd561e2d58898ab0b4d7c36155838e061bec1f85581a8621be2955c03f26fe4aaaabfc0f101ea063aabec63b0c454d1e9a38074aaf753bc12f82e7064555e633e875706fe1b92abbc7070afa0f0aabac06d00d601a439195430e060fd2967c43b259d55ce39193f6aae30d5c247556f8d020c542fb556da5a20bd492f52d18cee4b423b4c2410ed2194a713c4411c4d078638981e0aacf060cab3553b8ce254eaaaac6352aa955ae05892b2a97b111ca5e4e85887e3a12a83c63b2a0d39463418e508d6b084c35a4dcb8876372a022c0e900894f0e33a93c2aad310e4a1e41938236064a0afc06102bd468e03091a29127180c4498134aacf07c4a92437d89ca0104039436d86fa0db4070556580a202124f9c44513e5558e34286c0a69f04248ec47678ece4d3aab0c449222538ee33c8e3a88e70d74239555f86924db28f9d1f30dc54e762e9939ca94f036c06e86b69ee719e4a538449016209fc7b9555d8122025c291555b8126025c2d355598e861bb2aabc3df0e0d05c60b883f0aaab0dcc35686e6aaa70dcc35486e6a94f19e4320928b005149fe21e8093012a033c068927f294d55462e9954f8e460aac2a6554d8bae17c2a59c6792965552e1f582b30be6552638186fb07dd551e3b3877c8c37186c3835545835a06ac17155438e46188aa8bd4972a2d55069cb814b2711545e8829517006d54fe1e68f70aa7b04840f4553981963a62a0fc037038652820a0c44703d6079c0a095389d9b0e5c9a04dab9d9a37b4a0f8daaaa771a943345539812600daa9bc093012a10caa9ac74303d542ce85290b30e9242daa99c5b708f654c6109842eaa5f1d0c372552d8a8216e29ccc1c5273154ae09788e4aa53112c3ff5527841205e26e1c0471b8505de104812302ed5496087816caa470fc41f69521841e05e23f8c7f10755547e80f85a6aa3b0d5435d41bd837a0794101812ca5fb1c5c97e551b8a0a1472777ceef1bd94f7694c93dd0dcd54660e385730b72168aa8bc143087a070c09681e5033a3d329c6c70b271a45c210ac1bf08ce08a40b98214aa2b1c8ca868706aa270fc4a88c1270e0d0e761cd839d006d54361d083a3006d54168278e3f21163db44328ff4a9ef16b469854e798c21a4c62f54e58b5602faa6dc0b10a4152f60a483c4a93b1c141f654998e4a1c1aa3fc7fb113d508e39093a8a813047c0908706a7af033406e823aa7530e8c1f64f5d845a3d729ccc57b0b454d667708872a60f19dc17a8449016209fc194527d88c249f2977c449014a0df419343bd887a54141de52bd8d124512716ce2d1261478622887fea36314543a34f7d943a22b27bdc26510d61f7c1844dc79efa371c2718f7a9f971c1497581c71f95448e6308a9f02ce330a849c70b0e2232a2821c00d124940c617384f90cb5400606580c908d13f2e382939329ce169a7a0c25f05b53c262e586549d630b8c9b382dc9d0b10249774e2da66253ba701cf090dea05726acd50907793296228846e946315443634a2d86ba508a510c6871d090ebe1ae93a6810311448cd8f5e8053020401483af29ca35421d7ca210102539401488c11aa60ebc6ab90091cf128861d78081005228846ac8a2c94430ebc0408029087a28c4a728d571a521c2c3968887110a21848868e3923be353c2258723085a38b45104a31875e020401494e5190a332ca2b8d56945b0e7c1cc838d0e0a30bc64287112901101ea04857e875f00a4040840729ca3552040c3af01023ac4516839f071a1c142bf812f194a45ea516c3af080e358c1d78407145a28c470180809d630ebc0408399186602041cc83af12b22574701c3a7074a1c140e385a70afe05548f043758eae0dd424b43af875e02041cf87051d6246c47a08fcb1c062f527e5d50d20613d0604083990e0a3ac48d88fcb075d3ac61d78081073e3ac4800950d1e822e5c5d1945717a9400675883af01020e7c1cc90931871) (ReplayFast.packedGroup 6 0x1d8c2b69524832f065c726c11b02f5385e107817c9c1305441e24df981de47e403a4de7845e110ca7f45298a52156a09ec39d006e04f41df4dcf88720f0a6dfc1572669368e38686930e95363e9c3874e944b19d44aa4a058d164ca44a3884f089621cc9dc49ff9eb20c1474349f5a1fa0b824edc7ff13b6484a4f1c93113b7112cab849b7855626ce39189ad8bb6187a4d3c44b051e0fb24d1c8531141233621f88cc9327193416e498d84be4ca24c0c3771b9525f628885a092d722f436149678812258e13d912c928f393c8e39328927b37ac20a8643286e43f416e491987fe08bc24648f987ee45d2466c3f7252922f607b852d231122e62e5884710ae55ec2f6449388820dfc3ab8492916f3ba432a48ab8cfa4a6a453c0692942048c01b486d8c0642fa416c33110591f0e38b915922d91e7617c82ef00511b3e1008093021246a22fec0f7241d162e0eb81ce8b13017c90243df8a621284263429f8cc6379a112c5d50cd102861ab8f40804b03bc03a4007825e4c0a001c00300d601a41ef879d22162214886802512ce477c225800727f624f2003c02501b203542dc83df0f3a259cad388bd0b5a442c4429157221a028400386f7229900963ce83df01b203542dc8003004a08942fe829f030206b40d884032b1a162c4c4429f87be1e740018025044a17f48858885221a1c9c06c80d50b72165c36785ad1da2162405f898108321a1414f46cfa2162244408870f00d601a44c488e307fa26dc8b5844b07ea1c141c694808bfb442c44888110e4e036406a85b90bfa0ff42018e770b2e1b3c4718a25136e088c31d84710f4b112caba46cf801a1c3c036806b00ce16b405f86850492268c4fa88d68bfb0034ac6898912de25f405f868504911626885888522ae443444387ef0e1e01b403580690b5a477c05f844b0d0a0d0434e83f5071a17f430190f71cbe3e142c484f103f615bc87580f10d9e06141d646cf914e468a2c5d5a5001a01ac03480670b5a02fc3678f4f1fb6385c2c58eec8d9f01b403486031cbe402c7c28f130b1703b4436803d0f85089600183df0f3a00948858885221a0e3c11287370b16001a2fec06d00d601a48338f4f0bfa161437c458b88262632003c3df0f3a16b405f8685078e442c442910d001a1c9c06c80d50b7201b403480670b2e1064003824911ae3b4446d829f8c96564a124c06d00d63822003d10b110a44348ef84570b5a02fc44788490eea1fdc387816707aa373c7c295a30a72001cabf82210b8908961ef879d001a275c112859111c50896885888522ae1c3c06c80d50b72059c1128919140908962b585732b3a162a012d10b110a443400680d901aa16e403480250142275c2c888e302ce3db4ace85731231009611280d901aa16e4035802504924e0c4c44249a2162214886800d00da01ac03485ad23be02fc85e904f08961a14ad183eb12fa38244b74225a216221438780d901aa16e4036806b00d201743d286cf2b1a22ac4c4896b017e22647b690bd209e08941a0853908aa1614ad18249053d1b3e8858885221a221c3f7870f00d601a4033838f014226dc942917b04be04bc36788e3036a085ca148ea6814301ac2d680a123bd1e96035806928291e761ef8003128e1e94097879d13ce0354035802522e2221c3f7938328d522a62ed92d08f3b279c0358069132622a44668e7522e21e741c6889107ea204496948a9801a16444de47a5a606276a099c13302c51e764b9838f132627e499743df801a566406c80d50b720f7c48a445d80d2506422e8edd030e3b5222ec18503123cd21efc94313fd05be38a915923bd030e0e38705085d0286ad0904e800705bc47c80032b56036406a85b902c6028403683df2016088c06188de87bf56ac03680d901aa16e40b788f91cee42f20b7c8f9000656ac06c80d50b72058c05080c700d63e4c0b7859111be08ec1118fda82df000cad581631f26164447c80032b5605bc06c80d50b72058c51e80a112c622dc063806900ce017446f823b044637e479a8ff5030a567c0b381610832227439183df0fde287c7fd90050762130c020876882df000cad5816313c904ce0069596818716447c940a19366030c0b1400391f2000c4c988f90006028445c40c3932602862d689b6800722e4ace88b90b7e1bf445c85ab0b46269c45488f9000622e4006959500da019c4f1856112d1000e2de87090e5a22343b980030a761b02001c72d1122204423a83611b4a16f4238833303fe221c3f7800d00da01ac034805d01861e748f5879b225e200c413878923260284001917b20d20e3c1c9845d0ca616b49ae816f09963d2a001c05d03fe212c3bd879b2326030c89787a500d601a403389ad00060014024803d02664a148d182971b7d26b60ff806d00d601a40338075135a36ec6f98de9079a043c92e49ad81aa031c0348067047608e40e981811b46363a4d3c8b912ce16b44a348b9917223e438486fb01b203543968885221a4aac39185b91c9a268c4db93e51da202fc4d389ad0d0a19c43338509133139361e387090e5a2244408806b00d2019cad6847108de085c1ab950507be415472688651eed56b603580690896100c1f552ab801a22e4955859112dd4aae95587090e5a2214886800d117236b42c889d6844b2244408888f109208942e280f708e95646087856f0b15)) (q (ReplayFast.packedGroup 6 0x1d5c3919668ace7110cb3781d109221d5c3a083eb091a143414782ab2cd30acc1bb954b119a59a2a88c3eb2ce60744a88567387d65444b38c2012a6159beb35857eacd32b0c5648acd14ea2b14530826503c114361f5806b2cd2080415382bf0d9e143421b848f0e8208d407d85248a1b59a41f5806b04020a9c15182bf058a0ae404b84430462074c0e880e1091e1d0473980290386143402d8036acdb44c42dc566b8dfa1c141f7566987d60afc246566786fe123a9bbc755286e4ddc15f848eaccb1a1c3605663873e407ab30c68504494b7622392dca7e70d849f9501f887a407ab2fc0f30fc9597627c956aab4719dcad183230d0a4edab2dc5471b79407e97894df2a0a407ab2cc67705ea19b2b2bc15928aa373ab2ac5092519594e05980cb01fe451c17e56518cea1a0c014564f8e82593628e964b8a46592607f80b2a9b71a0ca6d563d8e061bec1f64e658d0209fc732536f8a5a07fc425529386aa4dba2c5c11d0b1541ce079963ca0430144949501da03a41cc1829020a03b0c1c181901cac8f10fc47c564585d61ae42a4866cac87024421e80ad283d47de281861a9b9f0e646e7519982d646648fb56418f720a5a265c5fb099558fe02084e52c3d482601f83010486482403a47ad89c6587a14dc29b007e1eb2b1ec3350f2d48d629584df246958ee2ea85f6ac7306740bc56378cee0caa8ecc10b23b1186e33a92b68c2f185c30d53eda7da0d2c21a56358a5e0d043cb51d9869247628dac19d236958ce0108084ac6313bc269562f8daa15a2b16d61d09a558ae274912aac5303c42c4417f841e05faa88c2bd09191e4e35f8792903b0494a8847ad903a01d20b6c6bf06c9004e009801502da1eb414c562783e60ccc4254339811a0ce43cb56258a8616e2275d2a109d5588e25284eaac4306748f7561f81e201d22ccc5470b31585e21e81eaab9b112405281ea9fc317047f0545f8cfa0decae64f3d84960b9264bd107192d3a0621d96169cfb39f418283011d0139f673e83031e7938dea2f8e36ac3b129c2bf47bd83ee1ef40dd561b83961efa4d6c6a51359586600984c6ac2f44d4105842ca8033cdca008fdcac2b0decb09c25f1b9541fe2ed907e8b6f16dc9c980e0ac230414ab2546bac2215042dc85b1041a51aab08d1470b61531638a94c4ac1f198c290560d85560b8ab05c097012a499ab04c097012a024c21a87050b4d4e7633f939c828319fcaae402380460244017801b005a4e4c4a781411205581e048809321d5581612f8e649c4f1a04713500581ee4012b01c44702ae4e5a8d4d1a91b5958063a19388abff024404a87410e860ca2afec4372a6d57ee1bd86e4a4e719dc93952238076488c907466f812e025433755f98dfe1c0c30e4fed9fda061c7b24efb830a3beaafbc5310b1157d61cf9536abe70254049839f226957c638185f4abdf19e494d45f38cfe17ca437c6ff10dd57b639195eca593110496455ed8556188c38183ec900b02540498804abd7025404995e9886e10c2982c095012610e49825299a62e4a6429054bd84f652f2af3c67d26250c5618a933aa2c71d642dc872122c55796054843b0d0637baaf1c10b0a49578621d8311068e10cc10580e0abbf08bc0a5932aabbb10ecaed82f12949576e01b81cd2941576628292b2abaf071c7e590eb090210baaeac095012e49aa13bc5d904ee4ceaae9d4472ad614f4ae78f492ba309fc99d55cfa88e55ac29e80b10876250c0e38dbd03cd5736222827b0645572e281851cab930d5433455c78a92493aae2c10126cd570e994860704be0a3c16d55c1851e181a441c1fd1105091e120824707550a6e120829aab7f0bbc21655bd8dea0eaaaddc1c724ad56e691183deab6f0bd499645718ae2005aadac331053156ce3be95b18f1220faad7c5c926790df6078837cab5b11443e155abaa4e1b8aad3c6ad0dc953c6a788acc892b0cf41e684950539569639183f4a9d353a449855a38cee56862ed8668ab3f41447b783cd215956761009210ab331054964559786ae22e22ccc4ab0b32144aacac7ef2861564e1328e02aaff0bc489a557b8c5e55c62e9934caabf09fca9dc6810be554c60808234aa4f153caaf48778e4221daa82c20d2a611f9e02f87e6a9ff03bc07980f71bed1f9e03080651b910d8e077832f048600fc18083630fce09a2445c46d0666222aa4ec74503cd520601a802d004e007c21e94a4a06b15cc1cf81cd206951ae2b98a18a8531a2432b5419a00a53ba9fdc059227a056c0e6842ea773153c8ac53878bb654ea2fec52f0bf94e0e3e6878900894d7e33f85f8a69f047409085a2a52b0fe494a52d38d4a4ada955c095069e4d3a934c6732315497628284aea47f1bf4a4e4d978a72365a907c0e500e9481629f84d8a3f3190443451c787fa0aac16e51a9a81e4eea8d1c6b724d21ae28c4d35f0d8d45661aa86b6a26f00c40ad50f7a812056a875c44303cd41a619e884aa0cf00ec0395055842205f2805c08d01163a2a802c24306021f5a7fdca5104462cd27edca730b5a2a027c2c101040608ea7bbd493040607927a7c1232a4d3d2e02891369e83040411d4f3582fa05ec064801d01093c4e2a284a509b53bb62d68ee9965e088c5254edd967a088c52c42258ce60892732c5d31cc93b56030806307a939de9f182da9ceb19f491f4e5f8f56) (q (ReplayFast.packedGroup 6 0x3a48d743bd87320ef26eac01d1ba933c600d927e98a30e84a414c4f8ea64592095c59f025531360518e5c988b33c461ec5ad1a1130ce21b94a0984f3cf41714c1980b245ba0d4c1a92c21302e3a0851c97f31674894434f869e198c50e482b8dfa20aa3aec75d21752ec60aa814309792c465298223166d29ee0d092e494631a14a1a495d8eb24b624adc3571461256633e911a92af558401441d9984e314438a85ad03b230cc4a18b10902f059cb3b48158d0610ac84a94968eb71c7c76f82b527e91bce2b996628c6f18dc9d7458da242150406485b883b3309c2d881d9189a1634627867b17622c422c6cc510c7e3c3458841d98b1a309c0ec85971832155c53d8c510de616e42a7854b0a8243bc6228deb18164f5c111875a8de730642ab86bd0192081c108821322421d6c3798f8917f11d6e807873d1fe51bce1118c0b16221d542008443092116360ec8c270b1a16c2348c2072cd9163653d8c510ae6163c627863f16221a44379856f0ada163440b8c4c8b1b31448858b11110e213c05f84dd12ae256c4ac895d0d1e1a2c62292eb218615fc61e81430bda17ac02684b3102a1d843ad84c9047e163401b950717f11a462c78c4f22162c4444291570ae64534b318bf883b307642c88c1883b35b0c6268181184e31444ab895b03b2164c62741d98aae18fc88580bf111e1a3c34888491082171407981d923395b0e61385b12d862c4432496c6ad8b1124af356c3984e16c4b6196c516225b1e6278c510c7e3c362b98817902e302cb318f0cad8b1d4ca6456c38dfe1bf42d8901f1621205e3ab927908862c42249c4bb0926154440b56c1855e09727c4c1671ed61cf47c4540fa81e1d3ab5fc2f1086552c632294b0ad7b0fb41f78f0f27d95aee2a786b6ad6b174c99d4e2b8c8a38aab53c64526bd599e3458713124558be3458922a527150c94955ab8aea40742bf519f8d0211041bb919ea9db11043ab9666a8d35ab487e842ca53b09949875187a30e360c3498d88a30f1a243458d80a0fb361c6c686871b153fb67f68e349e773fe47b881871c8539fe2a1962e9cfb173c349860683b307d40ec4bb1887a4c4a4fac43b0655249e2e48ed11346374a336c66d0cce0d3c35c4923a0fa1b0244bd5ab0dd9149e79d8e7d1cfd127e083823a802f5a9c5c496b5172a0e3c0978017093e2e7c1d687ed0fde1fdc4058897082e297429394ec912f2eec228914108de1616147835705b9127eb538b892d6a2e5400b838f0eaa4f1420a8deb0dfe2eec5d6859314ba059c24f844b02dd127e21b8491085a068c4fa4017ad4e2e24b5a8b95071e04bc44b96b5172a18e45d9871b2d4e2e241c7801707aa0f4c14a849f173e149e2288bba893f112c31c8bb30c922edc3218bb1172a248c4938755082a10dc248848f1776068c3e891a106e21a2c50284591b8a3dc474182670d72483c0728527230d005eb5a8b950c722ecc38d8643176217243248bb72d4e2e241c78923124e51a41e6829317761a2c7278947113a227c4508267109e21fc42d87730bd6046424f8dd30d82005c2c2852b253951a6b5a8b950c722ecc38d864317625a9c5c4838f07a2112cb5d8b9f0eaa105421b848f09220b5c15f91a1202a382c7528267241e0394a3456bb97120e3c8a08bbaad73059c1ea56b785f60972b5ad6b50afa510297fd2ff26515ad6381870115e2407c5d756b38c8650dab58cfd31e8e061c70556af85b65ab61a882b0ad570d44b54c20b08d15a9e0ab8af0a2d345a41e856a58cea4c32b1dc6732c75570e2e4889d113e213c42d95c2ad4722642df92de8ab714ac2ad53cf84ca4f3aadec265109e1fbcade85ecad4359543808a18ad3f13e4972569bac7a187a933d0e724cd52160aa94848f5f5a6c0e387aead3b00347c987ff13ad5a6e21e81e6ad3340742f29151003e056aafdc7532bf5594e2ea96550cfe58ec9e1824d00ae0c4cb2951cd8c8a16d27a9c70d23993cee04c8e7d1e760c1c7a952a1a542134ab4bc63910ed5a5634494eea87314cc27d47ad8f5a14aca1c569383ce01540f2569180b2015c0f4568fa45e54742164845872e3b34422568d823a073ab45c11d0402073ab44d2a109ad5a1e2049568ad0b020c31d82e4a89f19d4a2756838bc659529a8c04701ce4d42b40c1ab2c2116368838167110a455c2c6546f8cee0bd421d8328a79f213c3f793cf0bd9054e0a9946eaa9f15d4aa754b18be252c49745161a50a45847af567f8d4a22a2af8c7570cfa0dfc37646a78d521a9a887d10f0c8a57c2b3ec5f50bf21c0c3a283c2a61310fc984567b8cea59e62b0852491f310fc466805911f10fee1cb83fb029a0f02b3bc72f03161dd4447567588760c8ab34c44504f64a52a37c2871b9d4daea37842ca03b00cc010815a9d67025c2a3936a9d5740747598ea306023aaaaa5c7410e8a123a286c50d2cdd54467b58f01030a38f2286d54b03a259a4a888443092211ec46183eb091a0d143ab811d0a1a50dc04b84f900d6165c0aa82ab05463c4c01b84f70aa214f435c83cb29fa59d46af8d651e2e35aab3ad4f726ba16b4695554baa220474b34850d286e0fac0e780bd040210dc24688c309221d0415983772a96233482f8b6516ba2bd44218b66a9fb53f46b45673886e1242b34d66f023a14341f5828f2ce6073c100839f086e123424883ef0e82) (ReplayFast.packedGroup 6 0x245647789150006055c77849159282028246ac25f05064d1446a48ef804e242c326858f122a000c21c800311de097c1419345120923be00188ef0dfa1c04382957691df028400183f911de017445d88f5044615fc097881711f919360508003082219323d2d0a125b9193602e8596804f0284013864d12823e4a326c0270142000c70e841123fa24520dac27b25b9009e0068027137a009c035806d0c421a144f387ff089655d44fc4027801a25bc01387a513ad009e035806d12de1884342872700ba02840138f070ffe06d41fc8002836b035c06a806908d22622013c0d701b201ac0368621036a1adc050872700ba009c2259575083222b417e827b0c9906d6035806d0c421a1443788f522162214886888d0ee61c3c06c80d701aa06d42ed91a32a861bf4234893b23c21d2c2d592f312e924ee51c94c3259e24ea4c4cf7902ce26224b7c63b13861c9c00688f500d601a44e3969d23c225ba4e1c00d0bf618d44e58685138e1a244e685db289e270a4b7c44b12de0e7cad249cb939e18ec50d49c78c76275a4dec63b13791e96035806d0c421a1400688f523c21ffc3d2896e92831044001405d8142100c02e492588920c8a441c70d12810176050800d0b22017420b89d280bb02842c8888300ba1644006896f124a19040358067138e477416f49c781421644006896f11ea0d5c16389c7101632944eb49c78b2200344b7805d124a1fbc76c915c924b0e3c388800d00d6019c4e3872b213a564c443825f124a1fbc1bd82df0c6a272c8218fed1efd410eb09909c9fdb50c47974fc586f618ca4a0c6872b0922be34294c280bb1644050805d1107103c4a0405d801a16444b7871111ea273c7e289c70e5622143fb910d111a1dcc39388af00d6019c1c78e0304be098402e835706b60d8416f864f0bf63fb436089d71b5a1a3c97e888322813fb638888f50e562214886800d0d7e3d7c4eb405d801a16444b78711071e23d48bd8e0300921cac4488811110a455c457818100ba5b6c3b8918908ea113c07a96350f4626f42e09591026d3f162c880a1001a273c4b788f5081e25047e2825f04fe410c1ae942113ad3f16050800d0b2225bc2078941071e1c448bd8ed9825e0c520dac06d00d606d270ec7010dfa01b4035957c8c9b0dec32648c786ae18ca326c06b00ce5622319c44901621a0c19541b58d4a18ca0b1c27b05b502860018ea702c622ec2c880a0829305240da41638006060406a80c70476058c47a80d901aa01a40338ed927f2055c1118f2d0c9a27942c385b91185193603482231e5a019c03596b10b2a23bc1f593f708961c2497040a181423a9c70e4595879a4d6a050c8f5128216540b18f93001a1934a0188c7014225ba326c64d02963872753c157088e50f2463c06b00d20fac22592de8b2b058c00685950ae6270a2cac0d5018e1652326c06900ce06d46d588c681431c4439688870fde01ac033838f075602847534595a7d608e20b1d41702c619247f6864d0b2a058c47a80671f8a1c5c00689cf138e41fc7af88a10ee61b0c1ab86392b86272a83fc06d00d61a143458689139641fc4e64fc58b2a3f127f6c64302c5193691885958c9a058e47a80d701aa031c035806900ce11a4acf81632b1a1654acd823b04465ac47f683cd1e59567e06b80d508d20034acf896eadb71c44ac2559f80d601a4acf4999a89e1c0497948f591ea000c0ab930313315b6638296c32daf0bec219489b85ea4be42188703073e084c44d92d0adab15cc88456d388561c1ab68c9a500055b3e387871112e5269685089a4ad9b157c2b285b6877319fc1dc56cba256367a756c68522c139260498e4881d303a475d80f71d5903a607480eb21115b1e0cf8f349d2702240478e92a6d70e7c9b5511181264444b63968c9f5702340458faaad9310ec21656c78e0e5b0e2bd8579006d3b362558ecca027404c80686031fb95a963218876ad171cac44388612b0a0c0432b5681acb21524968566d86ae584ab1cc3e705b53bee77d8e34a3eb10ec17a91f4a6d74dac21a412d839a15ec0964965812a25926cbc0e51b2d589606480dd0ad157ee21b842ca59745fc96590e890db434443690508f2714bc3c95557aa1a555a038c03d01da06240385599821615a283ed18720f9485e934921707bd557e17a8224a66b0fe499a55338e0a15d42bb950925b9466e8cd8e4eaa271bfc381861ea9ef02c43419040a97b142430d5483a542189a8b4d16908e1507e7328b0e9f4b02441904f9b8056056a7c7c26f04fa00da78dd10d26e537667d28f8f1f363c6c4328dd89f8f1754321955e9ddf3fbc7f88ded1f8e3fcc777849b009a1eb2a03c745233a4f8c29253f584462cb29d7c64104fe52da0bfc12502fd4e86a7b8d6aa6f304fc0a78036a2ab527c8aa529382124a4a73ec7131cf9255eb528956a21f0a0c88753718c9257ea969c2132c494a2e38a9378a4ff1104acc52698a62501a73fc10b1cfd38ae3418e2aa04306ac81051b5840646d2907c2032c713d2e20794bc832b06547a551af8baa49a2833c0e520cd39d61bf8e749f0b00ec907419b83363e1214fc549053d0e1e325838699e300bc6784c4f8cf6313a8cec4f32d0145be0e8968aa2cb19cc94550ef8ce24b4a805c089201542562a395329f1310f4a0f4f3d8746544a786c52f27413b7e38793709cbb)))) (q (q (ReplayFast.packedGroup 6 0xa1c13a8036a21f080c0be495b92b6511a885d28522ba441612f812f2085439ea188da6836b0e640da50a19b4a21ac406507f833a59aa82ec9e507e1410e99592bb0c653ffe15293f09fdb44540ec432988920ca27e5c10301093dde7a78f769f2705dc7bb4f8f82ae4cd260ecc1d268a305a7c4c7012a9d3dfe380870529050876105821c9ebb02cc28f4a35870628d27aac25f1f89000e00196d892cb000c4b24e4980063922799c00322213cc600196c29833000c60c4f2b800654ca794c0031f1d3c9e00193789867000c6194f218006555a5d8c00317613c1e0019292912f000c44b481580062052778c00324493b5e00192669d67000ca424e8380063aca25ec0030979211600188448d4f000c3534e1d8006590a6f9c003235537a600191d89bb7000ca854dc1800657826ddc0032bb9365e00195149ab3000caed4a3d8006575a51cc00325d116de00185b6946b000c9134a2780064aaa510c00329490db6001836c8d9f000c367413d800604f250fc0032a4d286e00194b09427000c7c449f980063d724f9c0032a2d279e001927c873b000c1ce49e5800654324efc0031f95275e0018f5486eb000c1ba49d3800654224e7c003292d273600194a09397000c9e449c7800648524e1c00326d926f6001934a9313000c6e0498580064b024bec003245125d60018dda92e7000c93d496f800648aa4a0c0032249038600180e0806f000c01b493b8006441248ac86110b123569ca825f11a924467a783ee92170e6420789f2920b063c96848fda56231a247ad12b0c4d23be00180b12656511cab586cf03d1238e17383572779237e2218a2491af1a0c7f348478aa2235a3f0c7e1108e43ec2f682e70b8e19a2194c68301620ca246dc7732b2e1b0a46bc4f9257d2356a23956b0c66042c84848bb8cfa4dc21e1c5d5289e0f0c3659164913710ec44d482d800628640e592f30a1219c48a385652d9a1a9c17c866a903b000c50c81cd25e61424338842924ce19ac93b8565101f028c29047a585ea497cb2c460180aa15fa061c43d01864c2a2dac5b5085228622dac6750a12595433585db24d91656321916486df4bcc380836e895715cc5134447825e373a1e1c673261a594a1c0c87329850dbe28496550852169219fc0032d8625f401b429d880a5522124c707031f000c873413980063562099cda5101e530a06cc0a523e9035e33a93d081ab0b9cb3040c785e202c406384ab2565031e001843d1f1200dc214953c80db03bc8cc406b800602c4319836f07024cac0f48e490abe536c28185471b9e0682034c11b02f1019e40e8178800704cc001401189c24172006c5cf1441000e00680111d4e000a008c447002101760b38f26801b000c0088409001a00661cc92fa801b0044204805d070a036406b806d119a55cc16586b921a201b4008806b00d23fa4204805d119a0b2c23f844b2ae60064063805d00220ddc05983850272063c0338249001a4fe475f80d51c810926035806900ce5ac206ac33f1b2d01b609c801900221024063805d06ee02cc036806900ce003406a88df13ca26140b38f691b8a3a0c01d8f850efa1f247b3822f893612ca06ad6cf0e5a22343b98139117604e40088409018e0354035806900ce08d411796b127f20174008838506ae244436186850c0609244854139800605441e1405d800604e4008843f00ba13c400880d9018e15a4a1292ec82730044035806708120b8a02ec0030b2a0a74008806d00d6019c27b805d081604e4887863b05b623f412f8011081604e43878729110e213c4829329121501760088003087e03540638019081201747538235016636c424b45b3917a1b022cdc25f0c65165614e8003002201ac034806708120b8c16d958f0c8a18ec12f8a351426287c2cd89851fd2112c2ca459b943e28d4033806b0022102416d825f01b2035c034859b147a1ae4345953f03c1166e008840900d6019c16d825f0b2b251c51e445d905615fa223c40900050a7614e859707875b44008429d800608be0a88596831f237c46d88e31e2a235a0b1d0a1078505260ab87a4827300440348067045e052202ec01100d6019c1bb8162802323bc00181570021009e34394c2802323bc21e802700ba004446b8915073223541e140c18cfe16d205bc43d1ffd02863dc877b0049004647a822301aa0174063823b002223bc05b80a100da019ca298df2814323d4111805d000623bc05b80a10022111c06a9493018e08ec06c858708ba16cc2cd857e814303040088915014223d41fc859512e5044e29584c681830044477805d11ea0354063806b00ce08ec1118de9030a3b5c05bc1570005004603580690022017406a80c70c0208ec794401191ea088c41680b70182063c089800d1276221c44787ef0eea062c01e80750ef61df43dc9195053a0a640088241250a04e249dc027122a442c4ef482d831e044c48a805d0142003406a80c700da01a4300823b1e6220b479582c71e4e090449d910b220e46ea49dd1e911e9180611188f4831f23d4111805d01aa031c0348067047636ea089c8f50446017406a80c700da01a4089823b1e61044e48a870d0e5a223c3ba818b031e1804089464d811e022c7904113807a04bc48a872d110a193402e800d01aa031c034800304760ea479b84f11e6615fcb0f856b0efa1be48ca81130271) (q (ReplayFast.packedGroup 6 0x3ffc49d55298d06149428e80af015214044f38dbaaa4f2d745868b212a2f4c0c09791caaa2b1a246b9550dab7e0382a85cad71512114454d4fff85e23ffa35bc5430d6d0a1e0ab8286a8a3514476e819114b1514605f94511e124862a84c7bf115a06fc3ce80e0aa07072ca7585a50e0a5412a75c1cb0b4d27362b09502839310ec019801d1442273417781c901c14c9e3889326a23b1c0488e8a388e6b19ec2b087d30a4a3c4c39a52ed839a53aa096c3a702590d461c282e505c6092c1a9835125d9540e2688968a9b30e6421c912d29b25aa489f54d9873210e48968a1d0859534e06d82fd2963118c4564d0b886e342aa55c4132d0952965c9826518b9517e222867d28be09ec1bd90fd06560b7c16e840f27c547fe8ff8632a94309fc3195497885a5aac219427984f224eaa49c44b2bf5499e27f926725ed52169f182dea8a34024a2854839666515c5b854538e161d327bec0db08c63df234dc45123c21a6c44c543d88a2395234dc69b220e224440891e10a763e0465281f52cbd50964e98dce9d63032c1548eb0881712f430f4375887e102c23189e704660dd2a0bc2b7059a0fc2a06c11b23dd500e2eb934ca7f303341c553f780ae01640f549f993f207aa9f9c2e507b60b7a9f6cf8923865542966d35f0772097c96653db8aee4de29e4cf130a394ede1cf8e38a6f30a1413980369c3f175c2ec913886870bf41a18e1e82e705cc23383ea9e0f55e4af88f0729d94dc6a5485b8a6db15942af80e08473033406e8238a2a34544a04534b9de20b7a99ac37b1b954c2e1bd930185ea4ef288bc43708be445a97dc44328194bc60c983eaa5df5a6487b52ed8eae552c37252e981925362970c5730e0d4b7e3a29558a58324ec6cb52bf8c2e1b9a95dc1b1033a0fc2955c2f106454a4e3a2952ea4fb119423380e0a4f702bc8205277872e0f740bc811b077d44e60ac9138a4eb16e410685a6a4e73dac0c38e3ca4db1b4c16f52678b565a7a79ec5731e7948ae29f92a0a42b158437351bb84260382788c39f08be3c4492b4dbf87ee36fa8d5c70525d6279289cc145006d441622f9672908b1c8c155840302e20fec42243478e460d1c1a4969a82e30e8c0b84f3f9e9e0fd279ed45524a539e60a18dda938b117c1fe9242931f0ccc9b7490582360fc246acf3d2a450fee14083fa8fe710ecab6400391aa263c3f991bb110e223442788610ee6000c73c8905138a2ed442181d89cf32edc4218c1a920b000c3f988d5131e241473c88430956304a73cc4ab175d25d638292ea920b2c1c4218af0800746ec443884f131e000c1cc89751cf2241468e4e7992ea1fcc8dd88d5131e1c2c0148b471a072214886888710c25a54a69893092eb25d460ecb49095634124bac8d5000625d433a84370e8e4c141cc913908120a04ab481450272262e283964e92eb000c8dd888d0ee619d4982839922721024ab489750796141c3428f3f0a39235646a8b4911aa1fcc8dd888d131e000c21b898b0d06236c5a3498b911a1dcc4c58b4505ea4cfc33b8437115249cc34286af0d6249d436189e70a0e0d5cafd88152bd1262e4468773110e213c34593292cda1b0a46ad1bb110e213c4c78003131639e446a8d1c93171fcc8dd888d0ee6221c430884f131e000c21b898b138a1a0c0588a3d1a052716385868926c24e5436086dd1e11262e00187f3131e271417a867727160ca44c5825f1c06307273cc9c51a2e4d146cac25f1301343680286c0938b49cc4e2498f9686000c3f9898f1b2a00a2685c9e71441263e5a18d0f131e45c24e2c67705ea22a497789c4931f22144c7910d1a1a1a246854d95895633fa685d28b19e5263e4e4867705ea4bbc4c78d0b1152271635786b113ce03840df95e8931f22148868ed10b56364467f498b82a60bd4342952911591fce0018d1318ee1c443f98c1f071e564c8dd8bbb110e22143f78e0304be0ddc6e58d210b9656023f9c7f316992416a8193948fe7000c2d9c1572d0d000e0018b2d242a515c5a68003a456499c88292150e22000c4828cb7131e262c6008843173e1fcc22c84570b6632d417a8e0304be0ca22d9c84322e222343b986891cf216ccb6d49059a0a45c4442910d1b5a3d7c29d868508a2224440887f70e2251cc4988905213a4bf43b894ab04c227140fe93f2920b24148d58b888007071c21e871122e2221c4308003196e30044218b9f0fe6112c061843109f20b9c17a92c519691fce8b88885221a1ffc72789310d0a32cc4548cb480072214886888710c21fbc0e38cf1087a36b42d592f11b22365438282e709f21fcc99092c5040a0874b49812f000645740ec4905982e22a40ec41538732054c97c81c31209499e88292151962114467f95871285497e342923184be4582882d2151a2632ec8dd888711221fbc408922b183e564c84e915d220a2eea915ccf12451485658d8c6d18e631dc9158bef22e2380c421888d04be2e543b98633242a4eda915c9712453055c913cf2b0afd489612f88c6a42b1a14345868918de22a463851fd8d4a4c028f4c44921e905be0b3816ea3b3342c68686852979236e34488daa3771cac8b8871118ed46ae1ae8ca4a3471abc35880e0a3331abc9ed8545256d23d647a92b6a32b0e7c108820d27da0fd2892d43110fd26960a889a4a2231544ab14287888a15fc0b185770aea) (ReplayFast.packedGroup 6 0x1ca45b5909d04ce2da439384191ba213744488811046e2c447fb847109da13c427a844f089a4c0c7f88ff31bda27dc26296289d6709ec5aa8b1116e73acc5294b6982c250445b9916316a62da43948887109e4e5412f844727395006097939d9ff6205c5285377a50a3b648ae413191b22b3c0988c3aa68f30946f78d3491c74b2c47188829cef097c191832b21fa39da95fc16128221ca44488811110e1fbc0da910b03b106f60bd817d024a06f293fc64126bd49de84e91cb1db3097c76c5267910e1fbc4429431267904c684e8131239548261418e1fa676050470f8314a32b04bc40b5163961e37bc5b450e796b63ba47c04b3984462ce27ddc4c1217d3afe84e85e921cd3ace223881687371c141cd41c9805607221a3c345068d3ac6233919480071c9c0014153a60a054a035c44900d50a2eb01828a8f4b10ec3d24e938eaa49fa72fc08b1d2505fe1f1817e9b8315f47594dbb8232397a6acc40126ed1da6031876898ff017c9a34815884220523dec1170f792fc619792088f270cd43c94b99812237023adc62b0eb51eb627187ac944303ccb1348a78426458a402d6091ab117aea4f88a68b9b20146dd4299a93e2882006c719001905866e890c300463ac46e8863b0b9a05940b0802924ce0a620b0c0231d62374431d85cd02ca1c9c20c84dd0e5e22444088c61151a324c63f8b990446380c12f816124ed0596393841909ba2fb45f88a6d04462fcc2b9857f02c33fdc397888f0eea04bc0ee81d12cee064475f8fbb02c205947c29547037517366e890c31d6200a4011872708323ac4397888d110e213c6e885cd0bd611248e5909d025e097c03545eb8c7607642f58028a4f739340bd8f7f8aee15fa2f5c4491f263dbc2f58a7702ce308a2f5c37b0cfa4e5445c825f0d0a0b9427986e68b9b17ac388872f112220444428eb10bf6472c84e812f04be49ec6f785cd1efd49ee84e825f239604bc6e880230e4e1064397889110223ac401492778c7611247c98f6f2086448a7c9ce4d1f2517ae0118eb10bd649dc01445eb804617ac0ec527783b2499e3979229910e218442792278b96424e9ca903184be1aaa5cccc932b262e627fed04304fa09bc6ed4f7f933e2a6c65f813180921fdc1c78ed502611aae19490312ad517ae01186aa8b9b410c01444b1896217342f54f2b9666088c5274eb18046374431d8727083208dc7fb90c316223824742d5271bde2c64522c223148938266ff8b049bdf1cbc44387ef0b96439a6cecb051626550c58b496995f6564c5b546ab98862fd461f9543180d188e172860d05b5097621d825c87e31bf47bf40238046111413d83f1081e38221f8c02304f6373c0ab83f08a171a0c0548dee87f7008493d43f1804609ec6e7812f12ce0e6498284451cca1c9c9e081591ffe12f4383952f0e1244e43958887110a223c430910d0eea0fc431a837b0b2e49743e98561139a13e4373806f0d0a51421f8c4450d061d1c4b383bd8e4e1d621bac4af0dfa188a12ece81286505368b888db111904f69f1832a8047008c317939c8047008c1fd83f08047097431a8023081e0ef421f9305029a0e14742894b027a00d41cc956906ea11841a686ab22de1b9c798850b12fa16821dec023081e097431a956929b20dcc154954480470974011843f08120e14742894b040a44b41cc83bd227e5b5431a82350202042495f82e2847702b402d402384ba18d401194d90d5a0dccaaa82a91be23ac2011c7270b2e0974014839908720ea4011884502c605642be867b0ac214948de80b312d218541c34023818a033c11d802284bb457c1f8872704ba10fc2049305073255a48968157028a44fc7be89d32d1a49742cb425da60a0e6412e81571e564b7479b956884bb0974849872b110a44345938b572aa22ce2422c27105020eec6ed43fb87f244b4982843907f245d413883970e460aac0b883fb1b3a211425e8f3306990fc61cb872307f20aac1f683f1041e10e493b425da2be097279bc3bb0afd097612e8dd18e4e165a686c1512c06489a681d13913a60f121cdc39b227215fa4f1c68929a23434a1445678d1221cc44e89e30d8504f6207839d0279097612e8495ac0648a212ec25d081210fc9828399225a55a4138913f1efa44e492e968c854b102421f87050aee15d409c425d84ba10e4982950707f245d494a814513a5097631d84390732457c11b930509ba17ec2b39657260649740a28e4d2272274c39784bd054a0974443888511220b9c17b8861221a2044681961b13ae499c8078f37200e3f34a008fdd1ffa013459081fb1ba212549628da51731499e76e92671621340e21484692a0a13322b3cb610e5e221c42788612ada32142b387091a062d9aab6cb312a862d9a2b3c39908724c149ca85cb04be373c9e08159097a1c1c49d82a504ba159c30f55638ba2293aaacc27f06ee0b92a97c2a52a5d555ea3f8930aaa31cdc5c0554f871a27c214ccc7b0e1e32142b9857f025e45ec1c6901e826304c414c46ef8d124a2a2e8c1671666088c5ae86ef26050a663fb816711020f54120833d05321f343af85d10ada1be292ec5dd09a215e492e55438d12478209ec13d006204e2a9fc7410e860c8a145c157029209e62bf828b04f154f65158a0b142154ce25e92e0a61305f470b820309210536140814d261154be178825c9fff))) (q (ReplayFast.packedGroup 6 0x5242035c06b0182059410dc14102a209e20b2c16503b21c4439588870fde4a1412f838f22f604bc18a806b80d60594060821b16c205448ad85731e6e373a10dc21b00d7059403581d9005225a2035c06b12160302035c16500d61c440ec838f0ba245ea035c1650e220304035872b110e22443f7881122163d2c0ec469b862a09dc2b6c2891bb501ae0b2806b19ce1c4439488870fde03042c88f4b196a07642ab918906ae47fa035c1650182052c7a5806b23ba0762116c22d2b99113e5058f09258a0ceca5d416582ca457c060421b9a1a03020b2c44f02ca1c4410d872b111a1dcc060856d0d362c4c2c88b070aae43fcb32941f15d51a6e0a08727029616449f583152a1e4f6a2b6c44f02ca03040a08f7316164c0c09f814f1472400a227d27702cb113ca9381650051113e34d81651bde00a46ce41658d3603040b2844f161a052c6dc8c2e889f086c34d81650ada549a0b4c44f02d20f4a0b2c7110e56221c3f793611d7e05946ce469b8d36086ca418def16121c443958885221a1cdc58b469b84360304014814b0d7a0bfc34d825f00d51a6e388909d26c6254c4a8869b1885162606280d1071509e613c8e1e8437256c2c480c102a2086a4adc58912b649dc582495b8b12256a4c6c729110e1fbc9bb495b960a37bc5994817806a0dec794867d08764aaa34ac3571c191626060858902960c54145930304be427460245898182052c2c480291b72332a2c4c7111bde4d8c12f81490b1115be12f96a68adb1c4439588911022221c3f7910a8ab344a40d044c5862a4cec261c155028628e2223c315267605540a18141147111164ad863287af277c4f8434596422bb4ac98b02850f0b9c194428384f63f1210fc333117908662ab9664831b18bc9a641658e22087a0b1c4e11c81058687e82da82630d1415840c19ba204c471587270c8a03040b18161046e291410c416182c203040988dd10c8a0a2c0b294112599058e0148b18826303040b18b250182058c0b08c990262504439488911022221c4278a8d0446324c014847506ae166c994416381820a0c5908283031a04c40608dd102c250443948887109e4e544488811111a1dcc4308b2302c62bb4522802708ea0c0496284f90fa62c9a0b1c44505fe50443948887109e4f349ca804d04be13744488811111e1dd4430888d148a058c341847508e204bc1ab8333247a22e41738687258a37e427c81910fa62a3a141c495031b03040c68b21031a04c40608dd102c250445818b23046e1ca4443884f279a4e54026825f10c2282c2e587270832137444888110fde098474284751fee50c427684f109ea21fc7f894ff1dde37b41c984c318fd063609880c102c2504439488870fde0a0c0c6802885072fd45448c9127b2112c64294312a9e3cba0c6c1612822087a098c0c102c2504462f8c6107ae04c424a8b1882631ca4443884f18ba4e5412f886117da52943558b188183374406081311c5600a2098c131031a0584060802928221124aa082870e52087c603828319ad087e9148728831b04c40608dd102c25044394888519b2337c01485c91352330c4d5912309ba1fdc3938449050e3e4c20c81d91ede0e3c99e864b09e213d47a983d50ade15b46738f6b0ab23712098c0c100520634060816128221124aa082870262087a141c5cf24cd04c6394888710c2213c09885cf24ce424c53b8c2f2606088c8ca41318e52221c430884f110a489c09842218b9640c210fc729110e218442793470b9e499c8498c22831b030401492bf018337440b0818d043e030411b86450e4e2cc4981867f025e47348e584191c123fda060d4110e52439c32282210b9e08dc322872724ce030420c8dff1fed030632280c0844308dc3938ffb1fee106414194012cf9087e6e8818d0c8a1c9c11b8b1104333fdc0608418831b37440b094110e52223c3ba8b690442086459795630e52223442984c50d2e13744478775110e21844279395279a282c026818c84374c0c598418d831a291a10cc22104362da46e8816128221ca444787750d2a558ca088729111a214c262869709ba223c3ba8885221a221c43087ef109e4e549e68a0b04be013475f84470432087c097930316151a56394888d0ee62bcc0138b570c961cd2110cb6b02c2504410d8b5512d207645b48729110e213c58882208ba304bc9818b60844326345b9421b8442086a2c4d3031809086e0b08dd116d22cdc10d952684431c9c0b08dd116d22cdc10d841928221ca444688530d2e137444388610fde213c9ca93cd1416013475f8221098a08dc7048ff709e213d47f98ded2c5207b40b4817d1e5908860b094110e52221c3f7884f279a3afc584421b8ba22cbc59984dd28221ca44438861109e4e549e68a0b009a291c394888d10a6131434b888f0eea06360b38b31260604bc40b818d0442086c2c445d1a8223acc34a8a4f0e52223c3ba85d08d2b5044394888d10a6131413d869709ba223c3ba8885221a221c430884f272a4f34505804d043e111e39b8a58843f111c10cc167102e063410c821f0b1113162e78695098a1812759c27b09ba50445a882ff0e52221c4279395279a0134446885311222044447877514963ba46e7812f03163acc0c846978b9e1a5ca8c4eb38b9e4f6423a844d079a37e43438606966f2cdc75981d923962d5409781612822) (q (ReplayFast.packedGroup 6 0x646f1863b1c2a4c1421c839905520cfc2078dcf028a05642058709064a104447882df237a13cc277851f0c422dcc77b48f180d635347068923085a13e417388f11ef138265b994a71dee5aec0e7d2e5039d102e25e92e11c12102a154c2a90696384270ac33f082200643ac84392405384621684691c1f10b410584329c1b40049514df981be0ac26a6c10b25464ccc1c54d4799ba32542288d7e9947037c4d193b491e335346fc88f11cae328c0b38d469bf32b846f78e5515a935366a68df915d13826a5381ce9bf3059c6554def95c22b943448ae89bc70cfc208840f0b2d372698291392849371e9b492050dc5371697294f09b673b8c8b9486f89de21ba128c5e304a136762798524867f10e419f423984723c2a6a4c5251a0742442914c5fa1be578c1c54251831e094404a8a4e878b37b41e28fee96e7037c8ac92b8939b071c2bc85110b4d268e06f901a8cc319c4989465d8b92181499285ec84db4f5c6de426b9346393a002c26b000a09b22eec6391d9d0cfe753833e877f032c06686b884a30bac0c786610cba034412843758bba0dd219fd15b067d0d0e25784cf09a219b2098c2e502620b8219fc33f077e192c896828104f609c400c858f260a0e64ab4893b028a273427982c90dce2dcca6c834306aa10b25b9c18f0d4a52624e6d569225a09c49829139067e0efc325827b13992d568048d56939b273439a43bf87320efc0a28019067e163c3ac912d04f609c498291392406536406d80df0b72073c28292e4934b01ac5b24963ac161a9c52748f1994e059c6a443c589c23fc219fd30512c60cfc4d28019073253648968281019602cc1e2837304e223c4a3482e30dae53e24d2c33f00320e64896956929b209c414081452272032c06d80df0166073c2b485050a3d23c6478871f0b2d0e7606f93f8867f258c896828104e20e7419f86711317262c3a3433fa25a09c4140839d0bc224ec00c83990e0e00cc49d89a50a2253ac19f85b90a9e0f2a4d2c033039e036c06e85970e3e1ae41e547bf81b603241c541cf839e4c82192c177064a10ba31bc759240512b683e90ce8033269400c44098bc212b2011c1fd1f710066204801902ae008a2d9d2f1091909462f08a4f04a21ae2011c02308be4c140a28b73050209ec138840915e60acc3df44ad8a0e4a3221fc1dd0a450ed63439514804716cc01142a5aa3e168a011c02306a2163c3928145087e4c145b982710812340c15283b504f60a0431b92e1095a169c2d081cb2a5a317a31bc24916a9008e0a2843f260a2dcc13884091a060d4431b802324ba2d923dfc48d115a1efc3488a45067e0bf2011c145087e4c145b982710812340c1a884d1054a0a0425e84af0a0e008a3dfc7bf091934363a091bd233a149266fc48b21d532667208ff7030e3dba649c18f1519324633a8a8c8b8b155c2e24c7f9df63d9263dc50724d5318633a938b031d317e28e851f0e821a0c49191da96e710248964b6985d61de4868440d96d2103427084e521ad2da686a8e4509c6434a5abce051c620c0471143518b6610241a84b5596aa10fc9c2938129625a323dfd16f0f7d2d561cc843f069a534cb46440d9c8e137c7254351934a10fc1a883c507060404206859695e7495c22f8a479e9e0faa4d5c6750a450d461a889a50b2d0d461a8843f144925a65238db291632bcc7054783830a3da228acdc7135622c46e44351934a165c28a909b0c920d4228ac9a50a2a165a3bcc7830ef10e761ce896890df0b5c15e886e966f000c5584b1da2561d72584c017188a3af4815830520f52bce82484e320992a36b228668949f19a43358097031d103621f840d0eaa125a1a8d43706a1291e9c88f0692b74da425740118022256a522c0cb01b608d2187c30f2971256e70a8e0f09be3842008c01109ca138c82c4011802241923c1c78312b526ae27284e11f05248e729851e878b4d9c04281590789242e34489228ebb1d74485944d1c79259e12093832b6925562c390c08a2b4c141528967081a10fc1cc912d2ad244fc7be828104e20514b468d0312aa145428285a10a3e4ba405948f1a60a0e64ab488f10e0617742ef8969a2720efa4adcec71a49254632790d0921750ec9be458da2623c2a28ac5150b1a4b92478c57d0e0d1de63bc8d2091db3b6c6fd46f9828244722e8d3750e5509de18a81410cfe543c82080571bb609dc05980cd01fe144c8a4456d90c2533c784444f8e160f06344968a87374d0425e8d96818319f40604345a58a53bc24e853527bd0596386870f198103061bd82ab0c6a5214195406b80d60594592806b02ca03040a593031911086e12f830c82cb0d14060821b068a01ac39780c102ca00a413c825f1606519c58f427982820c5499d813f029e28e20b2c141110e1fbc13b816504f23c9c09785d72676097c1d88b02868b01ac060834502a2543c6868b2111e6172c0ae839b04be103c1e04345889e01ac0148344889f01ac060856d0e5e2244408844f0e1e2c74387814b2086378c63d84b184be380a227c56d0e5e2244408888710c21fbc427888505fe17445908b0311da23c458f85cb02ba09842c88267163650c42588b1d0df20e4c227876309f220c497292690b5618922e8c14b08924e5c7fe456d8e5e221c4308c5d0b9605748188b1884f315b4ab74165829655aca23950f2606) (ReplayFast.packedGroup 6 0x1c041b74d7b85ea4b3cb40933f13cd260600c8980948f142433a857325ca28641069370930335ec5238b0b2b26427412f898115e9291e6bd88c122e222343b98d890882322c5858e0304be362c5238b229b1745c4442910d111a1dcc8e085bd1da136265768843161535ee6bd85db1aed35ee28488c10cea45c4442910d0e16211438085e10bc64bcc2d5874f089626ac2bf843700aa201206bc75701ad35de2b98d4da89e4bcc34294e48d630bd445486b11c21351e2d68b4e9a834ca478d884c9a1b0164677d25b02b5205e1d2881699d74b3c8bb8dca99d3176c6cb468fa13a0e3c8f092fd194a11446d691410d1e07f4a2d935a99c719c431a91fc995717248314ca78d163b7a651c3850c6a471a40bc5e32d6d00b6016881691df11244774923a60e574a2efc5df124531963828f3298bf050c6e04bf180c236ea4fcd39713f128f600c9252903b10f451e45b58b264faa063c095018d0dbe40e85b506dd2056049881497cf07bc9a84b9981de2fc25b9c0fd17312d661738948948f0bd4ad14a3b8cee0bd49688e8123462a3251cc6fb02e228e24e9c39f1e7e10ba4dac1ad260526c698189a79e4e165a4d2c2a32d6d130e38084c30afd262e7bf8178881f0e7c21b845f265a0d2c207492387425b0247ad3a923de0faa478c2110999225e17d89f2908b14243e3d44f0cda1ab62a1851c826b09049c181348d2f275c2924617a6da4b7a1fcc5db11e90aa628180e0849f093c9524281825e05a213bc7010ccd09c61388c810e323272138c71b0e3a35020b4d30304ed05167e68f43030e381209ccda1112d006600c8f8f0872006494a827107f245d4b348399028a0aa414093051e6244fc08e81390a0a16840b492e92a5a3d720a2c019087259a494a827107f205148ba461585ea0a0a2b6c5e10051149e06280848a2b130432e44958a4e2f9a208d04100aa5924059851d019a3d22207ca47085d1036353866887770acc15c86e482b30564b0543b7806e144476b43b3928e269c0f0439598be0b921bad66523063c5a19fc28f064b1724303427b8a9e19b2134c68b2985073e36081a98aa215b20acc7012ab505263a88b62828b10e49828159227219d44c5412d86ae2d62089c2231675006609681b5025a051413d8dcf260a44e40a4839902260cfc208801903521f4a00cc12d028a09ec6e793052272006419f8411076e01ac08984390cfa0524a2f86d72a362d92096c495025906a639286ea825b052400c812d03520e6421c968f01ba328c2a4854f0062073a0d4c019022619c421c812d07321aa470886630e8e1b4428e412d822604b41ba81490e6904b619f8411003209a4207843907320c940d483bb04e2543c6e4812d134906a619f801904d2044c0d4837502920e6421c93051b9e0e541d982df21be1b64a7c43b3a1fa0eca1cad469194605a49a541a9859a36640d48dce84d30cfc982884504d2044a1bac33f0822006420781130292192c16782c305b209a41ba8399070e10e436b8dcf02b201ac19294f9016640045a580110a2a10341e68b28870f4c5c99b92e486eb006419f841102260b3c13489a485530d340b4968c84d319c413442838866383cb4642699b9e10e498293c102b2293c0c782fb0cce141c89c4149822609a41418269029200a2134c11300320524035833f082218d41cc8439260a378c134827b06f619f40a28dcf0656015490a8fff2272185c30a83750a0a2d92134c113029218d41cc843900320aa413486ad1c2228746e7867b0e8e343493642699bc6044c31a80190732052421c82a90c421344035833f081e0c94982841104d20eec4e9812d16c909a66f18113070e373c0ac80b304bb19ecb3c416981b60bf4707414982260cfc352967f1bc60e1c12e8dcf02d20cfc08986a51bc6052412ec635058e48520b4c159016659ea0a2c2f104b9044e904814500323854035833f082241f4478825d05ce044c6c48d831af633ac6538d8d0e2650f2089c019067e10446f181451c2a23c412e82e705fe01ac83e84dd0752248c6c58d87147e35fc51d8cef1956173ca778fd70e36218c43088510ff6216c43993290d2e181430396650d86013424d852b04820d8413487c70ec24dfc4258113072a05a2491c019067e10440a28e1511e2097417382ff073210e4035907d124626c44da81b516e611445944b738e2639545bd49b5993a360438b943c936335dc6b88c950b9e531c8c8942884bb09ec1cc801904ba0dac91e492380d633a46718cdd18ca26c44da8923113a228442788610ee64ca4874966512d7401436149239c72393c768886108b2115c439896b2cc923c603588f100522dfa478c06b11e200a45c148f180d623c40148b7516f62ca457f94c72286009a478c06b00522cea205c5ab0d0a26621dbc399003209ec17a8dcb06d609721d9c2a11c210c960bb9321041e10ba0a2c145067e0064208895c828b0cfc0a283b3076e0ad414083bb1c2a378c31d840f00324c1489f8177064a2dcc31084d113a604b40e186212276032c0598df10a3d0c9650e8e10828b385401480191c2a10e41cc82a9067e103c6e78325260a01ac2088de30c7617ec26e81450816112c6a3842d05ce382431084d122720bdc27782df0716038c5c188f1046e1d247768fdf1f9e37f479c83cd053523c65bd8b2916fe2e0c2e594f48817)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x245648a86569df74db42904ef7a8063c9c1dc46cb8baa06343654ec78a0a3b1a365c5d504f24abc142893b1bb61b2c79345c58c5e4fb2191d171111e212444c83230b892096390862b0e7e1d044124911873e24442174eef8e4208a47298edfa8960a3276dd36d29f13b3e3458d789d8f15e4a8d952d0b4137f63918dfc916f597445b47e18fc2530a51dd01d2c3909ae1358e7c881b0e7c1bd867d23ea4b3c97c82f5014a119c75f840c81b30e7c96792f908ca3afc51d837901b13afe2f081c3031e3ca4055946e9ab30e7c22f84371ab13af63a08745092d3acea8391aa9d4f508c9f346c79e9e0a92128c67504a21b1a742c1552605094650c81c504a1145613285149ca71c8446ac7010e0a2352478cf4f11e23852369c5730da5392e97589f29c8f18ec1558723003a01f4a9182e10e0a512a722c39f259d26b639182ab135908665dd8265183d003600682189c6316b449344bd8e461c0c25e92bb27ed388e8958522801b201c006496588761852016c02d006d1b1e979944f2caa2864974820d12c911ce5b18b3116162bd41ae93cf101621cc23985c30d8d387e31d960c9c2b15cc1524e0d85c2067c1f5427b8cea4bcc284827a9c1301641464dfda586046ca9147e18d0a1f826f8c70b241526961cf89a49bc715cc98191c318a23c9a4d6c6351359373e338840c9b931b642904dc1812a02441934dbb815e376a6d0c2f12901256e34185252566140cacc407b80f6256a116c14b0459073e34481ce9b33036c06e86ba92b702bc0a7805a8d970f2c283895a8b6b102428383130a45159622f88b4874302547d2422980620e841519522828f1b84172413b828e1b2c2b087270b2e05840a386cb02761b4497a413b82c21ab403581470d9633c42b2856102761c042da413b827608a41544c93887a19d4a3e8d95133104ee21e813a8d970584356806b1b2a19d4a3e81470d96324a6cac6750a0e1472365c6ad00d6051c0b0867528fa4bd467886cb079627cc44b85e32691324eaa9843d19e2273c44b8e10963b2c7428e4c6181161e4a13dc27b0ccd2bb63ac9560944f141c01b4975a36e3e12451c1c3149d051e35687270eb201ac33a930d02c104ee0a3813b16e51ab600c821c8c4f158c8c041e58c4e13b430f41a98d1224c448581a9113904ee0e1813b03c90bce33a85030d5908760b082f3046208ac10e86832ad6511caae853d1be60db43ce93bc85e7058410e932b0286110c1bf96070e5e221cab588a30a0e00dc1798d949147511cab5853d09f24cac09780b121d6581c43081bf06da4ef431982e704be4b1477081d8843b0584221958b02c2087422180292ca21204af588a30e02178497589989147594424095eb046208ac22182a9144e0a7c28395fb12ea0a621a1cb9d010908760b0844306fe581c393821d005259444608aeb133215d4283834327d50dfe0aa88a2843b0584b03844b043a31840148a4708c6176c576872f229e10a444393490d0a1ffc1bf8c39071e4e3cade93ca98c30584b0384430e4e1c9401496511182118463088a303ca10a40e18c9298c3050c0aa818f19220bec21282499276092210ec1612c0e110c0a5859125f6051c0f2821d014e366401488c1038631845764d9982c2110c0a581e50852051c2c880291182070c2308c611921008e6cc80231e3936660fb81f91ed9365e280851e9b2b0ddc9de4b9d820a46025b9c3cb26920bec01b4aeda3460aa20a3c1471145289e33a928d144e1472575c5e30bc21c0c33a95fb1c3a199429142a98cea4d24333879d055126664cc8a1286ff0dfc5ff4815829e59249e146d3a5e6451c89080ff2785058600c81608d1f43643019056878310ec17a88f30d6210241d38f2882c3058403583c10da620540b0806b213a097c34788f388760bd46e5946f0812024405789cf0532268c5b9468fab261c443958891102222143fb910d0d1e2bba40ac7110e5622444088885221a2c1458b8b13194a3d7ca39835d0d0a2c3c4548aea8da72c0c0b0959300d62c645768b2b11e60bd48b88e030812224412f88111b191a3e58088e715fa51cc34743c1878205840358b9d161659fca0886d3089620543b883571b96097c84e8b1e902b0f045ce8161161601ac369844b102a36546334815a83a2262369c2f5081210ec3f992cf08621b4c40a4d95ac2a42726c6d46f19d602bc4e74b9d82c20f044f1806a88173d7c2058dac96fb0bd470843c196fa0f045804b7d82c201ac5ce8af516fa01aa5cec84316162df69c985731059266617d8298897716ac4cc43c1ab262c5a0b0c01902c20f043888b2a8783058425d83c10b961cac44387ef286221fc1c78b2a897705845be84bb02c22c5c6ca8e0293c74e4c1b744bb87820584ac98b008783058458b437fab262e720b0c0190e1605848b8888707821104446868311b6172c3f7888506fe2c4c593838f2b010dfe220868306fe22e434284bb0dae55e20b0c01902c12606982868313c64c141cc8351088215742b189e72c365432191c44b28f105864c081d91302363459240838826020c1bb8441064652ac0b04d8da2e2221c3f78b611b13001c8ae49e3aa3654a21e0c46b1302230400c9171111a1dcc4438861109e0f0457d8afd0b96278c9ca43c1a2e2221c427870b1086076458985cb07824e523d2c68511510dbe28496590f4a) (ReplayFast.packedGroup 6 0x223443087730d06091431a8cf90d121b0446d88471e11091667d96b519e6324415587230c42544c895922b247505c667b8019182217ec4e08deb195a33f43fc8cf30b963bac67c868902e2097c13384bd18d20e3c38b8451298e3acc72a889d066e1fbc430887f0f9a457478484a3022a091225ec71f0c721014155802305c2187c0cf958282e333f46f58cad0e3e18e400c8c11138245846348877080a0aac3a1902f0046187c0b884bd167d3bae45d8eee8ff333f46f58cad0e3e18e467b80191822174c73294350c3e2eb4634828f071e11448a08eb30ff233e43f78eeb25093bbe0148b3e9dd7097c13291cf19e53ace38b955707a13a9eb658eea972b2fbc1328b948a4f006c2934e998e5645c43868d1a9ca710ec17a91789c8f273c21a49b58b2e26d42d84dd580ca023c29887969b570cc4a3b4c5f98be32443918c609b37380c7f64c6198be3244393867b18c21c04aae8bb10afd3246356806a98c318d41558c910e0a15cc7c48c610fa5324633d955d0e0e3acc9f54c61a9c2487262fc9ad02752c263ce843d012a2c249b68f73037e5a444824b098cf651f47b9890493eb1d4c97a495b8ce21b92482c24d00320a323f3c67510891b4e17a867708760dac1bb8a8d0e063842350c43b0baa557c17a8e5108120a644e7835516f91a56132801917f9185636c95988adb183c9b4455b89be156a239c81309710f963d387610b0e14dcb0c8368878b0104039837d01da3f621cad3d7077e3a6435c431b83d63ccc0f442b7a7ae3c2a11dc4d909ae0334b1941959476135a02dc2030d8d008e01185971ca61c8402d831b0afd016e11d85970e42008c02d819500a2407482e423b8f8e008c2cb872104760adc18dc143073e548a15bce53063611247bb82b686374ac477782db0f7e3a9c24f92a301fa585a11dc7c70046165c72992b10e420e5411d901d078a0c6c794913d12090c6e2cb82e105b61ce434191130636256c82043c58e4208a49588e0905b61efc034941480b7016c2cb439591e20adeac194408477165c011805b9ca615fa011c0232562165a011c05b004504f60c48ff480b7165c39082a705461a0c02d873f0e860e5411d82bd056e04f21cac5970e4223bc0aa81430d2a00da11dc2ab0b2e016c390873f0e8656ac11d857d072a5894a9683c51e5244f4723934f0c290f16b12868305560a9c172850b1cfe37cc68180550622056c3358e46872b56ac2cb87210d06149402a815b1faa279497c8e4684770a8c11d827d1bb5016e15585970e420a8c15f82b90c660e5402d868313e9016e02a893b00b6056a1cac2b9058a08ee1518dbb18bd016e6e58e468047008c02d40798e8654d40f482011e81016e02d93e30b2e1c8439f874100f25844292407980b64f8c2cb87210e7e1d041518ddb0a4a01e4681405b8b2e1c8439f8741054e0a8c3e3805b04763824172838b0216460211dc7210e7e1d0c15582a70afe0e7c0148f4d12221c042148c9080b70a9c15187c70e421cfc3a0805b1c120e5202dc7210e7e1d0c3a087c7046e0a8c02d8f3d1b3616c429296251baa36aca7890cc80b70a9c15182e5071603f462f402385720b1415180231276016c051c1550475016e3e382a312760aac32782b9057e0b14153857d0ae616c439087052d121c0402d873901460f141a592030836108cb35806701ba07b4b1286b90eba311471f908b218e433c7dc805f18c10f1611b85b107ca32441f78dab05d63cfc93e94f10eba0f1429e86a116210f961cf8f4f07c9008e155864f28820a8c3e380230ada392a011c2ab0c9e1c841cf968928820ae415f82c505461f1cad585e50da619d42bf80230cca26ac02a964c804716c41cf847300aa095cb2491851faa0efc3ae8069004631143f3908b218e433c7d5879288e71c8409785b10cea1494b12806907de112c5848237078a11cc7954f1b8a861ae2723c3a322a51f1e3e3850d8326143416282b726bd14360c9850d07fa1914aac83fd1e35143628681929c3f0ddca504c5f80b6376a286d6b30b2d064e0c983fd0a1a0af457947c787fa2bca286c3fd1e96064c286845f07fa12347c983fd091a59c492b450d80fa376c15184cf91aa15fa0c9cf4b07fa064c39182ab1c3e18ec114837705c2391c146419387fa2bcc7bc8193057e0a8c7a583fd24ae117c21b89111e9e1bec28681bf099d14361fe8377081e117c92b83852b3a44143a087c701ba072c286866c8f8f0e1451a968d0a1e1f1a267c155028600dc1b8838307fa28d403484cf2a92317c6f984f69ef30ff422f84371dc6244246ac6fd11a9064e22f819289b713c429244ad85d616c49d084ac83270ff424684db247e064c1f544db87fa12347bf8f4b1efa0ff47bc966b054e552c2468f831f1e136c7c9c1d124ad136e898901d234a136c27b4f8f87fa3de4b374f83857215fc73981dd226226127bec3fd091a3df47bfc20124ad3df61fe848d1ef259ac2bf91a1054e552c34b4f7987fa12341018179024e064e0c9857e9ecb00c400e828c9ebb412429b904e9bab37540bc4f4b9ab2165a79fc5b105d61de462290ce9a8f351c5b34f398c561cfa79bc3550dc91a56ab5839f0dd50c8e34a83229e67080424f4f2f9e26481428e4f1d8e5222343b983749e3746bc2074f078cf2190476294b3280600da77bc5d51519176677b85d92699)) (q (ReplayFast.packedGroup 6 0x8cc1cf95fd0032117c159c9190f8d08ce92b839f2bfa0ff400c932d05f2117c159805b891a016c7f4850d0466140c724405ba65a0be492b8f0f0b3e143c02d82331c910ace1fe839f2bfa495c22f82b302e72bcc1f581731e1e143c51a46d3a65a197c9e8423184620382362c15512751ac63ab895a8cbb0dd40ec45859cee281225ec25f0b090f4e10989bc82e32d241e98d23097a32dc1a8865d02e2000a32ecb49183a17ce49180288ae358eca5644bd87a611ac3ac84bc85331754728843b06de0bd4968965918f60a644e795c725f235ec74086b1221233a21e9c593155e15c465b83d31a4a45ac404910d23be004a1e9cd2507a631cc2288cb70ae31d5425ec957169111d62258e9287a7112c2028593073e1c841f788f11a090d6e38f8f3885d31c5c1e8947f22d90a1e1c78451265d05c6692870b0e56221c14381711a2d0a1e692870b0e56221c6878c1b10862edc4e882870bb602c408c825f1dc204bc722968123ea262499542879a4a1c2c395888710c2213c6878c1b10862edc9138d1c82e3343c6928c1b10862edc43085fb0b9205c43bc8d1d1c52195c12f828682e3343c6928c1b10862edc08c825f1ea63b841c6812f259e11944774119816251ba009c35b02e232b408c8cf32bde2cfc0098171195a1d5408c90b919e5004e67c8cfd19f6004c6c58cf482e305c467e42918baa57420b8c01319ea05c4345869319f233dc08c8cf3048b19048b241718026531408c8cf302e24584634824519f20a4467d82e908964e9c1ae8bad1f8e101413f86c485d305c48b08c69048a33e41cf83d3259e2eb4a6188730fba43ec17382e887a705c48b08c69048a33e41488cfb0e420464679801305d65a9420287431a5a09fc8174291873e004c67a91710ffe2234225877329862eb4b648e4505ce4b2c67b424582e2004ca62811919e6091467d8f73017e1cac44387ef076204bc0b483c3188909160b8916111f905c600994c5023233cc12f8171048a1d349d3889d10c20a4467c8e3b23f2171c32b8cf685230d5c0098cf506ba43a45d68cf70d0210ec148424582e2004ca628cf508961144634824507a633e41ae8bad27de391467b90e910ae228459f874b038e31121e9c25f023249fc679424588a231a42258171023233cc1228bad1c8a33dc1e98cf91ee62cfa1e9c01319ea5314874886710ae204445084750b7e1d2a122c3d308a231a4225825f023233cc17f8245097a33e42b888691ddd15c6321921319f512f61cf91f91c760d2c37d83dfa43e274a1e9c45118d20e7c22582e9885a091621e8b3e82e3097c00994c5023233cc1738171274e112c2288c69073e10b43a196a519f64d7c909864119f105c6173825f06ae0c045d686812ce904b620a82e8823304b467b8119175a09940b894e318d105c61cf8170823304b467b84bd195a091467b8c69192233ec749844b02310ba6324896882330e3c17f801319ea33f434994c50b9226fc4dd874d1caa510c44e889f10fe1fec25183d307a20464149829505d21f64410876307be099c32e44bd825a33dc0098cf519fa1a4ca6285c9137e26ec1228c6908a20e3c8b08f5f28860984133889d0fde21fc8ae8115094615c2122c43b002633f4a628cf5073e091467d94cd0e55091621d801319fa531467a85c925621c842028cf9048a228434188da848b0e7c34989311c72112c43188b510b657020b8ccfd002633d42e48e2919f64ac43908405076633e2096c01319fa531467a85c9025a33ec4218bad048a51c499a412d99fa05c465682450ce24ac43a9864918d2114425e8bad04ca45840969262897b4cd492f88ba848b33f40b88cad002633d467c868b07022eb412283570da61b0c7228871089639a21c0d5bd070109160098cf519fa1a2c6e5825f22c2251c634844b1c8905c667e801319ea10dc0b88cfb0eaa105406b8cf9140a097c1328bad2b6e1b4c6e5417199fa0ea410e88432b6e2eb2009c4bd002637ac6564013897a09144e0801318d200641fc40138be633e41228cfd19e605c434285fb137e26ec009835b80323042009cf5f114a204444f87fb113a1fbc2289161071e457497e846f08e20984133914123c607c4ab3810f06b61ea4009875e8ff3101492144bd848a33f42f984bd02e21a1467d800305561c8c3ff844b073e10ec95689d28be712f41228cfd19e605c434286a519ee17cc67d870b19221ffc395844b110e2184a77861f85ce0e7cb6445f3897a5b1459f44bd848a33f467981710d0a2eb400c8c1104ca12f46349161195a1ab46f58cfa897b2eb400c8c11048a33cc67e89c1108633ec1fcc4050b26008a122c5c51cca2eb43148cf9048a33ec6f58cad18d218bc2e985f306ba0064608825f284233f2122cc6900325ad48ee8c1082e30fe467c8629048a33ec679813b07f233e44d6817087f3091467d801918220fe45d684bd2b2633ca25ed43500323044634838f097a221c3f783ab04be5ad225ec24519f645c467e43f982e219dc73286bd048a33ec0b880030e460aac1fc43378bb643bc89591c4848b05c47538cf319fa1c7c2ed8019182218e46f585dd0c3e32b489582ab256e43bc634867719f228b45d64171803230440b88cfb048a0cdc6799435213a31a219bccf70b9638a467e424582e233ec67b80191822097cb5a8cf304ca33f45d69171110e) (q (ReplayFast.packedGroup 6 0x4249d984dd0ada4142084c53520a604140848fd301fe3a9408588012b663b9c3e784e90ada0b8a400c1f503e6413c96990448f9f41243c087c50a7214d482981051c16017c0848fd301fe3a94085903f01c603243e78f5d25a6411423682268f9f1dec0448a21208a4b4c82783e51e8e06660cc80688a73041470581091fa603243e74535820a382c07f8ea5007604247e980e31002413c29a93b30a7201cc3f3c1812d620624a068ee68a7314d482485391002413c085903f066a0414705805f01fe3a9404481091fa6038c3bd87e7109607bc7ce45359002413c085903f066a0414705805f01fe3a9401d81091fa613a4422912b209614d444a8f9d0fce4a1a400c10b207e0cd40828e0b00be03fc752803b011204247e980e3019214ec0fa88350efe414427888012766465c422c10502120334064818124de5ac2400ce0b1fa6419c3e7c1812d6206243e747e78efa1e243bd810b207e0414705805f01fe3a9401d808902123f4c07187e71442411404d8303085240f23f3c5352096167489947cf80d23b9a3d7c5cb016214942a888b68ecf097c8fc47638e36114434593a689ff1a24ad484fe8da70bac868448b838e0bd424546b59082170c6d4457b838a15ec50c46b1895600a2340c6890c664ef412f82e72d2a395488088628c2f097c1ae94208b3f3bc430b450d96722952256c68125ad0a669838298836306c411b425184a22dd2245c89b1b21094612884ab1ab909460148251087a288c0588d5d038e15cc4ef95d908660bc4725448385e20bec0144251918209421aac2ef064d09465ba825108820d540df822b21e911f64eb944688c319dc96782f50e062a321aac3551aba27c40e3870505490d566c1825106aa3274225846108c6361c38b847d1ae2120c6c09187126222843b98b75095a0b9c72b848b1da63462245c4f91446122a256d19f04a1122e4eb94da89071a0417a8ef688fb11841288a2308fa19dc17a8a8d0e0644d475f8b7488fb360c6c38355193a1c5c225846b1b02461c23bc93111421dcc72a94e912d6242a1dbc1cd076d09465ba8d5d293600a42b992eb04a10d561fe805b24ae445c25681c716e9054e5be92cf06aa054a1ead0cf12aa3dc21e7cecb183d0d8e24e9439275a0272150c5412375095615082551c210a9e33e892484d72e145c89141170d08f600c826b054e310c11e8403027508f600c826b18960a3c11e82a718861c3415a872b111a214c1928c0f05760b0c54082230d0a1c3439588911022303c1b18c551b4a2e443198b1686c71c9c83a86e6854f0ad4161935e84d7006411e82bb05820ad4161828f04d60f6c1ec82a705460d8c00c870b0e5622344298e7d03b20f3c192868b0d0a006433a83cb07aa557458992930dce10bc9b681cb16150f5667880a314250f3e4348c2f13e22c321b1c019186227c4587426b8e161cac44287f7051e43f4035886904d630ec5fb8c0902c245041c6843d292d09ae035886921fa1c2c39588850fee4434147826b0ce204ec6038bf51ebe4504342838d252619a42f1946884d704ec6038bf528e630fa11ec2b505860ff413586ad26be08f2180c01f226d09ae00c841507aa2e3c13583fd082629fc87e846b05760b0415a82c316ae0c041e7843706c50c0687e8b8f1d5629fc235848323420c040c2836286033b9477983011df10d8e23e848b06c611dc7ab448b88ee3d8223ecf4308ef05dc21843d587fa43f415d82b5248109ae20a801907fa43f415d82b5051e112c23b83d5171e09ac62b43d588260ff4b56803123ae11f420a801914fe43f423582bb05820ad4161814516ae14341e7c48b030e2d5a135cc49245a39d40ec826b18a508f61fe90fd082a0aec16082b505860a3c00c8c3b18822fd41e78c3f07aa095411e8c428a1b3d5c1b18f60879f0b0c16083fd0d5a43f420a841308d60aec15a86bd0eae0f3c245848324f108f6a49823c87ab1ab461d90fd08d60a3c1588353188645c444688531cfa07643588c3f0d16428c738908306c640ea1e7d0fd051e00641ea932726be30fc53b8bf51cea2e345ab81870e5222143fb83ce87ab314ca5b8c40879f0f541e7838d2925122e6fd8fcd1fd60d8c7f142bd8d6a1eba159c2b305ae0af4164902d20a2224c86842b39c86180c72082bf1c150aa632884fc84671d9c40f41738052016e33a817300b60e7cafe89c5222e4cb417c845f15d6199c78d8c9282e70ff422f82332a96123402d83fd073e57f44e29117265a0be4154866702e625f415942a99e360aca119c23300b610dc1cf95fd265a0be4154950512de0ace33a851c85530ff492b845f219a0afc1f582a91e1d08ce21b82330916480a154c05b07fa271488b81730fcd08ce2d5805b07fa10dc4e29117265a0be422f84910e8205cc3338f1b0a3905ce38086fb0b423c4202dc3fd138a445c996925708be11ac32f8665053e1b4c23d82330552016c24582b30a1a016c15483fd073e57f492b845f02e514361e382bf057a43448568ff71c8221140ff920701da3c3c3e78c9923663dba159c3c72156433c8158ff503e60d0422d880123aa51dc82782bf2199016e1549257073e57f41fe8019265a0be422f805a85530e7cafe801908be0acc92b81bf073e57f49969117053e19941c182a884671b4c99695b7086e08cc286848b05964fdc8b289048a1b) (ReplayFast.packedGroup 6 0x1d0c3a0803b21b63c2a01dc53d087e44c2004c0091d4a087c7058045209a02f47e9818100c200ec11a92370406413c7a3810709ba13a48248f5d208e161c0814107817a3f4c0308181008a413401d8235046e2304b12403b817a3f4c022904d00123a9410f8e0b007603940c281df208e436c08384dd26ad041e0048ea5043e382c01d80e5008a413403091210ad2413c29e8106830b02f47e98045209a087c7058ee7030a3d1c8da8443043e382c77381851e8e00240c081e915e605da10fc045209a02f47e9818100c213cc8ce9367025304a42cb8db3056e07763aa8956825308d411b9625288a165a004c045209a02f47e98129015a00248938e0a8013011482685172096146c05e8fd30252074c7ce81dd1dce04440c081851e8e46d425c8425090212148279045207e14cc19980ef001104a605e8fd30302018411a83671c16017c022904d208e02f47e9818103da0804103820504063e7482790451e8e022c0c28ee7253e40fc28b80ef0666412c24e85330f2a50e2022c3f1025241240328045017a3f4c0c08061046a08dc0f68201040e08142358f9d209e4114045831d237a4a2417f821f207d0c760949049017a3f4c030818107e208d41018f47040e413c2c382011f3a022c102904503da44c411b8a450a56019402285511c1622c407881851dce468418e94ed207e1e4c19990530f2e1ae441084ca87e3011405e8fd30302077477383f11c1606147a38203099e05f2212c203084912e605e8fd30302080c0fc904f084b588409386c70b610fc6022836783020d8e2b693e2825301140c0812909de4f8a094c0450aa202f47e981291dce07cc895923b234104a67059047017a3f4c0c081851e8e080c09481f389da41420b6c98905c504a67a7817d11aa1394895926f0026152c82785a9187901168238ea501d60604030812909ba137c27290491c164144168808505ae4054010903f060e0114243878f20a61fac19a816c82533a940948e0b2c7e1df43c48dc281ff206c07f41299d4a04a40108053202a07cc828434fa41e3d1a0f9c04709ea0b5c81f80450f161e4440c883d0bfa414c243822f209104a60c0812882ff14bc2969053143e413a05ec0bd1e8e06040c1817f1dcd02f605e8e0b030207cc15ec2bd024e15fa15ec56d00c24d9c9f190151d4a414416b903f1116548482241f3830205fe05e8e0b00a204a6030856d010902f610b818100de0624b588ee702360fc482780bd025205ec0bc8dfd01ba1364274809a825301bc82393b32092010407681090efa01d2084c7c9045d041e1b1904a8207126c91184c681ff1e147c240bd80de085c0c48ee72d6206041cf8e4c81371704826407f884a4112030c0ff209a0184827834f0212038c03f8ea5011202f47e98101020e382c81f805f0076040c0948f4703e64a0c7ce85af02fe026c822898f0f0d07ce40087ba82ff109c1a74129824a483a081c061209e0d3c0fc81fd03fe3e747a3904507c64ce205ec0ff209a01842e0904e80ff03fc8268061209e03ec2e08fd280c30d3c08480ff209a1a8c7e981f3208e01fc70587e7078a01043bd877d0f6e1e240308f9d1b86474c15e8ea480c3411c08480ff0d4601fc3f38e0b078a1dec4098061069e413409480bd097101fe82380ff209a03e4752834f0d463f4c0f98dc30f0e1edc03f817f084e3d1c9418f9c80ff03fc82680f91d4a411c6e1878d0f8a040c81f8061069e1a8c7e981f30e061bfc08480e301924114246883508da01fc597822700ce23d47a381671631018635180ff00c20d9c07c949d23010d9e0308f9d208e0d3c3518fd303e6042407f904d1c161f9c1e280411b6a1dec8e98ea50f6e0af607e903f08da41140bf81bb022e3d1a030d04701fe41340308e0b0fce36d40538ea480c3411c1a786a31fa607cc38186ff021203fc82680e30192040c07c903f1d4a011c6e185af0f1a1e3c3c887c50fd620f42fe9053057a41142368333044e0d9c0c0855500ce018404f4835a07e3f4c822848d241907ce0f981f1208a05fc7a347e78d460d3c38186ff0192060403396b08d47411c06680cb0192261475281011c1603fc8268db50192032c06689851d4a040470580c5138640fc1a787030dfe1c140c080671e8e06147739133023e211417f8307202a306489e89cd0051182e23d84b88b5f0d3c38186ff0e0a0c0c2d744b98972412a2d7d6d320791096212903c869f4ba41a7456d89ea41421f8cfd30fce382a1a7c0cd069e412482884ed0ada13641f8860a869f413c41a904b0192032c06680ff209a17047e989851d4a02240808e0b00be041c81f852d0212211c17f83070606405481e834f143a414c32883350d7e1e4c41b85af0d4620ea423c0c90196033407f904d0b823f4c4c28ea50202382c422c10912ea217241ac0ff209a17047e98107207e032406580cd130a3a940808e0b0a5a128441a885d0f0e204c27d48358212032c17f83070606405481e8a1d0ca213f441888018efe3e12030c0611e8d0426828880109ba15b482980ff209a14bc40084dd01c60334064912b208e412c26984e5011e00cc0108e0b2686040c07c93e91fa640fc7528f4702120cd403081f1237d200607f904d20921f3e26f90468a733e746d78f468a6b067c7a34109808a0b4480a40ff81fe04147528e0b0a724a1c29a9053020a)))) (q (q (ReplayFast.packedGroup 6 0x1fc7ce8111008a04da03fc02f01ce412c823849d00763b9c02580f50a6607d4047806100fe15a429f904900ca02ec3cb91eb0f5620643c484b3107e4ecc75286b303be0d1a05dc0ed01e6120203fc03b1dce002403f82091e8e043c28c8ea5017603b40798e0b207e1b641bd81db237902ee01d8ee7021e00bc073904b01ea14cc0fa808f0012469c2c3810280ff01fc01d80b5adaa15fa03fc0f5042e039c01d807f260615fc380961725ea526c35987410da21d4c415866700d64e8203fc02f00763b9c823804b01ce412c07a853303ea023c0048e0b01da465a022c647036d00be0228e0b017613cc030807f20921e7c196853f005e038405a8f9d041641141998341207e39fc82940b5808a382c07a80bb09e6018403f90490f3e0084042819f1e8e039c8259047093a1ef4419943880ff03d401d8587030a0432022c04500de02d49d990510a7e1364307861120a64a841a0833b00fd02d601d904701ea02d4081d0492a1e1e7a05ac00900763b9c02580b500e61dec19680e7209614cc95a83e50bf63d1c083903f02061b5478d4103a0a61a34828810302e102ee05a803b1dce411c02580e72096002405d8f4702d6382c0bf819d20924ecc1f9419d865a018429f879f09b200bc9489051208a183c1a0905282ff00ec77390470096039c82580f50a66002426e80730ef61d8493884e9209105ae05d8f47087e041e0308333065e0cd4822903d20a6025492640bb81760cb4073904b208e127401d8ee7009603d429981f5011e002408795670eca1ea441781071c1607cc752817f207e0cbc0b5903d02060b741898b09237905fe11f80e720960b2480a8243207a0c4415482fc82d7018419a90530a8613cc2b44107a25e1e0410f41038dbe1b3408340f5a09e040c82480f502d61f3c826416b81ea413c0b680e72096040c82484a10a620194047803b1dce01842a08569276607bc82886df0d9a40fc82980f3066a47ac417878909fa20fc32893b11d4a013c36b8317005202ca07ad04f02da039c825810320921284298819d099203d40b580ed01e640fc73f82b282d703d42a080e72096040c82485310942411c0bf87c10f521df401d8ee700960194047800900c201cc70581ef23d60cb40dd8f47021e05ac0fb809105424114226822683ef018407a854101ce05b49bd8568837708440cf93d481eb039c8258103209214c4250904702fe20e43be819d0992019410b808f001241341e280f50a52382c0dd91eb03df07bc0f8853883771af42fd832d0d1a4c6c829419d81ce412c0819049094214c440f817f905e039c27d904a82db011482380e720960024826905109ea382c091c37d08e61dea081c03b1dce00248238103209a048c2778e0b06fa1dec3db88130c1606dc7ce4129a4ea16c2091c54b0213134c253803b0afd040e2a584e92c59039e0918ea507e258ac0918ea502123f4c01d8ee707e2411c025800901ce040c705412382123f4c28b85c32099043615e8f46821304a47528517208e025c0048061209a0d9c705837d0ef61edc08681232092151408480e11c9207b40dd8f9c821301840048097209a0d9c09190490a8a3c4c89584ed02123d1c8238e0b06fa1dfc06d904d1c1603c402f806102da41140fd82e302fe271c19c903c82130674101817d021248ca091c009208e0d9c705837d0f0a20f43bd87610efe03c402f923503ee3d1c09182031f3a022c1a781f92cb6413a1a7c52b208e025c0308797065a03842a490530d1a156a0fbc52b021a002482383671c160df43bd87a70efe03c402f806106d2413c23d8e831f3a0cb404581f70f2d043601d8ee7021a043c1a74367835e04a41b18ea482074ecc0814129807601841f880530252137489593b28253018401d8ee707e2014c705904700960d9a029d127035e13cc02981288903382c21fd03f05ae4142212c4df0a560da42c387b1104e49c2091c123241d0fceadc807287e3413401d8ee7008600248238db51b86382c3c587a3026e00ec773810f022214e21b3c00902050c763a98635274507ce01d8ee72ace56c43d440e78a2e07cc8238ea50f161e2404480e70f560d9c7ce962306390d9e01d8ee702222f9a18ec31d041a167488f4347aace3d1a18ed04900ca00ec773800900c2413c7ae81f503be47aca92832d1e8e08246f9421f807601c477341f380763b9c28b883f1d49077e2c381851e9e3d1a0c2c5870a6904261a382e2820f414c19a903e8207419c07283f2817b06acab2403b807641348238103017a15b470540bd817a0024020837d0efa1f2411781f32091040e01d904d208e02f400481070356040a083c03b209a411c05e800900c25594081ce0b00820df43be87c9045e12cc824849d2256412a05ec06109be139482490211c1500ee01d8009233a382c8238041020e02f40819049276608bc40d878520ce01cc75280ef253e40fa081c4e90a7e3c2c93c81df118208da05ed047233a382c0308fd301da040c05e93b320a214fc2b485970c624812083d047233a382c03081a70b223f4c08193b320a214fca139204807700ec0d38106807700ec083cfd300c24674705904701da02f408193b320a214fc36d8568820703b405e8041001201cc3be87c9045e12cc82484990f3d02f6020800909ba13a4039904902121df201dc03b008b13c4828403bac22) (q (ReplayFast.packedGroup 6 0x34c35d40078032026c1cf8007272615cc41693030e8600b433d8a7b008a007c02a834d0b3a148a04dc019000e4c0c3ab8753008a01540a7805128aa53e420c86db028d01169c98573105a00b4358867b008a593202ec03125d90116003874303424e4c28485010a0a2fe492489cf085d001e003802d008a05641e181f8808b001c33d93ff005a06f404d81ef008a14045fc859900ba18d43a381f7049e04e40fcd455120907de37f8f3c80bb07bc0228007005a19ec9ff81bd01362fe4280805d0e8e04e479e41f3a4fa50ba02ec24d03a901160f7805d0abe01120f7c67b27fe29ea0dec1bd274a472478341bd8cf600b400382730c8207542b986412806001c142939f0cf6556c4e78f07039a169c21a850104263bc479b859e800f49fc0de800702b319ec28481592d425a0c33583b703961aa4353936d101d017633d851c800f001c33d805d0a39077e34a8c9480bb001c2af867b27fe29ec022c5730251001e0de867b27fe025c2808505034216743a38139000e007c1d290971c8e01141098ef100b904e60d080970cf61bfc21a82131de204e4022805daa5a1ba2003c67b037a4ffc0d0859d25361d1c98685050a02025c016805d0272084c7588435071a1c0c003863503be53e486f930283bf15843cf8e7f2bf1001e33d86350a0a13e496f8db70dca145c2a68685000e0a3c75581df10c6227c0f78f0915ed07be5f2928b1785077e1c487fb075a09aa09cc6350cf6167c77895a680bb480433d93ff034216642828501012e13e4016930d25361c1c1cf83a703be47cc2b0851703de4a64a6491ef0cf604e42d5952d01b63664158805d20262c44a0d8edc80bb2d4c5288ffb0f96017459141ef8a0219ec8f985610a0a025c4d841df8c92192c4d841bd8cf606f4284850503e6077c0f7859924f2107c31a81f70e0e4e142f241f7805a06f428485010cf607cc0ef81ef0b3249e420d81f70c92192c31a85010a1219ec91786e9069654b43928211136a0faa0fbc6490c6a0d2c04a94891de20b549c282111ee907ce211874683bf00b435881bd0a1219ec28281ef0b320754018801f0a0213e40ef86ed0dc647cc34281f3054a4924b0d8e9c83e70d5c12d8259005a0d2c17385b9005a1ac42d595050426084421c84372b4a153403587090e3e07cc3a5889d16f6218432c41f397d6315c7bd8d7e83bf00b435881bd0a1219ec28281ef0b32075417b834b0a0202542b0936d270a077c38f94a30daa165caa2930283bf075412d82590062007c1a58095245e077c37241efa7fe06820efd5050b3225cc21c87072606056c2c989b51c1a1c920eac2fd291237d20dec67b0e8e108c953402d837a4e4c0ea802d03be02c405781db120e04a20efc67b295200b20edc43b0b4e1c14b5f8f30837b10ec33d874706f606f428280970cf63ca421d832b2a7e02bc1788036837b00b428285010b3a025c21d8031003a0e9c4029505086626f417780a91db500b69d281bd23924e942d0857903aa02bc01641d58876540c33d85211b920d549b641bd86de00640d041bb8d121a0c3d741b783fe116a0d7c68908ed067672694d5037906161028a452a62309a0bfc6fb269905de9a68141098505b62ab92bc82d719fc92b845f039605ac76385cc82d719fc14480af1ce504de49186b082474d840ec411180b60762084c1091626258462a810d1869043e393875912ad04362b9857b1aee4bac0c74109962631548b8888710c2213c0ec85f3187e489c014410780aa04740eb815a820711ac002c06b078e0764537870b22e2221c4468885109e21844298773221a00140818a77272a172c0838a790d2639f49b993e50c0a4964329853709425162083c1d9000a296c8b88887109e29bc0358861111a1dcc442910d020629dc9ca85cb089e29f4035872322e2221c5378861111a1dcc442910d000a040c53b8c611485040e52d810314f250d434294c30c5229f2081c1d927ca49642d584f925ca29d2002d171110a44344438861109e01ac0ec839f0876040c002939514ee399471c8a788207172c2e78a771cca29e2002c06b22e22214886888710c20764002868501e9001612f82ff00d60e7c8b8888d10a6221c43083c703b229bc081844b08a65b24173810714f21a4c73e94ef28ee0754002410788761c8c15589d2820745c4442910d0e16076449887ff14fa1a4c1bd8a790e4618d415586e705be13ac31040f5a8a6195c225861e81cf112c0818a6d08a229bc0738701289e03d45394103873e040c53f8573143235347a786fb0bb6552411e83f4820729cc081870114323d3c14e4103a89e03d6342928a81cf19d402d928114fe08746f08a7681771c342e88606813700d4010828c80ff2c9c3458b2280ef097c9874073840a54c2030c451274d014e12583530775012e0bb905529aa168a01ed28f0fde202ca7985bf277500ee9288f84801305b401e8109208e00bc705803d01ce412c004853f02464132017c03b007a00bc7e980e709de06bc9f1851e807700bc7e9803b00c2014a01ec02f1fa600f40d78363005e3f4c01d80611d4a014c1f840458a9e547201ec03b1dce382c01e80e72096412400493b324d220c43bf8076805f03d404d80f503ea039c825803b1dce0024823804b005e011426e84f309d2382c82480ed00e61dfc6ea404580763b9c823804b0012) (ReplayFast.packedGroup 6 0x2ee2165c0030cfe400c2fb85f10c5e0b2c16782b905a21de417580091c86423c85b8041004a0cc400ac77b0efa1ee43e48297002a12d2199c32f06650cde49d945c866719ccaea86cb0b2d0cbe32191650c864d7c1cf96a50e8654dc32187411d8a0ea413f8285005244fc49d8fd4865b000c196817716350cb663b86410c8618bc0b88c751b1631ba189c5bd2381000e001800719fd000e67f8d1302e2004c38a80031a221cac442910d1a26479437794cb23b1000e0018c6d062632c41a889c90b261004011400396860c4c65883c70006077468843138626000c6888c6d003230541c78d1308a2004c0b7859315510c4e235839f139233fc5a180b7038e250c2b994df087a255c45392eb0a0a10cc9c289f285ef0ddc8cf827f12790af631c89b685671d4c25642af8b921a2c44e889f1142213c42d87731cda374c26f86c085531c6c345829c854b216c19f42a18c5617d214ec451075d0a2e202882485131a1c36942018e56221c44687dd0ee6035687d80d52985069e0b986ac81070ddc209844101f61c9c34191ad0106069c2148463040243f416e8235918209e432742018d5a399470a8b5c834f1a0c73980af06ee11048d682f101f6020c20983a1091a08049a182e505b6188c309893b034e1c1ca8789ce8403104c22083770e4e252c24686831ce603ec041828881f70ddc6ac9257138a445c22f83fd2a96123473980fb03a6080411a8591051302bc13c864f26860b920edc1db0152140493e426ba0fe15fa12dc68b2425096662386c2849f403480384e11bf5093612f82652d4e35520efc1df173507962c8858f01ce295c2c8858f01ce055c0f28ae900320014a4d8aa31eaa2afc2d694f315221bcc56541e58b22039c2c786b11595055e0ab80e70b22163c47081e515aa130c10ec67f231507962c8858f02ae00640f280e7157e2b2c0fc8ae10b962ba46f78715278e13e4a6f41e581ce16442c78abf0b5a2ba20abc0e70b22163c52b40e78b22039c0f28a550b220794073815715a6237414584c3000a4cec12f952b26062b220abc59101ce079455e870f0e52221c430884f09ba04ec0ab805b265a2b7c17393cd272a01341a241578b22039c0f28a5502760e7c2c880e703ca08740ab94dd15910876073859103ca2a8409d839f157a1c3c39488911022221c430884f000a564c5348e0304be33ac9138ade83cb16440f287d3043a0064113d5ab043f001c2ac421d8ac20794a23802883cb07942c887d30a122b320f2c6710b22158490d8a4729e222642258c931499039e073821d03ca1af42c88add22fe221c448884f1022087c56b932904be006400295bd14d607bc6e58aa506ae0dac237844b08c1087e8d7821c81cf006410e80e703ca1af42c78591000a2b5cac98a6b03de10ec31b421d8b22087455d821f1572430c55b8c91222a097c15582270497154427984f1280a2102113c591043a087c55c8019000a430c55b959314be511c525421f8b22087400c800515761c348bf8f17110e223427c884f0ee659942a8821f24762adca7d8a5e843b16440f2821d0e1e1ca44468773044e1b042a8824d049600a452c424d8b222b1c52994470d61092e2c88683288e3c74528423f80320012113c59103ca0874571868715b908763878729110e213c0f2858f0b22430c5718ad719224e5412f821d000a0e5c96e8a58843b1af41328a6b138a25720f2c5910e161ca4442910d03ca087410f86ef2996430c56c421f8b222aec33f90c31e3a2ae210ec1e50e161ca4442910d0b224594316821d0baa4794a658685289e2b1210ec5911572291ca788e2e83cb16440f281ff1576291c55a41ff8e161ca4442910d111a1dcc27f41e583fe1c2c3948885221a1af42c785910dde477ca65844b03ca4e4c2b98a4715b23244981925d18a204bc89c800510864b9c533825f0b9a1a0c05792d91ce61d620f2c70b0e52221488691e50d0a532c37785ad03fe16442d88ac7158a19bc2ed8591079619d409d872303ca0abc960821d09e251f4526421d8e46433430e83d9096e1c1c2b5862483ff1c2c3948885221a164455b86ef15a2291c56141478ae6168c98194551fa100160ff8a7d1502051c53880050aae087453c871f0c7229cc7ed871502da45140ec86850cea176c8cc85dd0796134a10eca810e26051c53881ff14fa155c7ed942a84231a2c6558159900e1b02002ca7f03fe29f40028a7702b2290a0a3c1ff14fa163c53f8005028e29da0ffc1ff14850826352833683ff27d453f8f73000a29da07ac73d1fe1039e3169164800b1c9c0ff800503fe1c9c64880f514f207642e580e714fa2a04714825f1945039e0738a5b08822a040ff81d90d060532073c72705fe039c54041ff950222fc521810d14e907e69e185732606041c50c40059502001453f40f583b2172c53f8c9122fe221c4428861221a2a04073869301e907de32b810385ce4cb2073ca7f01ce29bc356810307fa103a081ca7f01ce07bc53740e794fe040c8b88885221a296c53a870b000e042407394ae83df016c35641bd88764eda0acc72f111a1dcc33f88bf2af6130c53c83750bee4abc0ec82851bb6050c9bc8b73222236520a3d0c314f21c34394888d0ee619fc8d7865c827317e42f885d726f1026e4f3927d00d5014e43b8052808b173c48a8604805b1c4c9d3401f81a2))) (q (ReplayFast.packedGroup 6 0x59441cc43f18b261f1a061c3f1145e245c2218a3f005256ec4c38717018622ac51b40c3838e28fc045808f0112023435e86891cae112c05880c308620a7c74b43f18956245a1ccc67f0cea233a0d3c0191805054e1cc81528247564c0d3812305fe00643588c38834f048cac98019162d048e00c81a707e207bc8b88887109e210c3858123067607642f4844f11822c4a0d3c3f105fe069a1f9c4ff03b10fc61f8884322e222344488773102200645828b0b0ea2001c58943f1803233c417f802907b2210c82f889908960fc447f839f02750fc617f884319e200a41ec905f1132112c39381c3037e04ec33a930d19264dac3ac83e58f3a4db21ecc573139a407c97589ce878b58442bf43c38eae19c488c401b80363e6a1b6c36d07410ede05883b68777042c3418d02876f340ca2343af85ee08dc7fb811302c23caa1d0d1ed06550df601b89cf2afd0dae04b8a268227044c52b4369819647c21b3c06320d10d8e26b84d9006a37e21aac01918490d4e51d84d2869f00640844347803202521a0cb6715ea45c444387ef0032417c4218b550cfe05a409783b104be09e42fb833fab561042078ca4104462bba072c0e501e203ac6c940e59bee039474f433ba72a076219cd5bd101621cc3a843338c8605da197c62b02ed0bde00c8418855f1c44963412d880a006406bc58f004503061578e4e80c301840b880c1155a035c122800281af04b454a80c1155a018406b8170825b006417b812d15622acc0308171000a0ccc52e803d065d0cce0308171025a2ac43a980c1155a19c496b432fa5622a0a17bc06102e20304556825f0032001413282f6825b0184096823f1566097c0b880c1155a210c17bd33514b904b600c8e030009018611f806115621af40968003156645c444888111086297459b8e0304be018455880c1155a07bc1cf8ceb152904b60608aad0baa04b4153c25f267504b62f380611562427400a406180c204b46ac8a82825b2acc1e380610eaa030455684151bd62aac0968a5d0cee0bdc22083770b0a000a096c0611bd62aac1a88005071e0304556929d000619cc9404061952a04b45598019000a0a9c0018061155651cc2e4889d113e5654a804061952a0064002812d1566114415380031f922974030835701822ab4454925f1b9501860608aad0e2e1d8c03087a515550a9e0608aad1f8e190c52e82a18c2e21a2096ca83003200140608aad06660ce2060c0c1156504562e982a08183006400282a7152a030409686430bce2324462801508a20e3c19781710d12531c6ad8eb322c222741ae824104be1fbc52e953b22ba171c0248114865f0cbc09685e70032001400a82a7152a030432187530cf20cec34286930dca2aac16391ce867738048b0432f825a179c00c8005002a0a9c54a80c10c860cbc0b8831d22e62aac37d86932462208a197c38f08a21a246ad8eb3097a4582153c0c1025a190c00c80050ca2530420a8deb2d661bfc5558a831566004c349838f2bde05c417582a710da4cdc2d690ce854f0a3c87e94931d6504b6060865100062acc19782a708d637ac0968e9315561de40b8844b0e2611da153cab3067e292446288c90032001455980030b962a5419d826704c20a9c0b8811515060d0422580b7154d0d0600c80051566000c54a82a702e21a2419793a706ae1a0208ac689298e0e3c38b889d0fde218443f915d0caa128c08a9254854f0cec12f8ab3152a0cbc00180c125620dec45d8a830d0a114438b8e5505ce0a9c524433b952a0cbc5598019000a030419d8171256222ec7568a82867f1c54009433b81822a5400c800515661a248b08a83067310144658022865f000c5598019000a030452e8265065e2a5401e8a83256205c43448380865f0064002800304ca2acc0608755082a37ac555832f02e210dc502432f818210dc98f40c1818208fa0ffc25f01f5030652481ff02e23dcc52486511562000c55991710b9632447149593111a097c52e84490cfa0dec06088b90d262aaa0ffcab103fe2aca18ccdb90d610b6686185c485ab016c20742cb8d0616d2161c5e313490ad6b058dce84e3050434d424782821762050d41104e102560848c5281231abc8fb4075812a225a020d55d0d2d00fe3388962805f4c14a84402d82de1bdc24440258e2211443b8401580060cb419983a90cfe0b2c2eb80150c823dcc93f94b3043e4ebc01283190a450096b27867f2c964c4200ac003065a0ccc16585d30cfe0cbc0b8877905d6091c2fc802d002a0b141618e43216e40bc077804d00ea1df43e484b50936127486093172189005600185d3002a009416c802f205e36ac9c18ec101224f8c0278a38804b381c72d8e1b1b5601343e687c9096a126c24e8e63262e399a00ac0ef002a418480c804d00ea1df43e484b509361274835931720d90056198803f2066010400a8024807f00fc0508daa805b000c2e985c7056a0ff420182d505b242648118e33009a1b0c439887510f62184444885b10223a644ea8d271972347c128802d156219546e9845508a6452cafb42b58df6423c15f963d0aca112c0168e990ffe22447618cba805b349c65c802d04a1091e2e9833305d61de4197827f0bde091c86882c72145091e175877902e243441fe82cd056a0ce474c90e31ce241c44438041004a0cc43f7877b048e590219cccb906ba) (q (ReplayFast.packedGroup 6 0x21c18a8ddb02d6074e09d897882d7015c06180870062205c2f185df16e60a3c46c8685017504de442910d0fde030c04383ad025e0c5420387010aee24ec5b986850586020c02b813b12f23d7c50a412b8e0a0e3434c41118106224440887ef0186021c17a84091b1a030c21d808305ea097c1d883ab025e0e3497c92cf1c1e112c2388217265602d2061c0c300ae044477a8a0a822304ac0888a2a825728cc35e8057010611ac3938089011a45c444387dd25b624cc3418759261a243a061c057010611ac0618a0d146645c444387dd02560eec4998923121d04ae0618111800e27da061c0571dea015c041846b00d6030c46c811102564b8c5188a148223015c041846b00d6030c46c8723022228442e9839f25c227ea088c0c311b218a400389ec8187023c04685cf0cb5020e0ed80c3110e218404181111182015c50881ef2a79044600c888710c21fbc3ee81112bde04da0aad449043d04de4af93771305044602d91171456044449b816b13f504460478089011a196c18685cf04be5ad446c408381860444443813702aa015c3568083141a021c1b789ec810704dc44381550d7a021c00c808305320762041c083026e221c0aa88870fde075c0e9897e83af1af4043829883a70a9c942408380ae04dc00c888702aa1104442910d0e0617542e98a3311b2393c225842f1246389c13f8083020e0c520aac0570d5a2184047808d25ee2854491891a826f015c356888710c2023c046813725ee2854430808d21d2236433f90c306a258143f787dd02aa074c48f415581120234186413780ae1ab444387ef0fba0224046813712fe2834499801903b2457476c830c826f015c3568155125e04dc49441d3a50a247209bc1372ca505560e9801902a9074e02b86ad110e1f74044808d061a097c0e988870fba0234044830d04be015c35687ef2c7636244bc41d3ac7627b20aac0570d5a221c3ee8089011a254c10d963a8223015c44388610186055450581d32b26006408841d38186221c427815510c2282c0e981d700ae016c0ec81ff1c05075e043808b011e022447c83f7072e2334b23827504be4ca42f688d90b8e1c8c38381e91f6a3ae40eb8c6483d31c8ca048ecd006d074e02b81ef12650556443815503a6055402d81e91266016c0b589f6846b09fc07d41e9910e016c99687dd00ae1c9c044808d05fe0d2c185830d06ae097c1fe89c52d4e0b7411a82d483a7218402b808d25964b8c51888d882ab016c506812b1429030e1cc8155135e030c490805701120234ac9899f03a6221c3ee830d04be5ad446c92cb2c7626a2095c057011e023470991708187030c0aa89af00ae023c04681d3110e2214430910d13724bdc4d48e4508961ffc727812a83a7015c395870f1329030e1cc896d00ae01ac044808d03a62484061899f0baa0abc3ef82a70619074e02b806b010e074c350899e83a704ec02b415580ae05540e98767133e04ec091892111ee021c20641d39352076c4438861141607a20aac1551352074c0f4c99f0be623da0edc72f00ad074e9ca93151415055647b805702aa267c09189210916266a0aacf7311ed030e044808d2489015e02b8901018623dc0aa88e703a60224046858f11f6001c48992db0fc621eca4a415582aa015c480415580ae246c0aa8573069207a40e9843b25b2030c043808b011200c400e8033074e073440295052642076c39d8e8c83d30d240e992d908761a0c98f80c3010e023c04683fb07b607a41be85cd0b3a10a49dc88a721020f7419488d887f71414a758ec6869310ec0e9931f2392168428283db010e0d24384871311b20f760f489cf2a650f6e02b89128693168402b890f0a0a074c21d931f011e023472b844b0b9a07a605786830b1e5154af28d4883a7015c48b4155810e0dba095c7a511b1015e02b8087025624e450080b11b7257640e3815502860df2095c2ff00ae00a42558a0080af030c02b801907ba0f6c2c98977129a281c09589dd11a20e3c0b7412b92ee11445034057825600a40e982fb073e1c84043805713e600cc124405783d204ac014808700ae58ec2c9812c83d30d240e9879d025600a421e808f011207ac0f484051d72197c367947c86930f741a484050116023c0448fb51d7206fc2c54349825600a40e982fb010e1994362944083a70f74202839f087a10cc0478089011a41dc754909503a641ec046808f20ee0224754851706910f760958029010e0f621edc12b005212ac4cd43bb8112023451592db13510d267f0907886531a2c3438a32853f3f0c7d186031f7906963018e9081fb021c07083c7011602348058fa7130a03e407e83dd07b63762095d5cf2ad606948dc812a834b112498f96510192163c1db412b8162573c224931f2ad659440458089011a04ac7458e9523d207a417a82ef053e44ec1fd8e971d22031c0d284690fa23a3c73d87490b0e27a20d2c08b011251047468f49034a4f5a095c95701620224046812b08521cec754412b9b42573c49196510256032c06f879d005e0ca49de87a106921fcc1fd412b8162573ca23808708fa112498f956b12ae594429e8df3173a23bc1dd8633277a47d402c842b29ee3d2409586eb28821c7c3988733184d0fd622481e783ce13341038e148733006449f40c3818628043aa89571201030e0618019086e1d543a388b311ae) (ReplayFast.packedGroup 6 0xae40598c7c8607006461282cf19824ac415c8c7c85db2f042c982af84a20abc1aa42cf96a6077412882cf1a6a0bb463e80a1131a0d52176c2cf1a6a09441768bc1055e30946df8b5285db248c5a942cf84a2048c5e0844102760ff41bb8d4300b6445c22f8d3d1a7e552c0a642b9871e0ae41d583ad251e097c09783151a690ae611187ef10164eec6a140b38752278405983f1198102ce69f835d0b26163c55c80b300250abe17f89e116a649dc63e84c5005200447b98d3e84d71d0cb52425b81ee14b40ff40bb8d1617241e3872f017638bc12d93450ffe22346d588530ee647546e991c10a5603dc1354225887a26620dbc2ab255a3d3cad2409d8006048c5dd40438cfe1492008c25f05e61f7c43a80d500220b9c184830d06b20d7c0db805b04be0bcc44f8df10e56221c3f783ab07621bd41c88043013906de02d828504e6097c17988750d821a14a1a8d9f06d6026417988751be21cac44387ef076204bc11291c1036e2cf2112cb35036f10f482d409d80b637c4395888d10a6026433983c70aa21afc04e878b0f0e475414b86072c1e50d467289a128a60abc05f401184be0bcc3ef887501aa016cac983c7044a49ac34286c30d820d641af8551059e37c439588870fde0eac1d88391036e0c34021809d0f16475414b8010836f097c17987df10ea035411286850d860d640db40118baa19cc8d785f1002a121c16882b900210b3e33995d5078e00cc2528f2314360b3c168875d002906de02d865104be0bcc44f83c71be21cac443888d0fde214c1d586f507220bb43ec87db23aa200c8c686070606514c0db80be86070b6467242f38712440a000c00106cd0b0e0009072855f00049b742a780022fc214fc0010ed10a6600088bc850300047864275800250fa0afc00102bd09ae0008dcc849300043af422d8002212a10dc0010f2d07fe000879a83d300048e841db80021f920ebc00110f1058e85a8163217d074e08981a581e2048c795419daaf619049d7824702ee1cd42cb416b835a1d720a3d5a104a104dea6b8ba282571c6428a411184ca4e6c94240fd986a2f44ac98d5281f71cac44387ef05020ec2047c35d0d6900360478d6b001a163c684408f811e2d9c07d8bd5022235a407e8d570172097c397909d111a22446478773102205cc3a88cd4822303f47b98d5681fb03ecac98bd481f703ec6ab892316cd03ee70180fb19aa097c5b3863306ae0dec35a8d6881f7380c12f80fb0d59030e8468e7f219102ce2ab8223244100360598d6b0b260032059c0c301662f52061c0c31ad2006461c95931aae3dcc5b340b396ce030c6b4837b001a02cc201822d029655ac9959447277a14f44e5826a81871cbc44687730186335407e8d650222357c0138bd511c62d9a088c0b30e5e22343b980c319aa04446ab8e65286a22bc5ea4111803230e4397888701fa3594430884f272a56f42e5825f17aa1aac5b340fd96ce1af4059872f111a1dcc0618cd51412525406c8bd48167006461c8727001a323c059909d1aae097c13c40c3801a2d9c6f38d6901862d9c6f38d6901fa097c35680b91aad03f600c8c390186427464740c3a65a271402d82e71abe4b2c6b2400d801a518a05cc5710df24cea006c00d19aa02e406187531ad100366998deb1182357c6b4800d1aca237c5b340c388d602e46b492f516cd02e650480b901865a9409640c3880a34cc26e8a090e821ce4096954d0516357c26b8fba8173155c66a8acd04461af469984dd191e059c5b3843d033a255c39d8f6b056e3cb2059c13b1ad5023e00c8c38811b3a1c7ac89ff06063d141638f628117165c03e8dda810f00640c940839c3239843018e7080db01b455180832936295a041ca57010e2b540418ae515d22b84044c1bb0051021e04185f314ad020e00c81f9159501b65658a57087a001c23587590956444c0144057886e0d3201aca4512f9002e33f85f9269a45940bb9403028e1042000c05728da076c00c800b00021f740418089011a247496d895f123a015c09188eb1ee6254a005c0010186020c235801911d6122c4a640018fde000412f83b1025e543c04381110afe4c0c2bb93790015003e33a850305e6199a000c0c302220004b1d800f0a12002e3ee8089011a002a007c0c30fba022404689ab00aa4c0c005c9ed129224a2000c0870fde04ac0618675000200d401985750796141c2f084af0492147430c84e91e5d000604387ef025604444468853018604dc07e82fb1bb6021c061812b01fa0bec01b893b071e002c05c808b011e04bc0a1811d02360ec450c816b2342592405991bd21be461406680011f2e19346ef8fb1030e01b2000c11b023a030c00780010116198c332933b2812074c39185bb1e2623640f4829f03ae06947e08f251f7e37942c387ac83af1bc437a81d70c1107a6041808b07c20f9c7c88fb308da3eb20ebc00b01160a7c78c8f9f1bae3e847c68187084906963018ddd1f2a3c7c4328fae82d7021c06182fb006e0474793808308d6015c393808b0112397c74686630cca0bdc74b92c1281223641f08f13034a3a2207ec38f0dea030c04381d703d203f4805811d031e00dc99d816b03a507a606180870116023c0468fa9251a04740c740fd8186021c281963b03a605ac01b8143023a02cc8c28435019603f20e9c1d300ad075e1c786f500ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac04e928102b205c400a8b9f08762cb465782498162071c0f34159815602743a982ad262610f457840158d1600540c78063035e11542298159261e4ca41c8884d109e0a5c886887323263b44360825b0d8505660ac845308aa018c2e4868b0e26099c13086530f9a1f548ea882704360d84361887310ea21c4427885b221a39b46e98ed1093649c4124858107261ed20acc5c90d161c4c14e89270c0a14b40ac429d8a5614dca1641afa336170cb33418f8b921a2c389860710a6216c45088752b523b42040c081031e05c434581af053a02ac04e9281035e063c0b8808118b20e7c04e8721002a101413283b2853b0e0400a41af81560274940801918021c4c040818f02e21a2c1ae93a708962fbc1cf81af000609ee04e864302ee2c1a0d7c09d0e4205c434587132986101443a82a507d9063e040809d25621d4c97a8b1a810302040d78003003202ac04e8ccf031d020600c809d035e000c15481710ea6172408880810d26076498e843d160d020604e859300c2088c04041af85fe1c4c04e801f02e21a2c14e809d0c8606bc59691650051084e2c9809c835f027432180ab29821bec2f8418fa5023002055c01901561d044ab8b068157063c055874112ae2d32055c68301561d140d78b9f04ca19d433d8cb502e21a249d59395071a1bc442882b2835f02743a281af263e05c20d7c683035e594457841af87021a0c344867500522d1a086c68b070102ae341810d013a0d443a280ab144a0762055c745015602746f5810d0cfe000c5128c71176a333c68a418f8cfe000a086c10d118205c2086c10d0d7a19440558351031e000c60f8c77071e4eac3418bba831f027420a8deb0c862da2086c6bd0ca20274344810d000637ac20a86430da50436055810d06a211ac04e8deb18de305c38b838f275606bc23a8bb2821b172c34486bd0ca202ac1a8846b0e8a1d0404e85fb0e26043422584151d2628143698567091e2e544308357057e4efc361800910ea21c41e4885b0f6a44346e9874b0b02485a086c713035d02ae6ac809c814b02940558e45073e49f497c96810386063a04ec09d00060c3400c810d12462c1a086c09d00060c344918213021a02740018169025e09ec472430d813a0c341e38015003204340148b06861b043404e8003042601ac1a8832d0e221cac443888d110a1fbc3b9910d061a3dcc0b8927707e6307a186cb0710fa05a213dc25f055d0276109810d0e5e22343b9888700320c340b8809d0d0609ec0e78d9b04be11145a3409d8e5e2214886888d0ee6179c0918bb509fe0272186c21302460434186802915e10c36109810d0e5e221c00c8d9b04be0c347e28b46861b21844279227000e2d0213dc72f110e21844278d21244e2d32086c21304f6000c18680190652380c12f83490eb205c400181230e5e22343b986752716480c1a68355021a11245d7435588762bc21a6cbbb088a2d321a4c1ef00050cfeaef80868653251460f8b07021a304a186c27b0006084c09d827b04260c3419482130032000c5838e0304be4cd45784329842609ec1868213000619c40f7839f095633c418a846708ca4db46ca947d00ea4f845d74315887a10bc2168c93037e0f92186c123000509ee10985e7003209ec1e38315061a05c47b98015160d0c36397888d0ee6221c3ee83292c76097c06a830c86531754008933a862b09ec1e385e7002a00642ea95d117110c3602d8c0084f7091413d430ba8e609d213dc0190ce61754aea85e7065a083418588870fde4cec12f8273250a24ecabd827b18250c2e10985e7220e0cb2184d33b050a09cc73c93788567218c44f8e2c84272d2c10981710566000c69383090112347a159c2b31a3e0c262558d06856719442f94213800e341a0f4c1fd0b0e07a2106c2850bed07561d296d682ff32045e38ccf1a71014e33f933b04f20cfc18a401f803e1d4c31e867900a60c0c974952d1281014e00f8213041a033c33c863d1d8a0acc3a9946b03aa500ca598e46803f19e431e801f00a60b1c2fc40538c7a1d4c0bf873e803f1d4c31e801f0cf21bb48ce83b8803f19e431e87530dda007c27494032ae24f7200fc01f012e19e431e87530612014c20b86790c7a3b1400c82b3296624ec005857e803f19e43a98309296618f42f886e50566007c261964c86131d6c1ad40538ea60b8c02982e48607033c06985b885db0c7c2f542b9800e42540d042af84f2165a00fd5d5003d09c658786b1186102ce1aa80b31a6a00f413887f511220ae49af82af09590ae60598d3504fe00f2157c7390e5e0942138c03d016634d4138812f0762097c06bc27926be4b6439c96a70b2d02ce05982510e5e221c427803d01ae0dec5a986330162097c9ca91f51a79035e69f8019184a0b3c66080b304a2380c12f803d0d6a0d5c3198b528167164c05980190bce278420280d6816702cc6a142759ebe36b429d8451071e20443fa877708de11c4942914101e607d413a40b398fa04ec12882cf19820064612803d055e02cc69e94c71a7e5b145a942af859e330401e889d114a1fbc408910b16a502ce1678cc1081634aa01ec355059e330401e8d3f178202cc19c8d34807b350c0598d35055e00646128bc104ca4ac463e82cf007a3302157c0b31a6a2f0412880192b263092059cbc1055e0bb455c8bc106060b3c6608019184a) (ReplayFast.packedGroup 6 0xe3ca7985bf0fe102460148561288d00be0178d55012217cc02c4099887a0e7c93e842d11fe0be40df80e0812301640178d550baa003c501818d0baa19fc35e80898cda141c184402f805e022405f874100b21af40488bd30162511c8fa810b1a0502460a38090805f022405f874100b202443f787dd0d7a280c3138171029205545e98195013202b43ac8a0300b2279c112802f08122d6461b419580b2280c05f815517a61d040b886270a461d640b9866313ce3234456928f186d0556058944723ea37a43ac81bf19bd052602c80bf0e8202240b886270d7a280c0aa8bd302921fca0aac08900b202fc3a081710c4e02443f786bd05fe05543ac8173005e323461b824d250905c62ae95ca82ab02fc3a080590c4e1af4501814993ce1d62044c059001a02246b14147803256f461b409190e6052405f874100b210f40068a03088a2f4c014814709060be40aa86850d160f2c12880910c3605c42a8851721fe334c0ca8df328f6453c0e1837f006d065621e822b1eb505c605f8741140601646d891811c3a49f422589e7191a00646698fc9186d055605f87411406016436094c30aa2334c6d891810a3a02b4283850313ce08920a3c0bf0e82003450180590812051c36094c30aa2334c6d891810a3a02b42818d0a828f1a143458146829302fc3a08059087a21cc0068149004251f49fb80ad2d221544a3d81bf2082148c3608df30d0a1a2c3ce8146829302fc3a08059087a227443985e7001a280c0a48bd3005224142048225139e112c2198e4f0386094452786850e9a530c38b8cd3138a32320a4c0bf0e8200345018059016206ec6b182f523ea10241ab89cf0d864be434288a2817f255c02c4077990a007c645405980322c2c0298077256202fc02c800d163e29341c7845102de2d3a07dc0f303b502fe2c9805280b302fc5984053817e2cc45b2805300b200340e2872f110a44345ae812315ea39144868b4e80b301dc1228053803201dc07d8679275e05540b4964d00b2014a07dc0bf00d61cbc442910d110e21841cf800d2d462d745b0844b02462bd40de814927dd01de07d80bf16622c7c5b1807716ca01ac0558711258e20341488af529161144006407781f62c7c05f8b3116c601dc5b0800d08a206bca63407781f62d8c006801916162c7c1c780bf1662240c228817116ba3f2457a83c111e601dc5af4171817e2cc400c8b0b1f8e190c1508af481f702fc00c839f01f600345b18b0b16ca2cc4390819504262d847228af502e21fe41f78b5f1e1e1a2c1c0842f04d62d72109cb650e4219440b8839f2d79065607d8b63089606545b0800d017e2d945988b4f0dde06be452881122d6164c5264195889602fc5988b63001a065457a835d08de202488691df169d06562338465089602fc5988903001a0e7c97c8e53221200740198ce9035e2d7a0b8c40516c905260db8b5e81f702fc393875901f600645858b5d2b264b6457a40fb817e1c9c3ac84ad15ea1cbc4488811111a1dcc05f8149166102fe1098b650e5e223c424800d01f606543288d47113202fc2258685092605c20cac0fb088208640ca94fd1cde48620cac0fb04262d94397888f1092003444c80bf08961a14249821916c503ee0ca8019049203ec585424984262d9400c825915ea084c5b28249001909665c58123185d065602d81948493210c5ae40fb84262d94006870b003203ec12f80528433065402d821316ca1cbc442910d001a2d3c3778b60842735640cac195038a006458f9277161507160b08b5c832b2d942c98b4f001a16b42d88755032a2c7c0b38437082a4c247b641958b1e16b400180191bd6105456284c1032a42f20c7cd29003e34ba0b8cb610d122d8a055c3c702c2520a04ec5e300620bec1d281d52caa439204ac0f303ea076a030c0610d261a1c6be408184b20252030cecf1ae9005634180b10a0a148a009c0190f8d000e001801500260e7c6808b450ae6407a009c09d0006164cb4b80130e8657d4096401385160272001c09d010237ac0308b2d01020274009832f0005004e0308c5919761c5c055809d087a4c4c0b8818f196a172c34480130b5a4f1c27c94df195d063e030899107b232ba030c019031e2d34030817113ea0272030c18f183e31dc04e8b4d038a4a143f7880b001a164c030916b08960f5a0e2c18f169a071400186bd0156097c10c863306f20eda0e2c081207202720c7c18f0426018411191a90b5a004a0c7c18f163611241248c6a831f25c458d802907b231aa0acc223235102060558159261a02020acc0151a36004c04e8c6f0eaa32cc2288737114a20448b5829c810300545a24017842e064200ac015002e02743aa80ab22322d3200bc019002a005c00689d9197617ec055809d0ae62d34058911b08925b142c992eb2bb20fd403081f90382071411182eb0ef200dc39d83a1093e3fe200bc015169a1ac40064015802e005404080ab013a00645c48bef0e424ac413d840502e2000c7f38c01035e112c45a828f031d005e00a8081015602741e38019250205641e78c01035e05c200ac015010202ac04e825b250205645cf817108a21a2c8cd9161042e097c00b8af128162eba12dc0150102056415280ab1246096c00142a5815602740b89281165a0274228919b27ea0a762c9806084b711241c7930f04be142c1db40158102)) (q (ReplayFast.packedGroup 6 0x216c886832526e60a3c05cc44b1169023e00892b1186a00341558639011e1a1434489b303b1023e00892b1186a18e420280ad0006155c06190d0810f00140068451004a308482f802c807b021c0c0803c810f0094017823e807b00340128019000a417c0ac4025804a00be2c98010804b00bc012803d011e088c0068011071e114405c816f04be0454694402f804a00f40089039005d00960478223004a003413280b9018e021c19c8c8a810f179c1d48059002211ac01e8077ad2e10142c79601004500f6012808f007a088c006826500ee02e42f38011018e03544fe812c80ef009419c803d811e088c01282ff001a004403b838f08a24eec0b78809221a00f4727818e80ef023c0438223004a00340088077190e1a2c09940d5804a0034645810d190d031e00889f500b100be0438c84804b009401740ad8b1e0042017c08f044601640178449001a00442c78003015a097c05c8c790e2a16b4af38c8b0aae3abc0b69145190e1e9464440b9871e11443f840ad80b200bc224800d011e11ac05c8c79050e04bc05640b98022163c0018059011e088c0178449001a11ac38a85ad2352579c645816d11e63222012c01108d6016401784492712009409640ad81620c6c319402f804a00342358137231e46a45cb892b005d009604785e7010e00340128b97071e11440b78bbc811f023c02c80ad0ca200a2056cac7002202b42ca8ac2815b023c530801100b210f498f83391591023e469801100b2003405896c5011e2b1c8fa946f06ae097ca1080d9150d023e0088059001a5b14564892303762b0a043c0210022164c4f7802f825a0042010c02102ee0162010c6430023003402c8011004200bc0438f73011e332ca2b8c84811f008409d80878022023c9d7839f00421cbc442910d110e218402c8449010e38e442780ad244e353a056c059002219f41cf95f3010e194401080ad1a5216c431f844b2d924fbc17781bf016206d40d08efa815b00840088c5f00b1023e0438651018d021e04380ad018e00840088059087a048c0178ba3073e57d404796a2815b0164008843d2bea0e7c7b98d5100b200447b980211a5218fc047c44b0629021e02c801108920064985839f057255aa012c92300b1004602c80871246023c043802100221cbc4438861109e016400c81d9004a0884617408f80b2021c01080110e5e221c430884f011e35849138d52811f008402c808700221cbc4468773011e3544701825f0889023e010872f00b2021c006888d0ee648e42a89446810f00440634025867630ba008c0210032004401280fd004a27f402c80d9004a00446a9813b004100960108087027601640178021010e02b4ac980251746267406c40258042021c0569593001a45c4442910d112201641858025172e02ec5e6839f011e1ffc22580d4811f023c22580b9113103560db88fe81731d24b514025804200348b8888d0ee600942228058815b00840069171110a443400c802f180a02b405c8bf323c251cc34280e6817300340568019129e036402c40ad805e0064602802122e22244408888d0ee61c2c02c8b8b06ba09a4a578ca51862112c5f9808f85560e7c391843d07bd021e006801113de008402c9171110a2244886808f01b2021a047c021005e332c0478bca804b097c0108011005e00940568e03199502b6010801100b2427470189ef190a1cbc17988870fbe20343f783ab071a10f406c8bcb21f64cc4a45402584be00840088019005e30bc602894f268a30c42ed8675004a1cbc44680ad04de09f416592c0815b1dcc61787e117150096010813b190a42746174011803200bc0108059124600946688c051746035412f8011213a316a012c05901720084012872f110e1fbc00c8c350ce6175410695d501c1009606a825f00420094056800d0e160804010805912462e5c39788870fde0eac37a82d9177a2f3465391af0005035605c8058815b0164491801917161cbc443888d0fba1dcc05680d4804b00340108019004a30d484e825f2c75009601080250042114478a8059124600641ae8b8b179a4774b5a40e7915230c2043c059089232140178ccb001a054ca398275185d00be01780590886008404389ef2bea04ea043c02f00420164073812b06ee051c356845f1232021a0a3c021001a051c8b88885221a039c0178d4f1aa22d549f2414781ce04ac1bb930100b104ae0178021018e07bc6a7800d22e222343b9812b1aa60c4c717412b818e0f0c02c40e781ce031c01089c50d5a00bc0738d51190a27ac006846b05fe04ac4558d52825745c4442910d111a1dcc385893129a248e4a5f845908ae0a62073c021138a1ab40178ce31aa600646178c85001a45c4443888d110a1fbc3b9915701ce000c5aa859708260c8a073c02101ce34a45aa94312299031e0148058805f008402c801902563dcc61a800d005e46bc063412b8042016406386730baa0834aea800d22e2221c3f780b901c3097c1398336818f016470f8028815b097c05c402f800600642ab935d2af630c2010c00d00b200bc6b3867b2936280c7b98d5500424c2c5e98019186e0994056839f062a119c232936d1b2a51f44f980750bc64e1c33482b504a21a1469880a70256097400140ad986e02b4669402180b200bc6b380bf012200a4a7b80290042511c37093bd018e4faa056cc8d28ca) (q (ReplayFast.packedGroup 6 0xec00b955d008205c43138098808300ec00c859103f20102037c4e9279101b67f784dd0a4a3a6c27984e9008e37b47f8806181fe08ba020c58f16c900ee00b955d0b1e006401d92d70b221f1c02080b1009b09743ac40418032005caae803b0b221f1c2c792d72b5601043ac403b8b22163c01d802916c9010610f87d28077163c00c80172aba1f1c003802902262c542c79303025e15cc57f8b7f0b1e013401d880b1b4a2cea01dc58f0fde0ec42b78b6e802f00642c787410cfe1a0c33a867b002e00ec2c8804100c2255c58a406180324e4c3e385730052074c5bf8aff009b09948508b3a8083255c5b7403b802e163c3a0895716c9005e00b8027a606003200bc74100c2048c33f801712ae2d7200bc12f0156009c15595070e461cbc44787750cea01b4341867b0cfe00641e384dd272616442b98f3d009a0794628801705be01043df9489093e069486f81911fc63f7401d8ea080c31a0c3a0806f0b220184981406f92ae2bd2030c12f009a19fc341806d0cf6009c39780ab0556541c39185fb111e1dd41e384dd03ca15f401e8c51002e0b7c2c487bf093e013c0a28041034a2bf486f81911fba092c072829a8083028c5d892c0802f1cbc44787750cea19ec03780170081013601382ab0e4601b4341867f003208a446a8edf0afe0b8416e886f1bf9009e33d86830cea1d0433f8745004e022c02640278cea1a0c3a0867b0cfe1d14091802701820ff4030406d8d0619d43a0867b0cfe1d1431d806d00ee0ff40458123018201866b68d751af201844ed40c182461cbc442910d110e218405f85cf00c207da05fc2cf1ade1bbc6b9408b8e5e221488680ad017e022c16740bf87fa11ac3978885221a006405f868713b602e46cd8bda817f2fa45e285ad1b4502e6397888d0ee64b2cb328883048603dc3eb40ad97ba2f8c5eb80bb17c901de036867b0d0619d43a0863b0cfe009c026c04d00522bea026c4dd0cfe1a0c33a867b0e5e22343b98077110a443402680b301172f7c3778be0809b1cbc442910d009a2efc5ec94cb17b501362e7815d0372013439788911022223c3ba888710c213740068345260607940978223296a2e640c84077974e05945d48ba5175617249b0815d1e2e1b74b3240278246009c0148b32804f048c3978891102222343b98077004e1d446b74027804e255c5b6407782461cbc4488811111a1dcc3a88d7480db18ec34186750e82163c128808b015601dc0148b7b0d0619d433d802916fe1a1c03640ab8d060ff42c882d4811719d4341858f00522bfa03bc957167501b609982230b2201b2027c06913150106020804f1b3a1a0c3a0867f07fa01bc397888f0eea13d40d9815700ee04bc0c88957034901de393930303d616c40e983412021013e020872707fa491c3a0868312ae46f2020c72707fa01bc397888f0eea22343b988870e8a1d0caae80411b3a013c27a81b302ae17e41608077011615fc9f883171c4101de3a2812f03c606442868edd1622073c79540418196032407c8040804b009403b80ab004a01dc01082d1048d02ae010808fa7c64d9c0828042804b00946e8405780d609fc02b4025804219fc0a086cb0049021e711853f29190096010808702d20224012962500ee04fc0a0867f001a3b1c9bc408980064524895816a810f00840bb8025010e18bc007c1410986003c33f8088810f17cc01040778042012639382ae804b008432088c122ca01aa010c13b004200640128c5d180e02ac388838f22f604bc18c800c807b512c51e4025804201dc0128a1701560124035402580ee00642288087071e00947c091cb271e22144488183221a1fdc01e408788a218fc6114077804201ac590897b00930f64006403da3964274024838f0e223b544088f8123c2114444c938d04ea32948a0853b066a07d42ff829301e6086c1538da6804b45c464b40218042009401e95170d5a2c8201ec6ad16ba0096012802f8d620032012c00d0d0600f422083771b82009435688ab005d00f601286ad16e100be0018b6d0aae51d41b78b6a804b1a0c058881d00190086356835117ea1c440018021187e1ca444687731886155ca3a935d0d82076461d8685297a30ba010c3510d5a22ac0108029161900861e18b0c80231c8439f400d8042003401e8025015a000c063855719a1003601e8025001a031c668400d807a009466580110b2600f40128077199a00bc012803d18b632f454c8167001a004493d86390b6250747c54077801a00f40568003004a084465e40598eba000a01ec0110eaa02fa017c0111ab2009465e8011080a1c848b98cd1005e333405680031d5e0032017c025002200bc1458cca805f00442f3801900ee0162012c019005e009401e808717e500f601e80250022023c00c801f185d023e00c808f007a00946178c350ca20044321840505160a24618408f803200940ec803d185e19cc2ea9319002100f600c803d004a2fcc008800d256230d404786850d161a2461882bd03b1023e012803d17e600442f3846b00b2023c61880778b2601da047c025007a2fcc00892b1186a023c1ae8b8b06ae003402c80b9051e166c0f040b9804a00f45f98011256230d40478357080a003405c80c11a82000c12f89928173004439080b8811f009401e8bf300224ac461a84050e4200340478c310e261a2c361887510e2) (ReplayFast.packedGroup 6 0xec02e95f308760e7c1b7809d28de25946dd405d823200ea021c6832a361734280809a807f003401d803f0d061c9c003808a807f04ec01d86830bce11041bb8dc1067e006401d88c102121104341803f03b2053458b403f82760064460810907fa2c5c05d803f08962c3c15585db247e3534006403f8e5e221488687ff22fa1a14021403b807e1ab488b803f0d5a271401d803f0d5a1cbc443806100ba2fa4430876b020653ba030c05d007e00ec0f78be28077017401f86ad0bce018401d89c5015900ee01f805d0d5a1cbc446877300c201b401d86c1138a1dba036c03f00ba1ab43978887109e11ac2f385fb265202e4056406b8b420032030c1ef007d00ee2ab803a80bb00fc356872f110e56f402e80610032016c0ec86890d0e271462540618e5e221cade834e80bb1cbc44395bd0e4e0d1c01f80190d5a1cbc44687730d861b0407b88872b7a2184427846b00b60764a0c833a80af1334006403f8016374401f805702462bd202bc03f02c24e4c0038de30246015a01fc43d02964e5c09d802906320e7c2d88215021e19c4a87831508ca4db4a3e89f300ea00c42f18ed7007e140c05389f880af05845808af901762bf2026c00b004900860058020808712ec00640419aaa2dbc6bf8d39009a337400c8c41008601048ef85ad192a22748d487ef042e4574097940a809b1ac4025d5df006901066aa804108ce071c70a40438896114464a8041816e355201cc0390082002c21d86830e8e57cc3ac800d0b2e0ffc6f183b505d62542020c00b003257cc1fc4039807200342b9966316d900e613f80d6806b002c2cb402f8c1a184c3834017801a005c0038cc4802f005c0178b2e802f00d465f8019002e2cbc0068cc90b2606ec0fc8cc2806b2cbc1998017965e331c00b8a97132e00e401a8cbe8073331c6648039110e218442780191806210c5d084490d06489c661930b248d00d60a5803480731cbc6634017807232fc39380168077002c00140398e5e221c3f78b2f132e006460184c504be0ec409780358986543c1844017834e331c5978181132e048c09d8ba10e5e11244438017198619dc01a8ee1025e0bd4052831b064d00d659789972c2a036200bccc70e5e221c430884f02462e849138b2e8017163c00540158e3a5ae2005c00d000e1644981800b2186005401c801728aa00646774017948e00e400b85910016430c00a803b086e017401a9303003218ec0ad807d00aa0b7c1a5804102763aac57b4041a606164400a8a470072005c00590c3007610dc02e801902b6015401a863b00fa0b7c1a58eab15fd00ee31d83ae806b00e400a800b2186291c98185912726005c86f80350c760ebc21b8383146a0dc44f381cb22a900e600a800b24ba4c0c2c893930d06022c22089812a52158c2ae803b13ce4fec73940158d6202c4a238015009a558201ac55d1b2d002e005803501621ac201ac00b04ba1ac40059447002a2bb2005c0170e4a291c00c93030b224e4cad5830100ee002c715868322a214946ce8f2909e239cc17b81308017164452380170e4a01dc12e801926060794050812f009615cc0058f3d2d321c1c1c680350856072c01c82170d22484497284f9008204ec8bd8b0c80830944020806f02ce018424a4039802e1c942b985912606291c00c800b2d321c1c01a842708560e34977807d1e7a01dc12e82eb03ca0284097804b00861d0402b825120fa0104037803902ce3a1c7a2830515fd015e396813b00d622349fe877322f60d5c0408b6a8087291c00c80170e4a4c0c0058591060215ccb4c8707006a072c2158421071a4bbc03e8f3d00ee09740f280a1025e012c9c985250e8e15742788759026228d416f804322f608f2021c2eb04a241f4020806f02ce023457f4035948e006400b872526061644180857300ee13342d38e150a8e49246de80db05fa4554af4874500d601b2005ca470b22005c392807700324c0c18095ab2726191410e96a70cfe010c0058703050a59342ae803508f6492402b8c3300d901de00c930300aa041c9778e151c564612036c591002e0bdc089806c80df077c64a92ff17f901860b3818b0f661fbc430915d277e0762020c17f185500ee2b993030b22145c2d38019020d005605884410d0655742ae9303002a3a140f3814303820db401b40399c4a3f940c38f58802f164401c8099002e5574009858f011500e600b803909b6024400b80770032009cad5810700aa095c8c2964d019a385428940398146009c00c80912b56005caae8039008201548de91852c9213dc02788e900dd00e600b955d0076004c0488237004e04bc397888f0eea163c00c84dd0a4a079427480ab1436056c0e980390322401c7508061201902ae00b85250aba158c00c80912b5601dc82080270602557408e934f0b72036c17e81f28147009c00c80912b5601dc00b80a30156030429290410aba49249a740c180320244051801d004e04841808017237a437cb2484f727e601bc16c8ede8157006404880a3003a009c09080172aba01dc18095ab0c8a18ec27a84f11c125a6429290f71e42437cb1c40a38122006401383010132005caae80131436056c704807d189a0154951852509e24fca04cc0770fa60064113809180ee024403b80172aba004c2c7802901171d6496b40778b2200640fc800c80831c1430089e48077)))) (q (q (ReplayFast.packedGroup 6 0x1c3aa80e10e7a4c8c06a86390b1e0d442c983010c86343407283710706192480e84d708c6016406980e79be602aa072d6af09190386003841501ca038475e928081c3001c9e286fd0b1e164c1c180e12aca15fa070c007278a1bf42bf800701ce11e4a1b80e1082a37ac06a858f06a2164c3aa83010262492c68640e7800e039407093c50df61bf46f58415286e03542c783510b261d5424887450afe17c41808d0d0261039600393c50dfa10546f580d50b1e164c89884d901ca48441c296250f320162072c0070b26035452293c50dfa37ac20a94370b1e1e6461340e1800e37ac20a943701aa164c3aa8377264606149644099813239640508e6081b343b404d8e6a8133024404c90dc81af42dc86580a1218103560ee800681a7448499b8058801b003485f40d1887610f407840cb9852303462a802d17f500460038d8519c202cc2d6802d0e2a326c39080110e862444225940f22d5031e56e85ad016503160e88236818718e400340c18c92001a01bc093006d02fe7818069118501f6021807d025201f405540ad81b6459a04bc0990f063bfa03dd12b010e1472006c0ad1c81001e00680068097012c02e4075871e1c5c8b44061a14a026c85340499c6a02448524039a16238f404d90ba801f3dcc0078028801b59440064037812e0222007d57b001d00360258037012e031406780d101a616dc0064037807200a4024803700f60034044854f04ed012621e879d086610c438195c8806f00e40148049087a075403096931426273c01b843300ea4ba41e94061807200a4058822b046101260248061011102c621e95410096010c04481d525d601844f94039807202c2006c04b001900e6ab08753007102c600580b115da4bec2cb40bba01e403404c8dfa81733aec8448307205102de7b581831fe500b62d68451005902d60598d7318762b3c66b85ad071e059cad640afa002268c2b440ad81324322055c04300d502a603e81a0814f01f400640a589ba131a001c4e70005028e25f80028143137c001409d8aa6000a04dc4e100050266271800281231394001408d8aae000a045c4c1000500362d2800c8113169c00640818a02003203ec509001901ee287800c80ef072c00640618a220032029c505001901360e6800c8097071c00640498af2003201fc53703d100861298020803f007c0ce403b88fe4d5201ac53f252d009658e800280430a8c12a40078076018400380532ca600942b9857f025e0124344803502a209e4026825f00424d6436040218ae615fc0d5800b0aa20222003c00b0b2e014c9818053003201ec0128021000e01840249393025e04fc0a7807d00961a0c03b92d70b9a0df43ac844b08524cb40d48717007d01f6029801900f60094026802104ca4e5442a87f524c101ee4f19303228e20540fc40778d06002c28295d925ca02a4890951a80df093c001406d817a15fa01cc06d003200e2036c0072616014a01cc0390077001c0294039800e16c40d0956a804b009401d895d0071009600380248083250c006402180420102030c02116fd01360108b148097008457f404980422e0a01fc021165100ee01d804b007100ee0108b7a807300840148b7a804b358c010c03b004a008401c803e804b0084393819c804300e4010872f110e22343f787730cfe4abc024825f050a018409783b1001a594c0124049809200860058003004200ec026803916662bdc5bc8b6c804b55ec33f804d00320092026c00b009a374202ec5a300190136036805d04fe097c026872f110e1fbc01c801900762c341d8812f001a543c81a8f2880db017413f80390076242202ed2d90e86142c026800b0d0601b4155805d2256388c91d806f0a7e15a202ec06d2bfe01dc31a805c80db57fc3a18049009a002c00186830e4e3cbc03b864f0dae165c201875d058a06ac0364077809a002c00187270b2e100c03d81630356067c2bf8ddb054620aa024c00b009101d69cc800c80df1b5c36c82df05ba100c9f1405d80420ef202dc4490d0602c431994470a160dec68140438ae6003201cc00d00161c9c2b993ea804b04240ec837504e100860108039124605cc01291af005100e6010800b004a0ff411a805b08be4cb492b82d5069609e41f5830f1e1e16cc9814021918210dc00c804306ee008402695f508be24640c940218042010c01d805b00722daa021c03b086e010c026872f00b64cb44e2839f110e22141738861221a2dac05f8e3925962e02021c173009900fe0038b5c807704ec1cf803b087657cc02e800b000600fc1d486830bce1c9c701825f00de010c319832b235a02bc05482f11276018405e8075203a4d045b081ad070e001c327816280eb00ec341843b065602bc8d682f100c257cc39389a6808704ec01d805d001601d434192d7073e10ecaf9872700fa02bc0548311226a383c03b96d50a3a15fc021828280fb148c292853d0c2901d6341843b288e042c36c83b680df04ec397888710c2172c01d803f1c06097c355868325ae0e7c21d95f300ba002c00185e70e4e01bc03a8523015e01dc178893b1bb646742cb813f035a0e6c90281630dae193a03bc39f265a5184707936d0eb101d634184f90a2e4f4c962406f807610ec341851d0a4a13e405780a9258a010c1738283226a383c05a406d833e1172030d55d1bb5017601f84b10276) (q (ReplayFast.packedGroup 6 0x2401c93e300f2255a01cc00b01ee00e4012813f09b2016201cc0470239002607b80690afa00fc02e400181ee002c02d8025001204fc01c84d9009200040d18058800300ac00580f7027e1364034809700c2058c03993e3028200048594073a1f231fc3a48e4280c33b8c0ab404981ee0474005804782d204b497a4009809200248ce80268013009407b800b009208ec0158009217e002c05090b4801300ac01280f70016012411d93e301820b1416b82d1001203a402390af1ece3fbc07b800b04764f8c0c190851d6a3bf48128135017a0efc06b404780c602847b48ff11d6e421c81381f1008e0cc41838e5d013a027a024c00b00b6009471b806100560164048933709b24da471f8e4302b21d24024406180c2030464c4061804a00d407b800b00b658941b480af1e3654b40308f3b0e9202fa02dc00b010e0214012805b0302088c039808b01c602e40608ff701b242fa05ccca9011a00ac01a81691fe101ce69d800b00e6021c042805b017217241118c831a960e3c088808d261e2f24910825f118e2d6a039c08500b6088c0c080b9010e04b40608c831a7617240888f6f1fee4f2c4ac811c80b7016c07b8ac080b702e40058087004a022c07b8ad715261724088838f14d601cc573808d261e1a0c015825f1e5e05a402d81471fe101ce09680c10cfa01ca05cc00b010e0214012801917fe02e400c8223185a038e0c0808b02ce3da479680d9827e136205cc0f70009021e043802501ee2b72043c085004a327c05982230302059c7968b77008301a40204085802e021407b8114810b038c01281670172002c021808b00d63da2012c00b004901ee1c7845129e6504c25e82e8804b03ac01294470262030c07e874101d6009407b800727160da403d81770d6d009607b8131018603f43a18741000e00640128369010e05a408580d906fe0a341a182e4804b03dc09880c301fa1d04a3e811f010a009208fc131018603f43a091808217042c08f40eb8186001c075802b02da589407b952d1fee43340a4814681d7023407b811d029e3fda03dc0070262030c07e8741271605a49958bb100f60552000c0a11ed23adc85e90bf03f603ac6e1852d058a1e1c00080088283429405090a680c3018471a402180425ab201cc141007101ae895933700d500460088ada81b304c40618bce81a30364870401380260342065c013019500460098010815f004c05740b5802602d2058c013016105de00983c082e7004c0d8417180260bb20b7c0131ff505b60098238800f0c7400340f1802603c20b5c01326a50086009802082d3004c15b41658412001a0b1c013072901e6009807882c3004ca85415f86b6001a0aec0130f7d056600989a282af45cc00341558bba001a0a9c013162105460098f2a829f004c286414d9176001a0a5d697000d05260098eec828f004c76e414380263ba20a0c013200104fe00993d6827b004ca73413b80264c8209ccc4f000d04de009831e82671c8400341318e3e001a096c753000d04ae0098cd8802f004c00b412780262c12091c013166504860098cda823f004c1c5411d802608da08dc013153504660098aa0822f004c54f411580262a92089c0131819043e0098ce6821b004c54e410980262e4a082c01317d9040e0098c5c8203004c63140ff8e7a001a07ec73f000d03d60098ba481cf004c5d540e38026319a062c01319d902e60098ce4816f1ce400340a58e76001a051c013073901a6009826c807f004c062403980264aa2015c0070b1e001c2c98027000e00e4034802b22561c7c605873e805744ac0159337007d01a60038039005618e499b9317007f37148634039a176019486490b100b24f8c0d180692aca0b4416b8ebb058a3fcc7b580e3205202e48448047001207c419889670146027a015c03f001600ac89580388057004c0528ff3005600fca888181046e15f40e880888057004c00380a51fe6080c0c08179221e00ac09383a30e421c1c11b84c30259029601f8e3d030206249398f01023647bc7a78056807f001c2c78007030200fc05280b71e0201447e5908927c63aecab280e31ed642c402390c90c720b14168823b001240a485d824112ce0cc49c1849b0146057c14b40a5800e06042c785271e6a04b432190c880d3001c2c780690192559201fc013020206049eb95391e82066c72482071ed63edc863803f27c613bc85890bb0936161c29b8233014900fe75d803f008e42c201fc03f00120b14864403f8026066c7b581811e82081485483cd067a4f5c08095391c923edc08b8207218e42c4073902905924d9c07484ef007e42ea073c3cd053e126424d96312175037e06e80cd01be1504073409b800e01bc39e80f511da026c7f740f98cc2001a01bc223008600dc35e81810afe19fc03d8007002619fc321813902ee4d7c9a6811f023608dc59586fb282e01ba007c923001d03de2c9800681cb101400340e18e261c5405940d58c86001a05fc0bf027a38fa039c007063a371c85f401b80623d940984013886e001c2c980e100260b5c39e80d50eaa125c039848e8027009c003858f01c218e42c9835101aa407426b873d002619242c680588027001c2c7835101aa164c00d8013000e164c2c7835101aa1d54070873d2646190c68686490c72407426b830101ca0e0c86f80f709221d14681805881ef) (ReplayFast.packedGroup 6 0x140ec80f9087a2c0a002c685029a00340018693000a00a4592400580060034342812d000a1a7434f85fb0ce251ac37186e5006e0d5c1b980230042020c83787490d1e11bc0b581370076202c0f687ef00be404c07681ff045a464c3bd80710762075ca3b8f50800b000c34585fb0d0a00140068019027a04140808671025a007c0a686e50206042400e802104ca405c3019036800b0014001868b0d0a003409c8100800b000c34585fb0d0a003409e8101025a19c401b86e28007006400280030d161a140898139000a000c34581130d260764338812d078e17ec342946b01821b8c3728037004241bc3a48008800b000c00c80f7000a0f1c34580cb00060064005869303b211441e385fb0d0a04b4338946b01821b946e3802100131a3c0b5820b014d000e008802d0012180c00180150bf6005c2b583c7286215fc3f68025001644340358f87079a160c8b64015ab5e1fb48ae812f004d000e0048063005e00b42e4838f0d3a1a2c34f871308a200c497e80390066202c43f858300050026016838f002a11448a080750ff62034004846e802b00b400585c9071e1a4c38985fb002e022c304885910be21fc3bb856b07a200543a4806b21e251ac07b8116805f333c016c693005a00bc01a812a806f14fc98b84d50952199a01ac0b1024500be06a802d0d161a4c00f9165021d00b6349868b005e007c07b80d5006e4a1401a825f10d200b456f4037871200fa01ac01f250a097c4348d44805f0e3c38980370bfe010497e803f0f6a00bca0985830b5615ac0258b50805f00bc34287130d161a7401b803f07124a1413180630bfe0a4c02092fd071e1ed42b5915d06ae011c8d485ab009600d45b6404783e2478c15382c2807f1144406889f007d010622887770ff62294406803fa90e36b201bc451071e01d42df82e8806b04b40609364805f1a4c3458685005e00d4090814d01e900d600f810f0522039a017c6850d161a4c01a802e806711c4019846e806b0e3c349869d0d161a7c3898685006a00da01cd1a90066504a01ac01f08a203dc0a68a63125a00d201bc45101ee00dc01c829114d224d401a403981ee1144507803515a500de07b845115be28a401ac031110100be0178d45178a0a4469b402f803e05345df4003802e1c4c22885c9071e000c237880b0fde4492001c69d002e1c4c2288ccf0d3e1a2c017806300624bf401991a903fa076c07784710502203441486030016000a019c1f101f500c63bb87fb114a20343a78471012a11ba017c5c9071e1144389807507a20ba40fa87fd0ff6214c406860908de019407d400182e60002015d1fb000100960cb800080470b4c00040218576000200ec2c70001006e1668000802303fc000400f814a0002003c4f7000d00360728000801316fc2e48451071e1c5ca798dad05d21f0c6c791a904c20994133889d00c60a540f880f30fde45748f182a70fd2086c1b285552859001e00080ff01320342000c0f70012000415592d500020024155800f02961d0c061800d05c25834003801107d20f8c2ed8f4f0ed9001e061800700020064067820f02ea057416c95ed1e5213440114011800204cc1f5963d00cd003e46a8000801b002c00480f70002006429382d90045002607b800d003e006c0058009011a00ac01a81692c4a0da478d804f2a5a0f54008800f028e1a2c0b740119fe23fd42c38f2c8013002c00d800d003e008400880c51b0a088c045867f1e5e3fc4004811d2b8a111a008c00b0036003400f801d01160354008401d803616b4005800d003e0072010c00b0036003400f8adb15ce022c2d6801d8cfe3cbc85e92e9004e02f4069401b801a005c00d8ac1003e352c00083c7001600da00dc0b3002e007c005801b0446007401082eb1a8a1a4c7fc80410239008606a9164803b0234345802b02d20da478d8ff88037002c059801f157a0234345802b06d23c6c06a90d0801b002c00680010032015c0498022801b000400c83030045000600580f7001a001c00f800100320304b63817d02f6006c06d837b184d003607b800129aa05f40bd80db0062049400e800d005e0ac2006c00102fa03740bd8e17003a03240068021000205ec70b817d01ba03240e4801901aa3d9416d401d800205ec019801d006205f406d80250e8605c2012c00102fa03740bd80fd0262036c70b80c9001a309c010c1c902b90036000800b2d8d002602c81690135000600580010012057c3a08f04801303dc000802104fe035400f8025007200341b4800880730004010827f01aa007c1b184d901460b8a012c021011e0002010c00101aa17e433f80008013042c613400180b6009400c800b01ee00040028009004202dc01c803f016a2b6c086833914a25584532403f807200fc5698161011a599a01fc0e1008e17240888451007e2af4046962e807f022c2d68e3114aa504ca79922514d100e65478a85007e2a22010c009000203dc005805b004a00e40238021151e2a1401fc03f1515011e00b810d023200fe0458e3080430004004800b01ee009402d8019000a114403d90ad0b56031c0ac924f0086015c035886d083a008201cc05b003203dc0008005156e2a2408d85ad00f500260608009004a3fdc09680f7007e00e497a816e807f3fdc2df90cc807304b407b800b266e42fc04592f50285002600580f7023a))) (q (ReplayFast.packedGroup 4 0x1429e8522801b003c0018131008600341d394090bb6444c9c0400d801e00443a3800b003203dc0048301000200ac0ad805100aa00341a9800700de005c1b4959925b219d407882fd1d55005e0078747000604c40218011055a1b2433895f9270100360048011000603dc005801902b6014480e80dd000a1e7c2a195f9001a04ea002c00b00220014003400381ee002c001801b0046005a00dc0430789005e001800b00364f8c00b84d900120044007801d028605bc38c808b206e3b2484f830701e2004cb1b8321055a054c173814f0d0e011200ec00b002e13640008011201e40340509006802f002c0018043019a01b2001c00b000602ac7898057009a00240008011001e006400b801d004e01bc07b802b020e007e96c91b1015203c421195991d55007600180ab1e26004400340178006020405540038012000400880170a96037c2a7800b017603dc0a1814702de022c00190f2802f16ac0218017003a02242dc8f1309f210e400480010022002c03e8053043e589407b80bb028e05bca0d8152802f005c00ec0770b71005e00787470086022405692490862197c96c91548003002400040159bfe049a004c00f12ad0016021912b0156152c8958128800700440058003001a1a2c0028693194217ec058807e800b006400680030d26) (q (ReplayFast.packedGroup 3 0x4407b800b0032000402180051fa2041c028944b001a001c0378013000654b400f80aa8007004400480030016006407b80051fa201440068007020e4074b12867b02ca087c29140138022002400c80f7000a3f44028800d01be001a006c00b0032002407b901d225649940554005801603dc00694070022000c09880f700160064004800506a600343a28f05008610ec01e8001000e01bc04c815100260054132886b10ea005ca479625029e145c0cc8e05028a3e6487f91e71d45005e001800901ee002c00c8005008640740b2821f025202aa00ac00901ee006400a4005801a1d1421d800b01ee0024066956504ae) (ReplayFast.packedGroup 0 0x10c2bf8009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37120 : (runProg 6 (evenMask 217) (s37120,get4 s37120 0) p37120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h64 h84 h93 h98 h102 h106 h107 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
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
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37120 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,(R Z7462 u98 98),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),(R Z4643 u45 45),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1427,Z5340,Z1427,Z1427⟩,⟨Z2629,Z6797,Z2629,Z2629⟩⟩,⟨⟨(R u84 Z186 84),Z3837,Z7677,(R u84 Z186 84)⟩,⟨(R u84 Z904 84),(R Z4798 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1642,(R Z5479 u107 107),Z1642,Z1642⟩,⟨(R u126 Z2816 126),Z6906,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4091 u14 14) u45 45),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1077,(R (R Z4936 u14 14) u127 127),Z1077,Z1077⟩,⟨(R u102 Z1899 102),(R Z5682 u45 45),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2961 121),(R Z7132 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,Z4358,Z546,Z546⟩,⟨Z1224,(R (R Z5055 u14 14) u127 127),Z1224,Z1224⟩,⟨Z2200,Z5864,Z2200,Z2200⟩,⟨Z3355,(R Z7271 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3645,(R Z7520 u52 52),(R u65 Z23 65)⟩,⟨(R u48 Z776 48),Z4703,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u93 Z1479 93),(R (R Z5382 u45 45) u107 107),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2662,Z6824,Z2662,Z2662⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3884,Z7724,(R (R Z271 u14 14) u38 38)⟩,⟨(R u84 Z944 84),Z4835,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1672 1),Z5503,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2848,(R Z6944 u52 52),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),Z4203,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1123,(R Z4960 u14 14),Z1123,Z1123⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5704 u127 127),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z3048 121),Z7182,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u108 Z582 108),Z4449,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u121 Z1276 121),(R Z5238 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6730,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3413,Z7327,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R Z7580 u98 98),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),(R Z4734 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1541 126),Z5406,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u84 Z2705 84),(R (R Z6846 u28 28) u52 52),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z316 7),Z3990,(R Z7753 u28 28),(R u7 Z316 7)⟩,⟨(R u84 Z1004 84),(R (R Z4875 u107 107) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1773,(R Z5620 u107 107),Z1773,Z1773⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7000 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z472,Z4266,Z472,Z472⟩,⟨(R u7 Z1149 7),(R (R Z4994 u14 14) u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R Z5809 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3201 126),Z7212,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z629,(R Z4480 u107 107),Z629,Z629⟩,⟨(R Z1338 u122 122),(R Z5280 u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u48 Z2463 48),Z6752,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3470,Z7391,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R Z7611 u98 98),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,(R Z4776 u45 45),Z873,Z873⟩,⟨(R u93 Z1581 93),Z5439,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2758,(R Z6867 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z333 71),Z4044,(R (R Z7810 u52 52) u98 98),(R u71 Z333 71)⟩,⟨(R u84 Z1020 84),Z4899,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1822,Z5644,Z1822,Z1822⟩,⟨Z2924,Z7088,Z2924,Z2924⟩⟩,⟨⟨Z497,Z4304,Z497,Z497⟩,⟨Z1202,(R (R Z5032 u14 14) u45 45),Z1202,Z1202⟩,⟨(R u102 Z2068 102),(R Z5832 u45 45),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3320,(R Z7246 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z692,(R Z4604 u107 107),Z692,Z692⟩,⟨Z1376,(R Z5306 u127 127),Z1376,Z1376⟩,⟨(R u121 Z2550 121),Z6774,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,(R Z7424 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R Z7467 u98 98),(R u1 Z11 1)⟩,⟨(R u71 Z742 71),(R (R Z4648 u45 45) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1431 84),Z5347,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2637 u52 52),Z6807,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R Z7692 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,Z4807,Z909,Z909⟩,⟨Z1651,(R Z5484 u45 45),Z1651,Z1651⟩,⟨Z2827,Z6919,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z369 71),(R Z4100 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4943 u14 14) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1905 102),(R (R Z5686 u45 45) u127 127),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3018,(R Z7147 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z557,(R Z4366 u127 127),Z557,Z557⟩,⟨Z1228,Z5196,Z1228,Z1228⟩,⟨(R Z2210 u44 44),Z5869,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3373,(R Z7285 u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3654,(R Z7526 u28 28),(R u65 Z27 65)⟩,⟨Z785,Z4709,Z785,Z785⟩,⟨(R u93 Z1487 93),(R Z5387 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2693,Z6830,Z2693,Z2693⟩⟩,⟨⟨(R u102 Z289 102),(R Z3899 u14 14),(R Z7736 u28 28),(R u102 Z289 102)⟩,⟨(R u84 Z950 84),Z4843,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1701 65),(R Z5507 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2855,(R Z6972 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z430 65),(R Z4223 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1127,(R Z4964 u14 14),Z1127,Z1127⟩,⟨(R u7 Z1981 7),(R (R Z5790 u45 45) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7189,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z586,Z4455,Z586,Z586⟩,⟨Z1288,Z5243,Z1288,Z1288⟩,⟨(R Z2347 u125 125),Z6737,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R Z7590 u28 28),(R u1 Z43 1)⟩,⟨(R u1 Z827 1),(R Z4739 u14 14),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u126 Z1546 126),Z5410,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u84 Z2710 84),Z6850,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z320 71),Z4003,(R (R Z7761 u28 28) u52 52),(R u71 Z320 71)⟩,⟨(R u84 Z1008 84),(R Z4880 u45 45),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1788,(R (R Z5624 u107 107) u127 127),Z1788,Z1788⟩,⟨Z2907,(R Z7020 u52 52),Z2907,Z2907⟩⟩,⟨⟨Z478,(R Z4279 u107 107),Z478,Z478⟩,⟨(R u71 Z1165 71),(R Z4999 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z5814 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,(R Z7219 u98 98),Z3231,Z3231⟩⟩,⟨⟨(R u93 Z637 93),Z4492,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1352,(R (R Z5284 u107 107) u127 127),Z1352,Z1352⟩,⟨(R u57 Z2509 57),Z6757,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3489,(R Z7403 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R Z7616 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u20 20),Z4781,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1604 u127 127),(R Z5445 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2767 u125 125),Z6875,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4058 u14 14),(R Z7821 u52 52),(R u7 Z337 7)⟩,⟨(R Z1044 u29 29),(R Z4903 u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u108 Z1849 108),Z5648,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2928,(R Z7099 u98 98),Z2928,Z2928⟩⟩,⟨⟨Z512,(R Z4311 u127 127),Z512,Z512⟩,⟨(R Z1207 u20 20),(R Z5042 u14 14),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2081 u112 112),(R (R Z5836 u45 45) u127 127),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3325,(R Z7250 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4619 u107 107) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1386,(R Z5311 u127 127),Z1386,Z1386⟩,⟨Z2570,Z6780,Z2570,Z2570⟩,⟨Z3547,Z7437,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R Z7486 u52 52),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),Z4683,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1435 84),(R Z5354 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2647,Z6811,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R Z7705 u98 98),(R u71 (R u65 Z221 65) 71)⟩,⟨Z928,Z4811,Z928,Z928⟩,⟨Z1655,Z5494,Z1655,Z1655⟩,⟨Z2834,Z6925,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z392 1),(R Z4110 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1105,(R Z4948 u14 14),Z1105,Z1105⟩,⟨Z1914,Z5696,Z1914,Z1914⟩,⟨(R u57 Z3022 57),Z7153,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4424,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u57 Z1244 57),(R Z5207 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6715,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3380,(R Z7297 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R Z7541 u98 98),(R u65 Z31 65)⟩,⟨Z798,Z4716,Z798,Z798⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5392 u45 45),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2697,(R Z6837 u52 52),Z2697,Z2697⟩⟩,⟨⟨(R u102 Z293 102),Z3951,(R (R Z7743 u28 28) u98 98),(R u102 Z293 102)⟩,⟨Z969,Z4847,Z969,Z969⟩,⟨Z1715,Z5592,Z1715,Z1715⟩,⟨Z2864,Z6989,Z2864,Z2864⟩⟩,⟨⟨Z443,Z4235,Z443,Z443⟩,⟨(R u7 Z1135 7),(R (R Z4983 u14 14) u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R (R Z5794 u45 45) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3102,Z7195,Z3102,Z3102⟩⟩,⟨⟨(R u108 Z591 108),Z4461,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5252,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6743,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3430,Z7347,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R (R Z7595 u28 28) u52 52),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R Z4746 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1560,(R Z5414 u127 127),Z1560,Z1560⟩,⟨Z2719,Z6855,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z325 71),(R Z4019 u45 45),(R (R Z7768 u28 28) u52 52),(R u71 Z325 71)⟩,⟨(R u84 Z1012 84),Z4890,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1794,(R Z5629 u45 45),Z1794,Z1794⟩,⟨Z2912,Z7046,Z2912,Z2912⟩⟩,⟨⟨(R u106 Z482 106),Z4289,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u71 Z1172 71),(R (R Z5023 u14 14) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R Z5824 u45 45),Z2030,Z2030⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7225 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z679,Z4504,Z679,Z679⟩,⟨(R Z1363 u28 28),(R Z5289 u45 45),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2524 57),(R Z6762 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3503,Z7412,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,(R Z7632 u52 52),(R Z162 u20 20)⟩,⟨(R u84 Z892 84),Z4787,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5450,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2800 126),(R Z6883 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4063 u14 14),(R Z7830 u52 52),(R u7 Z341 7)⟩,⟨(R u93 Z1054 93),(R Z4925 u14 14),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u108 Z1861 108),(R (R Z5672 u45 45) u107 107),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u57 Z2941 57),(R Z7110 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z522,Z4324,Z522,Z522⟩,⟨(R u84 Z1213 84),(R (R Z5046 u14 14) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2105 u42 42) u45 45),Z5855,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3333,(R Z7256 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z710 7),(R Z4630 u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1391,(R Z5318 u107 107),Z1391,Z1391⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z6785 u98 98),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3566,(R Z7446 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7500,(R u65 Z19 65)⟩,⟨Z764,Z4695,Z764,Z764⟩,⟨Z1443,Z5359,Z1443,Z1443⟩,⟨Z2656,(R Z6816 u52 52),Z2656,Z2656⟩⟩,⟨⟨Z247,Z3880,(R Z7711 u98 98),Z247⟩,⟨(R Z940 u20 20),(R Z4830 u45 45),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1659,Z5499,Z1659,Z1659⟩,⟨Z2839,Z6933,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4118 u14 14) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1114,(R Z4953 u14 14),Z1114,Z1114⟩,⟨(R u102 Z1960 102),Z5700,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z3032 57),Z7175,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4438 u45 45),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5218,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2332,Z6720,Z2332,Z2332⟩,⟨Z3386,(R Z7318 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7558,Z35⟩,⟨(R Z808 u112 112),(R Z4726 u127 127),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5396 u45 45) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u84 Z2701 84),(R Z6841 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3971 u127 127),(R Z7748 u28 28),(R u7 Z308 7)⟩,⟨(R u84 Z1000 84),(R Z4871 u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1767,Z5596,Z1767,Z1767⟩,⟨(R Z2876 u127 127),(R Z6995 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4247,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u7 Z1143 7),(R Z4988 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5805 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u108 Z3114 108),Z7201,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4467 u127 127),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1326,Z5256,Z1326,Z1326⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6748,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3443,(R Z7359 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R Z7605 u98 98),(R u65 Z69 65)⟩,⟨(R u65 Z854 65),(R (R Z4750 u14 14) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1572,Z5431,Z1572,Z1572⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6861 u52 52) u98 98),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4031,(R Z7780 u52 52),(R u71 Z329 71)⟩,⟨(R u84 Z1016 84),Z4894,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1816 u107 107),Z5639,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2920,(R Z7072 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u106 Z486 106),Z4298,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1186,(R (R Z5027 u14 14) u107 107),Z1186,Z1186⟩,⟨(R u48 Z2050 48),(R Z5828 u45 45),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3315 u112 112) u127 127),Z7237,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z684,(R Z4512 u127 127),Z684,Z684⟩,⟨Z1369,Z5300,Z1369,Z1369⟩,⟨(R u121 Z2542 121),Z6767,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,Z7418,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3830,(R Z7647 u28 28),(R u84 Z179 84)⟩,⟨Z899,Z4794,Z899,Z899⟩,⟨Z1634,(R (R Z5473 u45 45) u107 107),Z1634,Z1634⟩,⟨(R u126 Z2809 126),Z6894,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4074 u14 14),(R Z7852 u52 52),(R u71 Z361 71)⟩,⟨(R u93 Z1064 93),(R Z4932 u14 14),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1871,(R Z5677 u107 107),Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7126 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z541 u107 107),Z4347,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1220 84),(R Z5051 u14 14),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2126 121),(R Z5859 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,(R Z7263 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),(R Z4638 u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1422 84),Z5323,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2612 u98 98) u122 122),Z6790,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3574,(R Z7452 u28 28),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R Z7463 u98 98),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),(R Z4644 u45 45),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1428 84),(R Z5343 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2632,Z6803,Z2632,Z2632⟩⟩,⟨⟨(R u84 Z187 84),Z3854,(R Z7687 u52 52),(R u84 Z187 84)⟩,⟨(R u84 Z905 84),Z4801,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1644,(R (R Z5480 u107 107) u127 127),Z1644,Z1644⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6907 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4092 u14 14) u45 45),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1079,(R Z4937 u14 14),Z1079,Z1079⟩,⟨(R u102 Z1900 102),(R Z5683 u45 45),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2962 121),(R Z7134 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,Z4359,Z547,Z547⟩,⟨(R u84 Z1225 84),(R (R Z5056 u14 14) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2202,Z5866,Z2202,Z2202⟩,⟨Z3357,Z7273,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3647,Z7521,(R u65 Z24 65)⟩,⟨(R u48 Z777 48),Z4704,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u93 Z1481 93),(R Z5384 u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2663,(R Z6827 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u102 Z286 102),Z3885,(R Z7732 u52 52),(R u102 Z286 102)⟩,⟨(R u84 Z945 84),Z4836,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1677 1),Z5504,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2849,(R Z6957 u52 52),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z424 65),Z4205,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1124,(R Z4961 u14 14),Z1124,Z1124⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z5705,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R u121 Z3059 121),Z7183,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z583,Z4450,Z583,Z583⟩,⟨(R u121 Z1277 121),(R Z5239 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6731,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3415,Z7329,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,Z7581,(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R Z4735 u14 14),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1542 126),(R Z5407 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u84 Z2707 84),(R Z6847 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z317 7),Z3998,(R Z7756 u28 28),(R u7 Z317 7)⟩,⟨(R u84 Z1005 84),(R Z4877 u45 45),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1779,(R Z5621 u107 107),Z1779,Z1779⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7002,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),Z4267,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u71 Z1158 71),(R Z4996 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R (R Z5810 u107 107) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3203 126),(R Z7213 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4482 u45 45),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1339 u122 122),(R Z5281 u107 107),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u48 (R u46 Z2469 46) 48),Z6753,(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,⟨Z3471,Z7396,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,Z7612,(R u7 (R u1 Z100 1) 7)⟩,⟨Z881,Z4778,Z881,Z881⟩,⟨(R u93 Z1582 93),Z5440,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2761,Z6868,Z2761,Z2761⟩⟩,⟨⟨Z334,(R Z4046 u127 127),(R (R Z7817 u52 52) u98 98),Z334⟩,⟨(R u84 Z1021 84),(R Z4900 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1825,Z5645,Z1825,Z1825⟩,⟨Z2925,Z7092,Z2925,Z2925⟩⟩,⟨⟨Z499,Z4306,Z499,Z499⟩,⟨(R Z1203 u20 20),(R (R Z5033 u14 14) u45 45),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2069 102),(R Z5833 u45 45),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3321,Z7247,Z3321,Z3321⟩⟩,⟨⟨Z695,(R Z4610 u107 107),Z695,Z695⟩,⟨Z1379,Z5307,Z1379,Z1379⟩,⟨(R u121 Z2551 121),(R Z6777 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3534,(R Z7432 u52 52),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7471,(R u1 Z12 1)⟩,⟨(R u71 Z745 71),Z4675,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1432,Z5348,Z1432,Z1432⟩,⟨Z2642,(R Z6808 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R Z7694 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,Z4808,Z910,Z910⟩,⟨Z1652,(R Z5485 u45 45),Z1652,Z1652⟩,⟨Z2830,Z6920,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z370 71),(R Z4102 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4944 u14 14) u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1908,Z5693,Z1908,Z1908⟩,⟨(R u57 Z3019 57),(R (R Z7150 u52 52) u98 98),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4421,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1232,(R Z5200 u45 45),Z1232,Z1232⟩,⟨(R Z2212 u44 44),(R Z5871 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3375,(R Z7290 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R Z7528 u28 28),(R u65 Z28 65)⟩,⟨Z787,Z4711,Z787,Z787⟩,⟨(R u93 Z1490 93),(R Z5388 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2694,(R Z6831 u98 98),Z2694,Z2694⟩⟩,⟨⟨Z290,Z3915,(R Z7738 u28 28),Z290⟩,⟨(R u84 Z952 84),Z4844,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1703 65),(R Z5508 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2857,(R Z6980 u52 52),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z431 65),(R Z4224 u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1128,(R (R Z4965 u14 14) u127 127),Z1128,Z1128⟩,⟨(R u7 Z1984 7),(R (R Z5791 u45 45) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7191,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z587 108),Z4456,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5244,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z6738 u28 28),Z2401,Z2401⟩,⟨Z3425,Z7340,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R Z7591 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),(R (R Z4742 u14 14) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,(R Z5411 u127 127),Z1553,Z1553⟩,⟨(R u84 Z2711 84),Z6851,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u71 Z321 71),Z4004,(R Z7762 u28 28),(R u71 Z321 71)⟩,⟨(R u84 Z1009 84),(R Z4881 u45 45),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1790,(R Z5626 u45 45),Z1790,Z1790⟩,⟨Z2909,(R Z7034 u52 52),Z2909,Z2909⟩⟩,⟨⟨(R u106 Z479 106),(R Z4282 u45 45),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u71 Z1167 71),(R Z5000 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R (R Z5815 u107 107) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7220,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z4494,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1355,(R Z5286 u45 45),Z1355,Z1355⟩,⟨(R u57 Z2512 57),Z6758,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,Z7408,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,Z7617,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z886 u20 20),(R Z4783 u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1606,(R Z5446 u45 45),Z1606,Z1606⟩,⟨(R Z2769 u125 125),(R Z6876 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4059 u14 14),Z7824,(R u7 Z338 7)⟩,⟨Z1046,(R Z4921 u14 14),Z1046,Z1046⟩,⟨Z1851,Z5650,Z1851,Z1851⟩,⟨Z2929,Z7100,Z2929,Z2929⟩⟩,⟨⟨Z514,Z4318,Z514,Z514⟩,⟨(R u84 Z1209 84),(R Z5043 u14 14),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,(R (R Z5837 u45 45) u127 127),Z2083,Z2083⟩,⟨Z3326,(R Z7252 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z704 u110 110),(R Z4625 u45 45),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1388,(R Z5312 u127 127),Z1388,Z1388⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6782,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3550,(R Z7442 u52 52),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R Z7488 u52 52),(R u1 Z16 1)⟩,⟨(R u71 Z751 71),Z4686,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1437 84),(R Z5355 u45 45),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2648,Z6812,Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R Z7706 u98 98),(R u71 (R u65 Z231 65) 71)⟩,⟨Z932,(R Z4812 u127 127),Z932,Z932⟩,⟨Z1656,Z5495,Z1656,Z1656⟩,⟨Z2836,Z6926,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z395 1),(R Z4111 u14 14),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1108,(R Z4949 u14 14),Z1108,Z1108⟩,⟨Z1923,(R Z5697 u127 127),Z1923,Z1923⟩,⟨(R u57 Z3029 57),Z7155,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z573,(R Z4434 u107 107),Z573,Z573⟩,⟨(R u57 Z1245 57),Z5209,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6716,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3382,(R Z7299 u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R Z7545 u98 98),(R u65 Z32 65)⟩,⟨Z801,(R Z4719 u127 127),Z801,Z801⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5393 u45 45),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2698,Z6838,Z2698,Z2698⟩⟩,⟨⟨Z294,Z3955,(R (R Z7745 u28 28) u98 98),Z294⟩,⟨(R u84 Z997 84),(R Z4848 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5593,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2872 u127 127),(R Z6990 u52 52),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z454,Z4239,Z454,Z454⟩,⟨(R u7 Z1137 7),(R Z4985 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R (R (R Z5795 u45 45) u107 107) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3104,Z7197,Z3104,Z3104⟩⟩,⟨⟨(R u108 Z592 108),Z4462,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1316,Z5253,Z1316,Z1316⟩,⟨(R (R Z2449 u107 107) u112 112),Z6745,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3433,(R Z7353 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R Z7596 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R Z4747 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1562,Z5415,Z1562,Z1562⟩,⟨Z2735,(R Z6857 u98 98),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),(R Z4020 u45 45),(R Z7769 u98 98),(R u71 Z326 71)⟩,⟨(R u84 Z1013 84),Z4891,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1813 u107 107),(R Z5630 u45 45),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2913,Z7048,Z2913,Z2913⟩⟩,⟨⟨Z483,Z4291,Z483,Z483⟩,⟨(R u71 Z1174 71),(R (R Z5024 u14 14) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2036,(R Z5825 u45 45),Z2036,Z2036⟩,⟨(R u126 Z3301 126),Z7227,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z680,Z4506,Z680,Z680⟩,⟨(R Z1364 u28 28),(R Z5290 u45 45),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),Z6763,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,(R Z7413 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z163,Z3827,(R Z7641 u52 52),Z163⟩,⟨(R u84 Z894 84),(R Z4790 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5451,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2803 126),Z6884,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4064 u14 14),(R Z7832 u52 52),(R u7 Z342 7)⟩,⟨Z1056,(R (R Z4928 u14 14) u107 107),Z1056,Z1056⟩,⟨(R u108 Z1862 108),(R Z5674 u107 107),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2945 57),(R Z7116 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z525,(R Z4334 u107 107),Z525,Z525⟩,⟨(R u84 Z1215 84),(R Z5047 u14 14),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5856 u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3335,(R Z7257 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z713 7),(R Z4631 u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1392,(R Z5319 u45 45),Z1392,Z1392⟩,⟨(R Z2608 u122 122),Z6786,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3568,(R Z7448 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7505,(R u65 Z20 65)⟩,⟨(R u48 Z765 48),Z4698,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u93 Z1475 93),Z5360,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2657,Z6817,Z2657,Z2657⟩⟩,⟨⟨(R Z268 u14 14),Z3881,Z7712,(R Z268 u14 14)⟩,⟨(R Z941 u20 20),Z4832,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1663 1),Z5500,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2840,(R Z6936 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4119 u14 14) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1116,(R Z4954 u14 14),Z1116,Z1116⟩,⟨(R u102 Z1966 102),(R Z5701 u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z3033 57),Z7176,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z577,(R Z4439 u45 45),Z577,Z577⟩,⟨(R u121 Z1270 121),Z5220,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2334,(R Z6721 u28 28),Z2334,Z2334⟩,⟨Z3388,Z7320,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R Z7566 u52 52),(R u1 Z36 1)⟩,⟨(R Z809 u112 112),(R Z4729 u127 127),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5403,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u84 Z2702 84),(R Z6842 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z312 7),(R Z3974 u14 14),(R Z7749 u28 28),(R u7 Z312 7)⟩,⟨(R u84 Z1001 84),(R Z4872 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1768,(R Z5597 u127 127),Z1768,Z1768⟩,⟨(R Z2877 u127 127),(R Z6996 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z467,(R Z4250 u127 127),Z467,Z467⟩,⟨(R u7 Z1145 7),(R Z4989 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R (R Z5806 u107 107) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3116 108),Z7203,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4477 u107 107),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1328,(R Z5257 u127 127),Z1328,Z1328⟩,⟨(R (R Z2453 u107 107) u127 127),Z6749,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3445,(R (R Z7360 u28 28) u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3787,(R Z7606 u98 98),(R Z87 u98 98)⟩,⟨(R u65 Z856 65),Z4768,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1574 u29 29),(R Z5435 u45 45),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6862 u98 98),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4038,(R Z7800 u98 98),(R u71 Z330 71)⟩,⟨(R u84 Z1017 84),Z4895,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1817 u107 107),Z5640,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2921,Z7075,Z2921,Z2921⟩⟩,⟨⟨Z487,Z4299,Z487,Z487⟩,⟨Z1191,(R (R (R Z5028 u14 14) u107 107) u127 127),Z1191,Z1191⟩,⟨(R Z2053 u38 38),(R Z5829 u45 45),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3317,(R Z7240 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z686,(R (R Z4590 u45 45) u107 107),Z686,Z686⟩,⟨Z1372,(R Z5302 u127 127),Z1372,Z1372⟩,⟨(R u121 Z2544 121),(R Z6769 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3522,Z7420,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3832,(R Z7649 u28 28),(R u84 Z181 84)⟩,⟨(R u84 Z901 84),Z4795,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1635,(R Z5475 u107 107),Z1635,Z1635⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6901,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4075 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1067 93),(R Z4933 u14 14),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5678 u107 107),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2955 121),(R Z7128 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z543 u107 107),Z4348,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1221 84),(R Z5052 u14 14),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2128 121),Z5860,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R Z7265 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),(R Z4639 u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1423,Z5324,Z1423,Z1423⟩,⟨Z2613,(R Z6791 u52 52),Z2613,Z2613⟩,⟨Z3575,Z7458,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,(R Z7465 u98 98),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),(R (R Z4646 u45 45) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1429 84),(R Z5344 u45 45),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2634 u52 52),(R Z6804 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z189,Z3858,(R (R Z7689 u28 28) u98 98),Z189⟩,⟨(R u84 Z906 84),(R Z4804 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1646,(R Z5482 u45 45),Z1646,Z1646⟩,⟨Z2825,Z6912,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z367 71),(R Z4098 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,(R Z4939 u14 14),Z1082,Z1082⟩,⟨(R u102 Z1902 102),(R Z5684 u45 45),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2963 121),(R Z7145 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,Z4362,Z548,Z548⟩,⟨(R u84 Z1226 84),Z5193,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2204,(R Z5867 u127 127),Z2204,Z2204⟩,⟨Z3359,Z7275,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R (R Z7523 u28 28) u98 98),(R u65 Z25 65)⟩,⟨(R u48 Z778 48),(R Z4706 u127 127),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u93 Z1484 93),(R Z5385 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2664,Z6828,Z2664,Z2664⟩⟩,⟨⟨Z287,Z3886,(R (R Z7733 u28 28) u98 98),Z287⟩,⟨(R u84 Z947 84),(R Z4837 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1698 65),(R Z5505 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2852,(R Z6961 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z427 65),Z4206,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1125,(R Z4962 u14 14),Z1125,Z1125⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R Z5706 u127 127),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7187,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z584,Z4451,Z584,Z584⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5241,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6733,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3417,Z7332,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R Z7588 u28 28),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R Z4736 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 Z1544 126),Z5408,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u84 Z2708 84),(R Z6848 u98 98),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z318 71),Z4001,(R Z7758 u28 28),(R u71 Z318 71)⟩,⟨(R u84 Z1006 84),(R Z4878 u45 45),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1782,(R Z5622 u107 107),Z1782,Z1782⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7011 u98 98),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),Z4268,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u71 Z1161 71),(R Z4997 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R Z5811 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3208 126),Z7214,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z632,(R Z4483 u45 45),Z632,Z632⟩,⟨(R Z1340 u122 122),(R Z5282 u107 107),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z6754 u28 28),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3472,Z7398,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,Z7613,(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z4779,Z882,Z882⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2764,(R Z6872 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),(R Z4053 u14 14),Z7818,(R u7 Z335 7)⟩,⟨(R u84 Z1022 84),Z4901,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1831,(R Z5646 u127 127),Z1831,Z1831⟩,⟨Z2926,(R Z7093 u52 52),Z2926,Z2926⟩⟩,⟨⟨Z500,Z4307,Z500,Z500⟩,⟨(R Z1205 u20 20),(R (R Z5034 u14 14) u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2072 102),(R (R Z5834 u45 45) u127 127),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3323,(R Z7248 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z701 u110 110),(R Z4614 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1384,(R Z5309 u127 127),Z1384,Z1384⟩,⟨Z2556,Z6778,Z2556,Z2556⟩,⟨Z3545,Z7433,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R Z7472 u52 52),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),Z4679,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1433,Z5349,Z1433,Z1433⟩,⟨Z2643,Z6809,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,Z4809,Z915,Z915⟩,⟨Z1653,(R Z5486 u45 45),Z1653,Z1653⟩,⟨Z2832,(R Z6922 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z387,(R Z4103 u14 14),Z387,Z387⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4946 u14 14),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1909,Z5694,Z1909,Z1909⟩,⟨(R u57 Z3020 57),(R Z7151 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4422,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1235,Z5202,Z1235,Z1235⟩,⟨(R Z2214 u44 44),(R Z5872 u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3376,Z7294,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R (R Z7529 u28 28) u52 52),(R u65 Z29 65)⟩,⟨Z795,Z4714,Z795,Z795⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5389 u107 107) u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2695,Z6833,Z2695,Z2695⟩⟩,⟨⟨(R u102 Z291 102),Z3923,(R (R Z7739 u28 28) u52 52),(R u102 Z291 102)⟩,⟨Z954,Z4845,Z954,Z954⟩,⟨(R u65 Z1704 65),(R Z5589 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2858,(R Z6982 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z436,Z4229,Z436,Z436⟩,⟨Z1129,(R Z4979 u14 14),Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R (R Z5792 u45 45) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7192 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),Z4458,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5249 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2407 48),(R Z6740 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3427,(R Z7343 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R Z7592 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),(R (R Z4743 u14 14) u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1558,Z5412,Z1558,Z1558⟩,⟨(R u84 Z2712 84),Z6853,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4014 u107 107),(R (R Z7766 u28 28) u52 52),(R u71 Z322 71)⟩,⟨(R u84 Z1010 84),(R (R Z4882 u45 45) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,(R Z5627 u45 45),Z1791,Z1791⟩,⟨Z2910,(R Z7043 u28 28),Z2910,Z2910⟩⟩,⟨⟨Z480,(R Z4283 u45 45),Z480,Z480⟩,⟨(R u71 Z1169 71),(R (R Z5001 u14 14) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R (R Z5816 u107 107) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7222,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4498,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1358,(R Z5287 u45 45),Z1358,Z1358⟩,⟨(R u57 Z2515 57),Z6759,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3500,(R Z7409 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,Z7622,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z890 u20 20),Z4784,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1614,Z5448,Z1614,Z1614⟩,⟨(R Z2770 u125 125),(R Z6881 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4061 u14 14),(R Z7825 u52 52),(R u7 Z339 7)⟩,⟨(R Z1049 u29 29),(R Z4922 u14 14),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u108 Z1852 108),(R Z5651 u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2930,Z7104,Z2930,Z2930⟩⟩,⟨⟨Z515,Z4319,Z515,Z515⟩,⟨Z1210,(R Z5044 u14 14),Z1210,Z1210⟩,⟨(R u57 Z2097 57),Z5853,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3327,(R Z7254 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z705,(R Z4627 u45 45),Z705,Z705⟩,⟨Z1389,Z5314,Z1389,Z1389⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6783 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3563,(R Z7444 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R Z7491 u28 28),(R u1 Z17 1)⟩,⟨Z754,(R Z4691 u127 127),Z754,Z754⟩,⟨(R u84 Z1438 84),Z5357,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2651,Z6813,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R Z7707 u98 98),(R u71 (R u65 Z232 65) 71)⟩,⟨Z935,Z4826,Z935,Z935⟩,⟨Z1657,Z5497,Z1657,Z1657⟩,⟨Z2837,Z6929,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z396 1),(R Z4114 u14 14),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1109,(R Z4950 u14 14),Z1109,Z1109⟩,⟨(R u102 Z1953 102),Z5698,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u57 Z3030 57),(R Z7156 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z574,(R Z4435 u107 107),Z574,Z574⟩,⟨(R u57 Z1251 57),Z5210,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2288 108),Z6718,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3384,Z7300,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,Z7547,(R u65 Z33 65)⟩,⟨(R Z806 u112 112),Z4722,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5394 u45 45),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u84 Z2699 84),(R Z6839 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z305 7),Z3959,(R (R (R Z7746 u28 28) u52 52) u98 98),(R u7 Z305 7)⟩,⟨(R u84 Z998 84),(R (R Z4868 u45 45) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1735 u38 38),Z5594,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2873 u127 127),(R (R Z6993 u28 28) u98 98),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z461 u14 14),Z4241,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u7 Z1139 7),(R Z4986 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z5802 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u108 Z3105 108),Z7199,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z593,Z4463,Z593,Z593⟩,⟨Z1322,Z5254,Z1322,Z1322⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6746 u52 52),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3437,(R Z7356 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,Z7602,(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R Z4748 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1563,(R Z5416 u127 127),Z1563,Z1563⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6858 u98 98),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4026,(R Z7771 u98 98),(R u71 Z327 71)⟩,⟨(R u84 Z1014 84),Z4892,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1814,(R (R Z5631 u45 45) u127 127),Z1814,Z1814⟩,⟨Z2914,Z7050,Z2914,Z2914⟩⟩,⟨⟨(R u106 Z484 106),Z4295,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u71 Z1175 71),(R (R Z5025 u14 14) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2038 48),(R Z5826 u45 45),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u126 Z3303 126),(R Z7230 u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z681,Z4507,Z681,Z681⟩,⟨(R Z1365 u28 28),(R (R Z5291 u45 45) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2538 121),Z6764,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3506,(R Z7415 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,(R (R Z7644 u28 28) u98 98),(R Z164 u20 20)⟩,⟨Z895,(R Z4791 u45 45),Z895,Z895⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5452,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6886,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4070 u14 14),Z7834,(R u7 Z343 7)⟩,⟨(R u93 Z1058 93),(R (R Z4929 u14 14) u45 45),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u108 Z1864 108),(R Z5675 u107 107),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u57 Z2946 57),(R Z7120 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z531,(R Z4338 u45 45),Z531,Z531⟩,⟨Z1217,(R Z5049 u14 14),Z1217,Z1217⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5857,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3337,Z7258,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z714 7),(R Z4634 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1393,Z5321,Z1393,Z1393⟩,⟨(R (R Z2610 u98 98) u122 122),Z6787,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3570,(R Z7450 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7510 u52 52),(R u65 Z21 65)⟩,⟨(R u48 Z768 48),Z4699,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u93 Z1476 93),Z5361,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2660,(R Z6819 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3882,Z7713,(R (R Z269 u14 14) u38 38)⟩,⟨(R Z942 u20 20),Z4833,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1666 1),Z5501,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2842,(R Z6938 u98 98),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z418 65),Z4191,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1118,(R (R Z4957 u14 14) u107 107),Z1118,Z1118⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),Z5702,(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,⟨(R u57 Z3034 57),(R Z7178 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4440 u45 45),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u121 Z1271 121),(R Z5221 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,(R Z6723 u98 98),Z2336,Z2336⟩,⟨Z3390,(R Z7322 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R Z7568 u28 28),(R u1 Z37 1)⟩,⟨(R Z810 u112 112),(R Z4730 u127 127),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5404,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2703,(R Z6843 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R u7 Z314 7),Z3986,(R Z7751 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z1002 84),(R Z4873 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1770,(R (R Z5617 u45 45) u107 107),Z1770,Z1770⟩,⟨Z2878,(R Z6998 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z469,Z4254,Z469,Z469⟩,⟨(R u7 Z1146 7),(R (R Z4990 u14 14) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5807 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u108 Z3117 108),Z7204,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z626,(R Z4478 u107 107),Z626,Z626⟩,⟨(R Z1336 u122 122),(R (R Z5277 u45 45) u107 107),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u48 (R u46 Z2456 46) 48),Z6750,(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,⟨Z3446,Z7380,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3789,(R Z7607 u98 98),Z88⟩,⟨Z859,Z4772,Z859,Z859⟩,⟨(R Z1579 u29 29),Z5437,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2746,Z6864,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z331 71),Z4040,(R (R Z7801 u52 52) u98 98),(R u71 Z331 71)⟩,⟨(R u84 Z1018 84),(R Z4897 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1818,Z5641,Z1818,Z1818⟩,⟨Z2922,Z7079,Z2922,Z2922⟩⟩,⟨⟨Z493,Z4300,Z493,Z493⟩,⟨Z1197,(R (R Z5030 u14 14) u45 45),Z1197,Z1197⟩,⟨(R u102 Z2057 102),(R Z5830 u45 45),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3318,Z7241,Z3318,Z3318⟩⟩,⟨⟨Z689,(R (R Z4591 u45 45) u107 107),Z689,Z689⟩,⟨Z1373,Z5303,Z1373,Z1373⟩,⟨(R u121 Z2547 121),Z6772,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,(R Z7421 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3833,(R (R Z7665 u52 52) u98 98),(R u84 Z183 84)⟩,⟨(R u84 Z902 84),Z4796,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1638,(R Z5476 u107 107),Z1638,Z1638⟩,⟨(R u126 Z2813 126),Z6903,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4086 u14 14) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1072,(R Z4934 u14 14),Z1072,Z1072⟩,⟨(R Z1894 u38 38),(R (R Z5679 u107 107) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2956 121),(R (R Z7129 u28 28) u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z544 u107 107),Z4350,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1222,(R (R Z5053 u14 14) u127 127),Z1222,Z1222⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5861 u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3352,(R Z7267 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),(R Z4640 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1425 84),Z5325,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2625,Z6792,Z2625,Z2625⟩,⟨Z3577,(R Z7459 u52 52),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R (R Z7466 u52 52) u98 98),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R (R Z4647 u45 45) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1430,Z5346,Z1430,Z1430⟩,⟨(R Z2635 u52 52),Z6805,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z194,Z3859,(R Z7690 u28 28),Z194⟩,⟨Z907,(R Z4805 u45 45),Z907,Z907⟩,⟨Z1649,(R Z5483 u45 45),Z1649,Z1649⟩,⟨Z2826,Z6916,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z368 71),(R Z4099 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1088,(R Z4940 u14 14),Z1088,Z1088⟩,⟨(R u102 Z1903 102),(R Z5685 u45 45),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7146 u98 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z551,Z4363,Z551,Z551⟩,⟨(R u84 Z1227 84),Z5195,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,(R Z5868 u127 127),Z2207,Z2207⟩,⟨Z3372,(R Z7276 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7524 u28 28),(R u65 Z26 65)⟩,⟨(R Z779 u14 14),(R Z4707 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u93 Z1485 93),(R Z5386 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2665,(R Z6829 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u102 Z288 102),Z3895,(R Z7734 u28 28),(R u102 Z288 102)⟩,⟨(R u84 Z948 84),(R Z4841 u45 45),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1700 65),Z5506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2854,(R Z6963 u98 98),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z428 65),Z4207,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1126,(R Z4963 u14 14),Z1126,Z1126⟩,⟨Z1977,(R Z5707 u127 127),Z1977,Z1977⟩,⟨Z3071,Z7188,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z585 108),Z4454,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5242,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6735,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3422,(R Z7333 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R (R Z7589 u28 28) u98 98),(R u1 Z42 1)⟩,⟨(R u1 Z825 1),(R Z4738 u14 14),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u126 Z1545 126),Z5409,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2709,Z6849,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z319 71),Z4002,(R Z7760 u28 28),(R u71 Z319 71)⟩,⟨(R u84 Z1007 84),(R Z4879 u45 45),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1787,(R Z5623 u107 107),Z1787,Z1787⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7017,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z477,(R Z4278 u107 107),Z477,Z477⟩,⟨(R u71 Z1163 71),(R Z4998 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z5812 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7217 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u93 Z635 93),Z4490,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1341,(R Z5283 u107 107),Z1341,Z1341⟩,⟨Z2507,(R Z6756 u98 98),Z2507,Z2507⟩,⟨Z3488,(R Z7401 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3809,Z7615,(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z4780,Z884,Z884⟩,⟨(R u93 Z1591 93),(R Z5442 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2766 u125 125),Z6873,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4055 u14 14),Z7820,(R u7 Z336 7)⟩,⟨Z1023,(R Z4902 u127 127),Z1023,Z1023⟩,⟨(R (R Z1843 u44 44) u52 52),Z5647,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2927,(R Z7097 u28 28),Z2927,Z2927⟩⟩,⟨⟨Z503,(R Z4310 u127 127),Z503,Z503⟩,⟨Z1206,(R (R (R Z5035 u14 14) u45 45) u127 127),Z1206,Z1206⟩,⟨Z2075,(R Z5835 u45 45),Z2075,Z2075⟩,⟨Z3324,(R (R Z7249 u28 28) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4618 u107 107) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1385,Z5310,Z1385,Z1385⟩,⟨Z2560,Z6779,Z2560,Z2560⟩,⟨Z3546,(R Z7436 u98 98),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R Z7481 u52 52),(R u1 Z14 1)⟩,⟨(R u71 Z748 71),Z4681,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u84 Z1434 84),(R Z5351 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2645,(R Z6810 u98 98),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R Z7696 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,Z4810,Z917,Z917⟩,⟨Z1654,(R (R Z5487 u45 45) u127 127),Z1654,Z1654⟩,⟨Z2833,Z6923,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z389 1),(R Z4107 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1103,(R Z4947 u14 14),Z1103,Z1103⟩,⟨Z1911,Z5695,Z1911,Z1911⟩,⟨(R u57 Z3021 57),Z7152,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4423,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u57 Z1239 57),Z5206,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6714,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3378,Z7295,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R Z7530 u28 28),(R u65 Z30 65)⟩,⟨Z796,Z4715,Z796,Z796⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5391 u45 45),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u84 Z2696 84),Z6834,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u102 Z292 102),Z3927,(R (R Z7741 u28 28) u98 98),(R u102 Z292 102)⟩,⟨Z958,Z4846,Z958,Z958⟩,⟨(R Z1706 u98 98),(R Z5590 u45 45),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2863,Z6985,Z2863,Z2863⟩⟩,⟨⟨Z440,Z4231,Z440,Z440⟩,⟨(R u7 Z1132 7),(R (R Z4982 u14 14) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R (R Z5793 u45 45) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7194 u98 98),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z590 108),Z4459,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5250 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u48 Z2411 48),Z6741,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3428,Z7346,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R Z7594 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R Z4745 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1559,Z5413,Z1559,Z1559⟩,⟨Z2713,(R Z6854 u52 52),Z2713,Z2713⟩⟩,⟨⟨(R u71 Z324 71),(R Z4018 u45 45),(R Z7767 u28 28),(R u71 Z324 71)⟩,⟨(R u84 Z1011 84),Z4889,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1792,(R Z5628 u45 45),Z1792,Z1792⟩,⟨Z2911,(R Z7045 u98 98),Z2911,Z2911⟩⟩,⟨⟨(R u106 Z481 106),(R Z4284 u45 45),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u71 Z1171 71),(R (R (R Z5021 u14 14) u45 45) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z5823 u45 45),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7224,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z647,Z4502,Z647,Z647⟩,⟨(R Z1362 u28 28),(R Z5288 u45 45),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2518 57),Z6761,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,Z7410,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3825,(R Z7630 u52 52),Z141⟩,⟨(R u84 Z891 84),Z4786,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5449,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2771 u125 125),Z6882,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4062 u14 14),Z7826,(R u7 Z340 7)⟩,⟨(R u93 Z1051 93),(R Z4924 u14 14),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u108 Z1853 108),(R Z5652 u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2939 57),Z7106,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,Z4322,Z519,Z519⟩,⟨Z1212,(R Z5045 u14 14),Z1212,Z1212⟩,⟨(R u57 Z2099 57),Z5854,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3328,(R (R Z7255 u28 28) u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),(R Z4628 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1390,Z5315,Z1390,Z1390⟩,⟨Z2590,Z6784,Z2590,Z2590⟩,⟨Z3564,(R (R Z7445 u28 28) u98 98),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7499 u52 52),(R u1 Z18 1)⟩,⟨Z758,(R Z4692 u127 127),Z758,Z758⟩,⟨(R u84 Z1440 84),Z5358,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2652,Z6815,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R (R Z7710 u52 52) u98 98),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z938 u20 20),(R Z4829 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1658,(R Z5498 u127 127),Z1658,Z1658⟩,⟨Z2838,Z6931,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z398 1),(R Z4115 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1110,(R (R Z4951 u14 14) u127 127),Z1110,Z1110⟩,⟨(R u102 Z1954 102),Z5699,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3031 57),Z7157,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z575,(R Z4436 u107 107),Z575,Z575⟩,⟨(R u121 Z1265 121),(R Z5214 u45 45),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u112 112),Z6719,(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112)⟩,⟨Z3385,Z7301,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R Z7550 u52 52),(R u65 Z34 65)⟩,⟨(R Z807 u112 112),Z4723,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5395 u45 45),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2700,(R (R Z6840 u28 28) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z306 7),Z3967,(R (R Z7747 u28 28) u98 98),(R u7 Z306 7)⟩,⟨(R u84 Z999 84),(R Z4870 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1765,Z5595,Z1765,Z1765⟩,⟨(R Z2875 u127 127),(R Z6994 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4243,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u7 Z1141 7),(R Z4987 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5804 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3107 108),(R Z7200 u52 52),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4466 u127 127),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1325,Z5255,Z1325,Z1325⟩,⟨(R (R Z2451 u112 112) u127 127),Z6747,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3441,(R Z7357 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R Z7603 u52 52),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R Z4749 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1571,(R Z5417 u127 127),Z1571,Z1571⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6860 u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4030,Z7777,(R u71 Z328 71)⟩,⟨(R u84 Z1015 84),(R Z4893 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1815 u107 107),Z5638,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2916,Z7069,Z2916,Z2916⟩⟩,⟨⟨(R u106 Z485 106),Z4297,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1182,(R (R Z5026 u14 14) u107 107),Z1182,Z1182⟩,⟨(R u48 Z2047 48),(R (R Z5827 u45 45) u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u126 Z3305 126),(R Z7236 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z683,(R Z4510 u127 127),Z683,Z683⟩,⟨(R Z1366 u28 28),Z5299,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2541 121),Z6766,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z7416,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3829,(R Z7646 u28 28),(R Z165 u20 20)⟩,⟨Z897,Z4793,Z897,Z897⟩,⟨Z1633,(R Z5453 u127 127),Z1633,Z1633⟩,⟨(R u126 Z2807 126),(R Z6893 u98 98),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4071 u14 14),Z7847,(R u7 Z344 7)⟩,⟨(R u93 Z1060 93),(R Z4931 u14 14),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1867 u98 98),(R Z5676 u107 107),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u57 Z2947 57),Z7121,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z540,(R Z4339 u45 45),Z540,Z540⟩,⟨(R u84 Z1219 84),(R (R Z5050 u14 14) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5858,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3339,Z7262,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z716 7),(R Z4635 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1421,Z5322,Z1421,Z1421⟩,⟨(R (R Z2611 u98 98) u122 122),Z6788,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3572,(R (R Z7451 u28 28) u52 52),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7515,(R u65 Z22 65)⟩,⟨Z775,Z4702,Z775,Z775⟩,⟨(R u93 Z1478 93),(R Z5362 u127 127),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2661,Z6823,Z2661,Z2661⟩⟩,⟨⟨(R Z270 u38 38),Z3883,(R Z7716 u52 52),(R Z270 u38 38)⟩,⟨Z943,Z4834,Z943,Z943⟩,⟨(R u1 Z1668 1),(R Z5502 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2843,Z6941,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z421 65),Z4195,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1119,(R (R Z4958 u14 14) u45 45),Z1119,Z1119⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),Z5703,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,⟨(R u121 Z3046 121),Z7181,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 Z581 108),Z4447,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5235,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2339,(R Z6729 u52 52),Z2339,Z2339⟩,⟨Z3412,(R Z7324 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3706,(R Z7578 u28 28),(R u1 Z38 1)⟩,⟨Z811,(R Z4731 u127 127),Z811,Z811⟩,⟨(R u126 Z1539 126),Z5405,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2704,(R Z6845 u28 28),Z2704,Z2704⟩⟩,⟨⟨(R u7 Z315 7),Z3988,(R (R Z7752 u28 28) u52 52),(R u7 Z315 7)⟩,⟨(R u84 Z1003 84),(R Z4874 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1771,(R Z5619 u107 107),Z1771,Z1771⟩,⟨Z2888,(R (R Z6999 u28 28) u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u106 Z470 106),Z4263,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u7 Z1148 7),(R (R Z4993 u14 14) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R Z5808 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3119 u122 122),Z7210,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4479 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1337 u122 122),(R Z5279 u107 107),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u48 (R u46 Z2458 46) 48),Z6751,(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,⟨Z3469,Z7382,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3792,(R (R Z7610 u52 52) u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,(R Z4775 u107 107),Z864,Z864⟩,⟨(R u93 Z1580 93),Z5438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2755,Z6866,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z332 71),Z4042,(R (R Z7806 u52 52) u98 98),(R u71 Z332 71)⟩,⟨(R u84 Z1019 84),Z4898,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1819,Z5643,Z1819,Z1819⟩,⟨Z2923,(R Z7087 u98 98),Z2923,Z2923⟩⟩,⟨⟨Z496,Z4303,Z496,Z496⟩,⟨Z1198,(R (R Z5031 u14 14) u45 45),Z1198,Z1198⟩,⟨(R u102 Z2059 102),(R (R Z5831 u45 45) u127 127),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3319,Z7243,Z3319,Z3319⟩⟩,⟨⟨Z690,(R Z4602 u107 107),Z690,Z690⟩,⟨Z1374,Z5304,Z1374,Z1374⟩,⟨(R u121 Z2548 121),Z6773,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z7422,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z185,Z3835,(R Z7671 u52 52),Z185⟩,⟨(R u84 Z903 84),Z4797,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1640,(R Z5477 u107 107),Z1640,Z1640⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6905,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4090 u14 14) u45 45),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1076,(R Z4935 u14 14),Z1076,Z1076⟩,⟨(R u102 Z1898 102),(R Z5681 u45 45),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2957 121),(R Z7130 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4355,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1223,(R Z5054 u14 14),Z1223,Z1223⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z5862 u127 127),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3353,(R (R Z7270 u52 52) u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),(R Z4642 u45 45),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1426,(R Z5326 u127 127),Z1426,Z1426⟩,⟨Z2626,Z6795,Z2626,Z2626⟩,⟨Z3579,(R Z7461 u98 98),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37120 ok37120)
