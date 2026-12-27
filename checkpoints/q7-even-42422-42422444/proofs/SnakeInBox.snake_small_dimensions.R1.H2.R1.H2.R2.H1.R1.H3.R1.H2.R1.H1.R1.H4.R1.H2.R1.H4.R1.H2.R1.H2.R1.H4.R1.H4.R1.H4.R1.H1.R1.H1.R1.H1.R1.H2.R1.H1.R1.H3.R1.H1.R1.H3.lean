import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s18673 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8043699256020504772672) (lf 286739) (lf 286739)) (lf 106114751783085) (lf 9224371956933029675210) (lf 3244301)) (node (node (lf 14026940557) (lf 1130507970007253012) (lf 14026940557) (lf 14026940557)) (lf 1144019871287656622) (lf 15369789635) (lf 3539291)) (node (node (lf 2214846491) (lf 1130514568956166192) (lf 2214846491) (lf 2214846491)) (lf 15503777987) (lf 7449894987) (lf 8043600157037493141532)) (node (node (lf 127005875298467) (lf 8560009907512451268628) (lf 127005875298467) (lf 127005875298467)) (lf 16040730831) (lf 16712130743) (lf 116561118134336))) (node (node (node (lf 1351813) (lf 8043735291414593568844) (lf 1351813) (lf 1351813)) (lf 101717107957927) (lf 15101305051) (lf 3195163)) (node (node (lf 14161240211) (lf 1130493676758532122) (lf 14161240211) (lf 14161240211)) (lf 106115288670369) (lf 9003074085041038983332) (lf 3359083)) (node (node (lf 14966579355) (lf 1130514570432561222) (lf 14966579355) (lf 14966579355)) (lf 15638012101) (lf 130307430383788) (lf 8043699236229295472668)) (node (node (lf 11544125602) (lf 6493992592248802672672) (lf 11544125602) (lf 11544125602)) (lf 8265082710607389065360) (lf 2056411) (lf 125358016593996))) (node (node (node (lf 9887797112474236461060) (lf 126458065109076) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 9076626847213796245654) (lf 15101321435) (lf 3473723)) (node (node (lf 100066162565266) (lf 1130500274231050272) (lf 100066162565266) (lf 100066162565266)) (lf 15235342531) (lf 127008828350631) (lf 3539321)) (node (node (lf 123705863938193) (lf 6272559594774731063308) (lf 123705863938193) (lf 123705863938193)) (lf 119860459299010) (lf 811091) (lf 100067101294636)) (node (node (lf 6936768500368374268044) (lf 936849888569327652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12544308438262509764628) (lf 2089087) (lf 126458870415456))) (node (node (node (lf 1433745) (lf 1130484879725854732) (lf 1433745) (lf 1433745)) (lf 12953559213) (lf 53332689952801) (lf 3195211)) (node (node (lf 18143888236557) (lf 1130512369261789222) (lf 18143888236557) (lf 18143888236557)) (lf 125908377215173) (lf 8121032805) (lf 8043555121041219354652)) (node (node (lf 15235080355) (lf 8560027917512914272268) (lf 15235080355) (lf 15235080355)) (lf 8707854107422429315212) (lf 1728691) (lf 123156845821996)) (node (node (lf 7449600047) (lf 936849889374634032) (lf 7449600047) (lf 7449600047)) (lf 2040021) (lf 17248821441) (lf 9371810780636921724982)))) (node (node (node (node (lf 1335429) (lf 8265096213702441074752) (lf 1335429) (lf 1335429)) (lf 97318457409680) (lf 9224371956382669815962) (lf 3244303)) (node (node (lf 11879587985) (lf 1130493676490096662) (lf 11879587985) (lf 11879587985)) (lf 1144019320927797406) (lf 1035953273856082082) (lf 3342687)) (node (node (lf 2080595991) (lf 104465953628222) (lf 2080595991) (lf 2080595991)) (lf 44535120453701) (lf 1630363545496010794) (lf 7379562406379015110684)) (node (node (lf 126456052433063) (lf 936849887495585812) (lf 126456052433063) (lf 126456052433063)) (lf 14966972615) (lf 2023655) (lf 1572928))) (node (node (node (lf 13221601413) (lf 8265123241897275113548) (lf 13221601413) (lf 13221601413)) (lf 135802505339063) (lf 15101305045) (lf 3178785)) (node (node (lf 5704491029) (lf 138001058578458) (lf 5704491029) (lf 5704491029)) (lf 9445602264933595545760) (lf 57731273252903) (lf 3539307)) (node (node (lf 1318945) (lf 1130517869235929162) (lf 1318945) (lf 1318945)) (lf 1712329) (lf 8523735087) (lf 9371864809538799108124)) (node (node (lf 26941055131661) (lf 8560036935707285307424) (lf 26941055131661) (lf 26941055131661)) (lf 6107603027) (lf 2056429) (lf 119860995244116))) (node (node (node (lf 112711552868493) (lf 9371954915616207143002) (lf 112711552868493) (lf 112711552868493)) (lf 12886417590) (lf 15101321375) (lf 3408193)) (node (node (lf 6107144219) (lf 1130525562998865952) (lf 6107144219) (lf 6107144219)) (lf 1613893) (lf 135805189808295) (lf 3391869)) (node (node (lf 1008894837821505680) (lf 7231790286609372577804) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 44535388921869) (lf 2056437) (lf 1409068)) (node (node (lf 8707709974640019669132) (lf 828759099599880230) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1728711) (lf 1720444884563640382) (lf 126459138850916))) (node (node (node (lf 1695919) (lf 1130493675819008012) (lf 1695919) (lf 1695919)) (lf 4362592311) (lf 15101321377) (lf 3211601)) (node (node (lf 10478164982626875817996) (lf 1130531060959739942) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 125907840311429) (lf 136904835916005) (lf 109961632350236)) (node (node (lf 1351717) (lf 882806691430170636) (lf 1351717) (lf 1351717)) (lf 5436465223) (lf 958549) (lf 105565330604086)) (node (node (lf 16040468655) (lf 909834889216999492) (lf 16040468655) (lf 16040468655)) (lf 15101239497) (lf 3195139) (lf 9371864823832450269238)))) (node (node (node (node (lf 1597603) (lf 9371927879724791709760) (lf 1597603) (lf 1597603)) (lf 12282388643) (lf 6241869901) (lf 3227925)) (node (node (lf 1812127763) (lf 1130507970141470742) (lf 1812127763) (lf 1812127763)) (lf 175926223028256) (lf 130307497681093) (lf 3514795)) (node (node (lf 6375596055) (lf 1130511271360757822) (lf 6375596055) (lf 6375596055)) (lf 128106595147973) (lf 893029) (lf 8265006121918684200988)) (node (node (lf 7046832167) (lf 855785094336987158) (lf 7046832167) (lf 7046832167)) (lf 53331750395977) (lf 1693419988264583272) (lf 119860189937736))) (node (node (node (lf 1179780) (lf 123158993305676) (lf 1179780) (lf 1179780)) (lf 105015642841239) (lf 14832803997) (lf 3309863)) (node (node (lf 85771907383428) (lf 1130514567479771162) (lf 85771907383428) (lf 85771907383428)) (lf 4765294659) (lf 128108608643239) (lf 3391859)) (node (node (lf 35736342732817) (lf 1130534362313244752) (lf 35736342732817) (lf 35736342732817)) (lf 6107537483) (lf 139654017630414) (lf 9371900838335818137628)) (node (node (lf 11068532859376786292772) (lf 1044936279357980704) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14295916691) (lf 2105565) (lf 136353669906516))) (node (node (node (lf 112711552966797) (lf 125359358771296) (lf 112711552966797) (lf 112711552966797)) (lf 136352328261814) (lf 17114587355) (lf 3178821)) (node (node (lf 120407194820755) (lf 1130507971080994852) (lf 120407194820755) (lf 120407194820755)) (lf 55531042054213) (lf 9076843046387410583718) (lf 3506557)) (node (node (lf 1335331) (lf 8191020978444014092300) (lf 1335331) (lf 1335331)) (lf 100344827939109294114897932) (lf 2023651) (lf 8265006130714777223212)) (node (node (lf 3288719399) (lf 891813892429758502) (lf 3288719399) (lf 3288719399)) (lf 2023623) (lf 9445881521099734106334) (lf 1884262))) (node (node (node (lf 3288473613) (lf 1130507969470382092) (lf 3288473613) (lf 3288473613)) (lf 106115691372719) (lf 15101206689) (lf 3391829)) (node (node (lf 121506840682645) (lf 1130511270018580522) (lf 121506840682645) (lf 121506840682645)) (lf 8412670170696942895236) (lf 136355080093924) (lf 123155772080156)) (node (node (lf 125905692565637) (lf 8560226075896518934540) (lf 125905692565637) (lf 125905692565637)) (lf 6375989323) (lf 2023543) (lf 119858981978166)) (node (node (lf 12819226791) (lf 1044949475108126800) (lf 12819226791) (lf 12819226791)) (lf 51133398212635) (lf 3285391) (lf 119858981978166)))) (node (node (node (node (lf 2483134469) (lf 9371972915721065496640) (lf 2483134469) (lf 2483134469)) (lf 34638307581975) (lf 6510321693) (lf 3424537)) (node (node (lf 10403111059) (lf 1130525562327777302) (lf 10403111059) (lf 10403111059)) (lf 106115691389089) (lf 9003074085041039229124) (lf 3424613)) (node (node (lf 12819112095) (lf 1130525565012131902) (lf 12819112095) (lf 12819112095)) (lf 15638012103) (lf 7315693613) (lf 8265042150715703230492)) (node (node (lf 368683) (lf 7453205266386399789082) (lf 368683) (lf 368683)) (lf 12396644407632502259728) (lf 141303956300009) (lf 136352864600136))) (node (node (node (lf 1638544) (lf 9371981929517390020684) (lf 1638544) (lf 1638544)) (lf 135801968320663) (lf 12913153249393756454942) (lf 3522871)) (node (node (lf 1237015) (lf 1130534358689366042) (lf 1237015) (lf 1237015)) (lf 13624713411) (lf 135805324288199) (lf 3424633)) (node (node (lf 87046201075363972919820304) (lf 5682263784414951669772) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 120410282221763) (lf 1144045712428351662) (lf 8412724189696705167388)) (node (node (lf 95119232770189) (lf 8560054952304818077732) (lf 95119232770189) (lf 95119232770189)) (lf 14698569923) (lf 1941725) (lf 1785946))) (node (node (node (lf 918828892453707908) (lf 138000118751274) (lf 918828892453707908) (lf 918828892453707908)) (lf 172627486720042) (lf 17114587295) (lf 3227975)) (node (node (lf 119857237680274) (lf 1130500274633703462) (lf 119857237680274) (lf 119857237680274)) (lf 117111747289283) (lf 66527500755017) (lf 3441023)) (node (node (lf 12013838499) (lf 828747003226963980) (lf 12013838499) (lf 12013838499)) (lf 8707854109071898132676) (lf 2056403) (lf 8412634126500250615852)) (node (node (lf 4228243499) (lf 1044936279760633894) (lf 4228243499) (lf 4228243499)) (lf 14966907031) (lf 17249067257) (lf 8043645207327418089526))) (node (node (node (lf 5436219409) (lf 1130534357749841932) (lf 5436219409) (lf 5436219409)) (lf 140200686117023) (lf 1859683) (lf 3539285)) (node (node (lf 8117414157133615939724) (lf 1130525563669954602) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1468229558850879559) (lf 7449976907) (lf 136349911810076)) (node (node (lf 125355399856260) (lf 6493974571253223391252) (lf 125355399856260) (lf 125355399856260)) (lf 7449862223) (lf 8523800679) (lf 136351656640566)) (node (lf 1450033) (lf 12765570287955625000986) (lf 3547567) (lf 126456051843126))))) (node (node (node (node (node (lf 548883) (lf 8265060184905422045248) (lf 548883) (lf 548883)) (lf 106114751766673) (lf 9224371956933029675162) (lf 3326221)) (node (node (lf 1319057) (lf 1130534358286712852) (lf 1319057) (lf 1319057)) (lf 1144019871287656606) (lf 15369789603) (lf 3162463)) (node (node (lf 2214846487) (lf 1130517867491098672) (lf 2214846487) (lf 2214846487)) (lf 15503843527) (lf 7449698347) (lf 8486322014807327686684)) (node (node (lf 100067236438178) (lf 828753600833699860) (lf 100067236438178) (lf 100067236438178)) (lf 13893198023) (lf 17114783975) (lf 119859653066816))) (node (node (node (lf 1613957) (lf 8265096220299510841420) (lf 1613957) (lf 1613957)) (lf 101717107957911) (lf 14832853205) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 1130494776270176282) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 141300197695665) (lf 1892455) (lf 3391851)) (node (node (lf 12819095703) (lf 1130517868967493702) (lf 12819095703) (lf 12819095703)) (lf 1646789) (lf 1957999) (lf 8265060165114212745244)) (node (node (lf 11678343330) (lf 8560027928508030550048) (lf 11678343330) (lf 11678343330)) (lf 941365585509941392) (lf 893021) (lf 1671244))) (node (node (node (lf 9887797121270329483268) (lf 9371981933915436531796) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 9076653869361651826838) (lf 123710025195727) (lf 3522875)) (node (node (lf 2214780949) (lf 1130507970812559392) (lf 2214780949) (lf 2214780949)) (lf 14161633475) (lf 135805726941383) (lf 3187075)) (node (node (lf 123708011454621) (lf 6493920523659648335884) (lf 123708011454621) (lf 123708011454621)) (lf 119860593516738) (lf 811059) (lf 112161729380396)) (node (node (lf 8707709976289488486564) (lf 1044936279626416164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295802005) (lf 69826975227967) (lf 1835104))) (node (node (node (lf 1695889) (lf 1130485979237498892) (lf 1695889) (lf 1695889)) (lf 12953559197) (lf 1585320401457348640) (lf 3260747)) (node (node (lf 15944730714125) (lf 1130514568285077542) (lf 15944730714125) (lf 15944730714125)) (lf 125907571875973) (lf 7047258185) (lf 8264916049926136627228)) (node (node (lf 12013887651) (lf 828753600296828940) (lf 12013887651) (lf 12013887651)) (lf 8707854109071898083468) (lf 9224480056518695862450) (lf 125355869110316)) (node (node (lf 11879702699) (lf 1044936280431722544) (lf 11879702699) (lf 11879702699)) (lf 1843401) (lf 1157564758855778496) (lf 8043699250522946633782)))) (node (node (node (node (lf 1597573) (lf 116561118134336) (lf 1597573) (lf 1597573)) (lf 105564995960976) (lf 1810525) (lf 3260687)) (node (node (lf 14027071633) (lf 1130494776001740822) (lf 14027071633) (lf 14027071633)) (lf 1581121) (lf 57731139018789) (lf 3408225)) (node (node (lf 4228112411) (lf 138001461477438) (lf 4228112411) (lf 4228112411)) (lf 57729796874311) (lf 1630362445313294378) (lf 7527136358968959959068)) (node (node (lf 1035927981531652258) (lf 999900282278887444) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 16040714439) (lf 16577781943) (lf 136352327729216))) (node (node (node (lf 11074183301) (lf 119860458373196) (lf 11074183301) (lf 11074183301)) (lf 101717107859607) (lf 15101305037) (lf 3277089)) (node (node (lf 10182981046450943836164) (lf 1130507970409906202) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9445602264933595480224) (lf 61029808136231) (lf 3285391)) (node (node (lf 4362346527) (lf 1130525565817438282) (lf 4362346527) (lf 4362346527)) (lf 15638077641) (lf 69826438291503) (lf 8043735265026314502172)) (node (node (lf 24741897609229) (lf 8560081971703559094304) (lf 24741897609229) (lf 24741897609229)) (lf 1745107) (lf 2056413) (lf 123159530176596))) (node (node (node (lf 95118293049477) (lf 126458467762266) (lf 95118293049477) (lf 95118293049477)) (lf 136352328261814) (lf 140202833862863) (lf 3440961)) (node (node (lf 10404368998033204142098) (lf 1130534359092019232) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 55531042021443) (lf 9076870068535266394310) (lf 3416479)) (node (node (lf 1008911880453079196) (lf 7305577262904345001996) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 42336231399437) (lf 2007251) (lf 8043600165833586163756)) (node (node (lf 8707709976289488437388) (lf 7674638259462424887334) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1728663) (lf 1720444884563509310) (lf 1867876))) (node (node (node (lf 113261375897744) (lf 1130494775330652172) (lf 113261375897744) (lf 113261375897744)) (lf 8523358271) (lf 123710025113761) (lf 3244369)) (node (node (lf 10478164982626875768844) (lf 1130534359494672422) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 125908377182341) (lf 128108608659657) (lf 112160655638556)) (node (node (lf 6778298403) (lf 909828289194442764) (lf 6778298403) (lf 6778298403)) (lf 6376005711) (lf 2040053) (lf 109963377180726)) (node (node (lf 11745452199) (lf 936856486981271620) (lf 11745452199) (lf 11745452199)) (lf 16711950537) (lf 3219847) (lf 116560447045686)))) (node (node (node (node (lf 106663500726404) (lf 123158187999296) (lf 106663500726404) (lf 106663500726404)) (lf 12282388627) (lf 6241869853) (lf 3227927)) (node (node (lf 10403094675) (lf 1130512368188047382) (lf 10403094675) (lf 10403094675)) (lf 1441187619047604256) (lf 125909316706469) (lf 3539297)) (node (node (lf 6375858207) (lf 1130512370872401982) (lf 6375858207) (lf 6375858207)) (lf 13490512069) (lf 893005) (lf 8412580074508629049372)) (node (node (lf 7046832165) (lf 936849887629803542) (lf 7046832165) (lf 7046832165)) (lf 101553310987325458780586000) (lf 1693419988264583272) (lf 123158724870216))) (node (node (node (lf 13422952580) (lf 9371954907919625748556) (lf 13422952580) (lf 13422952580)) (lf 100617327796375) (lf 14832738461) (lf 3457321)) (node (node (lf 116558702747794) (lf 1130517866014703642) (lf 116558702747794) (lf 116558702747794)) (lf 5033730115) (lf 135805726957799) (lf 3252619)) (node (node (lf 53330676293661) (lf 1130534363252768862) (lf 53330676293661) (lf 53330676293661)) (lf 6107553867) (lf 139654017630382) (lf 8486484144393913319452)) (node (node (lf 11068532857727317475340) (lf 8560226086891635212320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1794259) (lf 2105533) (lf 139652204838996))) (node (node (node (lf 774704907479523460) (lf 9371981940512506298464) (lf 774704907479523460) (lf 774704907479523460)) (lf 16644571321) (lf 14967070879) (lf 3195205)) (node (node (lf 86871888846994) (lf 1130517866685792292) (lf 86871888846994) (lf 86871888846994)) (lf 55531042086981) (lf 9076870068535266164902) (lf 3539325)) (node (node (lf 2886000675) (lf 8559955859918876213260) (lf 2886000675) (lf 2886000675)) (lf 114912724082885) (lf 2023635) (lf 105564659515436)) (node (node (lf 4228259887) (lf 909828290939273254) (lf 4228259887) (lf 4228259887)) (lf 1630359) (lf 9445881521099734106302) (lf 2031736))) (node (node (node (lf 5435957261) (lf 1130512367516958732) (lf 5435957261) (lf 5435957261)) (lf 106115691372703) (lf 17248821409) (lf 3424597)) (node (node (lf 6936696433977169445004) (lf 1130512369530224682) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1630279) (lf 128108541542600) (lf 125354795368476)) (node (node (lf 94569074278532) (lf 7674539170375017906196) (lf 94569074278532) (lf 94569074278532)) (lf 7449731147) (lf 8523817079) (lf 123157516910646)) (node (node (lf 16040452263) (lf 1044957171689521246) (lf 16040452263) (lf 16040452263)) (lf 52232909840411) (lf 3318163) (lf 9371927874227233570870)))) (node (node (node (node (lf 4630618117) (lf 126456722931776) (lf 4630618117) (lf 4630618117)) (lf 11437512784544503578662) (lf 6241820749) (lf 3490073)) (node (node (lf 12013723795) (lf 1130531059885998102) (lf 12013723795) (lf 12013723795)) (lf 106115691323553) (lf 9003074085041039229092) (lf 3457381)) (node (node (lf 14966595743) (lf 1130531062570352702) (lf 14966595743) (lf 14966595743)) (lf 1646791) (lf 15906676941) (lf 9150485866255372320796)) (node (node (lf 385067) (lf 7674566195271317061658) (lf 385067) (lf 385067)) (lf 123709085573325) (lf 16712016057) (lf 116561923440716))) (node (node (node (lf 13422952580) (lf 8265123246295321624660) (lf 13422952580) (lf 13422952580)) (lf 7010591510958326464662) (lf 105785658228184424664121374) (lf 3359035)) (node (node (lf 1252030385236402194) (lf 1130493677161185312) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 14161584323) (lf 128108608413863) (lf 3449251)) (node (node (lf 106113677910173) (lf 5903624713299868942348) (lf 106113677910173) (lf 106113677910173)) (lf 981897982156300482) (lf 974947) (lf 9371954881531346681884)) (node (node (lf 130304007577741) (lf 828759099465662500) (lf 130304007577741) (lf 130304007577741)) (lf 14698569875) (lf 1941693) (lf 136354072559706))) (node (node (node (lf 253969) (lf 138000521404464) (lf 253969) (lf 253969)) (lf 172627486720026) (lf 9371954918371161129118) (lf 3260743)) (node (node (lf 119857371898002) (lf 134702523793446) (lf 119857371898002) (lf 119857371898002)) (lf 125907840311491) (lf 8121032807) (lf 94568469331996)) (node (node (lf 15235063971) (lf 7674539165976971395084) (lf 15235063971) (lf 15235063971)) (lf 8117504253868195217548) (lf 2056371) (lf 112161729380396)) (node (node (lf 7449468971) (lf 1071957877524906022) (lf 7449468971) (lf 7449468971)) (lf 1108007568218308758) (lf 17249067233) (lf 8412580088802280210486))) (node (node (node (lf 1187981) (lf 1130488178797658132) (lf 1187981) (lf 1187981)) (lf 140200551833775) (lf 827491) (lf 3359067)) (node (node (lf 8117414155484147122316) (lf 1130534359763107882) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1468229558850871362) (lf 7449976875) (lf 139648446742556)) (node (node (lf 125355869642884) (lf 828750302298767380) (lf 125355869642884) (lf 125355869642884)) (lf 14027448523) (lf 8523800631) (lf 139650191573046)) (node (lf 4362477613) (lf 12765561280206010400794) (lf 3383707) (lf 9371981917422762115126))))) (node (node (node (node (node (lf 1161964990027153412) (lf 112163071557696) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 864788446912544912) (lf 9224371956933029609626) (lf 3162383)) (node (node (lf 1450129) (lf 1130488178931875862) (lf 1450129) (lf 1450129)) (lf 1144019871287591070) (lf 15504007363) (lf 3277151)) (node (node (lf 4228128799) (lf 1130525564072607792) (lf 4228128799) (lf 4228128799)) (lf 1035941177416278210) (lf 1630363545496207434) (lf 100066027552796)) (node (node (lf 126455515504802) (lf 7674593213570546450452) (lf 126455515504802) (lf 126455515504802)) (lf 14966972619) (lf 2089207) (lf 123158187999296))) (node (node (node (lf 10000375941) (lf 116561923440716) (lf 10000375941) (lf 10000375941)) (lf 105015777091751) (lf 14832853197) (lf 3391773)) (node (node (lf 1220629) (lf 1130496975293464602) (lf 1220629) (lf 1220629)) (lf 141300197630113) (lf 61029942616135) (lf 3441003)) (node (node (lf 14966579351) (lf 1130531063107223622) (lf 14966579351) (lf 14966579351)) (lf 15638012101) (lf 8523735143) (lf 8412634117704157593628)) (node (node (lf 1417261) (lf 6494001599448057430048) (lf 1417261) (lf 1417261)) (lf 1008921229322158224) (lf 208914994790492) (lf 136353133035596))) (node (node (node (lf 95118293082253) (lf 139652204838996) (lf 95118293082253) (lf 95118293082253)) (lf 9076653868811560468630) (lf 140202833862875) (lf 3350935)) (node (node (lf 18790744084) (lf 1130512368859136032) (lf 18790744084) (lf 18790744084)) (lf 15235375299) (lf 135805726941351) (lf 3219847)) (node (node (lf 123708011454609) (lf 828743704692031500) (lf 123708011454609) (lf 123708011454609)) (lf 1679437) (lf 13651122103079349665842) (lf 116559775957036)) (node (node (lf 8707655931444491223180) (lf 8560226089090658467876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9003002017000365523092) (lf 69826438225983) (lf 136354475212896))) (node (node (node (lf 1433759) (lf 1130488178260787212) (lf 1433759) (lf 1433759)) (lf 12684992669) (lf 1585320401323032608) (lf 3457357)) (node (node (lf 18143888187405) (lf 1130517866820010022) (lf 18143888187405) (lf 18143888187405)) (lf 125908377247941) (lf 8121032777) (lf 100066027552796)) (node (node (lf 15235113123) (lf 8560054939110678544396) (lf 15235113123) (lf 15235113123)) (lf 1695823) (lf 991349) (lf 126455380754476)) (node (node (lf 11879702695) (lf 8560226095687728234544) (lf 11879702695) (lf 11879702695)) (lf 2040033) (lf 3162371) (lf 8486421108292781178934)))) (node (node (node (node (lf 1335443) (lf 8265123235300205346880) (lf 1335443) (lf 1335443)) (lf 105564995944592) (lf 6510321755) (lf 3293455)) (node (node (lf 14027202705) (lf 1130496975025029142) (lf 14027202705) (lf 14027202705)) (lf 35738356162593) (lf 107598678076773038304280644) (lf 3440993)) (node (node (lf 6375596059) (lf 138002669437008) (lf 6375596059) (lf 6375596059)) (lf 57729796874309) (lf 1630363544824922154) (lf 7822284264148849655836)) (node (node (lf 3288653861) (lf 7674755343157132083220) (lf 3288653861) (lf 3288653861)) (lf 16040845519) (lf 2023607) (lf 139650862661696))) (node (node (node (lf 13221666949) (lf 9371927886321861476428) (lf 13221666949) (lf 13221666949)) (lf 135802102669479) (lf 15101304989) (lf 3227943)) (node (node (lf 117108525670547) (lf 1130511268944838682) (lf 117108525670547) (lf 117108525670547)) (lf 9445602263833815416992) (lf 131407277777123) (lf 3482023)) (node (node (lf 4362346525) (lf 1130534361910591562) (lf 4362346525) (lf 4362346525)) (lf 1908937) (lf 140203773452495) (lf 8265096193911231774748)) (node (node (lf 26941055082509) (lf 855785095008075808) (lf 26941055082509) (lf 26941055082509)) (lf 14698586323) (lf 2056381) (lf 126458065109076))) (node (node (node (lf 112710479093893) (lf 9371981937213971415130) (lf 112710479093893) (lf 112710479093893)) (lf 136352328261814) (lf 140202833862815) (lf 3522881)) (node (node (lf 120407194837147) (lf 1130494776941264932) (lf 120407194837147) (lf 120407194837147)) (lf 46734412161093) (lf 9076870068535266394278) (lf 3441021)) (node (node (lf 1008911880453079184) (lf 7453151215494289850380) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 59928551710733) (lf 2007219) (lf 100067101294636)) (node (node (lf 1433647) (lf 855785095410728998) (lf 1433647) (lf 1433647)) (lf 1827015) (lf 140204310388927) (lf 136354743648356))) (node (node (node (lf 1187857) (lf 1130496974353940492) (lf 1187857) (lf 1187857)) (lf 69823350956087) (lf 141302345490593) (lf 3342673)) (node (node (lf 88521223397525) (lf 1130500274902138922) (lf 88521223397525) (lf 88521223397525)) (lf 7822338331541218279556) (lf 136904835915977) (lf 116558702215196)) (node (node (lf 6778363941) (lf 936849886958714892) (lf 6778363941) (lf 6778363941)) (lf 7449747535) (lf 2007269) (lf 112162400469046)) (node (node (lf 12819226795) (lf 936857586492899398) (lf 12819226795) (lf 12819226795)) (lf 136354475966664) (lf 3227907) (lf 8265123229802647207990)))) (node (node (node (node (lf 1089541) (lf 9371954901322555981888) (lf 1089541) (lf 1089541)) (lf 100067571941522) (lf 6510321749) (lf 3277079)) (node (node (lf 12013707411) (lf 1130514567211335702) (lf 12013707411) (lf 12013707411)) (lf 175926222913568) (lf 130307766132933) (lf 3375461)) (node (node (lf 10805829787) (lf 1130514569895690302) (lf 10805829787) (lf 10805829787)) (lf 14027399367) (lf 892973) (lf 105563585773596)) (node (node (lf 162734700625956) (lf 1044936278686892054) (lf 162734700625956) (lf 162734700625956)) (lf 12396576851988690042896) (lf 206716307161204) (lf 125357748158536))) (node (node (node (lf 13422952580) (lf 125358016593996) (lf 13422952580) (lf 13422952580)) (lf 105015642742935) (lf 1826911) (lf 3391789)) (node (node (lf 116558232961156) (lf 1130525562596212762) (lf 116558232961156) (lf 116558232961156)) (lf 5033746499) (lf 131407277777095) (lf 3375481)) (node (node (lf 4362346513) (lf 1130534363923857512) (lf 4362346513) (lf 4362346513)) (lf 12175256455500821782594) (lf 131407076245678) (lf 119857237147676)) (node (node (lf 97318390292645) (lf 8781695102167609573408) (lf 97318390292645) (lf 97318390292645)) (lf 1728707) (lf 2007277) (lf 123159932829786))) (node (node (node (lf 918820095555379332) (lf 139653010145376) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228276251) (lf 140202699612319) (lf 3162439)) (node (node (lf 981871590655615122) (lf 1130534359360454692) (lf 981871590655615122) (lf 981871590655615122)) (lf 97926681079912863791333380) (lf 9076870067985174806694) (lf 3359103)) (node (node (lf 11208532131) (lf 8781316788803793485836) (lf 11208532131) (lf 11208532131)) (lf 112713566560397) (lf 2023603) (lf 7822338316140471222316)) (node (node (lf 7449485359) (lf 936849888703545382) (lf 7449485359) (lf 7449485359)) (lf 2023575) (lf 9445881521099733975230) (lf 2080894))) (node (node (node (lf 3288604689) (lf 1130514566540247052) (lf 3288604689) (lf 3288604689)) (lf 140200686117047) (lf 141302345375905) (lf 3473749)) (node (node (lf 8117288054694580748428) (lf 1130514568553513002) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1468216364308684866) (lf 136355080093896) (lf 126454307012636)) (node (node (lf 125355869642914) (lf 6051252713483388846100) (lf 125355869642914) (lf 125355869642914)) (lf 6375989319) (lf 8121147495) (lf 125356540198966)) (node (lf 16040583343) (lf 50033349713947) (lf 3350935) (lf 123157516910646)))) (node (node (node (node (lf 1155205) (lf 139650862661696) (lf 1155205) (lf 1155205)) (lf 11437512784544503578646) (lf 6241820701) (lf 3522841)) (node (node (lf 14161207443) (lf 1130534358420930582) (lf 14161207443) (lf 14161207443)) (lf 106115557171377) (lf 9003056068993060733092) (lf 3506533)) (node (node (lf 10671579287) (lf 1130534361105285182) (lf 10671579287) (lf 10671579287)) (lf 15638012103) (lf 15906676909) (lf 9371846795140289593372)) (node (node (lf 95669055742114) (lf 828753601236353050) (lf 95669055742114) (lf 95669055742114)) (lf 123709085556881) (lf 9445854497302812360888) (lf 119860458373196))) (node (node (node (lf 1155085) (lf 119860995244116) (lf 1155085) (lf 1155085)) (lf 9076653869361651925158) (lf 12913288357932668928030) (lf 3391803)) (node (node (lf 12282159251) (lf 1130494776672829472) (lf 12282159251) (lf 12282159251)) (lf 15235326147) (lf 131407143526599) (lf 3473785)) (node (node (lf 123705863954589) (lf 6051198665889813790732) (lf 123705863954589) (lf 123705863954589)) (lf 113263389532354) (lf 974931) (lf 9371972895929856196636)) (node (node (lf 103915460010125) (lf 7674638258362913259556) (lf 103915460010125) (lf 103915460010125)) (lf 12544308438262509879364) (lf 1810621) (lf 139652607492186))) (node (node (node (lf 1216014783430770704) (lf 138003608412254) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 172627486654490) (lf 1843297) (lf 3293511)) (node (node (lf 1286173) (lf 138001058676774) (lf 1286173) (lf 1286173)) (lf 125908377182403) (lf 7047274569) (lf 7084324429206577840156)) (node (node (lf 11476983971) (lf 828750301761896460) (lf 11476983971) (lf 11476983971)) (lf 8707800064226900869260) (lf 1859795) (lf 116559775957036)) (node (node (lf 4228243495) (lf 8560226090190170095654) (lf 4228243495) (lf 4228243495)) (lf 1843413) (lf 17249067201) (lf 105565330604086))) (node (node (node (lf 10805715085) (lf 1130491477332590612) (lf 10805715085) (lf 10805715085)) (lf 140200551833759) (lf 843875) (lf 3391835)) (node (node (lf 8117414157133615890572) (lf 1130507971886301232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 127007486189767) (lf 7315677259) (lf 7084369465202851627036)) (node (node (lf 6912663591) (lf 7010483405318030360596) (lf 6912663591) (lf 6912663591)) (lf 14027448519) (lf 17114800375) (lf 109964048269376)) (node (lf 4362477585) (lf 122610245001371) (lf 3178765) (lf 139650191573046))))) (node (node (node (node (node (lf 1204357) (lf 8043735284817523802176) (lf 1204357) (lf 1204357)) (lf 105564995961004) (lf 9224362949183415074970) (lf 3211535)) (node (node (lf 1712273) (lf 1130491477466808342) (lf 1712273) (lf 1712273)) (lf 9371810785588483047582) (lf 15504007331) (lf 3318163)) (node (node (lf 6375612447) (lf 1130534360165761072) (lf 6375612447) (lf 6375612447)) (lf 1646665) (lf 1630363545496207402) (lf 9371765730346996776988)) (node (node (lf 126456052375714) (lf 855785094202769428) (lf 126456052375714) (lf 126456052375714)) (lf 16040714443) (lf 17114783927) (lf 125357211287616))) (node (node (node (lf 11074117765) (lf 9371900864724097204300) (lf 11074117765) (lf 11074117765)) (lf 105015777091735) (lf 14832853149) (lf 3440925)) (node (node (lf 1946329093) (lf 1130500273828397082) (lf 1946329093) (lf 1946329093)) (lf 9445602264933595545776) (lf 61029942616103) (lf 3457387)) (node (node (lf 14966841503) (lf 1130534361642156102) (lf 14966841503) (lf 14966841503)) (lf 15638077641) (lf 8523735119) (lf 112160655638556)) (node (node (lf 26941055131685) (lf 828753601639006240) (lf 26941055131685) (lf 26941055131685)) (lf 1008921229187940496) (lf 2105595) (lf 139651667968076))) (node (node (node (lf 112710479126669) (lf 123159932829786) (lf 112710479126669) (lf 112710479126669)) (lf 136902151184567) (lf 17114603743) (lf 3375425)) (node (node (lf 1269787) (lf 1130514567882424352) (lf 1269787) (lf 1269787)) (lf 8338874188302428700867) (lf 131407143297191) (lf 3375485)) (node (node (lf 864779649745649808) (lf 7010429357724455305228) (lf 864779649745649808) (lf 864779649745649808)) (lf 44535388921925) (lf 2023669) (lf 123156845821996)) (node (node (lf 8707709976289488486540) (lf 828755801064947750) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1827027) (lf 1720444884563640414) (lf 139653010145376))) (node (node (node (lf 1695903) (lf 1130491476795719692) (lf 1695903) (lf 1695903)) (lf 1564735) (lf 15101321425) (lf 3178833)) (node (node (lf 10478164982626875818004) (lf 1130525563401519142) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 117111747289221) (lf 13282196222757368004680) (lf 105563585773596)) (node (node (lf 8338730055520019054755) (lf 8560081960708442816524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5436465227) (lf 958565) (lf 139649520484396)) (node (node (lf 12819243183) (lf 1044939579503476798) (lf 12819243183) (lf 12819243183)) (lf 2040009) (lf 3187075) (lf 112162400469046)))) (node (node (node (node (lf 1597587) (lf 119859653066816) (lf 1597587) (lf 1597587)) (lf 450611) (lf 6241869909) (lf 3326223)) (node (node (lf 1204243) (lf 1130500273559961622) (lf 1204243) (lf 1204243)) (lf 175926223028272) (lf 107598678076773038304280612) (lf 3490145)) (node (node (lf 4228112407) (lf 138004682702958) (lf 4228112407) (lf 4228112407)) (lf 13490512069) (lf 1941613) (lf 8043645193033766928412)) (node (node (lf 7046750245) (lf 828753600967917590) (lf 7046750245) (lf 7046750245)) (lf 1712209) (lf 2039929) (lf 112163608428616))) (node (node (node (lf 13221798021) (lf 8412724216084984234060) (lf 13221798021) (lf 13221798021)) (lf 105015642841255) (lf 14832804045) (lf 3260711)) (node (node (lf 117108525670533) (lf 1130512368456482842) (lf 117108525670533) (lf 117108525670533)) (lf 1597507) (lf 128108608643271) (lf 3359091)) (node (node (lf 6509830173) (lf 1130525566220091472) (lf 6509830173) (lf 6509830173)) (lf 1663051) (lf 140203773452463) (lf 116558702215196)) (node (node (lf 59926672416781) (lf 936849888300892192) (lf 59926672416781) (lf 59926672416781)) (lf 14295916739) (lf 2105581) (lf 1736788))) (node (node (node (lf 112711552835717) (lf 139652607492186) (lf 112711552835717) (lf 112711552835717)) (lf 16644513974) (lf 14967070927) (lf 3547567)) (node (node (lf 120407060603027) (lf 1130496975964553252) (lf 120407060603027) (lf 120407060603027)) (lf 55530505183301) (lf 8781695141208057757862) (lf 3473789)) (node (node (lf 1008911880453062800) (lf 7674512144379207122956) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 44535388872717) (lf 2056439) (lf 7527136367765052981292)) (node (node (lf 3288719403) (lf 882806693175001126) (lf 3288719403) (lf 3288719403)) (lf 1826967) (lf 140203773386943) (lf 139653278580836))) (node (node (node (lf 2214731789) (lf 1130500272888872972) (lf 2214731789) (lf 2214731789)) (lf 8523341879) (lf 123709890896033) (lf 3375445)) (node (node (lf 88521223397517) (lf 1130507971483648042) (lf 88521223397517) (lf 88521223397517)) (lf 8412634141899923931268) (lf 136904835899593) (lf 119857237147676)) (node (node (lf 125905692565667) (lf 7674737324360576057356) (lf 125905692565667) (lf 125905692565667)) (lf 5302214727) (lf 2007253) (lf 116560447045686)) (node (node (lf 16040452267) (lf 999913478834339920) (lf 16040452267) (lf 16040452267)) (lf 1794139) (lf 3252619) (lf 8486484158687564480566)))) (node (node (node (node (lf 1409392645) (lf 125357211287616) (lf 1409392645) (lf 1409392645)) (lf 1499191) (lf 6510321741) (lf 3293463)) (node (node (lf 14161191059) (lf 1130517865746268182) (lf 14161191059) (lf 14161191059)) (lf 106115691389105) (lf 128108474179749) (lf 3391845)) (node (node (lf 10805829783) (lf 1130517868430622782) (lf 10805829783) (lf 10805829783)) (lf 14027399367) (lf 7315693645) (lf 9371810766343270563868)) (node (node (lf 1400875) (lf 828750302701420570) (lf 1400875) (lf 1400875)) (lf 12396644407632502292496) (lf 206716307144808) (lf 1638472))) (node (node (node (lf 1638532) (lf 126457528238156) (lf 1638532) (lf 1638532)) (lf 135802505322647) (lf 69825498701915) (lf 3309873)) (node (node (lf 116558702747780) (lf 1130531060154433562) (lf 116558702747780) (lf 116558702747780)) (lf 13356277955) (lf 131407277777063) (lf 3408249)) (node (node (lf 6510092321) (lf 5534689831825006821388) (lf 6510092321) (lf 6510092321)) (lf 120410416455883) (lf 139654017433774) (lf 9371927859933582409756)) (node (node (lf 97318390292621) (lf 828753601907441700) (lf 97318390292621) (lf 97318390292621)) (lf 1728659) (lf 2007229) (lf 125358956118106))) (node (node (node (lf 918828891648401540) (lf 139653278580836) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228210715) (lf 17114587343) (lf 3211591)) (node (node (lf 119857371906203) (lf 1130496976098770982) (lf 119857371906203) (lf 119857371906203)) (lf 125907571876035) (lf 1908841) (lf 3383707)) (node (node (lf 11476967587) (lf 5903651734897633214476) (lf 11476967587) (lf 11476967587)) (lf 114912724033677) (lf 2056419) (lf 8043699245025388494892)) (node (node (lf 3154468903) (lf 999900283486847014) (lf 3154468903) (lf 3154468903)) (lf 14161600663) (lf 9408965512754617893054) (lf 139654620758136))) (node (node (node (lf 5436088337) (lf 1130525561656688652) (lf 5436088337) (lf 5436088337)) (lf 140200686117039) (lf 9445746397716005126304) (lf 3490133)) (node (node (lf 8117414157133615939732) (lf 1130517867088445482) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12027736546106405347394) (lf 136355080077512) (lf 1277980)) (node (node (lf 1026915284114751620) (lf 6125039689778361270292) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7449731143) (lf 8121147447) (lf 1490998)) (node (lf 8781505959783715651750) (lf 12765570287955625001034) (lf 3514795) (lf 9371972910223507357750)))) (node (node (node (node (lf 1220741) (lf 8412634141893413404744) (lf 1220741) (lf 1220741)) (lf 105015777091763) (lf 6241755165) (lf 3162395)) (node (node (lf 12013756563) (lf 1130491477735243802) (lf 12013756563) (lf 12013756563)) (lf 106115557105825) (lf 9003074083391570215076) (lf 3309929)) (node (node (lf 12819095707) (lf 1130534361507938372) (lf 12819095707) (lf 12819095707)) (lf 14027399365) (lf 15906480301) (lf 7822338307344378200092)) (node (node (lf 11678351531) (lf 6125057710773940551712) (lf 11678351531) (lf 11678351531)) (lf 1008921229322191048) (lf 2089211) (lf 123158993305676))) (node (node (node (lf 9887652997286160605188) (lf 123159530176596) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 9076653869361651925142) (lf 12913288357382577569822) (lf 3440955)) (node (node (lf 12282224791) (lf 1130496975696117792) (lf 12282224791) (lf 12282224791)) (lf 13624729795) (lf 131407143526567) (lf 3506553)) (node (node (lf 106113677893777) (lf 6124985642184786214924) (lf 106113677893777) (lf 106113677893777)) (lf 119860593524939) (lf 974899) (lf 9371981903129110954012)) (node (node (lf 130303739076749) (lf 8560081973902582349860) (lf 130303739076749) (lf 130303739076749)) (lf 12544308438262509879316) (lf 9445858999802391134396) (lf 125359358771296))) (node (node (node (lf 1302673) (lf 1103463281961631756) (lf 1302673) (lf 1302673)) (lf 172626681348122) (lf 53332690051105) (lf 3342663)) (node (node (lf 18143888236565) (lf 1130507971215212582) (lf 18143888236565) (lf 18143888236565)) (lf 125907840344261) (lf 66527500738633) (lf 7527046286976412385308)) (node (node (lf 12013854883) (lf 7674566187574735667212) (lf 12013854883) (lf 12013854883)) (lf 8707854109071898132620) (lf 1859763) (lf 119858310889516)) (node (node (lf 7449468967) (lf 8560081977201117233194) (lf 7449468967) (lf 7449468967)) (lf 1745097) (lf 17249018049) (lf 9150449851752004452406))) (node (node (node (lf 11879456909) (lf 1130496974890811412) (lf 11879456909) (lf 11879456909)) (lf 864796144030826654) (lf 15504023779) (lf 3440987)) (node (node (lf 1302559) (lf 1130512369932877872) (lf 1302559) (lf 1302559)) (lf 15503794375) (lf 7315480619) (lf 7527091322972686172188)) (node (node (lf 10847144912193109418018) (lf 7674566191972782178324) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 14966989007) (lf 2040055) (lf 112163071557696)) (node (lf 11215908654132681342992) (lf 120410684874907) (lf 3195149) (lf 7822338327135587500096))))))
set_option maxRecDepth 524288 in
private def p18673 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14e2560c461073129761bc8a5c957f16842cf826b0fe52af64638a3911892aee02f806504152ae647e8219111d2ade55a88b8836b055c0da4ab584ae23ea32fc6450cbd2ace14b820a836f06dc0cf4ab183d214da534ca6900b92abe303805c955b0a84129447580ba0e6423a8604836b06d40d045f182aa17c2555ca8b00b92a0e2b28a82955318e404980fc954f07ec14a428f84d60a3a552c5ad0b522a8e0e58aa18392078c0d1463d8d9618f254fc01f14492a7633686450c052a6e35c864a8beb17d43364a99804600da54bc08515252a560418a93865a00e2548c15d03d6068a2c9c593151f169435b86cb0d9118ce3568632951b001c00e80fd01b12a260498a890c710816102813895171aac3054a8980be184a2cac5650752103c2ca4a87874e118a542c18d11a12a0e2b985928cfb1b2c33e463b800e00c22fdc5fb0c751ae635d86b88c5f0d5c31746718d9619c2540c1a311dd05d608e817494ff083c137825a94fb0e0429b46d58dae1b542e54a7b914a140c4584a79870201aa533c07b14cd29de2cf853690fb024c14c487b90fa21ec43080df10c921ee07280e110f521f643e889f01c6219a467c59f0a6521a6467886910d928ee0108a3a88cf119c22d4a758b4223d451c88f294e7054c255817e94e31acc31648cf835a06a44674a118dae18ea492c4a709562492434c1a710d1248647184ab124117fe36285fe8d5f15142d28a110d5d29be43983d910ed29b60a182ac94d70404070805d008229a630286c30bf9299e00e805294cb00cc531c5ad0b56007400f80fa94c30dcc1bb892094bf197c2fac05d0bea183a510c60900b9247e35986588c6318c4343865c921f23fc441c4ab0ec70ad417d46a38b420dcc1bb8901147223fa31bc0211441187e03c836d03fd184e00f80308c1b179c0c145f38b3e2074292881a8bdf017430485ef0c2602ea0ffc05d0c1a07fc2f986368be307c411281828bcf002401845e589460bea055c0ab0d4605ea055c0ab0c5e0d5c46585ad0b52179c0e485e50246227406185f08bcb02ac31781e70b3e17922f8c883005628f22f2c5e50509179e43c80ab0c5e0d5c465806f0be2079c0d285a10b3e06d40d188d5001a004400c82991172038401f85fd0bce187c3b1828500ce049c091834312662274496809107e6032a3b1c0ab0bca18be2d685a9038e072c0f6862e8d4702ac2d685a90b3e017c0308285040601ec0e38663839618be0ab81a28c2b1b0c32a461180ba18242f7865905e90d5e08c859f03ce0a6c14240ab8156243a102c05d06ae18a20cdc5a101ad02ae2cf819b0156241c14b828500be0812055c0ef11f602ac0d388d5035221e4013854980f600c214cc11f0c7105ae30a86ab0c5d02ae14c890f052e241c05585490b3e05ac46a818d11d6066c1128288853302ac2cf8285033715240f881e711d6241c0c6816b11a902ae2d080ab01de23ec2ac854f00be049c091811f023224cc44e88b90122066c14c45e5852e243a165c5f30c610a664968a3907b505ee00e803082ef1b2c35141758b4217aa077c1ed033d02ae2f888cb015622e4084889d01de243a0b5c175001205ea077c59f044e0a6414040ab8be2232c07f805b0a921d8c2d080d701b603b406e80ef000e0034047888310f2005c01f85fd0c02179c2f785e50c2205dc46a816b01560014165891f0c470c8c01b45f181fe16840808103117222742f5c09901b50d5e3618604833722e44658a5f14ba16b42d585a107e6066c37080cb01f203dc3108623004a015c2f585f1068a181c331833500ba0acc03b891f06ae24c252fc0dd01be03844418879004a014a52ec5a106ea0dc452dc927147224b252cc155030515262d485570a92295c01b832d0646126252bc5a90aae15240108023093d29562b985c9140727fc2c846c78d8e169231cc5a101b50a0e2b98a0285030a0c03282808bf317e431c45f782be05842b14595877e19dc2ca85f70d7d294e20c812f08c5011e023836294a30b241b14a4f8192039a2e5c5730b952916522863a82b305640094a4d8af6172a323c137052117ee2fd86470521292e2b285949493189c339c6bb0ce5291e2cf857d0ba5186e2fb861a8cf71b5c33d4a458dae1ad2521c42d01f12906006800f09111a3613185be833b07ac0ce4359885e146c1728358874f1ae435d868c873f0e7c03183a6947f001c00782ec947b02140184a3b865a00da19dc2bf067528e61c182bf068528de2cf85dd146b09842df4a338b120c12518c65b145f1aac30a44b9860a12bc25c856282b7169434c86bb0d9905660ac815b0ac528b60458a2b865200ca514c083022e051a513c42b06bd289604180309447020c19180328d071b0c341414f88560d8a0a5c14f00be052a510c32b0069287e0428034943b0c9401a4a1b81120a8410544758d86199a19dc383067511be23a846f0b7d285615c8a149433046c235837f08b5285e1be831706090c7e043831f006528561a9837b0675284e21982650b7d0fde20883310a260fdc2d2867b14231b5c3634a0f83de067a506c5650b26123c505c6b70d2f1b2c34b454b8ab2152c28f8a09885616fa503c41106620fea502c097014203da501c593140317244ffc6b513fb1b5c36a49fb83e6060a4fcc5650aee16524fbc3af0762004a4fac20f04d209622c8c5650b21) (ReplayFast.packedGroup 6 0x238444588bd161a233415a809101c2006403780050bda00fa279c219111213cc0c7889a8e071c0c3f788e1094a13cc47447ef8e0613cc49247038b421fbc06487028fcb1f94416887384ae235a41cc54f0aae13542d685ab0b4223ac44e892709e6086449a84a90fde2adc06481b701f21c0a3f1c54f0006019c558855709aa156c3f188e3125a248441c8853848a225410c87f8907324a42d5859f0b4e045c09288c708ee24ac23085c510a51f8e001806715622b3c2a7855b0c0e09143fe811b0fc600f40db87e5105a095c586482d8432095c44647e584ae23ca3f1c54f0aae135453085ad0b56167c2d4835f01f21f8c3f288e510d622f41a480e10dfe09bc39447e58b5216ac1af883910e61f923f1c2570fc51ff656d86078006019c5588065024a095c473860711f11f8e4988b01158a232c1a48073003229aa2f4c0050bd21b1432b8762847b16a42d5835f105a1f8c3fe823d163d1ff62cf87e50a4a1ff23f1c8eb04321f8a449c08500120c7401a47e38b4224c45808a5b06921f8a41cc5a90b560d7c2cf8219112e218c4498349095609bc41c47e58b421f943f748738b3e12ac4918873069214943f447e586621f92357c2550b861aba37ec59f0e0e09ac37e4ae3811a2b861bf806a8007000c0f188e7834602142f345ed8bda1802416c5a90b560d7c2d0859f15c2225c4318349105a09bc3f1417594d2010a001c00302ea29ec0858915113223ba0bac8e711562bdc0ba48e795ee2c62310c621028d08f61f98ae10432239a001c003047a295c11e800304ae29ea001c23d14f6156c2a78003048a23bc47a88d7111a23ec10c88f305e60f343f94acd803a00d23f9c5a10b3e23e456f85c50fe523ce47d88590b42155c2a7859f11e6135459187ef0ff62b2e12a83f507e2170c28084f90d5d08f6001823c957f07a453ac08500d508f60f48085047a0e2c035423d8a9e156457b83da8007000c11e8a7b04ae295e48a88998a0602aa310ca63006113ce19584f314ae00d211ec6210112156c2a78899054208f4514c62d018122660a68a2907c62992330ca63144918b60038a248c43226455f86211166227c03b862d15611886558889900062afc3168257122e01dc4614003957e16842cf88f50cc223ec1b98003019601743108085114a23e4303892f863600e2065c8f511f60dcc304860b0d661aac32c8685125e032c47c492f91ea23ec1b98acd1149188650c8b3111ed181e47d85570a9e23cc26a8b231595000e47a866111f60dcc04288a5157e22fc58d800300ba01bc0bd886c800723ec1b986090d66196400180cb87b223cc15a8b2305f5000e30586ab0d0a181c3628621117e23ec1b9808511ae23bc47c85c507e610ec5718461019624bc0018a74963722fc47a88fb06e62afc2ab854f1636017403b88f7163a0dfc1be8b2311f213545654b1b91f60dcc04286090d66196459988f916360dfc15a8b2311ee0bdc183830911e200ee011803a9667182c355868506e62b3656688ee8cc32ac447a889911ee0d9c55f838d0716198402e8b3180e621b4576c01d0a91198647a88f3056a229447c83f306ce181c3628661066a0d1c1a488f110da008c2a44abf957e07640eb88de957f2afc477462d871a0d9444c805d0c121acc3168b3100c62bb410b8b32966b001c0604b338c760302576cb3304ae2bb44514b3391be2bb60f4859f02a62bb40bf4b318c161aac342836511ea229447b88f9117e2cbe1f98b2d88c210e2595c36506de131c4894b25964a2272594c90111da140c4834ad188d2116a561cac315a223b2593c2b50c212c96281888c964723ec25588d6957f077446b489987022ac20bac10f022622640ba88b4925f16842ab854f0b3e0bcc25584d5109a171449747d9957e1f62590c28d0fb11a8e3518906963f16842cf884f0a4a212a58ec8f706fa23ca58dc8f9071223ca58cc10b021a246258bc461108d24be49788f9011a2c4258ac0e10e6d2c4e36286609623078c0354b0f80fe01aa586c8d7036e21aa585c871036e23ba584c23505112c1e03f8b02960b16841a146558caa1b0c3338398960707940354b0191f606dc43c44c783e6131a558c59f15612bee2cf8afa95eb042c57a4aff80c601a41044afd871a2bee0f9853695f3074c0ee88d895ef167c1c68ab095eb0244579c2190bdd06de0f181b695e31404357491d8d66196444140ab81562472577c06304152bb6251853295d7199c1ca4ae983ea14da573c3810b3e2b960f7853694eb182c35586850c0e1b1433088ef11e629d445f88f911f60cd42e283450876117423088f7062a0e82571c8ef117e23e447d85c5025e10ea307c60f00b92b8644c83f31129296e49983f314b517b635985ec94b7168452d4adf94ea0fcc47c4add80be01941044a7b94f622e239bc5a10b3e17141f9873695b7153c2ac83da95b3118423a44c78b3e131a56bca5f05f12986530892706de24b256ac919024a2242569c60500b92b4656181d311dd2b3e56781df03c2237a567c8eb03ba2472566c5c507e610fa565c5a10b3e23bc47a85c507e62132564c2570a06245255ec5a106e60ddc55e4ac7834a067a358c0650a6d151636586b10a892afe1348abe8fb316842cf87d904de204253bc06700ca29da540c06502a2054c5404ac591f606d446a4ac383b2073c47e44c7898e)) (q (ReplayFast.packedGroup 6 0xc57c810b0b5a156c2a7859f0b4e0aac01980650372238c480892d118e0a3403a815112560494122889504321f8412b852711ea2b1c0ff41b9806601942d385ad00060aac00281f7086a0494102819f08ce06e412a88bd0c26230212ac1a50ab6153c12287d915f2042c12a828d00ea0ccc0ff43898c0e23aa12ac55b0a9e09143ec83f511b2216c4838ab904aa0fdc3ec859f019209ac37e80510fd109563ec83f107ea167c28042058ab6153c12285a70b5a0aac57c8b29040a095c45f42058fb201d41998b25156a140c57a88d683ef169c2d680030556001427985c311821a8c4838255120900ce2d385ad00060aac0028af9021616842cf803311c6240449688c7051a01d40a481511256198448088c700ea16b42d585a10b3e21d407c846701c201a438b845b0a4e11741024151918e24b408585ad0b5616842cf8a5d0b8a0174408860501921b0c38b862914c603e409c807b08c228ac49440338b4e16b400182ab000a16842cf81f702a2170c2f68389117a007403d803300d2067c0dc8613831a22ea280c50109f21abc3f0438995f216842cf828d0c26007403d803311d6155c2a7838909aa17ca309c28d021616842cf86130cc3007403d803300d20dfc0cf81a50372187e30f818d11a5184e2d0859f003a01ec0198069033e06e4303c18d11a917b621a8af9021616b42d585a10b3e03e4233806908b611742f688bd11962af4433807100ba2bd430488870d660f6432c8883118917b6085828d00ea181c43580e10bd9181e08585ed01c221e41b98af500ba218c304891d14dd17b62d085ec8b87000c0028aed0b4e16b415585ab01f2119c03085c30b5a16ac07c88cb11921cdc309887a8b8716842cf828d0b860dcc12a885d10ee03843878acb0e2d170e2d0893310f20fcc070870e82a3169c2d682ab15f2042c2d0859f11b22304351890704aa24142e1801d00f600cc1bf8389120623fc0a882b5095618243598659006a0c1c17b45c3821621bc037805d0c121acc32c8af5111e0f6448744678b5a16a4331819e84ab2be408585a10b3e0fcc2e28811026e04d421d805d15161a120fbc5a70b5a000c15580050aae153c0fb8b2909e6095403d806b0712135412b88fb117e0a342f94255800600142d385ad05562ca42d580f904ae16b42d481c715f216842cf88fb10b222fc436828d01c2181c38786dd0e2e10341fa851504aa170c57840058b5216b4001800503de067c0d18157039600242a440058b3e001403386b0836f000c12b85ad0b52071c2ad854f048a168447688d711f222341f98219036e1d2a002c0050293095c47a400580060014233825702910c7e00e8a2c829316842cf8a1915f2042c47688f906e20fcc18f85a10b3e286447c808b10da01c402e860b0d561a14330814908ba10e2233c005070216842cf846709e518ae1ec82448c0f042c2d088ed10da22fc0708071051a17b609c870f0c560ccc55545e98c160172279c5a70b5a000c1558aed0b5a16ac07c82570b4223b443688bf11f2038414683f30e1d001600185a10b3e0014179838d15a10bce179831f803a2892179c5ab0b520d7c12b85ad0b52071c2d088ed10da23e447b83f306921d5c0dbc869036b00845124005800616b42d0859f0b4e0aac002807b003a02e41c6803388b60f8c01940b984ae02e20a8c36700ba01e403b88c08173169c2d584770b4223b445f88f911ee0a341f98461101900162d385ad00060aac2d5855b0a9e16a41af8005079e09140a8400584ae169c2d5847711da21b445f88f911ee0d2414684611005000e001806501fe001445588b11146077453b8a7b117206d40db819f03460dcc4508865034a002400c80b902ea01cc03788b3145a227a05cc34b069222b418f88b2800b000c03280050172237c17988ef036a068c4688893031e246a179c0b90bd2295a05cc0b90006019412b88e711e902e600180650172068c008854f0bd2001403385571126133411ec31b060902e6001823d023602e42f48acf000a017c1798317159a156c2a782450b5a16ac07c82570b42167c47d885911ae21b444688bf043203843808acb0e0d0bce12b84f2847b156c2a780b9048a17a400282f3000601942ab85ed032e06dc0d18011047a224c2668a16847b0bcc2ab854f1126133411e45ed84ae23ec46b888d04321fca05cc5e9000a000c02f8065022e049405c831714ca181c004801d034617b2303c05f006917b612b88fb10da22fc58a88f88173000c0928117000a0bcc03280bf11ce095c05c45e994ee000a279c11b11ee22fc46b888d06ce01dc57a41518b5a16ac2d4835f01f2095c47b88bf11ae21b4446834901c2086437f40b98b4e16ac23b85a10b3e23dc45f8adf11f211843f6826f10910016001806715622984002891511be02ac4898a81056a12ac05c88910122140c4778b0b036a234400c85e88173237c0338ab10156244c255854f0aae13542d685ab0b4202e408b8ad511860fcc28188ef161606dc07080f90e6500162a7800300ce2ac42ab84d50ab60014471892d1242214c0338ab1125a24842a7855709aa16b42d585a10b3e045c092892b0b8a213412b80c911ea1cfc0db80f8800b1f8c00180671562153c2ab84d500be01942d685ab0ab6181c12287fd023620e43f28197036a06dc0cf81a301f206940a8870309e6) (ReplayFast.packedGroup 6 0x1c3e28084048a8319c434b848d0a820ef2383c3ad03711c0e17281b88e0316341ed46ff8b1a08fa15dc55d07ea095401782bb05d91bf617281f68daf10d419946d38ce618fa368c48300251b3e33983be8d9b15cc52546cb8906120400946c98a7e292a362c3ad05191b0e1d983328d37103c34d46bb95360a42359c141027a01aa358c12908ed1abe0fa85348d5b13cc20046ab84ce0a42353ca8f14951a8e09980e88d431ae4525469f88f6142a34dc3a907f501f603e806a8d3310941794055805201520a7c33f06860ae40a7437186e228c405d4691885a03f2347c01d00a91a26227868787660a32342c11d0132034a33bc51f06c114de03180610a6d19b60428023143919961d9842108820a32076c093022a03b4069466381a6035c050828c8cc3082403483a2898712f426185628cb310c42df4653810a0ca619480388c9f0af4176429f854a0a7c2df42f187860bc2326c31b00691916046820a8c870dac2e14637824601aa235c46b02990a7614e85be8c6b16142ed844706e518c609181e7052e089c13f462d83d20822315c5dd078918960f3812715c5188615882f481eb048c07a4237846e08c42b14325869e01020dfc325006d06f60df81bd0b7d187e50886c68c3b170c575460b8c1609fa30cc5cf0511184e01080308c1707d41c446098952181e15882f6838b16141c441c1838a16ec0e04605880e169414842bd857a0aec2b145f38bb6161422383888487166c27a423b8476155412145ed8c620bda048c091017517961b58ac08baf077457a437186e21d8a1e0c56907810efe2b483be8b2f15942cb43bd8ad20ef2246c5670919123e2b3848e8bab1aec30c45d38d761a62201c6cb0805174636586348b8b1b2c31245c38d862b4a2d2c64f0c99167632786428a93193c30e45398d221a3a280c6910ced13ce35686a6898f1ab433244a18d5a1a6a24fc6d70d41127632286888937191433644998d0e1a7a22dc6ab0d0910263628652880f1b4c2d244058da21692201c6c90b49100636785a487ef1b342d243f58ada126a1f8c59f0bad0f162cf85d28713167c2e843738b3e1752199c5a108050c7e2d0840485e71684203428d8b42100212ac56d093108162b684a083ff15b424e41f78ada127a0dcc56f0789066e2b5859c82f7168420441758042287a0a4c0870c6d04960118a228217176c2df40f583ea29e2079c51b0b7d017607a85bd01e500ce08b8a288007000c2d08033022a18b406d403380062a2402e85ad0b5600c42a4805f006502e603f820a81570024006863900be00c202ec01f0b5a16ac2d08a8c806703f40cd400380062a4405c88b114f602ac457836f056a00cc02e88a7115622a40418a91114a07640da80311142001c00a801d0046069c0bd8865115a2214038834b021e05d202eca911156227c08280ab115e22940ec88a700ea017430486b30cb207cc08581550bca0612085c8a703e622844678193096e22da05cc125000602e408588fd01062a4447789150b5a16ac2d481b5006223440e1801f003a298c01181a7110221c40a48910824b095c092417b822e08ac06041258172000c5488125010623d447685ad0b5616a40da80310386007c00e8a63004621fc436886911e205261b080e306961b7a092c0030172042e54885ad036a16a408581c9003a0224018410b8112079410440b980062a4401980b9122a23bc44c859f03e629f459588c3020223f403a8a911586017430586ab0d0a245c57d838d165e246205cc0031522052400180330b4e16b41558a910172095c2d0859f11da23ec42c88bf051a2074565880e8173000c2cf81f314fa000c01985a70b5a0aac5488afb071a02e2065c05d0c161aac3428438806700cc00140ab8716131a019c5ad000a02140f28a910b5208240bd81c8800b008451e40038066001400188a3114e06d40c688a080670014458800311562be445385ad0b4e0aac44f828d0156032c45c88ab0ab6155c2a785f3006618ac26a40cb9156156c2a780cb06de0ccc457862b1641032e03a8105051a07fc0d28199141e2292055c003000a22ac2d385ad0556228c453889f051a02ac043818d0322228431b88b6815722d444f88b10b5616842d385a9116611dc230880d0662200c576835e800b000c00280ab11be23f40da8a848157001400189150196049448588fd11be02ac2d385ad055606e408581a302ae2a12085c06500d2042a0dcc50311dd049648a891907e604940dc81f70156155c2a784cd163d07de04385ad0b520cac31b8035001200740e581a0837302ac56488ee824b246446185ab0b42169c48b8477162d032e48588df024a032a0dbc1ef0a7105460108034824b0e342d385ad0556167c358810b8b42156c2a7859f08b60f941e7824504a1032e48c83f301962b9c477808711fa16b42d085a903321d7c0e181910c6e246a065c8c3020223f403a81d112320dc402e860b0d561a141f98b2d122d00ce2cf881d04de1f72002c003000a00cc065810b0236020c310410b824a2be40a88b2910e616842cf8a19036a0a2c0858aed10d2187a0a8c907036a0e22065c033019604940a440cb8066032c092c083036a00c4004801d154a0682065c00500662adc1b980cb00060c7c17940cb800600cc092800515f2042c0db825710da01c4065805c824b095c4764033800a))) (q (q (ReplayFast.packedGroup 6 0x157c268440782a6101a439c4510d85212e2ed83728e43103c39048358a26144441a4721883a106c39048378b1611fc265468f80f61a3a407c3ad066502de09080b6901b104c52748058ac60af43fec48700250cd62b98a030b8d0ace1598347066916d625a85b4833b05740ce45338b12132a298c53100d214ca3fcc1e5030911d60e9807908e9123628b848c8fe310cc07e403f81ca00fa3f6c42f03710ef620783a907791f7620783a90fb91fae40684648fbb19c41de403f835a00fa037c4310fb90106072806f00811f9e12a87e38aba06e23eec3ab03711d962c483da854706b4021429d85460a722fac5f5072d1d7e207887a8ebb11ec288848e8ea711fc1fa473589ee13d423f81f689a70ff406d44cf89a615442674705913e165a381c3ab085e1c0a369c5730b8d1b1e28f805106c5172e13585ca8d671604123888e8d6315fc0cd46418a3a16fa31fc2650fc518de21385be8c4711fc268439d803a0e722fdc0230c4516d61c583048a7f07c4584450d8b0e0f12279c5f703050246084809088530ed41628562880f075c0bf4401884a0cdc344439d80f600d21afc13700fb1aec2cb404980920d7c31a85f303ea148c13384470bb615d42bb853f0aca1b1c03e87f90fe21d3429684010fce10ac1ce8279023e04643ee84070e0a014413280f8880f032409685fb04b50e76215827f00d6051e0a2839d08ed01f6024835f0be6148c2b2807d085210ac21684f30b6901f631a827d04ea14fc2b2826706be1b1c02485f30a46111c2ed857500fa018c1c0852d070e11dc3b2884b0802051c41b80510a3e289a03ec5710b3e176c31a84470be607d4024827d0a6a101c1ee853f0aca099c1af86c70a4601f42da86370a1a11dc35984f28a1b18d42f981f50aca148c1ee85b509e601ac35980810a1918de3af84010eb516d641e84011049143613280f90d22024c06d44f38aca17cc291863504ce15d42bb853f0a7a143405484f3077e1b4c40744f38aca13cc09687fc8a1b1cd4200872689e714f43388403077e144c054872680fb21cc29e847700fa289c1ad850f0a3e0b2420288850eb9101e1a18a39067e12141da83db00d608c41ce856308ee16d403e814e80930d7c31a85f303ea148c13384470bb615dc29f853d0a76159421086c30cca0f74063811f065e0e1c12d863f0c82167431e867309e6101c324850f0d8e143428981970d6209d431b847702520a444058753100a01ac1de804914a11ac613f874d0fce1fb4035435f8be618d413384470bb615d42bb853f0a7a14ec2d1840b07ba1fac1f786c3018e096c320863d09e619241af88a30c6e1ac414846378ae20ecc22386c30be619941c38635023e0f740fa84710c6e0f6c15f806b073a0cf231bc5f3070e18d40fa859f0ae2026434282310c6e0e74040881b0ac616dc34880b500160cf240dc387058a0cf23f5c1f50bb6206c208840f082620943f588410e5e09f429686b3111621ce1ce806a903707d42ed87f1109620f413e852d083a106c035873510560e74359888a880314ec1988513080213cc282480f8c6a111c133881b101e21d443987f0901f18d41338447101e21ce21086c3018e096a40dc6350be607d4133887310361f74296827d00d6096412d8199018e03243a9871504ca011421686b301f121ce31a85f303ea099c223887504f21fe4296825904b601ac0cc80c7019205143a6870504ca0114521435f8c6a17cc223852303ea22841af887504f21fe4296806b10e6051428283310e0a1f9c1ce888a90e7099c43988810d010d7e45086350be607d4291881b0fba14b413e806b0a0a141c198832f033220143a9842b073a012428f835e914317cc2918635114609d4450880e914717cc29187f111431994197850490e707d4291887504f21fe4296806b019221cc2838a070e9a065c3f687e6913f1adc34b848c913b0eac44dc58d0ac50b3e28b82ce9133178451a4897803e00da44ac2d1112711ec246488b885a11da43ac58704ea21d2263c3b3051a1d2c1ed42cf859e137c246435188fe222a171c401098e0d420e3c2650a3e01440e342d785ae0b8c009405980520162448c47f05fe1342447c5df033522362b284190d4d222e2758254911310542b4820f04de1b1a443c80d08c5221628083bc910710cc1af48818b3a032412d42838aca09bc141487f88f6123a284c1990a1121ee1d483be90f304bc0624877882e0fda43ac5dd06e512b6256856290e714540cc825f0a0e13cc320487188fe158a356c1990d5a141a10ec577043a292c2fcc5f90d8121be1d982f290db039406f895a8d9f1b3c1fb486b8e1e0ef22c9c5650b2521a601480568d8f14540cc86c714220962433c16302ca158a432c1550309218e08f80d290bb022408c806a90b7022408d806a90b304640f38853853609fa36ac6d50d692126505859090730d241a38948905b159454789f8903b0e2c1c44811879a0b041c484bd0609203629c84049007027c06d47fd8c920a423f9c02f00251fbe2ed83888fdb080c130851f0092071a3f4c377094a0bda3f2c06900c6061400480348e970e0c3a5420d837601fc02b4207841a018410340f1855203c42df47e38866014407e47e18fa61f6627087ca8ec715cc2ca40b78126034a059c0b7000e02ca3a5c2bf06091cde04080568e6700a41aa82b905d9) (ReplayFast.packedGroup 6 0x203a414c26710512ac620b84028437083c10d4aab818e29fa554c4310d192a7631e82588f9310543e44a738a3a1f8c0fb48bf83de00fe43381a2802f005c01f467780a219da282c5110a09141e28885069103178444048938a3e22fa37ec511112501c628d86fc803301c400c457d8bb215f2531c42114c528062138a0086bb147453940f184c603c21adc35d0b720d6a34ec5670d391c3e2b4870e951f080c100806a951b176c2238476951710441fb48ad825a29222bec57d071207d4456452f8b0614bc1e24a4988260ea405483bf14922032544c1e910b509de13c827700d52a1e099841908c52a160e581c90402068a462c04511891bfe2b086fe9227154c2aa80a2900f01ec02b47b592261ed2400c48105ba09523ffc7ff1002106c4034a81840a0fd424082ec86af0d5c0014a7b8abe154411f4a77898a158a348c26302861a423eec6b70fba1d521d8c3ad0762036a539c48302de0fd20b2c1650345230e03088c294df045406d4a6b8426036a532ca29002506c60cc81b094c7110436147ff881e10443ff4a6185ba0ebc0dc48cd8b12233252ec119050a053252dc5b301f9293e2d08a4e94af10542324a5184d21dea527ca1f113528060678a00833f078c0cf489b8766226a523c5bf155203e21d0c05f074101ce00d80729487047c06d487d81f203f4055809310fa00b40018a3d8572004a45bc565116d28d60f681a2945b2c140014a2b84d60a42514c4270776033c514892505e528a62138333019e004a513c0cd066528962c58a1f0ac51f7e13587de8fd7105c3f5428580c2017c14247fb8b1a2332353c5650ff61a9a50fc211143d288e111856290630ecc4184a1f8426004a50ec1f30309249e2b989268fbf09bc3ef4a19886a20c250bc2d7076f16341db82130ac528360288882941700b405a40bf817e1c02503c095012e158a501c06300ce053233bc4330ced20c6213828c858f0ed4163479b8f3620c2500c3bb066527ee3d183910f2d262e1dc833c92b71624266484f88f60b3a0cbc197065e142a282c47b0a0920f62b9884e8ffb20f42088824872f2a741cb44858b12158c24287fc91fb0b640dc44e188f6144427046d58ae61b5243fc51110fd138627088fc926b01e41ca45338abe14ca43fc591141621fa499c4150f5d141e23d85069263020c07e492d810600e2495c0f701f2009405a492983e613ca493ca0114950e8603383a091531594454483f8e9207ec3c447eb87221faa418c831107d1e6e20b84150f3520c620d8830924b0e1419e48b988fe22e2491c9fb0a65248623f81fe91730bfc2994829886a0dca411c82910451d5628985150ea920ee004801105d9208e4118417081a2082411c823082220ea3eec7dd122121c62b68870809b10cc28d804d117124761de87b89237022c02347fb8ae615dc2ba87fa92331594201491789ca1e5a48ac4db0fa1229e2b288a69227105c206879c91df23bc1b049118a2620aa487c13f0555235628d88d49217031c1fd490785720d023acc5d90eb1241609780e6915f106445744878b16121c2b147b58f3e10443da48058aba154c402490392061bc420987b49207103420c86ee905f15943534805830213523e4ca8714951ce640287c88e4b1ce420b84190e491ce6417841f0e7120162c588049067240c419841f0e75240e20b84190e512406480879f083e1bc2480c41708321baa442c423075a00bc01581b89093144442488928d3b146420145c7910a1a72023c433008d056e0ad88928af314942bc85c691ff0b4c2a048fd82da2832414c40f0836105441446d1840a0fd417486d08fd704dc3f5464b8c9617562ea80c490e31634438486b8ad221aa47dc6790a92031244ac4df11291d662be83888e5b1444396447d88fa149428247438a2a144c3a1472d8a2a144c3ac47238e4623ec38f84170e5923ee20c841f10451c8e20d8415083a1c8a302c1330c0923e6162848891ef161c1b9470f8e1e0f0247ac2bf07060cf2247c15b091d23b62cf88ec91e70dec1d248f189be1e5a477c34306f60d8a476c5850ac51a862b986a091d715942b387cc91d309a446048e78bb222b239ac73504092396006800f034601a41a148d780ca019c46b48e3823e0a1234fc5110d3d17262bd826d0b9123862ee838891bf162426a416582ca055c1fa48d981921bca46bc1a300220d0a46ac2df06a1035608e809901a9234e04583a49083149442048d18a4a1f42467c0c107b523361db856291970edc05e87009193157405e80a2918f0edc05148c58406072a461c06502990e9e1d385968dab1b5452548c18d7627e245fc2e9117b05c40fb48bb8aca15a43d848b985d20d8a45bc4030d6e2a0a45ac1e3041522ce35b8590916326244bd8461131522be09980e6915b15f41b948518a222142455c7d10a4a1f52454c5730d4d229e5478596914b1a141ed48a38ae615dc3bd45718ae615dc2b882450ef522764fc877a902314443e5437187a2204201fc075007d0a8e08883708033006415148958a222252192c56f113901ce039832490bb079c42e45e580ee17920edc1db14e50ace1b382b28083005c02046c788661b1a29fc1230a7d22861368a4c913f168406c800f01ae019c1a1811f000514362ee850c911f1764523488b871a07bc03548818286222a286c2750a1918ae2c2862a90f7)) (q (ReplayFast.packedGroup 6 0x25040ec8947051214fc10b82a3126d17c60eb81cd001a03fc03581a3128207644a38185155a17c2402c4bf14ed075e49f81d7128207343f9c00d0345196e3ac82508caf041c50d465384222014243462183b2250224cc36d03c22882234c94b08d21294196895288d3252c1588369060e0bdc48f866b0bc90e164a4894b05620da4183812301fe0e14310895508d224ec0428a7516062c440f3893f1282251c255810515d21fca234c0ff011211a424c814c8c4303fc1c28abe887310e419d4613871603fc55f443987de10e2121c4a30952254c19682428c1307d40428ab2869707a453c42f983d214d2165c0ff039a07540efca75128507760c78191127a05d44a141278596101a07fc0ff12960d2c49f805f06360544580893d031a250a091c0770c1903fe07f8612822f0c2431040ff8ca6253c1b48127126e03fc1a5893f022e24ec03b8123128e0774510891f03b70c1c196832312a618244a441278ca6253c0ed893b00ee0da407f805f0cae049c510891f05f207461838038824f195c329894f03b624ec4978947024e25442308369069624fc07f806703be075c0e889551282250c580830705f2196c22d843d0b822b9232bc34b127e017c32b492f8ca6253c0ed893b06d201dc1a5893f00be0774000865789522a4c4a941db8696076a329c6570ca6250a32bc65712a60d2c3f4c191127d195e195861380be00e203ac0750c1b049449d44099572251a1a5c34b00be0194306434b80be2a4c4a980151286064c309893c8683085c0c14015810a00c4092893b15b2254c00580150042008c57a83291292254c4a7830d024a24ec04280390636252c1b482b10fd2195c32d840908b60b541a2834b124a0d044a883ef16590496497894b152a254c0da893d024a2c56194894e925f020c49741db927e2a544a98b1503b6250a58aca95161b06444a94001821e086451085ef14e200040bf4ad789460c1c17f8ad712952bde0e681e503ce24fc4a38153043205fc0b5809095b3040c0828937046a251a556c4b714bf254c031805f00c229d40c989428ff707c4430885f001a027c52f85630ff616240c54a5f801a07c425f8ab90315286e1b58ad88be325142f8893c92df0c7425d87e506091fce0ec8a20857b0af43f947e985ee1fa425184a912aa24fc2f38a1c8cbb01e4184866b15850d9e0b0807706ce2a5c4a1815d15ee2884083810314be25420aec1cd039e07440ea8941127e05744aa4161861225240118307006d057e42f886102c2057c1e844e786ea25bc4a8449985422512092c1931286251409281e914350496092894905622c344aa8475094a1fa44a1865d000a126457a84e70b1e2ab44a2439980f20e62586c309024a2522115c22b12892b8e1bb82f8957308944a24a5f879e24da513c191031a254c49e8a270292253a513c4751476254a4b7c3691572253a30ec3cd12a117b61a2833c88eb075403c8369061606440c98945127e24f40da85f11276251c08285ed0fd20abc15a84750c3a25342308345124a25422f6c193127a25140da893b032224fc2f88947020a01e40ea836914bd12ce1e78950806700cc4a981db831e001449e403396020c1c3368949063a0cac4a5896f09560ac42f6866d129202140ef84ab03b60ddc1588217006624ec4a28631128e00e4183832b05ee2b8c4a744ad896612b2188c3110b692066132804501f91fde3fb826910311f6e135826f0fb50f461e883c90ac51d1636d80a90e8926362138a2686972c344c6834b129d2c361a7834712992c2e005830495870d1c5614b09813e034a580c085007129161d480a9077d27d64fc8a4513e92bee198899895f309d431a4a138a3e284a302c4190c092bde48f8ab690f7155443d4af5927a122c4a44ae9923e0bda571c65f15c51b4628d86d095a7146c12a47e3885e0b943f180709013144c20f84028e1b072458881ca8d33003c1dc869915a60a32221c80908321c32085c59f02150cde19b8443051922f628e82eb1179279e241816f00e1071622881c482b714440ad49958b160912452c9d9132a08644f346598ade099432c417b914a05ea544c0b7051915062a088b2845f158c26a85f703e208bc0c145f98a3a0fd210dc38d151105f6137857709b605f42fc8a8282fb05f410d413988c204e2403c5b90b7603e2369c4370da5007600e880695cf28b415c800284b309bc107825895bf0e34574495995ce2b7c4ac4af18a36081204bc093012e0cca575c43103712b9e072895895c7041403b860e93c714c429a838d06e5270e0f781a2937726ec4e189e3031a27624ddc9bb0326063c4e449bb937606444db4ae18bba09dc1b9495d8ad21074201495992ba037c4ac4adf81c6265a116c189030a08b42fb4adb84c603e20aec15d096e06121d1c05f00ce0e8a56ac20f04b52b4e09080d292df0db41bb896e95a3030c4a24329810e0ca20b9c02102f205cc28e8254959f020c08b814c89d311fc27483f483d705740f58182959b296401080610061007e00f80b49597020c0a64717959620540978716959704dc096873a959310842228332958f10744174ac5884621ca561c3670729123e2b385930a76123a162c55d06660bcc162892491f723ec1e04ac1805e28f2418c45110612af608a80d29573021c0938ae0956f0dbc15a82f4956b044405d480f8846) (q (ReplayFast.packedGroup 6 0x2b4454c89491442247c05080bb048624fa051ca97128604244a58329129e028c513893e82131874194894f02460db40608937152e250c0ae81251276040c307849d063a11842fa8345021210e44a641098652253c54c8838818303044a781018656021c01c40c1824a24ec00080ff0182041c080895112720f644a5836709a62532060c4b307a60dac06089430cda2524084812312960c24158865505e903d61c38abe8183000407f886110be03d44a58945063a00e4060803700c60f5c111800b097103d607a8949004606fa084c1251276118425940f586d2057409183090562184205dc3690612181a051c32d024a24ec1b3894d06d22a5c01c85fb006e02844a180631292002c48f83090cd617b449a40a186d200e42fd803700c2252400483090562061425182f6813b049449d8369071a25440b084610731026e4a1818502aa02660c9893c812312d429a408f81820f2c1ea8a2280eb0adc188405b82be061200ac08d0695000600781d71296024449c800106ca0dd41b78951129a0ff41a140018c1a000404d8951013a005449f81d71296026449b81cd000e040c0514001802a24fc0eb894b013224dc0e6805b014225542558001128e079c13f405b80d2005449f809b12a2075c4a58099126e023c02d812300ea253c4a1821303d2078c05d89551282185c25581268143005449f8099126e073404781f5128e043c5794015802a02840e681e5128601d404c893703e2251c087800715ae00da050c01503ca250c03a8099126e07c44a3810f01e9005604d8951012224e4050809f013224dc0e6808f001a218442f809d002a2554402818b042e17bc08787fb128d00560848091127202840eb894b001e001c006886110be060c0c28a250962254c00a84751285042604d895101fe253c1bf808700d5027607f806d024601ac1bf894e8137027449f800d0212043403a894303ca026c2518184821b023c04c8937021204440f54109813a24fc10b809903ae10d40488939014200343b28186813b026449b809d043207644a3409d8212250c0eb894b021a2554255816b013224dc08881cd011e02720ecc1091286075c4a5810d12aa12ac0b5843501fe085c4a282970cb60a1a0b5c099126e023c0f181e71282251c10c816b156904360848943013224dc08881cd011e03fc0f482350bde043410b82191276214c4a3410d8212250c0f48235013224dc08881cd011e17bc56882190c12251a084c099126e04440eb894b039a001c03a80a38c1e197c0ed8036812302440ec895501fe07a411a8a7503b2255404c89370212075c4a581cd06ca0e1c1c0860f129a253c32f80a2812307644aa8099126e04240eb894b039a250c03a81ef0c1e197c0488387070225344a780a3856a058417a4091928601d404c8937021207340f7860f093a024449f810d0432251c10b80a303b2255407f861912a20a2404c89370212003c2e0843f07de0fcc11c41ef813224dc048893f021a08644a38217014607644aa81d7129603fc1ba861912a104364a180a303ae252c086894709ce250c03a823c821b028c03a8091127e026449b85d703ae252c07f810c814707644aa81f503de028c4a341d9812224fc0eb894b04fe07640eb894b012224fc2558099126e078c57b894083b3075c4a58091127e12ac04c893701fe076412b80750136250c10c89470456251212bc1d71296024449f825704ff289c4a14257813224dc048893f04ae251410c894703b203fc115425783ae095c4a541d983ae252c1bb8091127e12ac04c8937021207340478217013b17bc04dc1d71296026449b808f01fe01b4091806b129e0dfc1bd895105462532048c00d0122026c03a87f91285026e06380910136003404e823c8137075c4a58099001a0ddc4aa81f30136062a048c00d012207c455c8182812310244a3809112a612dc0ec81d71296255412bc377047b026449b8109011e07ae0e685ee83b3085c0f580a384ae2502048c0c703ae252c04c80ff09ae028c0f98091021b0d941b481d8812302640eb80c709ae028c0f98235126e04240e685e9145e043404840a3922614cc265855d014508ae14b827e83af075c17f8007006d084e04c893701fe189404689471606086449f41d7801e08f400380630c9905ae0b58406821b00341a040f5839a023c00685ef013b085c0c3409b8426231a04cc09900c218ea04cc09903ae24fc04e809b001e218442f81df12a603d44a58319097103d6115894703ae24fc07a84c912a903d604d809d0132218442f81d7127e077c4a984ad0a690266115894703ae24fc04c8939039a018c1b284090a06252c264895501ea0e341c3810d129d132651384c88a071fcc4a08383071625342818954899325143188942821b25444a6810d02c22c9a204c123162908ae04c8939001a08aa11cc3431299077e07f819103bd08ae12b822a83b30764035423581fe01b4091806b0702253a115c1a31281075e11581d683c31304264856283b3021c4a741d7801a060a0e6c1d7039a00340c181d703b225540f0840883b3075c0e6808f001a17c41c0838b071a0e1c4a7894b12a225340ec818b042e058411a8937156a28c455b4235801a075c0e681d90316218442f809d047208d44a388bf0c4107662f8852d09460e1c4a6838d12a20e2c4a581d7039a023c00680ff0346) (ReplayFast.packedGroup 6 0x2c2406982c1001a001c04e803505fe23e204ec5b70b7a1b0c132811f16120b04342858d06d2098447181f104820ecc146870107060afc23f809d06090da62c683b30b7a16dc2d98451038a21cc1b9838504f60a341c3868506d21c021cac2610b7a16cc1ca845107aa21ca1cac43904c209941ad8281074e1dec372826b08121dcc09986e50ede02cc0a5839488131b943b783e5016610221d3c43904ca09a41d388c1085604b437d43a788720984132835b04d20a0405983a707ca1be420487b0874f0994130814b04ca0d6c059843904c20a042de836f04d209241d3443984c209941ad82810f1a1da4373878104de10e43c583e50166052c3c280a9025e25f221cc2610ed21e34215c57b04de16f436a8a4b086a1adc361863d1555102612680a9130d0e56054897c86d312f429a435b87c20d6c20082650b7a0f7c1d985b70b660da41ca8451158a0e1434283710e010f660f08240872b09841ca83dd07b1101e130825287b3144442887cd102e0cdc42b436984c2092c13085b307b20a041ca83df04ca16f41b483dd06de052c44b83a686d314441b443d988a22b141eac58506e603de08f80f6874f261c4d680c313210d6e1f0851304ca09841ad83dd0f4a1e9c3bf83370f3d0e561ca85bd07be0ecc1d1c89703710e5617583df006d0e3638481370e3104c6083813101950e2613586d4861f0f6c18c830f04a90e161d9845110e616141b988ed06ff047c584437d8f0a172c3e3437b8746034a1bbca6308822af423b436f879e1a14361435586aa1f3a1b4c7db0fed0d9e06386d686b70ecc2288ac50b0a0bc434288f507b50d563df83370f0d0d2e22b881c85e7157c2aa855b0ac2219c54889c30999069e0d382f28683027c06c423d8a2e08f219cc40f14890cde09b828686570ce434c431784c6243a0d8c51503610c4608d846a85970034165430b84c6231217ec4190d45016e215805a822f0da408b42f7885e23f217ac421066d051e2158146837f176c0df42f188461b1208ec11d0bd50b9e31c80930b5a227c2d5800f145a217407e81e7161d0b3e1308a848597001c51442c38b5a21f2160c5a111350af61088486828f17840a34159805605620f2c1e510b50ad621d86830c5106260f88188855f105c169854085470e9c52942898aca0fdc2c985d30a760b3a143ca2b15361b320edc1db0d2509fe09f82ac835317740d4425982ae270a12bc9b30b3626ba121c47f0c462bf4265423f8302059a11ec41b11fd05762b4815c847315b43204235823e035a115c0c714c5088e212851b06720b6c1b0421b88a62632016c02d05e10866044814c816b00b41e18a3f0169085e11f824103e200ca0d4c1a906e5084e29181c483df15dc2c941eb841e15120efc3690729077613588a90d9a1b54360845f03b7169451541d989f62a720ebc5cf15bd07362b68893149d06fe2c1844b0a5a0e220d5c2df15e106a62ee82a9054e086c1e241a781a60364090828c83170d8c212834306b5061e2c1837281ef182c1b9402581f2009407b417f951221ba02dc5470a9e016a0bac021006d05ae36581fe82c30b9c3f6415f8a7a1074367415382a620f20aec41d01521b3a0a9c049108d02c6007800b0161054605486f0824f1ebc05486f6824b1ea405486ee82470c6425d874a81eb03d44b38961034e2592087c5af0b760a9a086c51d03ed04260cc8258820b147c506410386aa241a07fc263055503d607a89df035626fa07ac1ad035226e2051c5b114b5028603b8642813b0f9c129409988c210f202dc51f113100ce2fb81848003028c25180010066040c4a14033800200cc4aa80a112a603fc04c894f0702016a04cc0010146128c04c894b00662554050895301fe0da4185810503e601ac1c3809d129a19ac15a8ae88003028c2518099129600cc4aa80a112a60004430885f00c202140438943129e0da418580f5127e13140c9893d128a008452c81550442004c40282bd055e0b0c4a482f7129a247c32e40f5814204244a940a38142254c051893f01ea0426030806303bd03d604c894b0142254c051893f095200cc4aa8125127603fc08280f51285041649f80a11619040e04c894b006625540508953024a24ec07f80f5802a07a407a894f00d62534091836906160e3415a895105ee118448f866b072620e405dc0230061028e019895503e628744328009127a00c40508a5e813302844a9803312aa184c4a1809900420c6c01b405b80d607cc3f440338142254c01984a51296129c49f84a30146018402d40a38142254c01984a3094a252c253893f0636026e01a87e5161500ce58a8033129602844a9847512862c04019894b0142254c23a89430616048c092893b0646252405d8469123e2544335838515862532019c0a112a600cc031837d0706253c4a6809b1286028c17e8175007625241ad883912422bd4186881e814700cc0508953063607743f2893e813700cc0fc806300d202844a98191032624fc49e809b05fa0542019c0a112a6000401989430322064c49f893d0042055400982b7058205ca019c0a112a60b2c092893b01fe02145888a75160625040f3893f02a600cc4a381dd126e041418b8219129e05fc0918a710931028605189550142252c18e85b50183002c01b40a1952e250c0ae8329129e048c092893b018224dc0818369065a))))) (q (q (q (ReplayFast.packedGroup 6 0x2da0a9c5131049048e27585b70b5a16ec1ae835108fe285a07bc437071103962cb86bf0a7216cc03e882908c503461de82c902190306130878904d2083c46080c3043902de1488a9b1505027e2af88c8809f099437b809f009e0f941ee8035025a02dc0968a49050e1eea05bc2870f61027e02783dd07ca00d42d9809d0f5e02a422e80b70b0a111c1b98267013e22b43dd40b7915a1ef204fc09f02a6292c09686ba813f1d7c064866f0a02284435f86c904b5027613286f6809f0f741f2803504ca098402786e70b660f743c1878d0f02103c1d48585088e0dcc064833902ba099c337867b14220fec27f825c809f098413286e70f061e043c580a90ec500d61328261006a0394027809d0dce0f7407b878d013e10743c0409f91521e2a04ec04f07ba1174130826501ee0fbc04f80b7018202a404e87b2816f027c02780e507ba22ec132845d04c203dc01a83ef016e030637d86cd04d60e2414386c1124e0de409581350b4a032c0ea828e816f0f7404e87b302be2b1a04ec12d050d013e04e80c104c2099401a80e5009e163419580b68183098413280f70f8e098413280f70f1a0984132803501ca03dc027858d016e29442b286fb0c0a1e3205bc0f70fae1f143ef80f7050202dc37c86050f1502de1268908813b0984132803501ca03dc02785890b1a02743e287c102fa1dca04ec7c70fae1bec20c86a6809f02742de83b3009e0ccc21a80e504c2099407b8035016e159438b86fb0f8e106444340b781ee1f5a04ec09d013f03943e9409d813a09843c4409d8f8600d40ee404f813e02740278435006a099405b88a901ca098413280f70b7a030420c826104ca03dc1be86a10db1030637885730766105c19b870b01820f7c0dc8703061e0b2438984df1091027e04e85b70b5a0ecc132804f08a62c242b18479016e098407b80350b7a027c41980d10e76105439883df03721c0c38e82c90e7a137c38240d188321f1a04fc09d0aca0994027843504c203dc01a809f102a1c5c443409f806a02742b2826104ca03dc201868b009e10d43e38a870df5027613280e504c203dc3eb8265009e10d407282610f161f1437c8a870266076a027c3b304ca1a141ed831b013a0ecc2de828d04ca1a141ed85b70b5a013c06880e5080d013e2de82650d0a131c04e83b307b60394130804f04a606aa027c3b304ca1a141ed85bd051a23d404e85b70b5a131c15e82bf1612027c50f82f300ca017c027812307660f6c2de828d07060e92091c2610b7a16ec09141ab8b6e16b41ec412386c6082c56081c081a30afc1c18685024612e41bf823a813b0ecc2de828d04ca1a141ed88f504ca0ecc34283db0636098413280f7076606ac06885bd051a1a141ed82bf0706031c07280350b6e16b404e84d70972085412588eb062a0ba43e3842b0ee50ba6130826501ee00d4174803504ca098419543158ef21be43eb87c514fe106430f424b93ce0fb204ec5bb076616f414682650d0a0f6c15f81ab01a2131c18a85bd04ca1a1426381ab00ca0ecc146832f018e098407b80e5013a092c29185050d4a1aa435c859d063222743eb43198d9a1de43ef8ad48497098413280f705021a1406380e5006a0ecc2db85ad049613cc4ad855f06320d6c366832b0d6e1dcc3c2863d04d22b521adc7790f32138c452432b915210640ee86e686331f5c3e386fb0ae2223218ac6d108fe0d74560825485d31bec171c419114d06ae1d985bd051a099434283db035623d20dec8f10fa506ae2db85ad07660994584856301a61a141ed82e906320bfc18a81ab148103de2de85b308a221cc2c280f681cb099413085bd0b6615fc1f280e508a221cc07bc37306d203da072c265037a00d413083e112020394376835b0c920caa072c0e50f5e257432487c3026628ac3ea40e58efe1e143c080e507ce1df2072c95d0d1615a416683910e1e119407282e286571bec378832b0dcd0d6e2b4840312ba0d4e20a86f0865709ac32342418abe085a0dec3e705d10306221841d082a1c4201ac0c107ce00d40c5c5130f4500d613285bd01820e542c683b304c216dc2d685bb070a0d4c27882df006a07dc2af836f048100d606082df0b5a16dc2de8265065600d422785b30b7606f4193818a86a716dc1308265072a00d422980c1070a16f41d985ad0b760e341ad886f06a6204412a836f0abe1634120c25304810d6e2c6825306b50e360608811035716f42db85ad0b6616ec16f81ab037a0d8a1c2c8d510210d6e3428b09042d0c3e38e87090e360e3414340c181822042174c5bd0b760a161ce8a9906520d8a060c03508820d6c06083ec848321c410b40c1818200dc2de826506de00d41ca858d076616dc2d685bb000e05c40d384e90482157c10b89250b360ba457842418b76073654c81f6806b0e542c683b30b7a09942d685bb0d860a343428701057e204401a83e7098e21c414284e8806b204401a83b30b7a0a341ca82650d861a1438082bf0b1a090409182450abe073447a4241876616f414682650d861a1438082bf0b5a16ec12088710ea60a160b88a1e84830ecc2de828d04ca1b0c342870107060afc2c682610b760c14187825314f507c63df86f302661e1a0f0c5b70b5a0784122409d8f9a1efc37987870f9e04cc1434035872a0ecc13285bd0d861a14380828d06d209842db8285023e) (ReplayFast.packedGroup 6 0xfb421182d6885700e41ce889712610e361ef838d0f5d0ee60ee83b90f45108e2188039112e020c40c4409815e02b436544078d8e28f408243fb8a261d3a1ecc90103dd0f5628a8748878b22ac2e487d4849b116412643b98a2221fc23d8849032f05a41648196876b04b41da43b7876a1c521b8c34b06e108ce2aa823285e71534179409986d6026209cc07702710ebe0c086d0869716141a5431181160c42165c00f05950b0e2d582c284fb176c13e41818902060217bc3af05ed0e2e20a859281230e2c04840a1820e028204cc107013104e60838138832f06ac0cb8676876b04dc37843a786fa0e8641188a6824714b4091439586fa229a1c8c143085a1a440498ada815315940548ac6819b017c0664333881e0cca1bec91707be0df21c6c38d082a1f0a1c6c56513f21adc408840286fb163c3f0809b122e135c48a88d5071a1e6c17f8391105e245c04d84d70aca14ec2bb874d06fa22e21c8c8d505fe1d0a1c2c41310410d561aa8384871b0f8c48b437f8c6a1abc2f942ff85fe0d7423f892306fd0e16412841f0e5d038e2a680e28437086c1d98a01119d0e0e1c1873108361ca21c1c41d083e209a015c02b00250dfe2c4889086fb148c35640e185ca03821b7c2650a3a05440e5804b15010b5e3a482d70f110d3623f834c86d300a4348435b8c6a111c0a3827686ab107420d872685af06644fa424384ca08e20c0c2db15a5057e0af86ed08321eaa04dc915122e090c2c3859f0fb215b426b847f05fe0edc311818105ae026a0b5c0ad015e05aa1a9c347103607121a6c2e515a50d1e228868682b31f5415e878881c310c426b851b01c22bc40568158868315b4160848314c90cde21685e10d190cc63d183310f710cce20d882a848724543ec84e504861e5a195c06100a9090e23f858b09ae0bfc311818101360b5c12188ca8137026c0ff42558b1e0fb20acc4d7100215b412a855d0aae15440ac4325817a0912023c04d008e00c218fca1f06490c760ba8a99040909f62c3827d089a0dca18cc417105d0c5621085be861f1bfc01940cd8276098c21380cd05d3009402b8ada84370ecc10d42d98ade16841d685628467158411983da83732024545872a82b305640dc415f883a0d4a054c0a902bd0af61358926855f0ed4242429180a210cc07c428f84de27f45088a4d086a2b54063880e851317840a180fe850f219c0d042818ade2aa213fc4190b2509ee0cc850684d3278c1e2425b8d2a127c283424d88ae01aa125c24b06920d1c4b4424b93d20d3c4b5417982f203ea11ec0db15b5039613d80e4835709940d5421d888a2b244c5831e842b198c18f420b910200540b041f18a3e28da0f6c86b0a7a20ba0f0c45110e906fe2c181bf15c1049620d82d3024a14ec29e85c70919077611e88b283b7068c4e181ed078906f613280510cee03ec197890a8357147c02881c8830b06a413c8123151e09fa0bec4450fdd05e653780fc82e7022445a41618bc2098c536415b88461c1a0aac441098d054613280510a3e072a092c517055d048e13b81a881c7157c2aa855b0ac21344494853281c3146c172842f0fcd037e3f884330b760d8a000c00101c603844bf40018002037c4af4121813605d207bc9f7037103962ed852e81b30eec1dc801281370084018806110ca0c8c0aa809b096e12fc0b9409b81b2026c07240d9959a0084018806110ca055406c817881cb0084018806110ca0c8c0aa84c102e50366275883681af0e1c19e409b863a25bc25d8011013601840c240d593f227fc2e4409f80ba03f42138a42813b161c222884a806b098401a8788809f04bc5244035813e0f840278035013a1f0c3dc87af02662922060c56702b5027e04f87d2817f0dcc29c8435150d027e02787c3013a00d404f87b9025e20342ea8626813f027c027858f07da027c01a8265017e030409240bf84ca013c04f80d7017e163401a890304c21e0409b83370f66039405f809f01aa1f62060c265009e027c06b80bf0b1a00d4481826101521b9c09b80f70df6030407240d782a21eaa06ac4db02461eb2060c265017e1f6426d81230de902fe0608776813f013c01a826512060304052858f04c216f42d683df02fa027c3b9876b0ee21dd43728769026603dc26f877b0b0a039204fc5ad0b7a09841328035009e163c05280c102fa0f7c1d581b90592240c2b280d905b202fc04f8795037a056a05fc58d0682035c06a8067024202fc08f81e10609027e1d581610b7a06e416c858d0592240c2db85ad03ba1e1c0f883550f7e287c072832509b2027c39c40d98b1a16b42de826104ca00d4027858f014a03040be814b075606e41ef890303b6082c17780070052036410a81ab0dd61e743d0879f025a137c07b80e50f4d06ae0a589030aca06ac3db81f10f7e1fac1c888d912ae0d344cd8a15133108562c7826504c21ba4129895884170984027858f006a099448185bd014a0f7c2d680c102fa076c0a583ab03720b2400782b901b2082c3c987910dd21e3c09980c915f5082e2b281dd0f7e1e8428987ea83bb159426f815a83b71df43bf87870357137c28b828882fb0f7c1d581b914c21c0c175817d02960f7c3b9876b0ee21db412686e50ed204cc1c880c9132e26bc1d080d682fb0eac50f832510e21b2c04f80d700ce048418280be82bb13ac3a940b784d6)) (q (ReplayFast.packedGroup 6 0x98c23f856d0b1e016454c87350b5216bc08782ad04e209cc09f806b07560c0c11b81d680b3012c18c801d0052163c2b68a990e6a16a42d78059013e04fc01c409f8862098c2c5847f0ada0aac10f8273044a059c43883b1004900a6025858f06320074014873507da16e42d4826308fe15b40b081430512087c1398871140a24ac16080da8053012c2b68319003a162c12a8a3f04c610b40b08143051224ac10f8a0b0532027c014864e8097012c28e82610d1e072a025c37d042a0f7418c801d033a012c13a850d10ea043c3a984b7028b0f3c11d404b8e860df41c2819d0bc2012c2dd81450559067618c858f033a2be41f6419d8e8606743918394833b0c6400e85e1009616a42dc85bb153224840a282ab043e09c4112831910e217842c5847f0ada067453e82af09a906761e38476828b051401c4163842208fa077c22f0026158418083da80b3162c077819d0342283c14381630ca60f5c4ca404b8bc2007423f874306fa07dc1648a3f057609141c18394803b0c642c7801d00b2098c0fe851d0386072c025842305ba287c54884f50bf20d742a883e9146a0c920fec0590b1e0c6400e81fd0e860df42b2859709ea1adc201816b05d608a41fa86cb05961ed2114c5a905ba0bac248831e83fb098c21885e102c20a2410f8229044a03bc27a820503fa05ae0ff855d02d62baa0fec5a90ada0bac248816680b3163c02c837d03fa08563a183fe840b15b41fa85570b7d07f61ee801c82ab13d439a80291501016628e8261038613d439a835d0629007612a83190b1e01640b082890452089c27a836f02aa0c641448273003a034e0a1842d072208f202cc58f06320164069820503fe15442b685a90a3a157414384f50a1e2be4533837d01ea07f2102c58f00b207fc2a880d30b720b14342815483fb085419c415588420552069c05903fa081202cc3190ada28fc02c8263085a05840a182891256087c1148a0b05320da432740599076016428e8261062a070a02cc059147e20ec2f0837d01a616e424a8377034203d410a838c857710841bb40d386322be451f858f09ea0fd415d8a810016034c02c883b05920df40d0824501ea1d9a069c42101a509162b98a830d6e19c4122437794c60dec1bb44398e861f0c55887a285031774140431986321dda21bc6b70ce2104a0f6c7430f461ebc20d81ec884710c4086840914e510463a185650ec221dc3ad415382a60ef448843e98a3a120c365804b059d0c6618c87a2878b0b841b943198aee10441e2818b06321f0a1e2c3c50152163c1f4824f16020582209c91d0f5d10461be818b0aee1e8c3d7841b0b250f163bb818b078a0d54416432b86fa0caa1e2c3dd06fa0f121ffc901114d0f1648083b58316229a1b9c4eb12410d2e1ee87c2851f1fd4147885486571ebc3e183330eed0c56167832b03450af615e880a84b71d0c1ca4245876a14543aa83bd0a261d5a0ffc4f503fd086e2f08314834f19141ff810482cf158c0b389f681a70b140d380d300ce0cf209ac587026a09120fac25b0eb905ee2c2883108a2086a068c585076611440e2837303ea14d41a5838702f5009e068802685a715f429a421b91ea086a060c2d301810ee622a898c876b15942c9859103731c8435b86b903710e363a188a6870b1c8c4534379826e0e1219cc565116e0fdc2c986730aea213442183390e7d0af6422837905790e1609686e28703164435b869d0ecd0d86479836086f3210442243678b4218da18ac5a106290a962d882a515b50d664f289dd031a271210ec5ab0b4216a40018ae704390cce2bb838a85e30f3447a82f0855f12bc1e8427d8be60e041bf423987a21342117c8cd055e004a0ebc58903ae0f6a04fc0a3013e0aaa10ec363067d0236046866083af075c117415b8b42109c11c40f786661ff2029c2eb015e056a013c7e305ca10bc28d8a6111de009c07b89e700a6018c040834306b106e60dc83850e3d085610a841f08221b8210ac6df08261d5a0bec27d0b0e1084222817d042a0e1c19e821d001e034a17fc2ff0dde103c37642ff883a104c3d442d78df610743d942938b4611f42bc832f143109b60a881c70d8e04140ab8ac1140223920cbc47b1092065c3ae41b98a2606e2128c061034507f62c784f4837b0e7433681ca832b2a1c1b388ae826b0f3c1b9412b8dee104c3dc40d185ca056a054c0a90eed0316097875081530344062812b07aa02a2095c3dd0f120314068837d021615dc2c886c10b4a2a9c3a440c581a20e341be85770b221afc30d878902560f7409386f7025a0312095c58f04a21e240a5810b136204ac27a83ed08fe22f401b412b82960cb44d8410b825a0eda06ac4970d8d034616b8789076a0ee41c6856d085a099428e810b08ba0df42bb85910d82169435a89fd0d7a18cc35b867d0ce20f143d787d508fe09b445080d506f214a417f879701a207f409a80cb025623a209ac40f075216541de80a505920b340de87a281a30a4c0ca8135025605a406880ca82e705440b981aa85ff13ac17f43b987ba0ed63c487c3026e23a21c6c7cb071a0ed428880a98f5e02a437b43b58f960df42bb85910d6e1a5c3ae816d071a164435b81770e920ee43d7438d87ba163c128838d0296108c3c480b3076a049c4bd442386fa0e343c4858f04a2052c1da89b107be13da1c6c58f071a) (ReplayFast.packedGroup 6 0x1ad42e088b712ba10643d78025051e240a012c56f04c2147c10d812a803b1d242b984e0802b1e8c1be86f7083e145c00a8169091d00560358025002a007404d83fe804b0f740128723002a026c453801d803a20d2012c0150136014c02a85a3070605f401240558a220e52029c01501360d5428888b6802b0054054404580ee195a00ac057002a011400e837d011e014c101850d03d2093443a40538a1a07a41be859f0412148456e807f050207840698823013d011602b801d06fa023c00a82750bba0c5c43a850d01fe04ec445804515da0702022c27505120df42cf85210502015200ac0570b3e177400e837d011e098c02c8053010221642c78045002a02d414b85cf04f2082c0574015852e080c2e785cd04f2098c06e85c105160fbc13b801502460d9427889f3136227c40838461056a04e2040c05300ae01142e6805906fa023c13185dd0b1e0204296824f0309011602b837d011e01640298091008a02b413b40b5886219640dd806f01f102be41a83a6815b161422b88e08103014c00e858f09e2062412789ba808b098c09f830b008a16e4403806f81fa024c521405380b2015c1be808f0bba163c0298203040201bc126818680df015c2c7837d011e01642ee8053040201bc2c289e280df18ac02b4059803a015c1be808f0b3e1cb403780810a420a0405682790b9e0e9c0698059110102b613185dd0b1e014c57f82f90b06093c0d4408180ae0df40bd808e80df007402b837d011e01bc2cf852105021cb4195405981021cdc02c80071485024602b85dd0389023e02b808f012221d421a87c305461bda048c05715f2023e3bb8091015a023c1ec40ad803a1c9404fc835114d024603583dd06aa02442bb876d01821dba048c593011f145c3d1406f8be6015e3ea801d0b1e1f843d1806f00d6023c54186b70d2e213c02b406f80d61e8c1ee857300dd023e3e181250f5d01be0ee87ae80d700743e5405787be1e5a029c263049e0a9a014c26306cd007600e802908fe043428e815d0bf200d40de404b84ca056a014c01d00520f141be8743114e102c1d58a99074500a600e804b0052163c00e80531242096c1f6801d0632162c23f856d01ca111c2f98635012203dc16083b300ad014e16481ec80530074014804b86460dca014c01d06fa11fc18c856d071a03dc02589210f360b04332844111ea00a446f85370071012e1be801d06320e342b6847f01ee095416086650882012c47a823310f5012e332844111ea0ae419e8029070e237a014c4bb04650076014801d013e012c1708422809701bc035401d8052007418c858f00a6023c056842305d6161c2b684f50bf2012c36540ad811e14742c787350052023c2c7883b04ca147427a815515420dba047c58f09ea023c03780290e860c64029858706fa05ac17582dd143e02b416586cb05b1023e047806f0e86163c029873503fe16bc2dc8353074d023e00e82070b1e13d4037802910760684164805306fa165c04786b9082203d43998830815b1ed4453408f8b2e1f741d3405380de00a400e858f0bc6014c047809f86fa01bc2cb86b70aca10e2047c4310a3a099427a820480a7163c037801d06fa00a42f1805304ca056c41185970d6e19c428e88a702a60b2439a406f87ba00a4216808f0b3e176c121801d06fa15941bf827d0c6a17cc5468267070e04a4344859700fa1adc03787ff0805023e1ee83e3005200741be858f011e147439a851d013e09942168a3f141605540bc409f84ca1474216866502b611cc39a80b50e6603f2047c2bd0e860236453841b0f4500a61be802903160f741ff406f8a2a0fea025c0bd04a6012a02bc23107b500962b2859703720e5200ec01d07be009201dc55d08122baa012c03b00ae0074012806b86fa01aa012c51d0ada0cdc2ab802480d71e6c1da4057803a0df41f1805280ab07843a183a080a71d0c02a404b8aba155c120403b803a0f7c014c37d031600a2012c10d064217e200ec01d0b1e009428e820300761cd2012c58f0096009400e831915fe014c19f806b00fe21a402b80af00dd01ae56e8aff0ada01ac046811d076229ac17388710b1a085a046cadd15fe10c4131856d054a2b6c07d813f05360d5c05780ad01e2082458186cb03d208ec11483d311be07fa035c43104c60a8456d80fd015a036a029c053011a0b7439a820d15fe033404683ad05ba0b2c02986cb08620bc416381ff0b161cd42d78a610b42067c131856d00d6023c07683fd055208dc1ed408f95b61b0c14d81e5028902360298a1f068101ae16580530d960eb42d084310ada0a8414e8adb045207fc2c58163144a023c17880ef07fa0b1a012c58f004a012c28e8735147e0fb428e82630ada10b40a1833704360b0c0818003053224aa012c74306fa015400e804b011a2bfc012847f11020f34220844901a601fc583862d11bd01660a1842d04c60ba2012c74306fa009402ac79b114d009600e858f009613d404682630bc210b40a18881040a110422480d3041a001c06d80248097007402a847f0096080c01d810c80971d0c1be83ff07ba012a02ac01d0b1e01ac28e82610406080439a84f500aa0162035c06b06fa0852035c3dd003a163c025851d04c208040aa84f500b305940e4404b8e860df4014c355114d00760258263003a14741ce81ca803b012c18c801d0052))) (q (q (ReplayFast.packedGroup 6 0x945768013003202ec4e74019802607444b1802b004226dc01689d90916008c00c831b13a100661a7801b05620b5400c8650805b004c549402b802600c2012c32913a9008e01c8013810e2754036801313a201ec4b18023139e0d3c012402380460c8c3cb402581de19ac48f81168033185408b4013879a021c4ea89d700261184012401393ae004c4e8807b12c6009404389d500460114015808713aa0dac01180851392073c4e3803f0cd619a448f85ff00322adc4e94019810e2754016801904b226da016c345069e035c15c89ce8057276c01589c90112269c011808713aa00b42f2866b0cce00bc341852b013100be011891f15c500b64d3808713aa008c022402b810e275401181d5008a009604189a68027012c4eb808713aa0dac0098603093600fc012401393ae00b400989d3057e021404189c9134e07540e789db138e035c1a28a390032010421289b71306025c0ab802a8027021c4ea836b009a19a458985ff0026009604289c88027021c4ea88db11ba074c0ea81cf139a276c4e3807b12c60d2400c89b702ae01444e7802f0106004c01289a680a30acc03983ef07e6037411a899c8027018c15b831300260c1451984bd140d0136011808713aa01b41c9834912c601fc1cc89c8805b00b4025c07b12c500fe011808707322752016c08713aa275c1b5802300da0f4c4c781110b86032c33383ef07260d141a4804a80470c1c04389d500c6236c46e802d0046276418689cf010a01ec04182b7079a27244b189a7060a0f244eb8461020e01340ea89db007e130a026c08713aa0dac03685f501960d141a483ef00970cec4e9403f839e0bcc4e34023805a0c1c04389d500c6008c03a84b5079a1d2c4eb808500f6020c12589c912c6269c01f85fd0d06028404c81cf0b8206dc4e34023805a0c1c4ed804b13ae01344e783d3131e044404389d506da01b4042807b010627244b189a703aa29a4011404d8096275c04389d506da01b4042807b010627244b189a7069e00fc230839680970f34016c307010e27544e883091532273a011c023007e0d141a489d3057200b417683c3130500fe00c8a3b136d00b60168017092e26da016c2ef005a0d14012c041130500462b6809e801f054412c81c6801b15b41328051001a003c31f829101260044509804b015a290c055806500ce08740d180cc8023003c31f82650522024c0068051002200942d3800f0c7e0994148809300a215b401f80f505b6088c33b842911ae200a01fc00f0c7e09941488093001a0544026815103c609940078291004a169c006856d034e00fa012c5a7001e18fc1328291012615b42a985550aa2224c01283af021a166416f848509e9013655d80da804b0094007863f04ca0a44049805101ea0b6c111867711ae036a012c00f0c7e09941488093001a0144008c1ab038e03d455d822301b5003e012804d0022003c0058471080d0136012805104ca14742b6804d073611bc3178a2c809b014428e8883004a0134034856d04ca003407681c708ce11cc04f404d828204f4132851d0ada053c1b3846d140203d43864025801a280c0458053004a0d0c03b804d012a0d7406c83b90432053412881c6812b1b1c006849702e501de006831114020252012c05108661474008800f0016060416d84071236009403b4053801a280c04580510ada014c2f18a1314ba2c1410e8181004a0392029c00d1406022c058818100a5022e082808b01f9014e057800d14060d0c58280528163003427788d301aa05ca057c00d012b03d40b94053801a014421982650ada033c1dd8a0101f60c4408d80950afe1b1c10c856309260542006c00d016a125c0a486c6801b10cc0288151015e0034132805100a602c2006c2650a3a15b414f85590a9e155c2ad8aa5015603e40068a0b01f502d6028851d06ba0b3c0c08265016a06d431f8093052103f6082867705be0e9207cc56d03ee16a42b140f784c615b42cf85dd013d03d60b8816f0025038e0f9822d100a12dc11080e2803f03f407c8093003d017e1f38039006e017c59a40f3876e04bc085881281e302cc4bd40ef8612077a076c06915dd039650188d281a7146c50440d183ce223a051c5b30b62028c07d81151595033632281c6817b04cc52b40b1816202f2060c2d30eb10006000899b000221b44b940bd8a3a2a8a05ac35d002605c41d740b18a3a120c0b781f6815f0b9421140ad8866146c523409f886603ca048c5690f5d023e49987c2810305b43a4407786c20e7a035c5810ad60c3c11d405b81620bda02cc5af0b760ab2029c05104ca10cc31f805301f1015e1f1879680a7024c505402586420c9c363401d8dee10743d7401581520df400a80250a3e0074217856f146e0162012c0530a22015c2bb802480af1444029801d002a015c21785110b26164442489030d6e0b241d681770fda1a7c197817e80af015c13f81990e8d015e0cc86da80a70f7400ec01d0a22057c0f780258dca0b8c3b9401d803a098400a85e10a96016c02c8057088a0bd40a38ae0803b0074288802502be07bc0294055888a051c0df80d0803b005400e835b0802015a00ec01d00a9016600e87d480af0bfc2cb87af0f721adc1d48671024e0efa02ac2d711460e02029c7410ee6146417140258db61b9437686f10a320cca00ec6f7003a2a0c00a85110d6e) (ReplayFast.packedGroup 6 0xc02b83e707ca1f0c000809113f6023c2ef86790a0215240078263002200141ea8404801f000c1f287c300ae003a00ac00307ce0f9402b87af011e013c01f80070cea128437e400f824e21e437b40078006015c2ef83c1077a00a409340018006000400386b300bd001e00183e50f8600041e7859b00060f9c02b8aed112e2c040ba892d0652009c4588055000e1d12000c00307ce24b400080078006098c1f385df15da225c00a842b006e017408f802d000e0132000c00307ce24b4000800f0006091c2cd805701660f943e183e715da2c040ba8329006e00e400480610306008409786db009600940c881271309003e0018057016615fc2ef819b005e04040018053001d00be01780028003000c1f3892d0006098402b80b307ce177c1948aed160200dc155800710c6000437b405b829603cc078405987ce000a02bc3e1000501564b689e1035a2702029c993018626ba028c7d109ba1e5a027c4e30f2d01361f780da805b109c3dc402980521ee2002c5a9000a0c2c1318aed0bce2a8a002c0050b5616842d38263036a0aac576802c809727944e281ad12e100f601e8238809300f40714033807a00ca014c03d0051011e01e83d0808b00f44764043844221ea020c4250f7100ae2c0819a801b00ac49685b90b76003201fc2d10f2d00f62b58002807727ec3e1402f87ce24b2016c26300de2b6a015c1750399009e4968aed04c22c040ba8059039500964de89cb031e0d62011c1e901a100860108023134a064c4d44023831e06344d540219342267c0c889a2803b0de406286dc8007000c3e9401b8a36011a00acb01062e00e2007c59b131100361ce801e80070df400180150f5e006c3dc840f07521594006818b0056003c37b80c9003a164435b863d0cfa1a6c1fc84ff09fa10d412e81eb04ce23dc3bb401d8006006c3dc80150f5e012402787c2801b00543d7801b003a1ee2001c0150f5e006c3dc840f0faa000c1ea88a880071f5400180270019000e3ea837d15061ad44fe86b70cfa006c3dc80150f5e249c19a82830da609ac21a87770f861e2401a8003065e28e4011869b119610b40a180c7125500363ea837d15061adc33880210a3a15cc00a87af00361ee420788d106a21e5c20982cd0f46003401184f9105d000e010851d0faa006c2b6892704ce09ac0018789004a0cdc1988022804f0b2400d8015086e1b32012c0210ada034c2f0815880471f542b9801b0f7200543d786f701921a6c33f86810d7216742c88a7f005900762cb86b7081e246200dc01b03160df400a808d0f5d006e010851b0b4215b400a87af00361ddc054801d001a03dc19b87490faa22243e1401d80361ddc107857701520df400a801d00461f5454188b704de1adc0ec8a5480470df421280210ada00543d7800f03e20f541c580550f85006e1be8425004215b400a80250dee00741ca83d500461f0c01387d5001e161c0f8801b0f11009e01187c3002a0df42cb86b7004a1bdc00e85c5084a1ebc2b9812f0f9210d436180c7024e039a011c01506fa165c01286f7003a0e541ea86c10b4a1094010851b0b420fbc2b6845d11321e2401187d502b20e2405b85270a5204c2011c09d00461aaa012c37d0b2e1adc0bb863d084a008400a87af001a00ac3a48199004a0cbc285853b0a860e2c12f822b0f85009600a83470cca1f5404788a880431f2c01087c30fb2015c00a87af0b2e1adc34b889480430df400a87af082a2044453401586fa00543d183dd0f86105c1da4015802a00944088021005e1f52010c0210f7200943e5801506fa15bc007859f14261d242cb86b702ee084c13d4021804a0df440883dd0f8610344534015804a1f2c217856f002a026c408803f0faa00843c481f10a1a1d242918199010207d2012c02705ca0df42cb86b70ba200ec0388169001a1d2401580250faa03dc41f81b0804f0f7401380a505ca0df428d86f7085e1f0c20c805b025e165c15186b7086a171448280eb018e00f440788ee807f0d2c37b8419115100be1be8a830d6e05dc34b8573004a1f2c3ae8197010100961ee82e5007601c40b4800d0e9215bc1be8a830d6a27f435b81770c7a17443e188b702120664206877703661ee401e85a1075a22141118293144a1f42011c12d0ded00861a586f7001e0f7c2c287970036137c26c84d70f960d343e8400f8aca0d142e085db0bba1f0c3c480230136165c35b86bf0d82171429c85a5001e1bdc20c8133150e01f423282950226074c1b580790bd22abc22d85ff080604cc21f880d0192029c17e81af0085003e2ed87c3004a1774011809b0b2e1b042d286b702ee161c3c485b100421ee41d68451026e0d7c14a826703f2003a016c09b0eed00962ee80a9004a176c04785650136165c35b84030057204400683d4804b16bc2d885dd0bb61f0c04780250dee1e241d9837d0b2e1adc35f85c50a72049c0ca40258f121bdc09987af0f72009404d85970d6e1afc2e286710a72104c05e82c9071e0d8c01e80c901d100963c486f7026623a43bb40238bba02a2010c5d90fa60f7c01088f101c21f2a010c5d90fa6176c3e185dd0f1204dc20685970d7e14e4231843508ca0e3c36085a50d7215941fb829503f209b41ea400f87e20a34291800f065e1d241ea8508803704cc03e859704ce02fc35f40198a3a0d7401a8aa28027)) (q (ReplayFast.packedGroup 4 0x4657685b90b76007a000c027016600440008745130225e4010819312e900864c08979024206444bb401d800e167c11280490059005e01080068023004c09381a5016607ec0028027004a005c4bc4007803a0ca40088aed0bf6001c0028023065a2a5406f803a804700145768007003a00cc018401d80b2225a003c057000a001a001c02300050006000801c8083000405c403f8182000a019c001014500c63588002805f239c001402d911e000a015c5d9000500a62c08002804f00040a540258002081a010c0010491006e2cd8002802f00040794015800a1f0a009c0010f11004600183e700062bb44b68011135e243444b8a9902ea00e4580898913d6270403089e100a6005c02f83d3079e18042c089ed13de0f2c48f82b106ea0bec0c684a30066004a008c90d002200140008003125a2a7c576814b11862b2c56780a3023200ac276806a8023000c0008083125a06d401889c100120fac19688c313e2060c0c78012801f000c1cf803b04ad001e000812700b500161f280028003000c02b83e507ce023c3e180050002146c3d787cb007e001c09386f7025e23ea003c00307ce00142dd85b90855000600183e507ce00ec000400580060f9c1f287c300020e3c02b808f13f61ebc00a87cb000a001c164801b024e1d7c0208284800b) (q (ReplayFast.packedGroup 3 0x15c002800700b224b43e18013026e049c00784330011000600087d50fa201442928531136900260088284800f00043ea8013000e192c5154007826e0052000c001002d000e00d80068003001c0018059003600ac014803702ea00240058001003215742af801d026a089c1ed85cf099e122200cc00700b2000c01c8061003600ac0148019005e0f1c022804304d1006600380590072018c00d859f0052087c1128045007a0f1c01f4003800e0164015859f079a0dc4023821f005d0006003801b00020094001804100310006003801b005600a400080350a3a0d740ed81c28003001c00d805900ae0014000892d063a) (ReplayFast.packedGroup 1 0x6015c00380050f86049c009813700b224b40008009009e1f2c23f800c8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18673 : (runProg 6 (evenMask 217) (s18673,get4 s18673 0) p18673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h84 h90 h93 h107 h108 h117 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u29 := (R (R (R (R (R Z5337 u26 26) u56 56) u90 90) u93 93) u120 120)
  have u53 := (R (R (R (R (R Z5412 u26 26) u56 56) u90 90) u117 117) u120 120)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s18673 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z5600,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1210,Z2342,Z3375⟩,⟨⟨(R u71 Z364 71),Z6136,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1601 u93 93),(R u121 Z2541 121),Z3741⟩,⟨⟨(R u7 Z707 7),Z6512,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u107 Z1805 107),(R u53 Z2731 53),Z4958⟩,⟨⟨Z958,Z7080,Z958,Z958⟩,(R u71 Z2013 71),(R u121 Z3048 121),(R (R Z5342 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5709,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1369,(R u126 Z2377 126),Z3443⟩,⟨⟨(R u65 Z431 65),Z6240,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1649,Z2612,Z3801⟩,⟨⟨(R u71 Z746 71),Z6632,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u108 Z1858 108),(R (R Z2821 u117 117) u120 120),Z5004⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z7400,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,Z2078,(R u126 (R u121 Z3156 121) 126),(R (R Z5367 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5780 u56 56) u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1391,(R u107 Z2428 107),Z3594⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z6308,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,(R u65 Z1701 65),Z2655,Z3864⟩,⟨⟨Z799,Z6889,Z799,Z799⟩,(R (R Z1922 u69 69) u117 117),(R u57 Z2945 57),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨Z1123,(R Z7526 u28 28),Z1123,Z1123⟩,(R Z2162 u44 44),Z3211,(R (R Z5398 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6032,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u126 Z1541 126),Z2463,Z3663⟩,⟨⟨Z654,Z6424,Z654,Z654⟩,Z1752,(R u20 Z2681 20),Z4929⟩,⟨⟨(R u65 Z853 65),Z6957,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1975,(R u121 Z2963 121),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u7 Z1149 7),(R Z7692 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u108 (R u107 Z2271 107) 108),(R u126 Z3306 126),Z5442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5610,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1231 u84 84) u120 120),Z2347,Z3385⟩,⟨⟨(R u71 Z368 71),Z6180,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1605 u93 93),(R Z2556 u117 117),Z3757⟩,⟨⟨(R u7 Z716 7),(R Z6533 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1819,(R (R u53 Z2743 53) u61 61),Z4979⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7132 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u71 Z2021 71),(R u121 (R u107 Z3058 107) 121),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5725,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1374,(R u126 Z2386 126),Z3469⟩,⟨⟨(R u12 Z453 12),(R Z6256 u28 28),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1655,Z2623,Z3809⟩,⟨⟨Z758,Z6656,Z758,Z758⟩,(R u108 (R u68 Z1862 68) 108),(R u53 Z2840 53),Z5011⟩,⟨⟨Z1079,Z7421,Z1079,Z1079⟩,(R u57 Z2089 57),(R u126 Z3197 126),(R (R Z5374 u26 26) u90 90)⟩⟩,⟨⟨⟨Z289,Z5822,Z289,Z289⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R u107 Z2434 107),Z3615⟩,⟨⟨(R u29 Z609 29),Z6340,(R u29 Z609 29),(R u29 Z609 29)⟩,Z1712,Z2659,Z3874⟩,⟨⟨(R Z806 u76 76),Z6893,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1928,(R u121 Z2950 121),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1127,(R Z7578 u28 28),Z1127,Z1127⟩,(R u108 (R u107 Z2217 107) 108),(R (R Z3233 u61 61) u64 64),(R (R Z5403 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6048,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u29 Z1554 29),(R u108 Z2487 108),Z3690⟩,⟨⟨(R Z676 u30 30),Z6444,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1757,Z2694,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨Z864,(R Z6993 u28 28),Z864,Z864⟩,(R u7 Z1984 7),(R u62 (R u57 Z2971 57) 62),(R (R Z5314 u26 26) u90 90)⟩,⟨⟨(R u71 Z1165 71),(R Z7742 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u108 Z2279 108),Z3319,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5631,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1276 121),(R u62 Z2356 62),Z3415⟩,⟨⟨(R u1 Z398 1),Z6200,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2592,Z3763⟩,⟨⟨(R u7 Z723 7),Z6572,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1847,(R u62 (R u53 Z2777 53) 62),Z4984⟩,⟨⟨(R u20 Z977 20),(R Z7248 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,Z2041,(R (R Z3092 u44 44) u64 64),(R (R Z5355 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z5735 u56 56) u120 120),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,Z1379,(R u126 Z2393 126),Z3505⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6272,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u1 Z1663 1),Z2643,Z3835⟩,⟨⟨Z772,Z6688,Z772,Z772⟩,(R u53 Z1879 53),(R (R Z2872 u117 117) u120 120),Z5020⟩,⟨⟨(R Z1098 u30 30),(R Z7451 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u121 Z2119 121),(R u126 Z3202 126),(R (R Z5380 u26 26) u90 90)⟩⟩,⟨⟨⟨Z293,(R (R Z5840 u56 56) u120 120),Z293,Z293⟩,(R (R Z1445 u76 76) u84 84),(R u107 Z2439 107),Z3632⟩,⟨⟨Z638,Z6368,Z638,Z638⟩,Z1726,Z2663,Z3878⟩,⟨⟨Z811,Z6898,Z811,Z811⟩,Z1950,(R u121 Z2955 121),Z5240⟩,⟨⟨(R u7 Z1135 7),(R Z7590 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u108 (R u107 Z2223 107) 108),Z3258,(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6068,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1584,(R u108 Z2498 108),Z3708⟩,⟨⟨Z691,Z6464,Z691,Z691⟩,Z1762,(R (R Z2714 u84 84) u120 120),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z909,Z7029,Z909,Z909⟩,(R u7 Z1992 7),Z3018,(R (R Z5319 u26 26) u90 90)⟩,⟨⟨(R u71 Z1172 71),(R Z7761 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2304,Z3324,(R (R Z5485 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5642,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1358,(R u62 Z2364 62),Z3434⟩,⟨⟨(R u65 Z424 65),Z6224,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1638,Z2607,Z3778⟩,⟨⟨(R u71 Z739 71),Z6592,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u108 Z1852 108),(R u62 Z2790 62),Z4995⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z7301,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,(R Z2055 u56 56),Z3102,(R (R Z5361 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z5746,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,Z1387,(R Z2423 u43 43),Z3579⟩,⟨⟨Z493,Z6292,Z493,Z493⟩,(R u65 Z1692 65),Z2647,Z3860⟩,⟨⟨Z782,Z6885,Z782,Z782⟩,Z1902,(R Z2877 u117 117),Z5036⟩,⟨⟨Z1108,Z7510,Z1108,Z1108⟩,(R u121 Z2126 121),(R u126 Z3207 126),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5906,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),(R u107 Z2446 107),Z3645⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6408,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,Z1743,Z2674,Z3883⟩,⟨⟨(R u65 Z845 65),(R Z6922 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1971,(R u121 Z2959 121),Z5262⟩,⟨⟨(R u7 Z1143 7),(R Z7595 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u107 Z2233 107),(R u126 Z3291 126),Z5435⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6100,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1589,Z2507,Z3715⟩,⟨⟨Z702,Z6484,Z702,Z702⟩,(R (R Z1790 u3 3) u43 43),(R u53 Z2722 53),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7071,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u7 Z1997 7),(R u57 Z3029 57),(R (R Z5325 u26 26) u90 90)⟩,⟨Z1182,(R Z2318 u61 61),Z3339,(R (R Z5500 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5601,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1222,Z2344,Z3380⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z6168,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,(R Z1602 u93 93),(R u121 Z2542 121),Z3750⟩,⟨⟨(R u7 Z710 7),Z6516,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u107 Z1808 107),(R u53 Z2735 53),Z4961⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7097 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u71 Z2016 71),(R u121 Z3055 121),(R (R Z5344 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5710,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1370,(R u126 Z2380 126),Z3446⟩,⟨⟨Z436,Z6244,Z436,Z436⟩,Z1650,Z2613,Z3803⟩,⟨⟨(R u71 Z748 71),Z6636,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u108 (R u68 Z1859 68) 108),Z2825,Z5005⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z7409,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,(R Z2079 u120 120),(R u62 Z3191 62),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5782,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1392,Z2429,Z3596⟩,⟨⟨(R u12 Z547 12),Z6316,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u65 Z1703 65),Z2656,Z3866⟩,⟨⟨Z800,Z6890,Z800,Z800⟩,(R (R Z1923 u69 69) u117 117),(R u57 Z2946 57),(R (R Z5197 u26 26) u90 90)⟩,⟨⟨Z1124,(R Z7529 u28 28),Z1124,Z1124⟩,(R u108 Z2177 108),Z3229,(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6036,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u126 Z1542 126),(R (R Z2477 u44 44) u64 64),Z3666⟩,⟨⟨Z657,Z6428,Z657,Z657⟩,Z1754,(R u20 Z2682 20),Z4930⟩,⟨⟨(R u65 Z854 65),(R Z6961 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1976,(R u121 Z2964 121),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u71 Z1158 71),(R Z7695 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u108 (R u107 Z2273 107) 108),(R Z3315 u120 120),Z5456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5614 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1233 u84 84) u120 120),Z2348,Z3386⟩,⟨⟨(R u71 Z369 71),Z6184,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1606,Z2576,Z3759⟩,⟨⟨(R u7 Z719 7),(R Z6536 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1824,(R (R u53 Z2744 53) u61 61),Z4980⟩,⟨⟨(R Z969 u67 67),(R Z7134 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u71 Z2022 71),(R u121 Z3059 121),(R (R Z5350 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5729 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1375,(R u126 Z2388 126),Z3472⟩,⟨⟨(R Z465 u26 26),Z6260,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1656,Z2632,Z3823⟩,⟨⟨(R u12 Z764 12),Z6664,(R u12 Z764 12),(R u12 Z764 12)⟩,(R u68 Z1863 68),Z2843,Z5013⟩,⟨⟨Z1082,Z7442,Z1082,Z1082⟩,(R u121 (R u107 Z2112 107) 121),(R u126 Z3198 126),(R (R Z5375 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,(R (R Z5829 u56 56) u120 120),Z290,Z290⟩,(R (R Z1442 u84 84) u90 90),Z2435,Z3616⟩,⟨⟨(R Z621 u5 5),Z6348,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1720,Z2660,Z3875⟩,⟨⟨(R Z807 u76 76),Z6894,(R Z807 u76 76),(R Z807 u76 76)⟩,Z1931,(R u121 Z2952 121),Z5214⟩,⟨⟨Z1128,Z7583,Z1128,Z1128⟩,(R u108 (R u107 Z2219 107) 108),(R (R Z3234 u61 61) u64 64),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6052,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u29 Z1557 29),Z2489,Z3691⟩,⟨⟨(R Z678 u30 30),Z6448,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1758,Z2695,(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R u20 Z868 20),(R Z6995 u28 28),(R u20 Z868 20),(R u20 Z868 20)⟩,(R u7 Z1986 7),(R u126 (R u121 Z2992 121) 126),(R (R Z5315 u26 26) u90 90)⟩,⟨⟨(R u71 Z1167 71),(R Z7743 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 Z2285 108),Z3320,(R (R Z5470 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5635 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u121 Z1277 121),(R u62 Z2358 62),Z3425⟩,⟨⟨(R u65 Z418 65),Z6208,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1631 u28 28) u64 64),Z2596,Z3764⟩,⟨⟨(R u7 Z725 7),Z6576,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u68 Z1848 68),(R u62 (R u53 Z2780 53) 62),Z4985⟩,⟨⟨(R u20 Z983 20),(R Z7252 u28 28),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2052,(R (R Z3093 u28 28) u64 64),(R (R Z5356 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z5737,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,Z1381,(R u126 Z2394 126),Z3512⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6276,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u1 Z1666 1),Z2644,Z3854⟩,⟨⟨Z774,Z6708,Z774,Z774⟩,(R u53 Z1885 53),(R (R Z2873 u117 117) u120 120),Z5031⟩,⟨⟨(R Z1101 u30 30),Z7481,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u121 (R u107 Z2121 107) 121),(R u126 Z3203 126),(R (R Z5381 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5846,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u107 Z2440 107),Z3633⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6384,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1729,Z2664,Z3879⟩,⟨⟨(R u1 Z823 1),Z6899,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1951,(R u121 Z2956 121),(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R u7 Z1137 7),(R Z7591 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 (R u107 Z2224 107) 108),Z3259,(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6076,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1585,(R u108 Z2499 108),Z3710⟩,⟨⟨Z699,Z6468,Z699,Z699⟩,Z1765,(R (R Z2715 u84 84) u120 120),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7063,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1993 7),(R u57 Z3019 57),(R (R Z5320 u26 26) u90 90)⟩,⟨⟨(R u71 Z1174 71),(R Z7766 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2310,Z3326,Z5487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5644 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1363 u28 28),(R u62 Z2365 62),Z3437⟩,⟨⟨(R u65 Z427 65),Z6228,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1640,Z2608,Z3780⟩,⟨⟨(R u71 Z740 71),Z6596,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u108 (R u68 Z1853 68) 108),(R u126 Z2815 126),Z5000⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),Z7302,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,Z2058,(R u108 Z3117 108),(R (R Z5363 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z5761,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,Z1388,Z2425,Z3589⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z6296,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R u65 Z1694 65),Z2649,Z3861⟩,⟨⟨Z787,Z6886,Z787,Z787⟩,(R Z1919 u69 69),(R u57 Z2939 57),Z5041⟩,⟨⟨Z1118,(R Z7512 u28 28),Z1118,Z1118⟩,(R u121 Z2128 121),(R u126 Z3208 126),(R (R Z5395 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5910,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),Z2451,Z3647⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z6410 u28 28),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1744,(R u20 Z2675 20),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),Z6927,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1972,(R u121 Z2960 121),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R u7 Z1145 7),(R Z7596 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u107 Z2241 107),(R u126 Z3293 126),Z5437⟩⟩,⟨⟨⟨(R u71 (R u68 Z361 68) 71),Z6108,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,Z1597,(R u57 (R u53 Z2512 53) 57),Z3733⟩,⟨⟨Z703,Z6492,Z703,Z703⟩,(R (R Z1791 u3 3) u43 43),(R u53 Z2723 53),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7072 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u71 Z2007 71),(R u57 Z3031 57),(R (R Z5326 u26 26) u90 90)⟩,⟨(R u20 Z1193 20),(R Z2320 u61 61),Z3341,Z5502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5605 u56 56) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z1229 u84 84),Z2345,Z3382⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z6172,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,(R Z1603 u93 93),(R u121 Z2547 121),Z3754⟩,⟨⟨(R u7 Z713 7),Z6524,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1814 u67 67),(R (R u53 Z2740 53) u61 61),(R (R Z4963 u56 56) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7102,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u71 Z2018 71),(R u121 (R u107 Z3056 107) 121),(R (R Z5345 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5714 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1372,(R u126 Z2382 126),Z3452⟩,⟨⟨Z440,Z6248,Z440,Z440⟩,Z1652,Z2619,Z3805⟩,⟨⟨(R u71 Z749 71),Z6648,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u68 Z1860 68),(R u53 Z2836 53),Z5006⟩,⟨⟨Z1076,Z7412,Z1076,Z1076⟩,(R Z2081 u120 120),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5371 u26 26) u90 90)⟩⟩,⟨⟨⟨Z287,(R (R Z5787 u56 56) u120 120),Z287,Z287⟩,Z1393,Z2430,Z3613⟩,⟨⟨(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),Z6324,(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44)⟩,(R u65 Z1704 65),Z2657,Z3868⟩,⟨⟨Z804,(R Z6891 u28 28),Z804,Z804⟩,Z1924,(R (R u57 Z2948 57) u61 61),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨Z1125,Z7559,Z1125,Z1125⟩,Z2187,Z3231,(R (R Z5401 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6040,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u126 Z1546 126),(R (R Z2480 u44 44) u64 64),Z3675⟩,⟨⟨Z663,Z6432,Z663,Z663⟩,Z1755,(R u20 Z2686 20),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),Z6980,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1977,(R u62 (R u57 Z2966 57) 62),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u71 Z1161 71),Z7725,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u108 (R u107 Z2274 107) 108),Z3317,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5625,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1234 u84 84) u120 120),(R u62 Z2351 62),Z3388⟩,⟨⟨(R u71 Z370 71),Z6188,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1614,Z2581,Z3760⟩,⟨⟨(R u7 Z720 7),(R Z6552 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1830,(R (R u53 Z2745 53) u61 61),Z4981⟩,⟨⟨(R u20 Z971 20),Z7158,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u71 Z2023 71),(R u121 (R u107 Z3060 107) 121),(R (R Z5351 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5731,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1376,(R u126 Z2390 126),Z3501⟩,⟨⟨Z473,Z6264,Z473,Z473⟩,Z1658,Z2640,Z3830⟩,⟨⟨(R u12 Z770 12),Z6672,(R u12 Z770 12),(R u12 Z770 12)⟩,(R u108 (R u68 Z1864 68) 108),Z2868,Z5014⟩,⟨⟨Z1088,(R Z7444 u28 28),Z1088,Z1088⟩,(R u121 Z2115 121),(R u126 Z3199 126),(R (R Z5377 u26 26) u90 90)⟩⟩,⟨⟨⟨Z291,Z5831,Z291,Z291⟩,(R (R Z1443 u76 76) u90 90),Z2437,Z3619⟩,⟨⟨Z629,Z6352,Z629,Z629⟩,Z1723,Z2661,Z3876⟩,⟨⟨(R Z809 u76 76),Z6895,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1934,(R u121 Z2953 121),(R (R Z5219 u56 56) u120 120)⟩,⟨⟨Z1129,(R Z7588 u28 28),Z1129,Z1129⟩,(R u108 (R u107 Z2220 107) 108),Z3255,(R (R Z5406 u26 26) u90 90)⟩⟩,⟨⟨⟨Z334,Z6056,Z334,Z334⟩,Z1560,Z2490,Z3696⟩,⟨⟨Z679,Z6452,Z679,Z679⟩,Z1760,Z2700,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R u20 Z877 20),(R Z6996 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u7 Z1987 7),(R u126 (R u121 Z2996 121) 126),(R (R Z5316 u26 26) u90 90)⟩,⟨⟨(R u71 Z1169 71),(R Z7749 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u108 (R Z2294 u76 76) 108),Z3321,Z5481⟩⟩⟩,⟨⟨⟨⟨Z35,Z5637,Z35,Z35⟩,(R (R Z1282 u90 90) u93 93),(R u62 Z2360 62),Z3427⟩,⟨⟨(R u65 Z421 65),Z6212,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2598,Z3775⟩,⟨⟨(R u71 Z733 71),Z6580,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u108 Z1849 108),(R u62 (R u53 Z2781 53) 62),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z7255 u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,(R Z2053 u56 56),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5357 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z5740 u56 56) u120 120),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,Z1384,Z2401,Z3528⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6284,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u1 Z1672 1),Z2645,Z3858⟩,⟨⟨(R u12 Z775 12),Z6712,(R u12 Z775 12),(R u12 Z775 12)⟩,(R Z1893 u5 5),(R (R Z2874 u117 117) u120 120),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨Z1103,Z7488,Z1103,Z1103⟩,(R u121 (R u107 Z2123 107) 121),(R u126 Z3204 126),(R (R Z5390 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5851 u56 56) u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u29 Z1459 29),Z2443,Z3642⟩,⟨⟨(R Z647 u69 69),Z6400,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1735,Z2665,Z3880⟩,⟨⟨(R u65 Z840 65),Z6900,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1957,(R u121 Z2957 121),Z5258⟩,⟨⟨(R u7 Z1139 7),(R Z7592 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 (R u107 Z2225 107) 108),Z3260,(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6080,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1586,Z2500,Z3712⟩,⟨⟨Z700,Z6472,Z700,Z700⟩,(R (R Z1787 u3 3) u43 43),(R (R Z2717 u84 84) u120 120),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7068,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u7 Z1995 7),(R u57 Z3020 57),(R (R Z5321 u26 26) u90 90)⟩,⟨(R u71 Z1175 71),Z2313,Z3328,(R (R Z5491 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5651 u56 56) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R Z1364 u28 28),(R u62 Z2367 62),Z3439⟩,⟨⟨(R u65 Z428 65),Z6232,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1643,Z2610,Z3782⟩,⟨⟨(R u71 Z742 71),Z6600,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u68 Z1854 68),(R u126 Z2816 126),Z5001⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7322 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2071,Z3119,(R (R Z5365 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5765 u56 56) u120 120),Z247,Z247⟩,Z1389,(R Z2426 u43 43),Z3591⟩,⟨⟨(R u107 Z535 107),Z6300,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u65 Z1695 65),Z2651,Z3862⟩,⟨⟨Z788,Z6887,Z788,Z788⟩,(R (R Z1920 u69 69) u117 117),(R u57 Z2940 57),Z5046⟩,⟨⟨Z1119,Z7517,Z1119,Z1119⟩,(R Z2157 u44 44),(R u126 Z3209 126),(R (R Z5396 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5942,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R (R u29 Z1471 29) u30 30) u61 61),Z2454,Z3649⟩,⟨⟨Z652,(R Z6412 u28 28),Z652,Z652⟩,Z1746,(R u20 Z2676 20),Z4924⟩,⟨⟨(R u65 Z849 65),(R Z6936 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1973,(R u121 Z2961 121),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u7 Z1146 7),Z7625,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u108 (R u107 Z2269 107) 108),(R u126 Z3294 126),(R (R Z5440 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z6112,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1598,(R u57 (R u53 Z2518 53) 57),Z3735⟩,⟨⟨Z704,Z6500,Z704,Z704⟩,Z1797,(R u53 Z2725 53),Z4953⟩,⟨⟨(R u20 Z926 20),Z7073,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u71 Z2010 71),(R u121 Z3045 121),(R (R Z5340 u26 26) u90 90)⟩,⟨(R u20 Z1199 20),Z2336,Z3372,(R (R Z5507 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5609,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1230 u84 84) u120 120),Z2346,Z3384⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z6176,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,Z1604,(R u121 Z2548 121),Z3756⟩,⟨⟨(R u7 Z714 7),Z6532,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1818,(R (R u53 Z2741 53) u61 61),Z4965⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7128 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u71 Z2019 71),(R u121 Z3057 121),(R (R Z5346 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5716,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1373,(R u126 Z2384 126),Z3454⟩,⟨⟨(R u12 Z451 12),Z6252,(R u12 Z451 12),(R u12 Z451 12)⟩,Z1654,Z2620,Z3806⟩,⟨⟨(R u71 Z751 71),Z6652,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u108 Z1861 108),(R u53 Z2839 53),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z1077,(R Z7413 u28 28),Z1077,Z1077⟩,(R Z2082 u120 120),(R u126 Z3195 126),(R (R Z5372 u26 26) u90 90)⟩⟩,⟨⟨⟨Z288,(R (R Z5820 u56 56) u120 120),Z288,Z288⟩,Z1427,(R u107 Z2433 107),Z3614⟩,⟨⟨Z599,Z6328,Z599,Z599⟩,Z1706,Z2658,Z3873⟩,⟨⟨(R Z805 u76 76),Z6892,(R Z805 u76 76),(R Z805 u76 76)⟩,Z1925,(R u121 Z2949 121),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨Z1126,(R Z7568 u28 28),Z1126,Z1126⟩,(R u108 (R u107 Z2216 107) 108),(R (R Z3232 u61 61) u64 64),(R (R Z5402 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6044,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1553,(R u108 Z2485 108),Z3689⟩,⟨⟨(R Z675 u30 30),Z6440,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1756,(R Z2687 u56 56),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z859,Z6990,Z859,Z859⟩,(R u7 Z1981 7),(R u62 (R u57 Z2970 57) 62),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨(R u71 Z1163 71),(R Z7739 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u108 (R u107 Z2276 107) 108),Z3318,(R (R Z5461 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5629 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u29 Z1248 29) 57),(R u62 Z2354 62),Z3390⟩,⟨⟨Z387,Z6192,Z387,Z387⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2582,Z3762⟩,⟨⟨(R u7 Z722 7),(R Z6568 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u108 Z1846 108),Z2772,Z4983⟩,⟨⟨(R u20 Z974 20),(R Z7217 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,Z2030,Z3071,(R (R Z5352 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5732,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1378,(R u126 Z2391 126),Z3503⟩,⟨⟨Z484,Z6268,Z484,Z484⟩,Z1659,Z2642,Z3833⟩,⟨⟨(R u12 Z771 12),Z6680,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1871,Z2869,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z1092,(R Z7448 u28 28),Z1092,Z1092⟩,(R u121 Z2117 121),(R u126 Z3201 126),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z292,(R (R Z5836 u56 56) u120 120),Z292,Z292⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R u107 Z2438 107),Z3620⟩,⟨⟨Z632,Z6356,Z632,Z632⟩,Z1724,Z2662,Z3877⟩,⟨⟨(R Z810 u76 76),Z6896,(R Z810 u76 76),(R Z810 u76 76)⟩,Z1937,(R u121 Z2954 121),Z5236⟩,⟨⟨(R u7 Z1132 7),(R Z7589 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 (R u107 Z2222 107) 108),Z3257,(R (R Z5407 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6060,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u29 Z1566 29),Z2495,Z3707⟩,⟨⟨Z680,Z6460,Z680,Z680⟩,Z1761,Z2706,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨Z897,Z7017,Z897,Z897⟩,(R u7 Z1990 7),(R u126 (R u121 Z2997 121) 126),(R (R Z5317 u26 26) u90 90)⟩,⟨⟨(R u71 Z1171 71),(R Z7760 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2295,Z3322,Z5483⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5640 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1341,(R u62 Z2362 62),Z3428⟩,⟨⟨(R u65 Z422 65),Z6216,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1637,Z2602,Z3776⟩,⟨⟨(R u71 Z736 71),Z6584,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u68 Z1851 68),(R u62 Z2789 62),Z4990⟩,⟨⟨Z1023,(R Z7297 u28 28),Z1023,Z1023⟩,(R Z2054 u56 56),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R Z5744 u56 56) u120 120),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,Z1386,Z2404,Z3550⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6288,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u65 Z1689 65),Z2646,Z3859⟩,⟨⟨(R u12 Z777 12),Z6884,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1899,(R (R Z2875 u117 117) u120 120),Z5035⟩,⟨⟨Z1105,(R Z7491 u28 28),Z1105,Z1105⟩,(R u121 (R u107 Z2125 107) 121),(R u126 Z3206 126),(R (R Z5391 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5861 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u29 Z1461 29),(R u107 Z2444 107),Z3644⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6404,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1741,Z2666,Z3881⟩,⟨⟨(R u65 Z843 65),Z6917,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1963,(R u121 Z2958 121),Z5260⟩,⟨⟨(R u7 Z1141 7),(R Z7594 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 Z2230 107),Z3263,(R (R Z5417 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6092,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1588,Z2504,Z3713⟩,⟨⟨Z701,Z6476,Z701,Z701⟩,(R Z1788 u3 3),(R (R Z2718 u84 84) u120 120),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R Z913 u84 84),Z7069,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u7 Z1996 7),(R u57 Z3022 57),(R (R (R (R Z5324 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z1177,(R Z2316 u61 61),Z3337,Z5498⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5657,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1368,(R u62 Z2368 62),Z3441⟩,⟨⟨(R u65 Z430 65),Z6236,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1646,Z2611,Z3799⟩,⟨⟨(R u71 Z745 71),Z6628,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u68 Z1857 68),(R u126 Z2818 126),Z5002⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z7398,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,(R Z2077 u120 120),(R u126 (R u121 Z3151 121) 126),(R (R Z5366 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5771 u56 56) u120 120),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1390,(R Z2427 u43 43),Z3593⟩,⟨⟨(R u107 Z538 107),Z6304,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u65 Z1698 65),Z2652,Z3863⟩,⟨⟨Z798,Z6888,Z798,Z798⟩,(R (R Z1921 u69 69) u117 117),(R u57 Z2941 57),Z5050⟩,⟨⟨Z1121,Z7520,Z1121,Z1121⟩,(R Z2159 u44 44),(R u126 Z3210 126),(R (R Z5397 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6030,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),Z2458,Z3651⟩,⟨⟨Z653,Z6416,Z653,Z653⟩,Z1750,Z2680,Z4926⟩,⟨⟨(R u65 Z851 65),Z6941,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1974,(R u121 Z2962 121),(R (R Z5289 u56 56) u120 120)⟩,⟨⟨(R u7 Z1148 7),Z7641,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 (R u107 Z2270 107) 108),(R u126 Z3303 126),Z5441⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6124,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1600 u93 93),(R u121 Z2535 121),Z3737⟩,⟨⟨Z705,Z6508,Z705,Z705⟩,(R u107 Z1799 107),(R u53 Z2729 53),Z4955⟩,⟨⟨(R Z943 u3 3),Z7077,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u71 Z2012 71),(R u121 (R u107 Z3047 107) 121),(R (R Z5341 u26 26) u90 90)⟩,⟨(R Z1206 u56 56),Z2339,Z3373,Z5598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18673 ok18673)
