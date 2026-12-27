import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s24197 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7084360458003596869660) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 8634031095177303195712) (lf 3288670247) (lf 3288670247)) (node (lf 1495237412451287052) (lf 8781325800401094754324) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1957999)) (node (node (lf 1695919) (lf 7084369471799921393704) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 9150593979034708475980) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 8781532969282489057306) (lf 14430150867) (lf 14430150867)) (lf 8121147479)) (node (node (lf 14563860629) (lf 128654404042796) (lf 14563860629) (lf 14563860629)) (node (lf 1499191) (lf 1103503963892465676) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 8781695105466144456742) (lf 121510733439131) (lf 121510733439131)) (lf 3522845)) (node (node (lf 12953329823) (lf 8855446060660679245876) (lf 12953329823) (lf 12953329823)) (node (lf 12953452704) (lf 8560036922513145774088) (lf 12953452704) (lf 12953452704)) (lf 195720049868868) (lf 3318163))) (node (node (node (lf 1409392645) (lf 8264961085922410414108) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 128655746220096) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854107422429315212) (lf 8560262109091584475156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1076488969238724782)) (node (node (lf 14026940557) (lf 117659019165736) (lf 14026940557) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 8634112170965712289876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 7231979448788838760480) (lf 117112149942421) (lf 117112149942421)) (lf 1693419988264484952)) (node (node (lf 14698127515) (lf 136350985551916) (lf 14698127515) (lf 14698127515)) (node (lf 3691421737) (lf 882787998591647766) (lf 3691421737) (lf 3691421737)) (node (lf 15101304989) (lf 7674737344151785357360) (lf 15101304989) (lf 15101304989)) (lf 3244337)) (node (node (lf 11476967587) (lf 8855301946572114755638) (lf 11476967587) (lf 11476967587)) (node (lf 5704818755) (lf 8560181037701221892104) (lf 5704818755) (lf 5704818755)) (lf 128108608413863) (lf 3506539))) (node (node (node (lf 1188972292932182020) (lf 128653330300956) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1417261) (lf 136353669906516) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 7231916392896497319958) (lf 16040730831) (lf 16040730831)) (lf 132507057660081)) (node (node (lf 12013723795) (lf 8634112146776456478760) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607913) (lf 123159932829786) (lf 132504104607913) (lf 132504104607913)) (node (lf 118211661586583) (lf 8560262115688654241824) (lf 118211661586583) (lf 118211661586583)) (lf 3318163)) (node (node (lf 121506572230805) (lf 8633941016587685855284) (lf 121506572230805) (lf 121506572230805)) (node (lf 12752142506) (lf 999906877670932548) (lf 12752142506) (lf 12752142506)) (node (lf 1008928926708973774) (lf 7969930296323065118788) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3547567)) (node (node (lf 99517145063587) (lf 116560447045686) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044291) (lf 7674521151578461880332) (lf 127008023044291) (lf 127008023044291)) (lf 8121098345) (lf 3424633))) (node (node (node (lf 112710479093893) (lf 123155772080156) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 128658296356966) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 7674737329858134196246) (lf 132506252353743) (lf 132506252353743)) (lf 2023669)) (node (node (lf 117108525670533) (lf 100067101294636) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 134700107522068) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 7453367402570055188518) (lf 136903762043093) (lf 136903762043093)) (lf 3211535)) (node (node (lf 12819112095) (lf 112162266251316) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372703) (lf 6124994647185017716744) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025113761) (lf 8781650087062056714310) (lf 123710025113761) (lf 123710025113761)) (lf 3178833)) (node (node (lf 10846928735012546469922) (lf 117660629778496) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 120410416439491) (lf 6494019602851450667020) (lf 120410416439491) (lf 120410416439491)) (lf 13355992209000575549482) (lf 6715371533333206204444)))) (node (node (node (node (lf 1204357) (lf 8043591149838238384156) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 8265105220901695832128) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 6494019607249497178132) (lf 114912724082829) (lf 114912724082829)) (lf 132507192090855)) (node (node (lf 2214731789) (lf 8264961092519480180776) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 126457528238156) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 8191291202118238208026) (lf 14698602707) (lf 14698602707)) (lf 7986667575)) (node (node (lf 10805747849) (lf 116559775957036) (lf 10805747849) (lf 10805747849)) (node (lf 105015642841255) (lf 720657312494387220) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 7969786166841337839658) (lf 120410684874907) (lf 120410684874907)) (lf 3277089)) (node (node (lf 106113677893777) (lf 9150639001836842729524) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 7674611221371986198536) (lf 5033746499) (lf 5033746499)) (lf 195720049623076) (lf 3514795))) (node (node (node (lf 10000343173) (lf 7527136358968959959068) (lf 10000343173) (lf 10000343173)) (node (lf 1044931881915957384) (lf 117661435084876) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465223) (lf 7674566193072293806102) (lf 5436465223) (lf 5436465223)) (lf 62129856716849)) (node (node (lf 11879587985) (lf 131952670539816) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 131955623329876) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 7305793446681575456800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1121531563521933528)) (node (node (lf 1286173) (lf 7822239241346715402292) (lf 1286173) (lf 1286173)) (node (lf 8120623145) (lf 1103509462792863776) (lf 8120623145) (lf 8120623145)) (node (lf 8265136760400524181660) (lf 7969903263730184568880) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3506485)) (node (node (lf 12013854883) (lf 117659958689846) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 8781559980984648679432) (lf 117111747289283) (lf 117111747289283)) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 11342585993) (lf 9150503880653881835548) (lf 11342585993) (lf 11342585993)) (node (lf 33538124898341) (lf 126458199326806) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966972615) (lf 8781442895090918227990) (lf 14966972615) (lf 14966972615)) (lf 1085498367919390896)) (node (node (lf 1220629) (lf 6715425585324827770924) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320616) (lf 136354072559706) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9076798002144061571270) (lf 6494019617145101828134) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795)) (node (node (lf 990878240020267148) (lf 116560312827956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 1103509466014089296) (lf 4362575925) (lf 4362575925)) (node (lf 1004422578034032798) (lf 8781623064364780814404) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227975)) (node (node (lf 99517145063557) (lf 8265123229802647207990) (lf 99517145063557) (lf 99517145063557)) (node (lf 126458200121538) (lf 7305631306099873546252) (lf 126458200121538) (lf 126458200121538)) (lf 136905372803303) (lf 3187075))) (node (node (node (lf 918820095555379332) (lf 131951865233436) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 792728653582860428) (lf 131957099724906) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353681) (lf 7674755344256643710998) (lf 132506252353681) (lf 132506252353681)) (lf 2023651)) (node (node (lf 1252030385236402194) (lf 8633895976193365557292) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1482805) (lf 1103464381204840456) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 7674737338654227218470) (lf 16711885015) (lf 16711885015)) (lf 3326223)) (node (node (lf 14966579355) (lf 8634031088580233429044) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 6125039683181291503624) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 8560289160376162697290) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342673)) (node (node (lf 100617059377319) (lf 128655746220096) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982156300482) (lf 7674638245168773726220) (lf 981897982156300482) (lf 981897982156300482)) (lf 1071986469458690250) (lf 9150341751067296202780)))) (node (node (node (node (lf 1597587) (lf 9150395794262824747036) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 8634058116775067467840) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 7969786154746709934100) (lf 130306155323589) (lf 130306155323589)) (lf 132507192058031)) (node (node (lf 3288473609) (lf 7822284270745919422504) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 8043744303011894837332) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 6494019613846566944800) (lf 14698569875) (lf 14698569875)) (lf 16577781975)) (node (node (lf 87970997764232) (lf 9150566939844758159404) (lf 87970997764232) (lf 87970997764232)) (node (lf 135802505322663) (lf 1103486372243030036) (lf 135802505322663) (lf 135802505322663)) (node (lf 990912328639266970) (lf 8781623050071129653290) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260711)) (node (node (lf 15100813457) (lf 136351522422836) (lf 15100813457) (lf 15100813457)) (node (lf 15235326147) (lf 7453277314084833198088) (lf 15235326147) (lf 15235326147)) (lf 57731273252903) (lf 3457381))) (node (node (node (lf 11074117765) (lf 8633941003393546321948) (lf 11074117765) (lf 11074117765)) (node (lf 1342130966160039970) (lf 131955086458956) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 6375989323) (lf 6494001593950499291158) (lf 6375989323) (lf 6375989323)) (lf 1657386792661942320)) (node (node (lf 1543675923) (lf 7896161319033439420456) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 119861129461846) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106488855) (lf 7674737335355692335136) (lf 48934106488855) (lf 48934106488855)) (lf 1007677)) (node (node (lf 18143888187405) (lf 8633895980591412068404) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705065) (lf 882802292242808880) (lf 8120705065) (lf 8120705065)) (node (lf 53332690034719) (lf 8781623053369664536624) (lf 53332690034719) (lf 53332690034719)) (lf 3227961)) (node (node (lf 8338730055520019054755) (lf 1490998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561454579844) (lf 8560262102494514708488) (lf 116561454579844) (lf 116561454579844)) (lf 9076843046387410583718) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 8634031075386093895708) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 128657491050586) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 7969849206241004863510) (lf 1712209) (lf 1712209)) (lf 974947)) (node (node (lf 14295408787) (lf 7896017206044386557996) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 131956428636256) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 7453277330577507614758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260681)) (node (node (lf 4228128799) (lf 128654940913716) (lf 4228128799) (lf 4228128799)) (node (lf 4094074909) (lf 1103509466953613406) (lf 4094074909) (lf 4094074909)) (node (lf 53332689952801) (lf 8560199086184591867974) (lf 53332689952801) (lf 53332689952801)) (lf 3195211)) (node (node (lf 774711505958748292) (lf 9150593966940080570422) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12175256455500821782594) (lf 8560009903114404757516) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 136355549880550) (lf 3416479))) (node (node (node (lf 385055) (lf 94569274638376) (lf 385055) (lf 385055)) (node (lf 1062946280693858444) (lf 2031736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898670224) (lf 8781587010278994346006) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1859763)) (node (node (lf 12282159251) (lf 7822284272944942678060) (lf 12282159251) (lf 12282159251)) (node (lf 4094074901) (lf 1103469879031496716) (lf 4094074901) (lf 4094074901)) (node (lf 16711950553) (lf 8560199068592405823526) (lf 16711950553) (lf 16711950553)) (lf 3277079)) (node (node (lf 1318945) (lf 8043744285419708792884) (lf 1318945) (lf 1318945)) (node (lf 4362575921) (lf 6272640657369000624136) (lf 4362575921) (lf 4362575921)) (node (lf 843875) (lf 8781623070961850581072) (lf 843875) (lf 843875)) (lf 3473749)) (node (node (lf 127005875364007) (lf 7896125303430559924288) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 7969885229540465754124) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1071985919098699946) (lf 7084324429206577840156)))) (node (node (node (node (lf 872488965) (lf 7527091322972686172188) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 8634085138372831739968) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 7674737328758622568468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1080995317913796782)) (node (node (lf 5436219409) (lf 8633941009990616088616) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 9150566961834990714964) (lf 1450033) (lf 1450033)) (node (lf 1531272257522516036) (lf 7305703374689027883040) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2039929)) (node (node (lf 118757994430600) (lf 126455380754476) (lf 118757994430600) (lf 118757994430600)) (node (lf 1107989974220161174) (lf 936830094608564244) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832853197) (lf 8191210149419573297200) (lf 14832853197) (lf 14832853197)) (lf 3375405)) (node (node (lf 1335331) (lf 7896071254737473241142) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 8781442887394336833544) (lf 14161633475) (lf 14161633475)) (lf 128108608643271) (lf 3359083))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (node (lf 11745452195) (lf 123159530176596) (lf 11745452195) (lf 11745452195)) (node (lf 7449862223) (lf 8560036930209727168534) (lf 7449862223) (lf 7449862223)) (lf 132507192074417)) (node (node (lf 10403094675) (lf 8265105207707556298792) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 126458199326806) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441748167) (lf 8191291205416773091360) (lf 119311441748167) (lf 119311441748167)) (lf 16376496348)) (node (node (lf 10478020865789331144716) (lf 7822284277342989189172) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819259563) (lf 891820486613844036) (lf 12819259563) (lf 12819259563)) (node (lf 123710025195679) (lf 8781623061066245931070) (lf 123710025195679) (lf 123710025195679)) (lf 3309887)) (node (node (lf 3557105701) (lf 8265096208204882935862) (lf 3557105701) (lf 3557105701)) (node (lf 1468229559387799623) (lf 6493929530858903093260) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 7584161895) (lf 3506547))) (node (node (node (lf 112709673787525) (lf 8634040082585348653084) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068316684945203691532) (lf 128657893703776) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 101553901350691461298487312) (lf 7674728322658879438870) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1007667)) (node (node (lf 14295474325) (lf 8855247897879028072492) (lf 14295474325) (lf 14295474325)) (node (lf 1482931) (lf 136354877866086) (lf 1482931) (lf 1482931)) (node (lf 66526426882133) (lf 8560081975002093977638) (lf 66526426882133) (lf 66526426882133)) (lf 3244301)) (node (node (lf 6375596055) (lf 8265060178308352278580) (lf 6375596055) (lf 6375596055)) (node (lf 12953575607) (lf 7231754255613330292744) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401054597152) (lf 8781587036667273412678) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375437)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 7231871351402665394188) (lf 120410416455883) (lf 120410416455883)) (lf 136355549880488) (lf 3539325))) (node (node (node (lf 1433745) (lf 98967321215016) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 117661435084876) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 8191102050933888303130) (lf 6107603027) (lf 6107603027)) (lf 2007253)) (node (node (lf 118209782145171) (lf 105564659515436) (lf 118209782145171) (lf 118209782145171)) (node (lf 134152566751396) (lf 891789700288266252) (lf 134152566751396) (lf 134152566751396)) (node (lf 12765696389844703002698) (lf 8191327237512327004198) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391773)) (node (node (lf 10625756950164884652048) (lf 8634058110177997701172) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115624206496) (lf 7453232278088559411208) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007363) (lf 8781650096957661364312) (lf 15504007363) (lf 15504007363)) (lf 3391835)) (node (node (lf 1035927981531660455) (lf 112163071557696) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 42336231399437) (lf 8781587004781436207116) (lf 42336231399437) (lf 42336231399437)) (lf 16175177933) (lf 8633850931400998748188))))) (node (node (node (node (node (lf 548869) (lf 98966515908636) (lf 548869) (lf 548869)) (node (lf 2751782921) (lf 9150539929242110165056) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920055308) (lf 8191048004439824875540) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 62129856929895)) (node (node (lf 113261375897744) (lf 100066832859176) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449600047) (lf 123158993305676) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 7674737332057157451802) (lf 14698586323) (lf 14698586323)) (lf 8121147447)) (node (node (lf 10805764233) (lf 136350985551916) (lf 10805764233) (lf 10805764233)) (node (lf 4228309031) (lf 1103509461450686476) (lf 4228309031) (lf 4228309031)) (node (lf 121510733373595) (lf 7010555475006696325162) (lf 121510733373595) (lf 121510733373595)) (lf 3178785)) (node (node (lf 10805813393) (lf 9150593965840568942644) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 8781397851398063046664) (lf 1597507) (lf 1597507)) (lf 195720049868836) (lf 3408225))) (node (node (node (lf 4630618117) (lf 9150404801462079504412) (lf 4630618117) (lf 4630618117)) (node (lf 792726454291169416) (lf 131954281152576) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898083468) (lf 6493974572352735019030) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1974385)) (node (node (lf 10805715081) (lf 123156577386536) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491191848) (lf 126458065109076) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9003002018649834406084) (lf 7305766425083811184672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905775456473)) (node (node (lf 14698143899) (lf 7084369478396991160372) (lf 14698143899) (lf 14698143899)) (node (lf 8120623157) (lf 1103472079396962336) (lf 8120623157) (lf 8120623157)) (node (lf 14832804045) (lf 7969885249331675054128) (lf 14832804045) (lf 14832804045)) (lf 3260721)) (node (node (lf 12013838499) (lf 105565330604086) (lf 12013838499) (lf 12013838499)) (node (lf 5704884293) (lf 7674755336560062316552) (lf 5704884293) (lf 5704884293)) (lf 131407143526567) (lf 3539307))) (node (node (node (lf 145138219294724) (lf 131951865233436) (lf 145138219294724) (lf 145138219294724)) (node (lf 26941055131685) (lf 1736788) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 7305703369191469744150) (lf 13893198023) (lf 13893198023)) (lf 132506789224625)) (node (node (lf 14161207443) (lf 9150638995239772962856) (lf 14161207443) (lf 14161207443)) (node (lf 132503030800529) (lf 126458467762266) (lf 132503030800529) (lf 132503030800529)) (node (lf 135804653068487) (lf 8781623044573571514400) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 88521223348365) (lf 8855301945472603127860) (lf 88521223348365) (lf 88521223348365)) (node (lf 12752142490) (lf 1044942873944719428) (lf 12752142490) (lf 12752142490)) (node (lf 1008928926708973726) (lf 8191291225207982391364) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3178821)) (node (node (lf 99517413499043) (lf 8486466144289054965814) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 8781325796003048243212) (lf 127008023109831) (lf 127008023109831)) (lf 7584161833) (lf 3449251))) (node (node (node (lf 112711552835717) (lf 9150638988642703196188) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 131956831289446) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 7969885235038023893014) (lf 132506252353741) (lf 132506252353741)) (lf 2007267)) (node (node (lf 117110136348821) (lf 7527091331768779194412) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 134703328747588) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 8191237165519779430438) (lf 14564384981) (lf 14564384981)) (lf 3244303)) (node (node (lf 14966595743) (lf 7896161325630509187124) (lf 14966595743) (lf 14966595743)) (node (lf 12819292335) (lf 6493929528659879837704) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961617) (lf 8191291228506517274698) (lf 123709890961617) (lf 123709890961617)) (lf 3211601)) (node (node (lf 10847144907794660253730) (lf 119859653066816) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 129206509461699) (lf 8781415867995595816972) (lf 129206509461699) (lf 129206509461699)) (lf 13355992207350703931434) (lf 7084306414808068325404)))) (node (node (node (node (lf 1335429) (lf 8264952078723155656732) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 8634040102376557953088) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849485) (lf 8781415872393642328084) (lf 121509793849485) (lf 121509793849485)) (lf 132507192090831)) (node (node (lf 3288473613) (lf 100066832859176) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 9150639015030982262860) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 8560262112390119358490) (lf 14430134467) (lf 14430134467)) (lf 16712130791)) (node (node (lf 14563942549) (lf 8043744281021662281772) (lf 14563942549) (lf 14563942549)) (node (lf 105015642841239) (lf 1103472078591655956) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867210) (lf 8560172049193664806954) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326241)) (node (node (lf 123705863938193) (lf 128654940913716) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 8560054936911655288840) (lf 13356277955) (lf 13356277955)) (lf 1892455) (lf 3375461))) (node (node (node (lf 11074084997) (lf 7822284264148849655836) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881915941000) (lf 123158993305676) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6376005711) (lf 7969714098252183502870) (lf 6376005711) (lf 6376005711)) (lf 62129454063665)) (node (node (lf 14027071633) (lf 136350717116456) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 136353669906516) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834291348) (lf 7969876233336327274528) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 136905574121688)) (node (node (lf 18143888236565) (lf 7896026217641687826484) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362510377) (lf 792723702625468452) (lf 4362510377) (lf 4362510377)) (node (lf 1826911) (lf 7969930285327948841008) (lf 1826911) (lf 1826911)) (lf 3522869)) (node (node (lf 15235080355) (lf 119858981978166) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 8191291192222633558024) (lf 117111747289221) (lf 117111747289221)) (lf 9076870068535266394310) (lf 3375473))) (node (node (node (lf 92368641532036) (lf 112160655638556) (lf 92368641532036) (lf 92368641532036)) (node (lf 24741897609229) (lf 128657222615126) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 7231979443291280621590) (lf 16040714439) (lf 16040714439)) (lf 1085498367650955440)) (node (node (lf 46732801122323) (lf 7084360466799689891884) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855234388183685070992) (lf 126458870415456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8191327264458147414166) (lf 8560054953404329705510) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178761)) (node (node (lf 990879889489035404) (lf 117659824472116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362575917) (lf 1044949471014486096) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 8781695121958818873412) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 99517413499013) (lf 8634058111277509328950) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200178887) (lf 7674566187574735667212) (lf 126458200178887) (lf 126458200178887)) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 918828891648401540) (lf 136349911810076) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693907620) (lf 1917034) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898670284) (lf 8781559988681230073878) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2023635)) (node (node (lf 1252047977422446610) (lf 100067101294636) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 4094074931) (lf 1103469878763061256) (lf 4094074931) (lf 4094074931)) (node (lf 136904298930389) (lf 8191246172719034187814) (lf 136904298930389) (lf 136904298930389)) (lf 3162391)) (node (node (lf 12819095703) (lf 8855392017465150701620) (lf 12819095703) (lf 12819095703)) (node (lf 4362592305) (lf 8560009900915381501960) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976446263456) (lf 8781695125257353756746) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375445)) (node (node (lf 127005338443943) (lf 131954281152576) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053955576194228418) (lf 7969786150348663422988) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1071986469458690218) (lf 92369446043676)))) (node (node (node (node (lf 1597603) (lf 98966515908636) (lf 1597603) (lf 1597603)) (node (lf 7046766601) (lf 9150566950839874437184) (lf 7046766601) (lf 7046766601)) (node (lf 121510062301325) (lf 8781442893991406600212) (lf 121510062301325) (lf 121510062301325)) (lf 131407411994831)) (node (node (lf 5435957257) (lf 7896071247040891846696) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 9150548947436481200212) (lf 12819226791) (lf 12819226791)) (node (lf 8043744303020015894674) (lf 8781415878990712094752) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577781943)) (node (node (lf 118757994446996) (lf 119858310889516) (lf 118757994446996) (lf 118757994446996)) (node (lf 135802505322647) (lf 882786899080019988) (lf 135802505322647) (lf 135802505322647)) (node (lf 999919527894007962) (lf 8560289142783976652842) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309863)) (node (node (lf 15101075617) (lf 105565330604086) (lf 15101075617) (lf 15101075617)) (node (lf 13624729795) (lf 7674638242969750470664) (lf 13624729795) (lf 13624729795)) (lf 61029808136231) (lf 3506533))) (node (node (node (lf 13221601413) (lf 8855301932278463594524) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 136353133035596) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 7231871356900223533078) (lf 7449731147) (lf 7449731147)) (lf 1657386792259289136)) (node (node (lf 1812111379) (lf 8265096200508301541416) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766697) (lf 8634085150467459645526) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641372183) (lf 7969885240535582031904) (lf 52232641372183) (lf 52232641372183)) (lf 25502367804)) (node (node (lf 33537050976269) (lf 100067638165556) (lf 33537050976269) (lf 33537050976269)) (node (lf 1405158271735988264) (lf 1103509463866605616) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 53332690001951) (lf 7674737351848366751806) (lf 53332690001951) (lf 53332690001951)) (lf 3277113)) (node (node (lf 1351717) (lf 8486421108292781178934) (lf 1351717) (lf 1351717)) (node (lf 116561924366468) (lf 8560289124092278980616) (lf 116561924366468) (lf 116561924366468)) (lf 9076870068535266164902) (lf 3359091))) (node (node (node (lf 9887652997286160605188) (lf 8855392004271011168284) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538124849165) (lf 131956025983066) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192781) (lf 8781505945485701529622) (lf 62128917192781) (lf 62128917192781)) (lf 974931)) (node (node (lf 117110136283283) (lf 8043591158634331406380) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 136354475212896) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 7674638259462424887334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)) (node (node (lf 6375612447) (lf 131953475846196) (lf 6375612447) (lf 6375612447)) (node (lf 4094009373) (lf 1103512766159634536) (lf 4094009373) (lf 4094009373)) (node (lf 53332287299617) (lf 8781560015069509140550) (lf 53332287299617) (lf 53332287299617)) (lf 3244363)) (node (node (lf 810740302977712260) (lf 123157516910646) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12175328513094859710530) (lf 8781370831999322030092) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 131957033582760) (lf 3441021))) (node (node (node (lf 647215) (lf 94569274638376) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 9150539935839179931724) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898653840) (lf 8560262110191096102934) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1728691)) (node (node (lf 12282224791) (lf 7896071249239915102252) (lf 12282224791) (lf 12282224791)) (node (lf 3557072917) (lf 1103478675124649996) (lf 3557072917) (lf 3557072917)) (node (lf 1117015867454570708) (lf 8781559997477323096102) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3293463)) (node (node (lf 53328528793629) (lf 9150548929844295155764) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362477601) (lf 6494001586253917896712) (lf 4362477601) (lf 4362477601)) (node (lf 876643) (lf 8560289163674697580624) (lf 876643) (lf 876643)) (lf 3490133)) (node (node (lf 819750800968704162) (lf 8265060184905422045248) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1679437) (lf 8781541968785162420236) (lf 1679437) (lf 1679437)) (lf 16175177963) (lf 94568469331996)))) (node (node (node (node (lf 1409359877) (lf 7822239228152575868956) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 9150593972437638709312) (lf 97318121824393) (lf 97318121824393)) (node (lf 8117504253868195217548) (lf 7969885233938512265236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8855513644349823500462)) (node (node (lf 9731940489) (lf 105564391079976) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605737) (lf 119860995244116) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522515988) (lf 7969786161343779700768) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147497)) (node (node (lf 1269787) (lf 9150638997438796218412) (lf 1269787) (lf 1269787)) (node (lf 1107986125593821334) (lf 1103503964429336596) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832853149) (lf 7305793455477668479024) (lf 14832853149) (lf 14832853149)) (lf 3457325)) (node (node (lf 2885984291) (lf 8043645207327418089526) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 7453367386077380771848) (lf 15235375299) (lf 15235375299)) (lf 128108608643239) (lf 3391851))) (node (node (node (lf 7231862348606289805445) (lf 117658213859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 126458065109076) (lf 15772016811) (lf 15772016811)) (node (lf 14027448523) (lf 6494019608349008805910) (lf 14027448523) (lf 14027448523)) (lf 132507191877809)) (node (node (lf 12013707411) (lf 9150548923247225389096) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 128657222615126) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653084887) (lf 8560226086891635212320) (lf 135804653084887) (lf 135804653084887)) (lf 3162371)) (node (node (lf 10478020867438799912972) (lf 7896071253637961613364) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819259547) (lf 909834885123358788) (lf 12819259547) (lf 12819259547)) (node (lf 123710025162911) (lf 8560181070686570725444) (lf 123710025162911) (lf 123710025162911)) (lf 3350935)) (node (node (lf 3557138469) (lf 8486457137089800208438) (lf 3557138469) (lf 3557138469)) (node (lf 12027736550504854511682) (lf 7231799293808627335180) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8121032807) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 9150566931048665137180) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068316686594672459788) (lf 131956428636256) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12396716473473078771728) (lf 8191237156723686408214) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 811091)) (node (node (lf 12147925125) (lf 9150395803058917769260) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 131957099724906) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 8781442903887011250214) (lf 66526963769431) (lf 66526963769431)) (lf 3293453)) (node (node (lf 6375858207) (lf 8633995059783214399540) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 7453115184498247565320) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212121) (lf 8191327255104513048646) (lf 123710025212121) (lf 123710025212121)) (lf 3391821)) (node (node (lf 30239724216359) (lf 136351656640566) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221763) (lf 7969741114352389636108) (lf 120410282221763) (lf 120410282221763)) (lf 1925227) (lf 3383707))) (node (node (node (lf 1695889) (lf 8855247895680004816936) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 8634058123372137234508) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 7305703371390492999706) (lf 6107619411) (lf 6107619411)) (lf 2007221)) (node (node (lf 963870386419851410) (lf 116559775957036) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 134152566751380) (lf 1103496267310956556) (lf 134152566751380) (lf 134152566751380)) (node (lf 12765696389844703002650) (lf 8560262118987189125158) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3440925)) (node (node (lf 10625756967207516225552) (lf 119858847760436) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953567408) (lf 7674593206973476683784) (lf 12953567408) (lf 12953567408)) (node (lf 15504007331) (lf 8781695132953935151192) (lf 15504007331) (lf 15504007331)) (lf 3440987)) (node (node (lf 1035927981531652258) (lf 7896161332227578953792) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388872717) (lf 8560262104693537964044) (lf 44535388872717) (lf 44535388872717)) (lf 16175177901) (lf 8855211860285916020764))))) (node (node (node (node (node (lf 548883) (lf 7527082315773431414812) (lf 548883) (lf 548883)) (node (lf 7046766631) (lf 116561118134336) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082885) (lf 7231844334202947633172) (lf 114912724082885) (lf 114912724082885)) (lf 13503521126143666798638)) (node (node (lf 1187857) (lf 7822239234749645635624) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 8634112166567665778764) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 8781541976481743814682) (lf 14295916739) (lf 14295916739)) (lf 7986798679)) (node (node (lf 14563942551) (lf 1409068) (lf 14563942551) (lf 14563942551)) (node (lf 4228309015) (lf 1103512759985618956) (lf 4228309015) (lf 4228309015)) (node (lf 122610245066907) (lf 7305703380186586021930) (lf 122610245066907) (lf 122610245066907)) (lf 3211553)) (node (node (lf 12953329821) (lf 123157382692916) (lf 12953329821) (lf 12953329821)) (node (lf 4765294659) (lf 6494019600652427411464) (lf 4765294659) (lf 4765294659)) (lf 1603338648525766692) (lf 3440993))) (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915957412) (lf 136352327729216) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695823) (lf 7231844335302459260950) (lf 1695823) (lf 1695823)) (lf 62129856913489)) (node (node (lf 11879456905) (lf 126455112319016) (lf 11879456905) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 9150639019429028773972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834406036) (lf 7969849211738563002400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905708437736)) (node (node (lf 14698111123) (lf 100067638165556) (lf 14698111123) (lf 14698111123)) (node (lf 4362526761) (lf 1103478676466827296) (lf 4362526761) (lf 4362526761)) (node (lf 14832803997) (lf 8191246178216592326704) (lf 14832803997) (lf 14832803997)) (lf 3309873)) (node (node (lf 15235063971) (lf 112162400469046) (lf 15235063971) (lf 15235063971)) (node (lf 5704818693) (lf 8191264170624869285896) (lf 5704818693) (lf 5704818693)) (lf 127008828350631) (lf 3162479))) (node (node (node (lf 145138219352073) (lf 136349911810076) (lf 145138219352073) (lf 145138219352073)) (node (lf 33538393350187) (lf 119861129461846) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972619) (lf 7674638250666331865110) (lf 14966972619) (lf 14966972619)) (lf 1085498367919587536)) (node (node (lf 12013756563) (lf 128654135607336) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607889) (lf 128657491050586) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804653068439) (lf 8560036937906308562980) (lf 135804653068439) (lf 135804653068439)) (lf 3416479)) (node (node (lf 990879889489084564) (lf 9150449850652492824628) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12752076954) (lf 1071964471708991556) (lf 12752076954) (lf 12752076954)) (node (lf 1008928926708908190) (lf 8191327254005001420868) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162439)) (node (node (lf 99517413531813) (lf 9150548930943806783542) (lf 99517413531813) (lf 99517413531813)) (node (lf 117661570228418) (lf 8781343810401557757964) (lf 117661570228418) (lf 117661570228418)) (lf 8121032745) (lf 3473785))) (node (node (node (lf 112711552966797) (lf 128653330300956) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 136354877866086) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 8191246163922941165590) (lf 123709085556881) (lf 123709085556881)) (lf 2007251)) (node (node (lf 7822230220957683957892) (lf 7896026213243641315372) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 1103458883646619656) (lf 1466531) (lf 1466531)) (node (lf 136904298930391) (lf 8560172046994641551398) (lf 136904298930391) (lf 136904298930391)) (lf 3260687)) (node (node (lf 10671579287) (lf 8043735278220454035508) (lf 10671579287) (lf 10671579287)) (node (lf 12819292319) (lf 8191029983444245594120) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 8560262138778398425162) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244369)) (node (node (lf 10847144912193109426215) (lf 123158187999296) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 129207314800843) (lf 7010555458514021908492) (lf 129207314800843) (lf 129207314800843)) (lf 130307900137643) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 8633886960198017777692) (lf 1597573) (lf 1597573)) (node (lf 3288670217) (lf 9150548936441364922432) (lf 3288670217) (lf 3288670217)) (node (lf 130305886871693) (lf 7010555462912068419604) (lf 130305886871693) (lf 130305886871693)) (lf 132507192090799)) (node (node (lf 5435957261) (lf 105564391079976) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 128656551526476) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 7305658338692754096160) (lf 14430134419) (lf 14430134419)) (lf 16712130775)) (node (node (lf 14563844233) (lf 117659287601196) (lf 14563844233) (lf 14563844233)) (node (lf 100617327796375) (lf 1103473178103300116) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867162) (lf 8781541985277836836906) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227941)) (node (node (lf 123708011454621) (lf 9150666023434607001652) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 7231916385199915925512) (lf 13624713411) (lf 13624713411)) (lf 61029942616135) (lf 3391845))) (node (node (node (lf 13221568645) (lf 8043645193033766928412) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 126457528238156) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 8560009908611962896406) (lf 7449747535) (lf 7449747535)) (lf 1657386792662138960)) (node (node (lf 14027202705) (lf 1376296) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783081) (lf 8634058128869695373398) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 8191237162221244547104) (lf 1761367) (lf 1761367)) (lf 1007723)) (node (node (lf 18143888236557) (lf 8043600170231632674868) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705077) (lf 882796794684669990) (lf 8120705077) (lf 8120705077)) (node (lf 53332690034775) (lf 8191327243009885143088) (lf 53332690034775) (lf 53332690034775)) (lf 3178809)) (node (node (lf 12013887651) (lf 123157516910646) (lf 12013887651) (lf 12013887651)) (node (lf 116561924366530) (lf 8781587002582412951560) (lf 116561924366530) (lf 116561924366530)) (lf 9076870068535266394278) (lf 3408241))) (node (node (node (lf 1155085) (lf 8265096193911231774748) (lf 1155085) (lf 1155085)) (node (lf 33538124898317) (lf 136353804124246) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040845519) (lf 7305766419586253045782) (lf 16040845519) (lf 16040845519)) (lf 1085497268139327664)) (node (node (lf 46732801187861) (lf 7527082324569524437036) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 9150639026026098540640) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798002144061571222) (lf 7231916401692590342182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211529)) (node (node (lf 2214846491) (lf 123157382692916) (lf 2214846491) (lf 2214846491)) (node (lf 4362575901) (lf 1103509466550960216) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018385) (lf 7674755370644922777670) (lf 53332690018385) (lf 53332690018385)) (lf 3293511)) (node (node (lf 6641602578041397330052) (lf 119858981978166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 7969714092754625363980) (lf 1663051) (lf 1663051)) (lf 136904835915945) (lf 3375485))) (node (node (node (lf 918828892453732493) (lf 6641602578033813061672) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1062946280693907596) (lf 136355548954736) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008921229322190992) (lf 7969930271034297679894) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023603)) (node (node (lf 1252047979033059346) (lf 105564659515436) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 3557187621) (lf 1103463281961631756) (lf 3557187621) (lf 3557187621)) (node (lf 15101272277) (lf 8560181054193896308774) (lf 15101272277) (lf 15101272277)) (lf 3211543)) (node (node (lf 14966579351) (lf 9150539922645040398388) (lf 14966579351) (lf 14966579351)) (node (lf 4362592289) (lf 6125057697579801018376) (lf 4362592289) (lf 4362592289)) (node (lf 1013430876934635680) (lf 8191327260602071187536) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3391829)) (node (node (lf 127005875314855) (lf 136352327729216) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173398221003) (lf 8781442889593360089100) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1071986469458493610) (lf 6641602571436743295004)))) (node (node (node (node (lf 106663500726404) (lf 7084369465202851627036) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318121824421) (lf 119859653066816) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323533) (lf 8191237155624174780436) (lf 130306155323533) (lf 130306155323533)) (lf 131407411994799)) (node (node (lf 3288604689) (lf 8043645199630836695080) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 117661971955796) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 7010555469509138186272) (lf 48933972369477) (lf 48933972369477)) (lf 16577650871)) (node (node (lf 118757323341960) (lf 9150593961442522431532) (lf 118757323341960) (lf 118757323341960)) (node (lf 855784546461073558) (lf 1103490770289606676) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305051) (lf 7674701315354766327856) (lf 15101305051) (lf 15101305051)) (lf 3195179)) (node (node (lf 123708011454609) (lf 7527136373262611120182) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161600707) (lf 7969786148149640167432) (lf 14161600707) (lf 14161600707)) (lf 108203214782563847118798886) (lf 3539301))) (node (node (node (lf 11074183301) (lf 9150449837458353291292) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 1671244) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 7969741119849947774998) (lf 6375989319) (lf 6375989319)) (lf 132507192107185)) (node (node (lf 1812127763) (lf 8634031081983163662376) (lf 1812127763) (lf 1812127763)) (node (lf 97318390276241) (lf 123159664394326) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215151126) (lf 8781541979780278698016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007277)) (node (node (lf 10478020867438799962132) (lf 105565196386356) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1405189058732671028) (lf 936853184352747582) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 123710025195735) (lf 7969885257028256448574) (lf 123710025195735) (lf 123710025195735)) (lf 3309881)) (node (node (lf 3557072931) (lf 8633995060882726027318) (lf 3557072931) (lf 3557072931)) (node (lf 1468220762757849154) (lf 8781695088973470040072) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 9076870067985174806694) (lf 3391859))) (node (node (node (lf 9887797112474236461060) (lf 9150539909450900865052) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11068316686594672508964) (lf 1785946) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12396644407632502292496) (lf 7305793441184017317910) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1007715)) (node (node (lf 10537312389) (lf 8264952087519248678956) (lf 10537312389) (lf 10537312389)) (node (lf 3691405331) (lf 128658296356966) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 7969786164642314584102) (lf 1777753) (lf 1777753)) (lf 3178765)) (node (node (lf 2080595991) (lf 136351522422836) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 6124949611188743929864) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 7969930297422576746566) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293515)) (node (node (lf 810742502000967812) (lf 126456051843126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175328519692063694914) (lf 7674584201973245181964) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 136355080093864) (lf 3473789))) (node (node (node (lf 1216014783430770704) (lf 6715425583125804515368) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 3288719399) (lf 116561923440716) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8781623039076013375510) (lf 1728595) (lf 1728595)) (lf 1108019663920054450)) (node (node (lf 14429708439) (lf 8265006130714777223212) (lf 14429708439) (lf 14429708439)) (node (lf 11363464594523139899412) (lf 1103486371706159116) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1794139) (lf 8191291208715307974694) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 53330676293661) (lf 117659824472116) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806208975238779502624) (lf 7231871349203642138632) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7181492323) (lf 8781650092559614853200) (lf 7181492323) (lf 7181492323)) (lf 3424599)) (node (node (lf 1035923583082487970) (lf 8486421113790339317824) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 44535388921925) (lf 8191264172823892541452) (lf 44535388921925) (lf 44535388921925)) (lf 15906726093) (lf 7527046286976412385308)))) (node (node (node (node (lf 2483101701) (lf 7896026204447548293148) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 123158187999296) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707800064226900869260) (lf 8781541973183208931348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1080995317913600174)) (node (node (lf 10805715085) (lf 112161460944936) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 8634085149367948017748) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531270608053633044) (lf 8191147090228696973344) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8121147481)) (node (node (lf 1270031589472165906) (lf 128654404042796) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1107989974220062870) (lf 999880489391865876) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305045) (lf 7969876242132420296752) (lf 15101305045) (lf 15101305045)) (lf 3522861)) (node (node (lf 2886000675) (lf 8265006136212335362102) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 7674728314962298044424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407277777095) (lf 3441003))) (node (node (node (lf 1188972292932182020) (lf 123155772080156) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 15771984035) (lf 128657088397396) (lf 15771984035) (lf 15771984035)) (node (lf 14027448519) (lf 8781415873493153955862) (lf 14027448519) (lf 14027448519)) (lf 132507057856721)) (node (node (lf 14161191059) (lf 117659019165736) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 131955757547606) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881943) (lf 8781587015776552484896) (lf 122610110881943) (lf 122610110881943)) (lf 3219847)) (node (node (lf 88521223397525) (lf 8043645206227906461748) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819194011) (lf 936856482887630916) (lf 12819194011) (lf 12819194011)) (node (lf 122610245099727) (lf 8781541999571487998020) (lf 122610245099727) (lf 122610245099727)) (lf 3408193)) (node (node (lf 88253503491431971867082756) (lf 8634031089679745056822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 7305586270103599759372) (lf 118211393151171) (lf 118211393151171)) (lf 7047274537) (lf 3375481))) (node (node (node (lf 112710479126669) (lf 119857237147676) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 136354475212896) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 8781532967083465801750) (lf 123709085573325) (lf 123709085573325)) (lf 679987)) (node (node (lf 14295408773) (lf 98967589650476) (lf 14295408773) (lf 14295408773)) (node (lf 12148170899) (lf 136355146301546) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 7969849215037097885734) (lf 66526963769429) (lf 66526963769429)) (lf 3326221)) (node (node (lf 10805829787) (lf 8855355988668131672116) (lf 10805829787) (lf 10805829787)) (node (lf 12953575583) (lf 7674476113383164837896) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 8560262136579375169606) (lf 123710025179345) (lf 123710025179345)) (lf 3457357)) (node (node (lf 56628540153895) (lf 112163071557696) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206375243971) (lf 8191102043237306908684) (lf 129206375243971) (lf 129206375243971)) (lf 61030076604459) (lf 6346436651858344083484))) (node (node (node (lf 1433759) (lf 9150395800859894513704) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 9150566957436944203852) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 7969786158045244817434) (lf 5839151171) (lf 5839151171)) (lf 2023543)) (node (node (lf 10805764245) (lf 117659287601196) (lf 10805764245) (lf 10805764245)) (node (lf 1098977826827436180) (lf 936825696562053132) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696388194831515674) (lf 8560289140584953397286) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3473693)) (node (node (lf 10805829789) (lf 8486511179185817124916) (lf 10805829789) (lf 10805829789)) (node (lf 12953567392) (lf 7969741112153366380552) (lf 12953567392) (lf 12953567392)) (node (lf 15772442819) (lf 8781695136252470034526) (lf 15772442819) (lf 15772442819)) (lf 3473755)) (node (node (lf 1384489) (lf 8265096213702441074752) (lf 1384489) (lf 1384489)) (node (lf 1495239061920104516) (lf 8781623033578455236620) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 15906480301) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 1161964990027153412) (lf 7822230220953321111580) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 2751766537) (lf 8043744292016778559552) (lf 2751766537) (lf 2751766537)) (node (lf 121510062301387) (lf 7305649324896429572116) (lf 121510062301387) (lf 121510062301387)) (lf 13503521126143398363182)) (node (node (lf 1140957193) (lf 7896026211044618059816) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 8855473095452583051340) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 7969930273233320935450) (lf 14295916691) (lf 14295916691)) (lf 7986798647)) (node (node (lf 14563860617) (lf 112161729380396) (lf 14563860617) (lf 14563860617)) (node (lf 3691307031) (lf 1103469879568367636) (lf 3691307031) (lf 3691307031)) (node (lf 122610245001371) (lf 7674638261661448142890) (lf 122610245001371) (lf 122610245001371)) (lf 3244321)) (node (node (lf 15100813469) (lf 126455917625396) (lf 15100813469) (lf 15100813469)) (node (lf 5033730115) (lf 7453250292487068925960) (lf 5033730115) (lf 5033730115)) (lf 195719646969892) (lf 3490145))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 116561923440716) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465227) (lf 7305631311597431685142) (lf 5436465227) (lf 5436465227)) (lf 62129856913457)) (node (node (lf 14026940553) (lf 128654135607336) (lf 14026940553) (lf 14026940553)) (node (lf 91882494649641645491191824) (lf 128657088397396) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9002984002601856041108) (lf 8191210140623480274976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905708437720)) (node (node (lf 981871590655615122) (lf 7527091336166825705524) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120705079) (lf 1103489671583268896) (lf 8120705079) (lf 8120705079)) (node (lf 14832738461) (lf 8781541988576371720240) (lf 14832738461) (lf 14832738461)) (lf 3424565)) (node (node (lf 11476983971) (lf 116560447045686) (lf 11476983971) (lf 11476983971)) (node (lf 11953868503918561476612) (lf 8560199052099731406856) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 135805726941383) (lf 3211631))) (node (node (node (lf 11342520453) (lf 1277980) (lf 11342520453) (lf 11342520453)) (node (lf 26941055131661) (lf 123159664394326) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 7969786155846221561878) (lf 16040714443) (lf 16040714443)) (lf 1085498367919587504)) (node (node (lf 14161240211) (lf 136350717116456) (lf 14161240211) (lf 14161240211)) (node (lf 7084346957107568115856) (lf 131956025983066) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 135804116066455) (lf 8560262117887677497380) (lf 135804116066455) (lf 135804116066455)) (lf 3482023)) (node (node (lf 990879889489084556) (lf 105565196386356) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11946770586) (lf 999913474740699216) (lf 11946770586) (lf 11946770586)) (node (lf 1008928926440472734) (lf 8560262135479863541828) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211591)) (node (node (lf 95119098552453) (lf 117659958689846) (lf 95119098552453) (lf 95119098552453)) (node (lf 126457663250626) (lf 6493974566855176880140) (lf 126457663250626) (lf 126457663250626)) (lf 66528037642281) (lf 3506553))) (node (node (node (lf 774704907479523460) (lf 9150666010240467468316) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739076749) (lf 1884262) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178579089) (lf 8781541974282720559126) (lf 132505178579089) (lf 132505178579089)) (lf 2007219)) (node (node (lf 1237015) (lf 8264961094718503436332) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 1103463281693196296) (lf 1466515) (lf 1466515)) (node (lf 15101272279) (lf 7453376409769309945894) (lf 15101272279) (lf 15101272279)) (lf 3293455)) (node (node (lf 12819095707) (lf 8265096207105371308084) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 8559964864919107715080) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764448) (lf 8781623067663315697738) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260753)) (node (node (lf 100616656707747) (lf 126456722931776) (lf 100616656707747) (lf 100616656707747)) (node (lf 129207314768067) (lf 7305703363693911605260) (lf 129207314768067) (lf 129207314768067)) (lf 129207851638955) (lf 7822176177757792567324)))) (node (node (node (node (lf 1335443) (lf 8855247889082935050268) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 117660629778496) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 7305703368091958116372) (lf 121510062301381) (lf 121510062301381)) (lf 132507192058063)) (node (node (lf 2214731785) (lf 7527136365566029725736) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 136353133035596) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 8560036935707285307424) (lf 14698569923) (lf 14698569923)) (lf 16712130743)) (node (node (lf 14563942537) (lf 8634058105779951190060) (lf 14563942537) (lf 14563942537)) (node (lf 105015642742935) (lf 1103478675661520916) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253801626) (lf 8560262121186212380714) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162407)) (node (node (lf 12953329809) (lf 131953475846196) (lf 12953329809) (lf 12953329809)) (node (lf 14161584323) (lf 7305703361494888349704) (lf 14161584323) (lf 14161584323)) (lf 61029942616103) (lf 3424613))) (node (node (node (lf 10000375941) (lf 8265006121918684200988) (lf 10000375941) (lf 10000375941)) (node (lf 1342097980676988962) (lf 128656551526476) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 5302214727) (lf 8781370837496880168982) (lf 5302214727) (lf 5302214727)) (lf 1657386792662138928)) (node (node (lf 7674638256168252833928) (lf 8633995053186144632872) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030849705) (lf 9150566962934502342742) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775721031) (lf 8781532972581023940640) (lf 52232775721031) (lf 52232775721031)) (lf 1007707)) (node (node (lf 33537051025421) (lf 8264961099116549947444) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120606761) (lf 882798993707925546) (lf 8120606761) (lf 8120606761)) (node (lf 53332690034767) (lf 8560262124484747264048) (lf 53332690034767) (lf 53332690034767)) (lf 3211577)) (node (node (lf 15235113123) (lf 136351656640566) (lf 15235113123) (lf 15235113123)) (node (lf 112163408068740) (lf 8191327221019652587528) (lf 112163408068740) (lf 112163408068740)) (lf 8781695141208057757862) (lf 3457393))) (node (node (node (lf 42333143932933) (lf 8486457122796149047324) (lf 42333143932933) (lf 42333143932933)) (node (lf 33538393350181) (lf 1753174) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 7674701301061115166742) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1007735)) (node (node (lf 12147925139) (lf 7822230229749414133804) (lf 12147925139) (lf 12147925139)) (node (lf 8855301943827363070096) (lf 128657893703776) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9076770979996205891734) (lf 7305703377987562766374) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913)) (node (node (lf 2214846487) (lf 126455917625396) (lf 2214846487) (lf 2214846487)) (node (lf 4094074925) (lf 1044953869060997208) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018337) (lf 8191264204709729747014) (lf 53332690018337) (lf 53332690018337)) (lf 3342663)) (node (node (lf 810742502202319010) (lf 8634085132875273601078) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 58829979623499) (lf 8191075021639542636556) (lf 58829979623499) (lf 58829979623499)) (lf 136905372803241) (lf 3391869))) (node (node (node (lf 918828892453707908) (lf 7084324435803647606824) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062944631225090188) (lf 1966192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080978823360118928) (lf 8191291199919214952470) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1859795)) (node (node (lf 1252047979033116695) (lf 7527136367765052981292) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074917) (lf 675616918174089228) (lf 4094074917) (lf 4094074917)) (node (lf 16711885013) (lf 8191264187117543702566) (lf 16711885013) (lf 16711885013)) (lf 3227927)) (node (node (lf 14966841503) (lf 116560312827956) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 8560027915313891016712) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 8560262142076933308496) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 127005875298467) (lf 1572928) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053962173263995074) (lf 7674737324360576057356) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1062978719843958954) (lf 6715389547731715719196)))) (node (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 8486511185782886891584) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793800333) (lf 8560172037099036901396) (lf 121509793800333) (lf 121509793800333)) (lf 1080995317913796814)) (node (node (lf 5436088337) (lf 8265006128515753967656) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 8634058127770183745620) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 7231916398394055458848) (lf 46734814781461) (lf 46734814781461)) (lf 1117028512710705334)) (node (node (lf 118757994446984) (lf 123156845821996) (lf 118757994446984) (lf 118757994446984)) (node (lf 1107989974220161190) (lf 1103496267847827476) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853205) (lf 7969849220534656024624) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 8265006124671624773776) (lf 7822284278442500816950) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 8560081958509419560968) (lf 15235342531) (lf 15235342531)) (lf 108203214755541699262988326) (lf 3457383))) (node (node (node (lf 13221666949) (lf 105563585773596) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 117661971955796) (lf 15772000427) (lf 15772000427)) (node (lf 7449731143) (lf 8191102048734865047574) (lf 7449731143) (lf 7449731143)) (lf 132507192074449)) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 8634112172065223917654) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110882003) (lf 7969930276531855818784) (lf 122610110882003) (lf 122610110882003)) (lf 1941725)) (node (node (lf 10478020867438799962124) (lf 7527136372163099492404) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1405189058732654632) (lf 1103509464806129726) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 123710025195727) (lf 8560262132181328658494) (lf 123710025195727) (lf 123710025195727)) (lf 3326265)) (node (node (lf 3020234789) (lf 112162400469046) (lf 3020234789) (lf 3020234789)) (node (lf 1468229558850871362) (lf 5903633720499123699724) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 1908841) (lf 3424627))) (node (node (node (lf 9887797121270329483268) (lf 116558702215196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11068316686594672508940) (lf 126458870415456) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12396716465226540220432) (lf 7453367393773962166294) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1007699)) (node (node (lf 12147990677) (lf 8633886968994110799916) (lf 12147990677) (lf 12147990677)) (node (lf 12282405043) (lf 131956831289446) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 8191147093527231856678) (lf 53332287348821) (lf 53332287348821)) (lf 3195149)) (node (node (lf 4228112407) (lf 1474612) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 6493884492663606050824) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315872) (lf 8191291226307494019142) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342667)) (node (node (lf 810742502202318980) (lf 128655075131446) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 113813212455107) (lf 6494001588452941152268) (lf 113813212455107) (lf 113813212455107)) (lf 1117024664621465768) (lf 3506557))) (node (node (node (lf 1302673) (lf 7084360464600666636328) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 8043744298613848326220) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 7305631313796454940698) (lf 5839167571) (lf 5839167571)) (lf 2040053)) (node (node (lf 14429905047) (lf 9150449846254446313516) (lf 14429905047) (lf 14429905047)) (node (lf 99517816152213) (lf 882782501033508876) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 8560226090190170095654) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 10625612834976808796176) (lf 8265123228703135580212) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691323553) (lf 7305658325498614562824) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772475619) (lf 8560289168072744091736) (lf 15772475619) (lf 15772475619)) (lf 3359067)) (node (node (lf 1035927981128999074) (lf 9150503900445091135552) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388921869) (lf 8191291194421656813580) (lf 44535388921869) (lf 44535388921869)) (lf 15906726061) (lf 7822194192156302082076)))) (node (node (node (node (lf 4630585349) (lf 8043600157037493141532) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289445) (lf 9150639008433912496192) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898132620) (lf 8781587009179482718228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1080995317645164718)) (node (node (lf 11879456909) (lf 116559507521576) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 123159530176596) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522401300) (lf 8781442900588476366880) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8121032793)) (node (node (lf 10671595675) (lf 131952938975276) (lf 10671595675) (lf 10671595675)) (node (lf 4362526773) (lf 1103512760522489876) (lf 4362526773) (lf 4362526773)) (node (lf 15101305037) (lf 7453376415266868084784) (lf 15101305037) (lf 15101305037)) (lf 3178801)) (node (node (lf 11208532131) (lf 8633941017687197483062) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8560172030501967134728) (lf 1613893) (lf 1613893)) (lf 131407277777063) (lf 3457387))) (node (node (node (lf 145136608681988) (lf 126454307012636) (lf 145136608681988) (lf 145136608681988)) (node (lf 1053937981860438178) (lf 131955623329876) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14966989007) (lf 7010555464011580047382) (lf 14966989007) (lf 14966989007)) (lf 132507057856689)) (node (node (lf 10403111059) (lf 119858042454056) (lf 10403111059) (lf 10403111059)) (node (lf 106114751733905) (lf 136353804124246) (lf 106114751733905) (lf 106114751733905)) (node (lf 135804250415303) (lf 8191327234213792120864) (lf 135804250415303) (lf 135804250415303)) (lf 3227907)) (node (node (lf 88521223397517) (lf 8265006135112823734324) (lf 88521223397517) (lf 88521223397517)) (node (lf 12013887643) (lf 972885279906660420) (lf 12013887643) (lf 12013887643)) (node (lf 122610245099679) (lf 8560199085085080240196) (lf 122610245099679) (lf 122610245099679)) (lf 3522881)) (node (node (lf 95119098552483) (lf 9150539923744552026166) (lf 95119098552483) (lf 95119098552483)) (node (lf 127007486173379) (lf 7453160222693544607756) (lf 127007486173379) (lf 127007486173379)) (lf 66528037642343) (lf 3408249))) (node (node (node (lf 112711552868493) (lf 9150593952646429409308) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 1835104) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595533) (lf 7453376400973216923670) (lf 132505178595533) (lf 132505178595533)) (lf 13651140118577370775602)) (node (node (lf 14295670933) (lf 7084369473998944649260) (lf 14295670933) (lf 14295670933)) (node (lf 1499315) (lf 136355548954736) (lf 1499315) (lf 1499315)) (node (lf 123709622509781) (lf 7305793449980110340134) (lf 123709622509781) (lf 123709622509781)) (lf 3162383)) (node (node (lf 10805829783) (lf 9150503893848021368884) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372719) (lf 8559919828922833928200) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179297) (lf 8781623065464292442182) (lf 123710025179297) (lf 123710025179297)) (lf 3490125)) (node (node (lf 56628540203047) (lf 116561118134336) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314784459) (lf 8560036924712169029644) (lf 129207314784459) (lf 129207314784459)) (lf 13355992209000575549514) (lf 6641584557038233780252))) (node (node (node (lf 1695903) (lf 98967321215016) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 119860458373196) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 7969876230037792391194) (lf 5839151123) (lf 5839151123)) (lf 8121147495)) (node (node (lf 10134659209) (lf 123156845821996) (lf 10134659209) (lf 10134659209)) (node (lf 134152566636692) (lf 972854493581082636) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610379350171) (lf 8781650069469870669862) (lf 122610379350171) (lf 122610379350171)) (lf 3490077)) (node (node (lf 123705863954589) (lf 8634085131775761973300) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115624206496) (lf 8191102041038283653128) (lf 106115624206496) (lf 106115624206496)) (lf 15772442787) (lf 3490139)) (node (node (lf 2751782949) (lf 8486457142587358347328) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920104460) (lf 7305586274501646270484) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1080994218401956012) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p24197 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3c33a426784ce1ae23ddc03d1c42389a386c4130d7106f60de870d0e2d1b06055846c863b1d7c3dc4315862a19b418e41e58d8207923dbc0db1b511ec604984548f53053c73f40eb829e03aa2f1c6ad0bc5178635685e08bbf1ab42ef44f98d5e13e23d2c45307f913f635784fc89f71abc27d479f869635fa3ccc7c30f6d1dd63e187748f1f1f0c3c7475b8fa21d6a37cc7d10df1001e3dd80068e631eec398470d8f761c323c4c7c91c791d063e487a48e7f1d0439f472b8e821caa38ec7410e391c063a087008f0f1e243c3477f8f121dfa3b9c7890ee51d7e3c4875e8dff1e2437f47978f621e7a3c8c7b10f2d1d763d8875c8f031ec43c846bf8fb61afa3b4c7db0f311cee39d87688e6b1e0439a47338f521cca384c7a90e111ace3ec86b28f731f5c35947b38faa1aca32fc7b90cbd1afe3d9865e800f1afc003412b811e04aa713c0b51c4d37ce2928df2816705340594e1d8d5e395a6dac6771b690bf633d82fc894b19e425244ab8cf212aa253c679094d128e33c84a2895319e425442fb8cf60bea17fc67b05fd1a9633b86a48d5319dc3544dcb8cf6372a6dfc3931b7d04ae70e803c816702cc095811c9d1715f400a4e898bea1ae238dc7b10e353a1e2fe84189d0b15142a38e838912144239cc7810e713a06100820317211d5e39d87569cff02c4074421d8056087273ec19f03a1387e148862084a309440458e1e9cf702b421e80829cf3164c5444e77815a39a273ac4b314ed390672080569ce718a422b4e71807e0ed4737c7450d951b86050806c80eb01d43a886e09cab39540bd41e184f607823e5c7470ea31f2c3a84e6d850a020a735c2bd010539a621f80829c6301d471880ea800700fc00183b49ccf0e241da4e658c0629aa731c01900ad1b7e03a86df0f921d8422b4e6188ce020a374c6e900e91b3e3dd86cf0089397e25980ea9cbb00cc0334e5b8336092c1174dab8aa236aa71ec6df00e91ed63e887b50cbd1bce2a884b315691b4e36986f31c791d3e39d874e9c83390403a4dab80ea116c6d586de9c3b38740bb42c780ee0b1a72cc7130db1395e23d852d09f5395637787069c8703bc378c6f10f521d2c1dc4263813e098c7214e53830a0512728c1930ad91b0e36187689c9f0a1c0f94e4d89a6041426446c98d921dca70ac2871c291de63e887788f831f0c3e046e78dce01d23b6c7d10ed9392e0f683169c5702747154e49889a151270cc0771c31384e0138e129c3b1c1c389c7bb0d9d1b0638986c10e9a0eda36bc7cb0dad0a9670e82a49b37197c3598d9b0f65391e2c1879b8cbe1e6c3c54e459b8a160a3e9c7d30d65390e01880668e2b1f2c38a4e418dbe1f2436a4e3f8e9e1b0e03a86c30dd11b8e37180748e9301d41db86e303c71eec3a4419d833a078a71dc0190079028e0518e3a9c7b00f400080e89c5f38bc03a4e3b8056012a71cc0b50dc938de21d80829c6b38c403a46e58dca01d2377c7bb0ddd38ce04a83731c3d38c637787bb0dc51b963728dcd01d138be3738e2d854e1c9636087249c57050c70c46eb8f921baa70dc03d00ea386c3654e29830a0e02713c15501d1006e00d803c8e1f1f2438746f78f961bda35ec0530dae1af4712c70502ed1d163e487449c4702540bb80751c361c0a710c6eb0f921b2a3cdc7db0f65075e3e8879a839f073c00581d683c306740f04e1f8542387603a871f1c371f2436f4e19805e019a70bc2931c2b067c0f947af8526067c0fa46c78d8e1eba709c09b009538460c98380835706a40d586748313149c0c44e0f89de1a9a364c6c90f8d383633c86b89c17012408b4e0981ee0c6a703c6a10d8a1efa702c0d71c0319ec70047cd8f9a1aca701c5cf058d380616b82fa9bff1a3c3534dfd8aae1f3e3c186c58d8a1f3c3594dfb8ede126a6fcc03103a137de06b8df58cee0b6417d4df3830637c606c81449b8719e424084e30a4a036425247278d66370c3934def8cf20b6406f82fa9bdb11e424d4deb8d1a13a4353c6770d4d1ede3db865e8edf1f0c3b74de98cee172434586a49bcf1dac3bbc7db0eed379632f877b0f861eda6f1c343068a0b9411f4de18f861c9a6efc37f1bbb0b1415880829bb7149c02e818b028d06260c4805d028d1d0e3318da08d770a3411f43a7874e001c3a187c90d751e162fa851907be1062239c7c10f861e12235c46b00f611ca6ecc1a303420d1a6ebc343068e37560d08dd3851e08fa268c39309a13746221839307e10be633d82f89b9f1d2c6e6c7a90de1372e16c82f89b93058c2a24dc78b123716359878f1b871f0c3e94dc18346069433a4dbf88860f126dec68d0a8136ee22680829b73147c20f4db78cd219bc2664db58d161aa26d9c51f084536c62fe86b88d5719dc3554daf887e11c26d6c07d032d0876052821d009536ae3e487609b53033c0e1801489a3110c1f444cb89a219ac265454387160f1a2a0c54300fe15026d3c1630ac210fc2a24da5887a0f1a6d1c5fd0cca368629386b89b3f1abc1e784f91b3b1acc3bb8d9b8fb61f326ccc7bf0f1b1f443c64d978d5e365612a8d938d661c6c3d887d49b23147c35c4d8f8ce619ac0b281670631363635783cf09f9362e335866509e21a9a6c4c0c7024d121e24284870029361e0d3828d03f53616357852d08f613e26c1c9e109b627926c0c9a909b626b26bfc29f04a9) (q (ReplayFast.packedGroup 6 0x67c0fd46178c2e020430c4ff7846e09aa7fac34905a6366a7f9c52309513fc623c84989d1b008474647cf8f9e15627f7c507024d3fb62b186b88d7b022435e4e5f82b2397a7f5c519083d3fa6098808900a93a360988e8c88b31b0c22c46c98d921a820edc08f016a076a0cec27b0339150e34a85429fcf17ec35c4fe5829e05ea5aecba307f22d727f1c1211f8d076e09681da9fc31afc3de45b38cde19a426745af8b6619a42d741db8032015436c86d50e261bbc3c4803d03b603a27efc3df0bd13f762fe806508453f6e1c483d09fb306ec2c44fd78bf217cc1f54fd58ae216027e9c5191dd93f4634686a49f9f11dc24c4eb9870a3ae27e6c68f0d493f2e28d812102893f2628d86b88e731ce413740038da21d2c0014fc785be0d0a7e2c07b00f218827e1c1ab03e53f060338da100d504fe04e813f00cd3efe2458fbd873619d27ddc38d006e00527dcc51907b23ad26d8c67b1b613ede0ca84650ad1062e232818b1f553ed63d987970bbd3ece3df878d0b013ec633f86a09f5f120434a86749f5b15cc2c04fab8a4215a27d4c1611e8d125e32d84970b0d100e1a984029f4f1adc0a38145005e01aa210c3df08411e963af8792880701443d9875d08050c7618e87a49f4b17f4032826c9f4713b47874fa1806601ba7cfc0191c813e7633982f89f3704241c04f998bba336a62cc6870aea366a5e0c5711b352eee62c8bc107ea2eea62cc3f707f23162095c14d02553e5e34586a49e2313c435344e589ca3c427cac1bb05e93e4e1608e109f23064c1be4f8f874616027c6c1b31b8d3e2e1d1865f8cbe3e263b984989f0f1dcc32f4f85879e36127c1c2c10c993e0606481489eff147426f8ef29efb1acc38081389ef715cc2c14f798b86160a7bbc4830a213dd63d987810b0118c63d986c70c613dce10e83809cb3006401f8e591cc53dc60c2837c9edf1b2424d4f6d89ba11e46fdcdfb0fa53dae78984989ed31a843df8f678f1a1b1432a85829ecb0a340d381f49ec7085473e4f61850e067c10a81f48a8703dc24084a3099a133c22485429ebf06b40d786749ebb19d40d783468ef3361426d852d0ef21e0c2ab4f5b885e0e241dd87cb07a9157e2af85469eb3036c17f4f579eae15342a98cac9eaf35142a88caa84bf027c12f806a9eab05840414f5388960f2a7a8c5f30bd133667a88b97040633627a8c20f040208345c04f4f8b82298a7a6c48b09860e5c33a4f4b89123b927a4c5730b0d16a62d481fa80a739640294f47851e020a7a2c5f50bd53d0e01c80149e8315e434986749e7f01ec03c861c9e7b017c1364f3b82ca02fc07d4f2188920f2a71ac4431e411bf60a78e3501dd0b3e1a9805108061bf409c42c9859e01e4164498d86b20b7c1a0487d8a4e01940a5487b90f617042e1887c90f726342e2887a9e7313c43554f1f8326147478f4e779cee15b261ac30518693cde2b885829e6b11dc26b849a9c8f15c47234f3389e214842b34f3181ae0bea797c51d09453cb6244850c9e570a3c1b34f298a6e0faa793c48309453c962758f0e9e4717cc35c4f2187260f1a78fc56d0ace0e0473b837c9e3b128c78dc66b0d4d3c663c7879c876700dc1d743ad875a00341d94f178f661b1c3194f15814201aa789c7730f713c4634686a69e1f145c24184a49e1b0f7c7584f0b8eda1e342c0865b09313c2624184a89e0f0b6417d4f058a32019409081489e071a542694f0185ae3bc277fc69506313bf616086469df712042534ef98ede126277bcd9304b13bd63d987970bc53bce24084a48e331da438c4ef18d2a3bbe07b83189ddb19ec35c4eeb846e0d1a774c51907be142a773c51b1dc91d663b487589dcb04842864ee385820e02770c4dd09361264064839f0296108c0b884510ab13b7e241850a9cd70aac7354edd8cca1ae20c5c18b02fe020a76dc0d909493b6615d83809daf08dc2f54ed585b20d02769c2bb0c913b460d0823e9d9f038c17f4ecd8bc61a843e0879c9d97114c1ff413782ea04da764c5730bc53b1e23c84fc8dfb1d7437e4ec58a3214426d9c3ed07e20e346d9456181561582761c6d70e8d2fa6049808701222fa25f2c27905062f92734c163015639a2760c02101123afc3d4c7a90dd61b5275fc13100a51ce633d81d28083007c048821100811b9e2bb85e886af1b9c39c83569d7b022c1fc802300ad3aee290814a9d73007c1db8e6f007d3ade01380688c370a2c31d84410c353ad629e84890a153ace2fe84208a0b14146c44e7f80a639fc0bc4eb18912145429a850a897b03ec25e81189d5f023401183fb00ad3a2e2bf8e8a9a9f353c21584351a99353e6b184291a9d3ab62918e0c9d57149435c4ea9872e0e5433a4ea788960f1a752c2d705f13a8e21587888e4f1c9c17a4ea182d6020a74fc5f50bdd3a7632086b89d37021c00c803e8ac315840cb4e9986ce3a5e16f83469c4b1bdc7124e9586ba020a73bc28902de39da6ddc16f1b753a4e1c283b49d23182c0414e8f816e03ea746c17900aa39fe36b87049caf0e441d8412b803204b40954d7f889a35fa6ddc2971b751c462f985ee83c31c440f04e3d887a11b231ec63d0d71388600983ae9b5319dc35c4d7f852e187a3edcdc103a91f661c283b68faf1cfc35947118e221ccc19947d5852e0d9a3e8c29701051f261c583b08f8717dc13643918722) (ReplayFast.packedGroup 6 0x41be08d8ec6a0db41ac2028a5aa0d7149c834cda915b9416e21d846520b5419e119822d079a262c4bd8ec920c625ba3d5c7690f55418e23c80650a4e0f343ce87a10ede1dfc763811b0292032424e839f1fba10ec83150658a4e06347db81471f56047c71b492992720c9c494492f925e24fa496c3271259418e0a380ab02fa020a830c0650a4e111c1f8838d1fba119c04186b9023e199c0a381610685060e0c18146a0bf0e6c1f8505d8a4e1efc3e3876d0f0e3b825a9c0ab028d1016032852705763b4c5a8840508ce2d4c82dc11f010541661169057879a2c6282ac7730f25414e6ce8ec6a0a31a4c18b504f89ba297a826c32d1421296e1968a208b7f16fc7d8416589ba296a05fc165017e049a4d0c3231341412e0558470925f0c9c4974fc786b23f1a824c5710b723dd27ddc22d079a3eec535501d821e0e027ddcfbb12ad2b9657288569f772c647cfc351108d3d9634585aa90670d441a488329e0706e44624ef589b628da6f3c48d0ce9230e23c8de71d8d226646188989bcf379c24c4b258ae62c942c04ad3865a2b4a3bcc97b102625d43bc89909ddf123407c8f029dbb00e41d84967879a262c11689669cdb05d46fe4e4181321b7a461c32b065a230a6d1c32d1401259e5788b18900f201c4b3896d12c61de60ba877898b3118c6d94b538d72108c33384671d2a0d0a5a8c45f1647111c32440179646005a0c5c28f03163d1a5a4d01d022d2cde736837a96670b4c62c4b2986921f5e3eb8374964f280419588b4964b3c642f14b238a3204846d1850c962f1a843408974802f005c58b4b1f878a16d258ec4d50d4d2c5e28c8b0f9dba1432583c4d714952c161918814953b03346fd499f865a267a505c32d141521ee510884d865a2b72377c31b06cd08d6407834d1285005e11a80168b8f1e643ce42358a320f641ed8125046a2c7400a846500be15a421180a9007209c215ec351069220ba105cacd00830cb450c402d959a0c8c4e740178082146411683cd0d72005c4b3884d15ca2a7200bc677046a0cf4092904b07b20f6c1f98241005a2c7400a8085015a02ac0538467002e09c48248035038e176410586ef0b8e21ea016c6630cc219dc11a833d067e0494020904b0a320f641ed83f30482108c58e80151f7600e40168271057a0ad482485d9130a2c147278f650b563bbc1e24b05960a03344304b059f3e2bb2581c6ad1de92c0678c858295f727b457ac3491631226650f832f11312bce1a88349104d20c61a8834910612bc6401834d12692bae3df86a095d32ba41a8834910552ba6403834d12712b9e58c896895cb0d4458c4a4d901a0d344a0486782ea04d2429c4d713c1210e26b894a854b0aec1bd4211864626f2076c0b901c9015e26e84d714990106825851907b20f6c1e683f30482049419e82350d7219dc58e8015010a005c07680ad01561014053846704e2412401a81c70bb2082c43d86ef0b8e084402b86d90e260104098885280832c9c592804115d5084657a8ae516022c145798be502b6084415245c78cee03343f288430b8e2112377cb1b16222b9c58f8b0f02b6084414182a58872189c152420b96522cdc5a88b0316662d4c0a9827708723902076c017010a19dc11683f30482108c1cf8037007200b413880a9057a0ad482485d9169221ec57880570db21c4c3778afb01da082c429c7e710aa171c429420b82622bac591820b008503b633b85d91692198c33080cd019621042b988670bc616b42d5879d1c9e0f143c78301095a03dc2c380ed0372014c57448678abe402c4334afb96362c5c2a88b0695e32bec580855115e12d265948b510aa22d227cfcb1b162e2c445868ae7085602340ad827f1f3d3be677c879ca0970f6402f8b1d8466048c0414b198d5a412a584c0cd1efa2c7458c85511611412e3e687691d913df61a880cd1ef9267e191899ea0930a4430e50478d0624ca4b9c4dd09ae25ca7fbc32712653a3626e89549cff1ab44c544bd811239fa0b6c16d09791ce60448e8c8d6b1ad439c40038126000a2a1c4e30a853ebe2fb8ff6884314642104f4f8cf23eba799c1871e65157e2dd8f4e82c7058c2af4ebf80423afa81ec51b2079401628b9004a003109c8004fef82d23fba7f4c0211fd13f762938fdca08b16e479b45a9852a16a23eac16f0fa93d2e28d8f4a8ac3058c2b04e63810e398a282c1690a09410e81a904100d53b961f683eb07323b92820c00b001a40fe11f808107d540f6090850ea0771adc81cc121206f14343398346a06b01e403d823f00260faa819c44d20630a44041502f88a61552816c34f205706ec12c50058242401212bcd9304ad40a616f83169ef306e47bc4f1d8d6e3c72813c5cd1f2d40962db86a4850f0a1c0fc5023801e00240e941f7833e07da810c6730635407e16c83429c2b085470a501d9d1e046280dc44d02de151280cc03501c9405e1d18f48a02b0d441a988daa027147425250118d0a1a0456c4e659cca299a807c34704ba375a806c3a31139402e2dc85c114c9014e00c80529d6f026c75b50098fea0e8c3fb500783420742802c4830a19400e2bd8014a0030e1c1fa83d08b3b167475346bb834e1aea029c08700a600f27ffc5f50afa0f742f44ffd9ffa06dc0dc87ec9ffb1f740dd87de9ff714847f34ff99ff227f426c8a1a9ff3135c26d8a028c33))) (q (ReplayFast.packedGroup 6 0x37a441885b70b9e28f458c8ec906a21e7442787e70f1e06e479b4211913220a455982bb115e2a945748210915f08b413383cd15c922664148ab3057608b40d18267079a2c246d485031f8e37a444c88310b9e22bc42083a306a2033441687290cb23c0c17a48af936a0c84457489996323b241a8879d0f421e3c3af889910952c260d1826710520aec55983cd045a2c245748add161f0c8c4eb4b0996323b241a8879d0f421e3c3af889910922ba4191881895d30d641bd4ab3905225bc0d18ab313152afe21d83ea95670aec11683cd1d921e743d0878f0ebe258444cc3a3202e10040d9804d04e120c632686470876387a416c7b90ebe0ff42008451009a193413885b71f191ca6394872b0ee61acc32b849c905308b413383cd15d220b411681a304ce0f3444c883106920d444148ec907461e743d0878f0ebe405c20081b30372013413882b70fc522665598489105a08b40d18393079a226455f4ab3845a099c1e68ab315d32ba458c8aa6960f17247b24ab3905a099c579882d045a068c13383cd161236a428a8b0f16322c945838ab2964b135c5674b0f845a2c644328b19019a2a341d1849f0ee21dcc3c0875d0f720ff432a84510b02161c2db8f03056e1932584c82d045a0f3455f4ad389b2292a55fcb1914422c6442649c78746259e789849e92cb11dc6fd48998d1a13a4264487b87463f3a42dc80507462c92416c26712cd207e16f8f4090130ce433a47d7926e24ec4a083a31d9211dc7fc8ef887270e4c22183ea8ef3137426c8b1915651ad635686c484cf146c119c121161d065e18f89be81db005c0d1826701da102c136826f05560adc8118197081201fc0b383f11bb208ca204c1271d31065e1a0834505ca418c0e940ed802e068c13383cd1b5203b423185690d7205c435a8667068e0d0408d83551e7a111c3248299056e10245748197164e1ab45948a048813102444c8af30d5a2ca4356905313c5102657881979cfe1f5c4a340ed9b52005c0d1826701da04de4b2896e81db005c07686b5034601fc1f8838d0812004400680e50732004c6d482671ba20f3409b81970ef22b4c50e46b582ba05841a24409801a004c204907d04da0adc35a47799b522bcc1058423009a1de4404816702d60d1c168866d09a61ab42b987b90efe207c23c8d851b36271c55f481f939a0c9c564480995e6082c1a2811b10111de657986ad0ef2046c1a2834702d619b426987b90efe28546c28a0e90132024843832d0d5a3df441748098d5a1de458487b90efe3b1c40f832710b51de641682bd8c023ed20cbc0170346065a105c2df06ca0d020cbcda904ce21ea09bc1a301da01fc1f883991b52005c1338dd1079a04dc0b3816b068e19b42698778826f39fc03f83f1071a099c1e68341068a199c08d907d084601344c28af10d661ee4380877f1d8e202409b893c81db005c07683470cce1ae2076cda9002e068c1338dd1079a046c8318127032e03b400882e707e20d04040835506ce3bbc10582bd12cb2814403c32d15550af64b288071271082e00883f1088e117c0078017079a1de484082bd0416287484282b703a609bc026832d210f1ab47be885ea1030f3400b801107e2117c2238779001e21ec8438349210a0a6415b81d304de0134840832d06561fa2843caf3105b1ab484282b703a609bc02687b916121dfc763882ca10b09ac32581b30b6e41ea3bcc779130942060ba813721020dd23bcc779128d099e15d826b04da2d44205826707e2199c008834721070d040b38126a1031be439e507f84da09bc15b81d2a0fb102474e826c8347005c1ec8519206e048c09283db034541ee35685731c893cf6735907d1e79068e7358f3d20f609ac13681a308120d0483ec2970c9141ee735801500c609b283bc35b010541d62e581d29f6b1ab42b98fb49e7b39ac79e8082818f0e640638014a0e31a2c2da506b88761592832c681138f1a0c4e34a4d8b82254a2abc55708e711cc3504831906229320cbc15d032e049c03d801107e1418e004800d024e01fc1f8504d871a413282ec79d0f1e3eb2826c4ef09453eee07a84ca8b7f0cb45024405865e226a1bfc32b118d08ce00681d2808306141bf40179f76005c11683cd20ce101402085bf046641d2770c32d0646265a119c5bf0082419c119822d1dc13de61968a149dc30f34831904c93370c8c4cd45bf8b7e01048338233045a0f347708065045a2aa42b985c11d921e743c78f790b0622dc0d990789dc3019483283cd20c601945638527158215cc2e084dd0bc61e743d087c10ede1e1c35086531dc116fe2df852720b736a4555504da0e22c62725c4770f3116fe0208233045a0f3483185271b522b22020d06720d616fc6d1906720d616fc11980650a4e37441e68e4b20ee01040c3814720b63eaa725d06b20ce41342dfc233154e019456285bf20ca2b3a2dfc47909ba417456d85bf0b822b54350867d0d060cbc4eb88c505be0d647255079856609c283bc52708f21abc51083490fa61f343b787771d8e361408d8abb0292051c064849b09aa41ce07e84caa0db122c00a5061893e12641798496880b005c7dd9067046608b4836840520c20f34839907595ea2812839c3cd20c7418c7645061846641841169072880b41842025073879a2c64202907186922852836c0171f7608cc833906120d9) (q (ReplayFast.packedGroup 6 0xffc12d84510fbd1fd635683510f721d7c359871d14ea242402881bb1f6a0ffc83d825b0c0211442db87df8532192a126c12f12521fd443280a1025e24a43fa824d0ffe0d3c35683cd0496212a126c7ed101a20141e686ef079a39fc4068759102209346d485b70a060d1c33686a48eb320141d1857304960d2c400824d0b6e17143ef82c11dfa193430084510bbe1d641fe424d900a0e8c2b9885b0b020934574424b87461ee43e98b190ebe1e3c200824b202d24a628d90388feb02843fa8951019a0d441e6891d151a23de02881bb07461ca420082f50eba19643d948ef87323ef23fbc32d11f11fd63fa812f01421fda436c07b12511fde0668351079a1fdc43686ef06ad238e2e786a486af1ab4359872b151e0d5c0dd868f204a41ea436c35110bf0f3437789068fef1ab41a886b30e5603343dc8773079a1fdc424c1bb20f60bd432e869f09351fde1a883230fee263437788e28fef0d44377832d11dd1bbe1d186ee8feb02841e6896107460844377c5730d5a1ee43e98fb50ebe1e3c30083fd1df21602155c0510801013e4b08211009e2c62108c35311b906f61a9834d1195013e1d185730d5a1ee43e98fb50ebe1e3c13e8401202e1604028804f0336396c2e281bc835b084482090430d763b940908147010201fc1f080150a1a05246f181ad0cd603f40c286ee825f0284821812f055625243fa88510a3604840a38da9154a06146d147f5845a0f3413387f7069e2c623bcc349069e23c2155c12f05561de455342ab879a0284116812f119e0d4c573412f814208b41e682ab025e099c432826710923b2458c879d0f420d3c3c7875f0fea402480b8fad07fa3ff42db84511f0521363c79016909320143f683a31d921e743d0878f0ebe405c2008253163104d61a7813386461fba097c2ab01420844820822d0252039409a812f0ef203341a88add1b52140c7e38a8d07461ca448e813313ad1de6116885e86af241c4db813383760b4c17a412f879a39fc0d183cd16320f341a99015119a36a476483a30a2a140c3ce87a111aa1dbc3af840107fa04bc0998c030a9a127a09ac22d079a1de442480cd20861aec1c981350a060c8c7e389d684ff1a4c814413586a20da435c866515c22c545868b1b15da1434359843502360cf4380813516220c8c0a9808904fe0d5a424c3510faf08b458c47799cfe1de40d1c8d706a6068a3bcc849119a0e8c764879d0f421e3c3af8fad07fa16dc2e284510c9a0b0443642ab8142410c11683cd12b20aac3bc87d7143e21344a247d78fae0d2458c8adc8faf23dc4c44779855602844ac9043045a0f343bc87d71442213658c834f11de21343f847d79002146c0908f4b028e061c3eb477985560284821822d065a0f3473f88f711ae20341a5851b024205243dc850d0ef203243b98475093523de58c834b119a1fb4426c3a31d92146c09081490f3a1434064876f08ea1272155c0a112b208b41e682ab109a27dc50f894511ee15cc1d18ec903763c642c3484d81420aac4ac884d15b9256681a892907d6004c11f82850522192423685151b5124a6040843b088e20c47018644909b0d3482c42ab814208b415583cd109a217c510489980a23bda42fc35120ad2136465894110930d4c58c42ab81420cb4155477989aa0f342868f2d07321de483583ea85570d341e6822d1cfe2c640d14211801e004481f41a391ae256c1d180510f721d7c2004137806201a2050c1a304ce084409b8da90a060d141a382e505be212415580a106cd212603b807f07d60034034907e832f04ec4b68197140504ee7708928826f068c133813b0422028409b4837836606e413582b7118d20b618f89d0901716ec7d8413b8276202c0d1826704220284510480b909a262a09dc1a304ce084405083cd027620dc356881306921ee43d9875f0f020cb442483a3164504ee35681a304ce0844050882d0276145481b811b0246251c0668351101520b635681a304220d3409d8515113240dc333811b02460d041aa882d019a202e3598f7d0e02013409a826d02e2202a416c6ad079a25847b283a302e220b4405c569087639aa09dc1a304ce0844050813a855701e404082ab07d609b4006806881430aec418826b04da0fac018801300d201e40508ed30c9a41d4310413b8422068c13383cd0276202c5668a19065a25fa405c6ad1016286c42f8a81069a2c22405c959105e0cb440549598d5a256449f8f3d13e525661a6832d0d5a2c244ac413b82762b744e3ca210e7f0cb44c5413b8422068c13383cd0d5a271c09d8811109220d41d183490e7d04ee356813b13ee251479ec3a306a21cfe3dc87b30ebe1e04591413b8d5a0d340ba8f8d0d66033439f870110ce04ec08d804d068a09b41aa8f3c9f1b1ab44af8b098f721ecc1d1875f0f0210045848f48938f08440d18267138e204c789c32d106d271e26e8f13128e03341a886ad138e27e2789c32d02ea0d341e68f130a061ae4333834106aa3d96356896107461acc416873f1e7b0a641ba4f13868e0b7c7fb4f038c023be62288eef8b6e1912593c773093d2c963408a0e9647405c2008b09836601341374ae98f4a1002572c323132921de1948876956724dc1938926936b046c79648af865a27e244cc5150d7120c621d8b2290531244092850c842308b413383cd10520aec55988990422) (ReplayFast.packedGroup 6 0xff408e8861122e1d0c293834f11ee1ae47da85b70b76198430085ab1595047631180cb069e2412065c4dd08f21ab47da8b190fa61f3413e87c10ede1ddc405849b09f23b1c065852f0a62181c08e86f70f4d0ff61e683ed0876111c32285b711ee245c48384dd07f923de1a788f694332b24489834f03763ed483d86010b6e171477e88be87fb0e8c1fe8771093110260cd80a1079a10244f78a190d5a0d241968afb045a1f343bb831f1d8e276c08d8e96943328541968ac888131ab446e897b128e26441a58b191fee1f3411682df0eee1022457c34f0f410dfe1a587b8856f0fb404083ef002608fc03f86ad079a0adc1bf87df06921f343bb8ec702363a646f1483792421e8454747df8d5a23e44fc8715869e092a1bfca1514fe244c1a487a0856f23744a3834b0b7d066e050819b057620c41f680ed002e3e920cdc0a11432066c07680170e2a3e9451282b706fd1c56076801700ca3e9413782b703661c541a484048e2b41ec2e2832d1135066e35683cd07da10940cd8a25151e0d2458c87d3045a1e3c41b90168337188c0cd822f865a28720cdc4dd0482066c1a48a1513f211e43ef419b89ba1ab458c87d31f6a1f043c7827d1016181c3d38715045e066c80b88ae9433075405083cd102625ec4a38991130a11e426e87df12c2419c7d282b7136b0cc443f47df874612643b887810eba1e5c80b84011d9206cc026822d04dd0af623183ec83ab29ac4ab812901421f7c07681d5136a0d441e68ae7057a2862573c40715c336a45384a199dde28624dac1290fce177e28f84630bbe1ae42b4808100fe2d4433383771bc60d04093800f047d21b619188e08fcf0d4406686ad15c21ab44898f6d122d07563f381290fbe03b44ab80a106a2033435681291ba20f347da87d30c02378443683f100260044006839901ca075450c85b70c8a101c4da81bb16160bd460382d105a616344d88f4114cd286683d898983762412436c3cd1f6a180422f886d0c8a24842db88f7837641ea42fc09d00cd1f9e4ab80cd06a21f7c09480ed0d5a2622105c2df068e082c09347df92ae0d4406686ad025202841f683ef010201fc0098011024e1f7c11f87d31bc20d1c16882f50376217a3efc0a107de00441f68447087601fc040895706a204a41e68ed30fae068a2efc3f1001a147c62c8fb700cd102683783468347049c20483448143068c55380a10bf617e43f381a30fbe215a1ffc71b0eba1e5c12d83ff0bbe0a6422886010c951f7e47b83510d5a02840d183cd143206ec3ef85f914e928662fd89088fbf01443d98fb520f61c6c3ae86010b6e1f7a47bc1a312911e86356824a86af08b476441a3814217e42fd83cd0fce0d5c43285f90bf6068c48e8a8d06a2033447b41a39cfe068a1abc3cd0d5a1e8450c834f049602842fd85f90fce0d5c2fc884a86af1e8450c80a10bf217ec066834f0d5a0d5c570c7b90fa61dcc6f08848959b2c9c3c94a81837221ca50cc0a10bf62412403c2df131a0d6434786bb062d1e8605085fb0bf21f9c50c880684a70e8c3ce87a10f1e1d7c80b8253080128661e68a8110261ab450c4a818bf2258250cc3530495280e356834b049521563498fc7131a14248208f5f103e0052403c0a10bf623723f3c6b7035a40ea2dfc6ad04962582099c32311bd04be16986870d7d028609785191b5204bc09980a112de16fc28c823310aa20ac191832f103627dc3f345bf8266201c4b740a1879a02840978519026616fa4fbc35913e70b041bd45bf92de2a9c4848351037641ec7da860120b616dc2e288b71dfa16fa431c693063519762848674826704cc32e812f0a3202844f989f7046636a443149f78a3208cc28c83d913ee280c1a781bb1b520f3441a86b90cca3ed483d850d0c0216dc0918ddd0c8d280e6d487fc93ef36a440849f3826604bc28c906902661974097851901420f344f989291b5208b457a899093e7204c3ff81bb069241ec2db831f108a3f3440b41338cba04bc099851904662192433c323104904ce4f988670cba04bc28c80a1046614644fb834f0fe21ae43308719026527de1e689f7160a3ed430087f3037641ec2db85c51dfa1f924fbc3cd163208b44c6882693e70cb4433c65d025e146411988028e3326341ac87f4830715cc7a48583073e16dc21186450c9a013430082990bbe1c6412d405d80ba060a32ec12f07b2255c32e851920d214641968a210d72199428681231bba0e041bd818f20ed1fde16086488cbb1ab4050812f12ae03341a885190fee219c3e98de10ede26d40dd907b05ea16dc32e82d30936135435589ae936b36a448148678d5a03341a883cd16321f4c1168de10ede263443388ed037641ec17a85b70cba126c26a86ab13d9219e35683510d661c043e9876f1bc23ed430080cd0a3227cc0dd907b05ea16dc32e86450936118c26a86ab14ba219c4da805693e7240c4ac832b10e11fde35680a112ae03341a887f70fa637843b78323109223824e8cddd07011fde1e680a112ae1ab4066835116321f4c1168de10ede26343fb49898fa637843b787f790921fda4acc68f11c52546231864490b70b0c15780828feb1aec81447a588021e942c343fd8ae61e043ae87971f5a0ff478185de849b1804322412f825e24a41268857049a2a9c12680a10fe92016018806e8feb0f343fa896e8fbf)))) (q (q (ReplayFast.packedGroup 6 0x387481486950d262ada46dc31f1391235e1ac902891ab0d647b8486b8902138425148678fe20c8c196899c90ab16c42d6883788960f12416c07d02de378a38ac22d0e2920a619189d290230b7c40843ed89de0fb23fac359131a1a543fa480d8d5e2b1217ac7d30f66378438d82f504b201347c047f98b9a36d23efc0c902e205123ebc5b70d51066e357819a8f4b0b7c34788108e331a4c38c477586b20df23a1c10b06f91c063358e0e8dff1dd43bd466182363f1a0dec1bd1421177e35d8314880304f409343ef869e24021f6c0d90955068e27683b2819717e46d44017802e145c241850d023640140658679079a1bfc35c85fb034620344ad88d71cfe0d4c2ef41a38cf2145c35c85fb200a068c1a8834f0ff1068e80288650a2e120c286811b0cf2145c35c85fb09060f34546891d00a206ec0d180c909520e7c20087a50eba19543d941a382721bec3808de10d66196417a40cb8196005c0d1866107da0fbc03d843b088e004c00687430d6e149432280690b9e074c21d84470c8a16dc1e6895711ee24140ea826f15e61f5a3a1c1a3002e032c33083ef07324132377c34f11e914c61a781bb0ddd068e00b80cb03460ffe27783b28347005c28b87428197032c4c8801707fe068c2fd86791d55068e29886ff07da111c21d83ff03aa0fbc008807f0102032c1e681a3045a2bea1ffc5310dfe005c1ff83ef07320e343ef43ff8dfe032c1e68a8f12420ffc43548118fea0d02400c6930af619d23fec3671bc51fc64168a1a8fdb00bc04f80668197032c4ab475f8cde19ac3af420b85be082c05c83468fcf23541a5893e8eb30d1c6e9834287370c9c6c0424d9fee251a065c531002e1d6433083ef071a0e643ef866107da10ec22381d507de004c040823f0736004403f8dd1024e3f1c1a3866d019610ec22381d50cc20f3412688668eb314c437f83ef071a0e643ac80171e261f7e29280d909511f6e6cc86a08f4f0b7c7a7475f83de16d23acc531079a04a41a885730dfe0fb41f7808100fe00440d1822d16051d0e2fc8e0c8e2b0d541a246ff802e198633c85f90a461ae22dfc671068114c635680170cf20f342418517200a143408d86b90bf617e433085311022257c46d90150bbd14c633080170906145c29886790d7217ec80286ad079a1bfc3fe834f037615cc3e98b190b7e08b4169898d10451bfe33080170dfe19e428b86b90bf6248237fc0170cc2145c33c86b90bf20f341ff8a8e8ddf1f4c2dfcde10f1e0bd42df85868cc3255c00b8661200a211a330c531002e145c33c86b90bf217ec41483cd0dfe21541e686ef0cc11bfe33c86b90bf217ec12646f7819204e2126c351163208b44c6824d0ddf21b41ffc3510d5a1ecc2b988f700a206ec2db83fe849b2a2412689068767145c24183b28cc30c8c4db460789da3c7a298ca710a62005c4ab832d200a013c28b84830d5a1f4c3c7860709460e7c7a481bb11d9181e35687d30f1e1f0433c84d5101623e40dd88f71e9216dc2e2839f111a279c25483231326043406e869303da1f6c11343b389463c3c1c683b28bbf1ee402886ff0ebe100409c85bf873e032425445318bf6005c297c5171c190fc66d18968802f005c52142bd8582089215bc8f71211094e33b82df0d1e19d2126c5bb11ed07562fd8ed2837b0c7c4e5413f9f121e4a050c1bd0fda0d2c400404f86920d441a787f0802f028400b85fb0bf20fb41f78081002608fc21d86b7009e15a403f81930022061c0d1404f94d6028400b804f0bf217ec4ab86ad07de0e6c1f684471ba22c1c03f8081079a093423c813f100e24141a787a1136e2ccc544413f8fbe0d24303404f8142005c2fc85fb027e028400b85fb0bf2188c02740cb8b5616d42e581f2809f0f340ea83ed01020fbc009823f009e0adc4c6824d04a6032c490834f106d094e35689170e2a2a0a065c0cb069e21b2126c6ad12261c5453f41d5932225844c288dd12f60e8c26e85bf08f2126412987711d921e041249016809f013c1a887e7106d013e027899083170e8c5174017802e29aa09fcac51316247456e8acf151a1abc23c834f09ba04761d18f6a81db032417a4017802e075405080ed0cee04746d0813f080e36a209fc3cd10261ffc297834f0b6e09347da411d87da10ec22386450b6e255c47b890481db005c33b80a10d72047429380ec823b0f341f6808100fe10ec2238ed312ae14c43778606802f028408e82bd03aa005c09f818a857b10ec15e413f87e2147c2b4813f088e19142db85df030e23dc3fe45df8b6e0cb40c385df11ee1fc21f8c3cd07da111c32285b70a5e3eac0c687df07e20d2441b452f91ee1ffa1f8c66106921f7a0c5c11d03aa14bc28f84630dee15a209fc3f11b66003404e8fc1027e019c3338347068605fc0c546f7830e204a297c017023a075405083cd07da10ec297881111b6257c7d58a03031a2512297c52f030e3eaa297c6ad0eb21fb200bc11d12ae02842978463002e03b47ee8065071a3b74137452f879a0fb421d84471da61bdc512852f151d1bde33086ef869227ba330c32d0dde27e2303c6ad16321ee4116877f1d8e046c74c83448a63285453f852f86921bba204c11b045a0d1a0cdc4791ed504760ea80a10336047420444f98646239a1fec3a31e1509fe1ac81ed04fd04761e68957143229c423c8dd1079a) (q (ReplayFast.packedGroup 6 0x48428d8ae716a21ae423a866f0ce60d1c1a1835d04ae17fc0d680171d0a0a6e0c2807b1f4d095e1ae86bb045a04845a8851b100e06240658f4707b240f46dd844920e20a6c12b835587de262a14dc98f069e247a12bc5730d62095c1a7891911d61a1c30182d30b8e14fa12bc8dd130e16e430181030f5614fa076ca6b120a1cac07682571bee0e4c14d83550ef228d41e787a10c62290a1aac39301da095c6fb872b053628844a389210c6239ac502429b86aa1cf440687790f9a1ddc14d891d1f0a243214dc80d0f9a1ddc359871d0fae262c56d8abb0376387418f811b13ae0b7c4ac8347118a08b414d82548faf0f3c6c28a4e8ef30d244a2473d86aa233440687b30f021f343bb867712c229e454689070376387418f8f49023626dc1cf82df0d1e0fb470646318d1a1494270886b0d520e7c2db8ef684970f3c1254375819206cc17e431d84321a9217ac0351cf9095e0768393101a37dc318872b04ae203417a8907123a23741e78921063a0e7c1d1837512110bd6535880d06961ecc3c0868d0e7a06ec7a4839f146a405c1ba84e905e91cf64068961079e0c743d0839f06ea25ba12bc73d120e2474486825711b91cf614f834b0d661f3438e87770e7a1de44c58abb037638746cb831f023608b474b89d68ef30d2c3e68777079e361418e87a1073e0fb454a473d92c229e40dd8e1d0f3e0c7c08d822d1d2e26da395c39314a918c61aa880d13f223e450a8a21128e0f3c490831d115e0e7c50283758a4a21aa1aac9f9141e2854510894704af11ec29689211b3d091622987ce81db149c06580ed14dd040e2b9862f048a093c580853e81db040c1c98257120a370c2748df70d1a149c406834b053e295435987cd0f661c7439587770f020bd44ab81bb0f3e096c18f9045045a0134076811b16063b1c295814915aa275c16f80f71c121aa42d084ca82930f3414f834b0d661c7412d804d0f3e1ecc3c08f490bba0e7c76e863081db0d1c0a482d101d90bd64b78aa70fae0ada12bc1030d1a23e45108df709d2251c3eb88f6820737dc081811b0726203412b82f5121a244c46e8e1d1242367217ac34b101a1f343bb8a551c3a293a12bc2571242251a12ccac71c3a2af212bca15141e367470e41039bee149c0658393101a095c490810306aa1e941a1834506ea0b44116825903760bd212cc80d11d62434489847b0d123fd42b9891c8207149c06586770e7a0b7c34787a5068e375c7068363045a1aec06c83ed09de37cc166831b029205141cf86a9020601342db822304b221cc19588f88e7b24844068375063e2764475829f03761ecc594871b02e21c5612d804d028d0dd640689a3142a283c51082d30d1211ec2b98d9a84af20344a2898b131e251c46e8975053e0dfc36287730e7a17840a48145009a05c412b871506e9178606480d91e6a25ba29fc5730bc10e4e33b81210a361de4770868d1e96122429f853d0a2227241c983eb05be00343fe8afb00f201ac27481471df303f42674ee18a360484573866b0ce61d641a3800b0d762bec0d6882d0a8e2c3403d806b063603f40a347798a36048433b87790d1a122476283db1392018603082e493933d743ac47798a360484770866b0ce60d1c35d8779105a2c3478d831b020a04040a2477982423b8433984830a3637dc02e8343068e08b423a850f07b23ea40a28147009a29ac28d81210a1e03241e68ec90f3a1dbc3bc8f351632126c4e488538692214a3bccec90f461c744b78779205624220d6c51b024206b42874ae78a3604847738511105a2b9a77bc6ad1b8a3eb212cc34f03763f6412c8eef8e3a1e52030c0d500c2052212bc34b053e095a206c51b02422c340be882d08193b860908ec51dce0f644168546881b143c20681469dbb114420d4ed383ba33da599c12116651bfe2968e1d096b1bfc25a4eab893a41547d64e998a4a04847bb4e8d929606ec47e4e6b93d224d473589dc909b21343e94e6b879e22bc47648c38366372a1abc3cf07463fc4461877102361e5c1ab83469cb70e441d74a1987462862466c349119938363ac8347001e004c2498f5e9c070e8c7f890550b11281e35683a3202e1e4c3c087730f66126423b8a068a8b133426784490a890a5614a8fc29bc73c5473481469ba701ec2a3437f8d5a0dfa6d9c07f08d92c8e3b98b229b470b647984631853e0d2c3184c59891619d2603c7d318071dbc591cb2309352d4616c8b339bae372a593c9ef06962412503ca070696242a591c0c905f52c6e22989ea962b114c51f47df89361f7c6fe4b11961a01dc0b08fa6961b0d1c795834296170a7c3174b098c062b2a583c6ad15b92c1622283ea960711e427d4afb828a052404e806a90ef194c7b5480d8d5a203243ac875064e21da43ac8750662248a4ddc6830cfe26ea57ad0470d412bb64a68e8d12912206196832f0646220200bc017105a2ba600b8ae7888a151a50cc4771ed5015e50c80571dea290250dcd6f198215446bb423985ca0d020d8c1b10472020a50cca3914ba284626c8a4694071494380c0d909de1c0425248cd919a0d2c49b49c991a20d2c49d492b8d061a0449549b585b2257e07182fa92b725ec2968974928b251c1a588dc85cf26d44a342e585ca0b9c00a46ef86921bba49fc4ef0d550fb629283ec92430d241a788f891cf3f1c4c6811b0d76) (ReplayFast.packedGroup 6 0x1f9c16f872b0ae61ab4168897b0a4a24ac37f89748fcf02cc3cc872b05be0b641688007100e237449585730d5a0dd4495897512de21fc23b87b5030a1efc7718a4d0d411e6639580b305be0b64126470b8a4a14c62b986ad0a611bfe23d87990ef6387408d80d91ca514b63488675045f15e480140b38a5a02cc39586ff045e0c8c46a89ce8dff08bc395852d0166245c19188f70fce274a117c72b0a5a02cc1174661900200522efc121068514b60598f3113090ade00981d0816714b439580b309b61fc415b873f1b8623f2059c0b30a5b1fc437f872b056e370c52d891d0d5e0d3c19187b90efe2aec70e866113ad096639d870a81670adc6e182b70a4a1fc437f872b1e6203644268185028a046c12c890d0a5a11ec34087ab01660d644c680e70bbd09660c286af09ea0d3c47b87b90b8a17043bf82591c3a3b8c45e484d865a27ba3fac32d11e50dd60db83748fe33cc44ab46ff8fea1bfa39fc69f11ed1c6619189aa8dff0adc37f872b0fe23cc4395873f056e1bfc4bd8913158a2ac40dd868104ae0c8c2dd89cd0e322b0a403c4db12e6258a39fc73f0feb370c15b47f189b6291239fc2b70dfe1cfc7bc872a8e7f3cc415b897b0dff120c573435594260d2c48842bd8382072400a42b78e561cfc15b84dd1e620af440687df06b21bfc56283550d8a1f343df87771016239a37fc7df1f8e046c4c686bb06b213743f8891308f21fd418a88d7121a039c33e86fe8fe31f7c7e3811b131a1aec1ac84dd0fce23dc4bd84790fea0c5446b895b12ea039c33e80b28fcf263435d85bb0b82171445688d70d2606147718ad68fbf255c3ebc32313610af6798872b0e7e04847e383471bae0af44eb832313150af60908fc70e560af43d588f712ad1eae43688dc857b04847e3872b0b6e17042e287ab057a263c19189d8857b1aec15e47ab90fe1d7e191888a856f1cfc3958aa71e6225bc15b83230b76270438c8aa28e7f1cac39f875f0f4727bc3bcc32d12ad09361268323065a268a3afc75f1c0a1de23ceca21064e275a3bcc4dd101a2c9c3e989b1064e300c23c8a148ebf281439e83271c0a270239fc72b0242375c3af8a211b961cfa3afc72b0ebe13740908347045a146c3568b330ed21f4c58c876f079a144481e84750a561f7a3b4c92112891d7e0908dd7140a372c39ec32d12dd1cae0038a708e2b2644512831f13b51c060858ef88ddf1a54704468787462b3480b45e18f363cda29fc7f1130512d6204832d125910264cd893c84872c8c3c9410382061b143e6907b0f5a1da431782430a7d040e08187ad0f1a075c7bd82490a7d0fbe467832d11e10e9682e853e86eb171412b418388320f340c142d583760d3c572899f0d5a213214dcfe10d410956116825484af1a846cc8f7a84971e343b68f7b06ea126a0d8c5f91b4106260dd825682fb0e8c51840ed874628aa059c4b509f5005e09f9016800f001c00b8ace80c31ab412540179bd6001c00b8061100e37dc35685731582245c4c280ed069e1f4a030c017000e37dc0c4806101660b7c3568ac1156a2a0c23d87cd079e1ddc0d840b3800e37dc0be8a1c80c3001c6fb80170a4e018416f80cb0312287456086ad0f9a1ddc48b8ab5016611ec0d8c4fd08122c620c4c6ef0fcd05f64e9831f1309018650e89170ae61ab41a580610fa603b64e98ab50bc22612059c6ad130a2b440dd814880c3236c4bb40179bd6005a02ec51b02420f6c03040178a3604842b986ad000e19dc02e880716a21ae400b8ae70bfe11d4337867303120d0c1a3835d06b608b435d808307b240f4226844920e205f429f89d3156a26141f6879c80bb02cc28d8121000e2b9c770866f0ce6032c1a183470eb2375c11686bb051e017407687fd03620f6481e844d08921d7c0be853f122e2b44565879d03761e3c822417d96122b42076c12115ce19cc1a3822d0a3602cc00386ef02fa20b40a3850f009a0f3476487a30e3a40ac48b40b3800e37dc4c240079bd6001a00bc12115ce19cc1a1835d0cee146c35c8ae907de40f414d8546800f001c00b80ed05aa280c403880d06d204a43e68777074a2b1455d8aa71c3a14b405943a58f661c6c3e687770fa60da40948573074a0bac0c28381053218c423c8b031b3e046c059890d14f206ec293871481671f4c3b786c50f06135c79a8dfd0aaa02cc0a680971c4918c654a89c10bc311ec1f6c2d30d121e621d2c5730fa60bac1d0c52d149d0bae55889cd15360b4c3448e4a85ab001c00b80ed15ce11d433584830242146c53586ad0fa61dbc0c286a70d4a051426a85b70192126c15b4007802e03b44038df71cfe25d44c58933000e25ec4ad847b0f9a1f4c6cf87770ede258470e8527030a178408d8144800f25d4344898b0ae639fc27a812115ce11d43398483068e1d644b7822d0332135c7b58b190f9a366c1d183a1074a1da416a853f000e10cc3a983d0802f37ac0768807002e37dc17586b106aa15cc1f6834f121a241c475847b079e0b4c3448de51b090fb62b9897511ba25841e78d850ef61df43c787970bc609247a49017073e0fb44b742eb9bee0d5429380171bee03b43808573100e255c358834f05e20bac486890911d63cd423d86891f0d095e54088dc802f005c6fb82568b8f135c43d43ef8a4e032a1c9c979069e243a12bc913069e25ea00bc0ed0cee))) (q (q (ReplayFast.packedGroup 6 0x17fc0d680170cf205fc1aa8f7f10d604f4208856c86ab001c00b85211b5206b42ff867902fe0174090811f0a9211742b6813d1e36404a16ac4ed000d0a6e29090051e521442147c3cd0bc5097e03c807706cd05fe0038521161a20b40bf828e80bb148402e813d0acd08ce3398eda835f19b435341ad800e13b400b418387160f2209dc9b5002d04ce2e285c11151017625584110ac9005e02e82df05b21f7c00b405d80ba005c79888d50fbd0186191895680bb005c0c182d905be1a6c09d85730d5a060c16f82d90cce0b4400b805d036206b4099832d0d5a15cc0998ab30746018446988c908f21a0c32f40618696018425a4133835e0b5409941af927a248c49b84790d063e2a0d6c0070a42199c35c81b104bd01760c182d9002e1de409d818305be0b6433382d1002e001c29081ad00ba06ba0d6c631081211e40d688f70b8226820d6c5730d5a250c49185c10d060a6a09dc01703060b6416f813a8307005c0c181ad138e288411983271c0a23a2119ca2106962ccc406839307d506b6500846514020c9c1aa4183802e060c7988778830723b427d82331e6206b450a835713f211e4003852108c61ab43b48183128d08ce7988a050e7a005a0d6c121046606b234dc69b064e0cb4498469b933e2502318c133119513ee00b8f3109f6005c7988779144223e42e088f7128d13ee27d8a2289fb1a4c2d644fb865a263a232c32d12d110363568aa687db0af417c43eb864e38144e5439388f2301a1aace0513790a3e1478146849f0e8c5194017802e093c538428f8a421ae420a8faa80bb19cc003852102420174288425f85be19cc00381211dce14e43fe8079030e3e9a127c0070cda3c420d7c5ff0d71005e00b81af14e109262178eb8835f139400340cb830e001a00bc0cb002e09240d78add15920d5c54741af800e032c00b81af031a1484090824e8493032c00b81af160e2a4c5528a730ae6097c08d8121153209241e78d8d0ef61df43cb8ec9045a26344df83ed1e6225b212fc007031a1484127c759068e051c005825f070106be5838aab035e093c1248b07151e0d5c232891a849f0d5412741af824206b60d78b0d000e1484090875900162bec1a18347051e1aec00981ad030e14dc6f1856d07d60404288866b063506be003852100fe14e4772903c802f001c2908da90bfe005c0c681af023e04842908f3309e21524230856c835f001c0c685211b520d0c7d3835d00f6274200bc007035e046c09080171bee0e4c553847903163fc43b5877709f614ac7994393901a29ec5568a970726286200bc1af024237dc00b8a4306ae28d200bc0171522242c53b89710376281a00bca7f12262a6c4bd83a308ee06ec00b41af800e14846d483430eb20d1c58881af1b16094a065c0cb14e10dfe08f882c830706ec2fc8f6b0f660e7c3c08182846717e40038521024208cc1a183471bb614dc29c8f46837b1d443b14149824210341a1836306ca18c2065c007037a13d4065818d0292047c175c5211e6613c4121c54908ba15b20a4c007031a14846d48147082a040e278856c819729ac0038521019606f453786af02921a2c482810314cd052612184f50cee001c2908e0d0236241423c86af13de0dfc3b9877f093613f40648149036606ec17e89568487001c29080cb15521abc121868b1212040c551424389ea001c33b85211c1a046c3578909140a2a541bf847b0efe13f40a481b303760be44b741bd800e148406581bd05d620345628a9b14a6244c08182428a6301ec2a4424395622b0c23b9027117e06dc2e188f71ef6090c4bd42eb82420d0c1ad835d0c6106f60de87a506c60d943188a54837b001c2908da9081a0bac0de8f3112f10bae2b980070a4236a42068a15101a14c434d834905d61f4a34dca150d3611dc558469b8d3637dc469469b86fe1dcc24d80c905f625ea298c0070a4236a429887a506c60d9454d8631800e04846ed808307b214dc81e4531881a2a6a27cc79b208911965528a1f15160d2c08e424f955e286453e424988f211ec54941038b72180c08140d588ca117404140b3834237e2016c6bb1da9001e00380b305b20b7c06a8249005a25fa124c2490c62093c29280d501660b7c16886730a6213e2318c00701aa02cc16c89830ce6093c292891505a214c2127c72b01aa02cc16f82d1049213e42b986ad03760d3c19188f70f721ecc3e687d313721a6c3b987810d7e378424b88488493035405982d91309035605980d50492093c06a800715b9093e16f8b0e849302cc06a82d9131503563188dc30492035439580b305be0b6416887ab0ae61ab41a7832311ee1a6c38c8d9b08f22702124c6311b861cac05982d90dfe03543cc872b01660b7c16c82d1030a15cc356897b126625bc23c868306521ed443f87bf1dc6293457a40d58c62370c05987990e560354090851b0d5a0b7c0c28145019221b416881bb069e1c9a06ac0b305b22374059872b05b21bfc05982df05b224cc059872b0f320ca428d8121030a051406a80c9028e19cc28883cd05b225bc43f805d1dc625840358f152086263c3d08687057e114c124824f1a0d1bfe26e896e8c631cac05982df05b20b4433986ff0c621c2c3d546318dfe02cc3398ae70e560b7c16c82d10f5615cc356834f0e3223dc3e9869b1b3611e431846ff81660b64339879915ce) (ReplayFast.packedGroup 6 0x271c32286090c9a3f442a087850a5e13545218a67149e28d423b83a30ae212643b887810b02161c2de81b3115a256416089b113de1a9418f866d05f2255a4e5c34b069a1fca4e3c5f30c8a182c4e58169138e17cc2ad49cb939a272a2adc55b1b51273635286ab0cd613bc47983ac939713c42748540938f3f442a349c18aba1aaa2acc4530ab126fe23b84d9093526f62fe8da0937319b433885aa936b07b411446a98d1e1aa24d5cb710bba2e0a096c12d02f126860468748933f07b42d88671062d266e2448512932317ec6d449838fb63eb24bfc2371f5e09bc04f806892f7372c7838035128525e635b864492ef0e8c7d6497584b63bbc2c34973832613ca4b8cd99208925b6082831892d308dc4c649639cde010a4afc5711ee9256e0668956928f17045374945855e07a41144943846e08f40e84941856a09c249ec5b512660c2433a41a98526385c0f981a905f124ce1498fc2926302ec00a492f9e162baa496c00b1c4112d625a80148ef705a43bd492b8a32142a493c27d04f609cc66d49238d2a03dc26749218a2a1484093409b8d6e09b2013c0270135247e0188f148cbb19741a340c58bee08dc1a283410ce203147f785ee872715dc1c945258a4a12a2373c6090dcd247610b819f061e0a4c0f9491b887a0f2a48cc1ed044924562e786aa9227159405585668b1f163c6788d510b2635aa2c7c58f19ce1634679458f8b22163c6a940c3818603ea488c30f06f1243e216843717dd02960528380921b053c72a80e8851b069c14681f29217073c73e88fb85ae00d417d48f9887210b42aa45978b76165a47bc5fb04d523ce1ef8ec491d714dc835850a91d3052459b8ed491cf239c4ca832d124d239e1938323126d236e07b81168fa3182c3e848d7884e115a46ac60f0b59234e22e8015019e0bea3cdc579078216c235dc2d70f361aea468c5c1119f3da4328864f1c891336339866d09991e6633d8798919b17d46d448cb81be0bfa464c35f06f523162bb85ac917f20c430585e8915f06041b0837891530acc7d7488b87ce142a04cc0991ce522062178e668f531ea47f447bb860e1eea43ac6710cd20c6a35fc2d10d7d21ce7b786a090d717ec15d864690cf01a413848558bee3b5a426ce0103a51dfe5798af08e4f14ac39343938be61dfa0d8c0650361028628d8392809f013c05044218bea108220ec0891d7d106e28b8f2681d71a3c7884003883a1adc20d4001800637340758005000239c2154c2b90552020a424c1c505f1210e0538b48905b03ec16e82fa900f06cc2c444ed89da404a400c1c51b95187603e807f0c391cfe39f82ca81f303e426783c7099912d617084b481e303c418d47fd8d2607b442a409b813601aa16ac2d51a2e0dcc65247f590ce24ba3f8c02102a21af23f3c10d04511ed621d846c8f571a4c2d847a589160e723d0c2df0ddd178e34a8c58835b40440d64405880a0cc42f14405880a24d23cdc19f0ddd1e6616b8f408f2f277c26c89e08eff18242f5477d8d22379a3bdc16f06851dde741850f0ed710fc2a340cb8b5e032c6df473f850a0a2c2f5473d80ee36ca163c07d058d1cae15d82708e4f10c46a74719877a0e72385c45f0c911bfe33982fa8a6301dc29846bb81ee1bbc77f829303e9188614b8620878f11241e3469b89aa132c02b465f86620c9c4454631934e26b426e89ae88cb193423286468bc70cb443c44fb871611720b6c16d022112d634a8de688bb0b6c16e801485c30b8422e4465888211b222ec2e30029105621f846c88132d9c2598ba087e3210c4a443ef94e20fae8278a4286ff03dc18a436b81ae0bfa1abc9ed05d7277c26e89e485ab0dac1b68c9a85370a6c1b58373194d0a6e68c836d19390a3e34b867484673364109820f040a2dca05dc0bb017a19d20d8c5271d6506b633f8ab8831b17dc35c417f910221d20a4c35b1d29036600b80d9000e148426a818d0ace0dfc2b6837d06b6035206cc0d9029205fc3d182df12bd052606c81491c0a1e8a0a4c01701b2052434a8b1d14e1052600b80d91c0a06b40a48add07e21364505898a835b005c06c8e0502fe06b41f784d90fea23420d6c1ad09b21cfc4ba41ad8e7a28120bfca710293005c26a8dff01b3368c3d180d8827723ec26c88fc81c32b4c51e40d99b461c5400384e5002e13540d780070a4236a433b817f0292047c0c382ea81971a442d6405d9da23b5200bc0070a42005c33c80cb0d7201742ff81ad000e0634290856d1d3a0e0202ec2d5000e148433c86b9031a15b42b38411082a0dfc25181470906120402e40cb802e001c29080cb0ce606b476d40cb835a005c33c800701b206c414d80cb06ae19e400381b10a423dfc240869501c2396c25140d9851e08cc00b81ad0276001c29080d91de612ac1cf83eb0f7e1e347d68fd912390fae350832d1649036606c8016851f08cc09d832d051d04ee0d682330276005c4c58007149a14842b980d91de612ac58b839f1f650a3e2e089ea848708b41474233802e001c29081ad0466090a1c9c1210a21090e00b8dc3002e19e4003824303620a6c0d68357830e001c29085670ada0dfc230854886ab001c29086b88537001c24181210eb2004c14d424386aa29c202ec52104860172065c017035a370c0038521019637c479d80d902250d560d681af035a37fc00385211b52)) (q (ReplayFast.packedGroup 6 0x1d9475788d717e9133e34a84cf0b6619cc25a49999aaa18a46914749870a1d2225ac5e3096922ee5f58c9b1d823042449cca7193d20d641a88bb141a0ca444948bb864e0c9445d48878d02095a41ac887138a0cc44cc482389622a923a4c4370e911d9e349831985ae0c621b6c1291fdd09666308c67184e3134621809706da054422d825902f50ede6228c230aa6311a096c79916650236096808d012e2eda096c6d908aa1d943b381e30e120edc0968c55177a3af462f47e98cea1246248848f00291f863f087e9102a0ca441a47e9864a0cc441147e18fc21fa419387e295f700ac0e9479987321e6236ecbbb15f62efc1fd8c688db31b6436e81e30e760edc22a8c630aa6309a652cec1181d03a665280e8825b348c64c8c7b17ce154c09648b989b2137445c4cc58d26067c2d581d30af22cca65dc429085a109c6a94ca78412349a627cc4f09620dbc6904c4f989e12c4699445b885a18a422d46f1886e1bc24e6c9cd194b12c43784c9d8d5e257a62cc68f1c1d215653e844710a9315e0c880ae985b11a4324440988122eca3e1c2370f852a965528ec31d5d301e1bd8381031e0a5a2bfc57d0afe05325cecd4b1a16177469f493182a6056461641b9837232ec2a68a1a83e7012c03c81f290ff00a449841b98a9e286a0c4c18910fe06dc0dc88dc97370c3c5934a078afa0f9c2f84627885a281a163cd710c4e34aa0afc16b02be0df416340bd8cea0bec05e89d889430b5c70086750942395a069c039033e074c14682d71c0227640698e568dc709cc3714ad1815a11c24b1ce93003e258a3e5cad10f9622022d6c66d0ce216b220fc41f1cba1062591c4530c65268e4d1832911352c7e0df81c700292b660438e3a9433120479748eb91d61c52060c0c1142520a6414894c829b034406e8014825b053409649bd964626f221ac4351431082604b8208938f025c4e345978cfe165a475c51511d502662168098917f17cc45f4ad1885e3f6a00cc0ad00312a962148e9291ef17f47e942618d222a92059c261016512fe01584be851702b414547b1857623da3cdc6910f3506b634c81ac8e5717ec395415d8a2e3b7a0a1c14315a104f609e815c8dcf17cc37340ab81562b6227fc68b163d076e0a781da83130ba40c442818bd217bc2259030825b022409641bd88620fd42a89001037a1ec20b4c51f0ad905060b480b9028213fa0f2c28103c92dbe3359020922715c42dd84d9122524be1d184dd125d2a2e06f8a8a96db41547c749bd937a001a489c9131f9d2d462b78580966f14742758dff01863a3c2524ad988820a5a512c6e10ad1244e82a85808e8b0d4c3e94715922611bc2b246eb964e361c1a046cb875a0ec40198db883bf093438a403d95b22b7c3018adc803311045124005810e006401e86cb0dd61d140ac84351cbe12cc70d800501de077c1dd41e5886e164c0f24b3391f6234a12dc35300a2364c12d42918bde17a4148861e9653088c593c29303f52c960b38366835f06bc17c4b238bea368258ec35905be3bc258cce011d4a036c73e4b1794e22c4652f84db149d081e745871083ff081c0ff4b0f893a2c261d18a3496071704538417d82fa28fa000c429000123d61a9834d11e92c065ce83f717352bee5dd8c5695eb3aa41e24af3806e395a578d00d113d2ba62e68fcc813b0274036414787be2b343c28feb0ce200cc72b4145828e00bc0a24ae78fa619542c04ae587463aaa56dc0bd20d9086e10d831486ff063c70541e983d20d7c1bf4ad59c3e18841a0466185ae1e64330452f8bf614ba569c0b9024d057605c815d024d2b4604e8069805e01a23fac5c511591e860f687a08a7f1fd429f4207840a081a0ffc207040607fc5b74acd8bea3f7a563c4dd1c0d2b16209863c9587003c00481d0958317dc11b826e8c5b114c3164ab58bf23642559c5fb05761932306c60d1d212abe1d58ff291f723ec75242fd85ae036c17e4aad8ca6193c6fd4a9781ee139c54a81ed03de3a9454b848b0782133a54bca99152d2a962bc83c10b552a6601a802b02292a5e00a80cf10992a5616b86ee952717f41384a9185ae3a94700837b062e00d47b14a8f8cd619cc18c4a8b89c63bca44cc35311312a063008f4494ff136443d4807873e201a53ec5f7046e17ba53dc421075229de00a857f047a29ce1ef8e9e8803057478380b908010a5e14b8f54859b13dc73a428b851618ec1664a5b812e3a8a211c0030bfa374428c84228abf157c8058a6c94a7185c30f84470bdd285626d84dd13f513fe27f8126850b0a1450a41f5921638520d5c1ab03e90826214814f09620822257c4af148d1f6621487d88b3b0e2c2ce442b82a610aa522c1a104ba08fa512c63b08e1288e03f807708e1287e6e780ee943312cc1dc4a1584ba0b2a509c16b01f5282e1778d9a8e471ccc391421b84360de2503c6291c8110ae2158daa93b7054413b878893b30e447a149d789663d6a4e9c19f042e07d225fc2171cf912e625f84b90ce907e64e981f88b2f15c42cb49d38c3208aa4e7c67b033e074a4e6c14f096203ba4e3c4290aa6116a4e0c0871cb1235e1fa88d6918b0e341d843b58c122312104ce311c7e00141da4207840e33141098b6c840f081c1048b808ab70d1c0b38340887f1a942ad89c10d1a19ac21f8dbd0a8e1cf40b488f28ab71aac2f9855b0be6) (ReplayFast.packedGroup 6 0x33142cd81cd00420c0404280a3139e053c2a9827701d230444498d3d183a008c05d8373138a3f9405a87050e06321436b878914b6015465d836d1ac103a610b802b0096021401080d30aa6053c21687890daa1c0c7f2802b042e067c0f9821d009601e44e98693198a166c0e684bf04823abc1b98d1a81a7008410b802b0096029c042821d0146034c0988177054e04346918cb31abe053c1b98999085a03a471742a78056085c0cf884d03e509de0a780b10f521b942168bf482ef04c406982170056012c0cf81f30602029c0518e1317de3554658810d183203a47604131842e00ac025807913a6067c0f98cc5139e028c10e8085014e0c04349859b004207340698131109a04346958d71196e21fc05d843706e6053c3c48e390dfa1c0c64384b302ee35b40948fef0a0a0e720e6c9cf033e12840e941318852034c010802b042e012c03c89d3033e07cc2c58085043a028c70981b3026209dc0e687d90e961d340f187090e4a1d94426810d17fa2f3457f83730c5202640a78177054e1b8c44c41cd8852073213bc19f042e00ac0f980a3043a012c042807913a6162c01080d3026210a4662859b0d260c0403d8077139e054416a810d04ee301405886e502ae05646508cad061224f425b87e90a6109de214814f0dfa1e2437284ad09661c0c058827718290b5621480e70602133c655814f0dfa1e2425987031a8a09de2a3854b06e63f920e6c0d301ce008410b802b009601e44e9819f03e633142cd86930602021405189cf03a6213416b8e050ece043450f8cab18fe053c71c41518fb21d1c36b8e7d04823aba098c02b109a04346988c9b1a3a053c3a440d38056085c0cf81f3043a313425e802b042e012c03c89d3033e07cc662802101a60edc62682170056012c03c89d30b36067c0f98693014e021403d80770146384c4e78c7518da30ac21b8629022621fc1b9813106120c341c880030dba27744e88a3082631d9c62881cd02a2090471740d3843a034c62181071a45034e06980e9848212fa069c021042e00ac02580a7010a028c70980d318c6319c6138bbd18c204343148bff083a0dcc71686da81a7085c10e80a31c26247407f810705aa306c5f88d35196604c43f84021842e00ac0cf81f3060208740518e13004212fc12080d301d20e3c48e81071a6a09dc69140e981d209e45f98d5f196a3b040868c1c81d3348c64c8be7021a3292069c21d0042085c015804b00f2274c0cf81f3097e029c03d80771c260eec0cf89cf09aa039c26786ed048201cc0388cc50b361a4c2c5830103a6034c16b8e05025a1fa433a8d890a9213dc0748d5889ef09e463d8d1f1a4a13dc52a43bb804200ac10b819f03e6087442680ff071f319c13c8c42861b067c015821703e6012c03c89d30d26028c4e7891d0612308c089427389aa0b7c3f48675096a03be24380570a6215aa010c4bf00e600ac10b804b00f2274c0cf81f3198a162c180821d0146384c120802104e60c3413b80ef071e0edc661438f842e384c051802b0096029c0cf81f3060209041c7807913a6166c34989cf109a043405d8d3906e60c2461189d900062efc1ac89dc871f35c465e8bf9021a3b0460f40ef80e601c418084b101de1bd43a783bb07062ccc0e9430d993e27345f64273804200ac10b804b00f2274c0cf81f300e2162c180827309621bc2139c279004200ac10b804b00f2274c0cf81f3198a09cc120859b0d260c04053807b00ee08740518e13139e0c34184893d0fd212d435e88bb10fe308c1c78003067a152416646bd842e00ac0cf83b703e50c3613c828317ca325468b8ec1021a3032010c21d061a0a0c13c80210d7a24740838d168d7b085c015819f03e6087425ecc47076f04344264021861a09e4141802b042e012c03c89d3033e07cc6628273048201cc2cd86930b16029c10e80a31c26273c26a8021187e31141db8309127a044c43f8c2307060e3c36e833d0119008613c828300e2085c015804b014e08740518e13123a03fc5f28d15192a30342a98021026212f2186c02b042e067c0f9821d061a30ec624430d8056085c0cf81f3048201cc03880a31c2609dc1868c3b042e00ac025807913a6067c0f98cc50b361a4c2c580a7010a028c70989cf18e22f0c6298309127a044c43f8c2307060e3c63586dd0db23af462e430d820e04346178bc31802008409883730d7909ce12082170056067c0f98301043a028c709882304e62f1448e830d068109ce139827d04f232445f08d091d820434604427397da09cc6888be3192604347608c0a97db34c45f68c9f021a3b046094bc5843a2f1461e4823842e00ac025807913a6067c0f9858b043a208c5e28c4d187b30f41398c48989b085c015819f03e630ee07f884c978b0874141827d04f230ec48e8d02904701cc03883010962390a376c6ed1a4e09f468246ed84e609e468640e9904602d471380e90dda34f45f986d71d5d208e6428c8110462f1250fcbbb12791bc637880ee886b05642598a1f0869308e33a839910fd30465e98bf5041235241fd8bfc97eb34f41fd8bf297a732bc1fd8bd2977f35241fa8d669777363c107c7e915a5025e2168155016a189c37280971931025604a83731fca083c38387310665283626c8aa8859b348c68e8d2d1a5234ac63e83f5059927161b9890c91af1f643a381e30dae))))) (q (q (q (ReplayFast.packedGroup 6 0x295428a86ad14d605741ef85f51dd2143c337848f02463a7c11d80d50d961e120aeca4304ce28d43578a550cae19545388b031f1e1e4c3b98b0f14fe03245278f4b1e0e256c42341478d5a29ac3578a5502ba051c241827306da0cf447942738d5e29540a38517090609cc52f83b714de1ab45358a3508a613bc1d98f0f09463a6428880c9006e0e7c423811b024a3a2c167833e828f05740b78273076e19dc3568a6b0d5e295414a851907be17d41b6833d0a223a143bb866b089a051a1b6c5f507be29cc2f685771afd05761db86ad14d61abc52a833b06da0ffc0ae436d84e61abc52a86ad14d60cec14a43679bd6293a19fca7d12090cee774866f071d0a565218a5f14de28d423583ad052909ce1db86770d5a29ac3578a550a2a0db4139848309d63c942518037067e0e34288833b067a0e44503868b1afd09ce3578a5506da14d429b816f076e19dc53786ad14d6290c1dd84d501d609dc51a8273075a0e8c1b3427381d61abc52a85150a96064c139884302910d9e0b787d506ce097c5a2828908de2cc43148b3c883b290c51a83ad07462cfa1ddca430d5e295433b86ad14d609dc51a83ad074613c459f436d8d5e295428a83b70d5a29ac1dd848309d60db21ddc3b704cf290c3578a550d5a29ac13388470a2a19dc6d482770bee28d41d689050746014457b809d14490ede3568a6b0d5e295453883b709aa0eec1f78b171e1e037c2bf89570f4e1f5a1ddc3bb076e29c43578a550a6a293c26c8a430d5e29547d180df12ae29c4196860713dd0eee1db84d50d5a29ac3578a5507760fbc241815d1dd20eca1ddc3b709aa1ab453586af14aa145420e8a430906057477483ba883b1abc52a8515076e135453886ad14d613645278f0d1d620eee1f2871487730c9c4f743b794e20edc5378a710d62230c46843b792ae0cb44f7832306b226c21d7c6b11606234410b81b301920bfa14ac45305290e3e28c83df14e60cf4287424f849e29021b7c491111600521b6cee911d5099e81e82670bca24a219fc3af11e6049453b430d8caa202c2dd8fb285ab138c78742cd819e0fb2153c5f51fd50a561d18b3c84ef146474442739ca2297a12cc4b3154907be0f784fc847b2c045ac42178c9e195c43942098bea147c77641f38fb616220e9c5f91dd907363c786fa82f3145c78441778c062c2a0abc39f083505460328a9282670b642ef40e381c61bfc2924131869a2592096c5fb1dd9044e2b885b90b0103be3398491047a0d1a074c8170646200a073c7fb06a22362069c33f0ce9029e15f80a6817b22ac2de8a64816b332c1018b8a814f063c1c040a38ce219b433985b1052a26e204bc5d90b61025622f8e60811b18943158d3080ab145428e8492804704cc53685c311550086015819f042e273c02581f300f2274c010869315f60b5c7548b328043067c015821703e6012c03c89d30d26162c18080a7010a01dc10e80a31c26273c010859f0b46008c02a82e905ae38143f484b50cea362462685311e0e2ccc1a380bd025a04341c18003012e250c79f87590c46090405a808d1aaa32cc6318d5b0aa20252046c0d30e4e295421a83a118da1b7404640d39ada235c6a240b598e6357421a8d76816308740518380812f0b3462340558056067c10b81d28047085c015804b004201e44e985a30b3e067c0f980a3139e074c26a8693014e0b5c3f484b50cea36d40774021833e00ac10b81f3009601e44e986930b16029c042807b00ee08740518e13139e33142cd8021039a034c26a8c4d099e008c02a8429012e02c405a8c41184a18a44e3842b0ec2316c4ed854918960c243f440b58fb205440f18bb9176e1d942a9845a81632f0c0a88c5c812f10a41808209096210d41dc81e30eca02c422a809717a502c626a854b0a8e2f3c0a88f56812f116c22a8c9707f62f1a02ac4d5099e1a4c2c5830100f601dc02a8c29086a02c465c405589aa133c3498301010a01ec03b809700aa02c62a380eb04e5015626a856b095e015204bc3010a96153c2a3805598de35d425884370df9008e015819f042e273c0f9804b01a6135462684cf014e01ec03b80a3004632c402a854b0a9e151c6ab4055842e00ac02580a7004635640518cb1043a348403c89d3033e07cc66280d3189a31844e784d5099e166c180808500f601dc02a84390866355c6a6830d1a6615241b78507121a02d464140558056085c025807913a6067c0f98cc501a63134053802318c2028c658814f0042166c3498301010a08744e786fd0f121b9471c87030162320c0bc8fe5183204a46278309143d008e01582170096034c6268e13043a008405380850146008c5de8bc917e62f9c0a78553121e1b0c22d40238056085c025807913a6067c0f98cc501a6313410e86930b36073401080a3004631541fd8c2718ce01542a986271886346c07f83fb0e72303a02ac0230056085c0cf81f3109a034c26a802b042e067c0f9821d009601e44e98693198a166c053807b00ee028c4e780ff099e309c2a9815304b2319418487e90a91008e06984d50056085c0cf81f3043a012c03c89d30d2633142cd81cd00420c0404280a3139e039c0748cb5193232a4216862907f6008c22b86df012e1d8c0ab8c770dae328c02a8309127a04a45dd811281d3034c26a802b042e384c0cf81f3043a012c03c89d30d26) (q (ReplayFast.packedGroup 6 0x14647f5850b00b21242173c3b3065a0b9a1ddc6b70ac619121dbc5f912a10ece2e2888c862f1e8418b43af8d6e191a1c9c34d1cd90c5e0f68693128e16dc078831707260d841af82c1136a01240238083045e23521c9c3930f450c5e0f686930b6e0c5c4cf83150b5a112c07986110106216c02489b4872707b434980f10b6e19ec16b82fd07250b8e34981ed01e219ec17e866081e30b8c07841f183e20b2a1c9c22f0f563aa43fe42fd83920bf21c7c2d71c020e363db82f88713197c4d1436d9e0e0b6417c81c1039219ec1a2cadb019e14b219fc48b0a5906560ca831f857e0e02062c0c5144d0c3641f8351129d08e60a4823884df26c40308a6f13621a0c137804d0cf6368c42383291e0e372c45680c9036607146f7890514860d4c56388d10e8a371c83d8a5f092a1dbc5358b0f0bea3642172c9b106523e4c4564295836e096a141c4df143105a6231816882db0f9c2f440278a42061c75d8ffb156a247c013816d0ad109ce1dc89b084df2c0c537416382c620e2133c3ad0739094628f8db0849f184c30a8082847b05d46eb421181be3802103cb510ce9078e03c8dac83bb08f45ae83f507f62d6a0e6c3231269068e2e285bb114905d60938ad315860bfa0b1c84509b220ea04fc351042101b604f806c82bb15cc4ba415b86922532077ca6d1466093c0778a5c828f11dc26c8c02828b272c413835311d904fe4f6834912a904e60d98f7a820715c434284f881ab17041d1810301a904ce06b887c824b0e8c49781038ca2194c09f858081df114c6a040d587fa2baa069c67b156903362fe806504dd031658a8a388143071415982ff1f3608aa04ec31f136101363578a550d5a29ac04e804d0a2e19e4791409d813a031433286af14aa1ab45358519014103163568a6b009a1abc52a809d07be1b9c53385190be603141cf80cd1b5229c41f7830c819b1abc52a86ad14d6013404e80c5073e0f7c3738a670a32290c2f98f0d01a6293a062c8f302460f7c2f9878508ce0254306823b0bd9027652183ad013a033406240d392262b82066ca3507461ab453586af14aa146c42380cd0a06034c11b85bf14f903363578a550a36211c3568a6b0cb21ac480f834512ae08dc06689050e523e52069c90500a22bdc037802f00622c4c17f895a813b290c51a83a3075a01343568a6b0d5e295404e86730912293c0698eeb120a031428a851b01de0d1c52f8847045a135c2e38051083a1dc457b84f30e3600bc6fa902d12ad034e3378509067a1c4204eca43146a01343568a6b0d5e295432a809d01a6145452f80d5087e16dc7c787930ee6171c1b340d3875a03165218a3507462b8c062409d813a0eb45218a3507462b8c3568a6b0d5e2954062851514be034c1f3850301aa040c00581250ce2179c1a3412595c601343568a6b04a604941c9868b101104964d8804d14ce38d45938b39165a07742c888ad0b9e2d0a081c847146a1ab453582e51dd62414037805115ed03561d68a43146a0e8c571804d0d5a29ac53883ef083a0c342798a670aee0e4c348880881a72d043568a6b009a17cc3578a550dce144c59d812502460cf421882070bda2cbc00687d11d4e021459c838907aa1d4c3ab81e3110212b4259853316421ba4509830f04f62cb2062c6ad14d60286791804c813b0eb45218a3507462b8c3568a6b009a17cc3578fc914a901363578a55013a120c0a386ad14d602841ef8ee911e63a6408d8125018a211c48280d5009a040c0698e8b005e2aba06aca7b07561082050c6af14aa027428b814714de1ab45358a350142297c235845301aa04e40908e990266177c1f283e7076613841728163028904e651a86af14aa027428b8483028e1ab453580c5108e24140288afd00de3e8401784a8826729c43578a55028e04cc7f187de81ab051c050846b146a29bc52f8453166a1abc52a809d0a2e120c32786b10a1640145a383cd0766211c0ad84d509de29c458188d116961a842ec87bf0f8a1f1c0fe875b0d8e1e1c765862d0c66156421c828302ea0942050ca350d5e295404e85170906051c3568a6b014214e429a8a4f01aa0314423890500a204e42758f25166e0ecc2518511125a3e8401b812515fe2bbc00a84b107162be209cca350d5e29543568a6b028e027405080d5108e031448280510a2e120c537864f0d6229c458181030236407c2888957076606ec26a8f68820729bc58186af14aa027428b84830caa1ac408184d51e1e128c064839f027207342c04103960629c432786b111a21a840d981bb0f7e255c37c86f705fd035633c81211d323f242f2834481431abc52a809d0a2e120c0d1850a813b1abc52a86ad14d6027414a8a6f1486028429580d50a322332069c8f30cee0f7c74f8acd0476034c226868b0c3d035652f8a430d5e295432b864f14e20fbc58183af0aae21cc4ab8171019203347e5884681431ab453586af14aa146477484890142293a04ec6af14aa035429a8a4f0a2a290c53786ad14d60274050c5f51b521abc52a86b114e22c0c26c83af11a2085c4ab80c9019a06ec4238f05120902763578a5501aa14d45278a43028e29bc3568a6b146a0eb41d18ae302ba02740908fc90bbe0d142f286730141027651a86af14aa14543568a6b018a211c482805115ee0274370810282bb19545388b0316da29fa06aca6f0d5e) (ReplayFast.packedGroup 6 0x20044484197832e005c341824b9186095a0cbc01704961a0c34c853f032e24bc473424b8d06005c27b80271b861dfa013c327004d04ce0c3813282c71a640b141d791da278c4ee83cf0555009e0138683002e092c00b81d70399092e3df87970d41075e3c6813991863dea013c1cd0956009c341824d0d5a005c1c48801028a0e6a071c4bf119503361a3855b15a5009e06681cd0cf6035c17d836b05ba009c13740cd8d06005c07184390652075c35087bf0f1a1db406684f90271075e35680170d3227f4504853f112e11dc06b82fb05fe138416881b3142e15d42f041398d5a1a0c34c8ac7032e04e417f40cd8d06038c21c80170d421efc0eb878d04963dec06681b306d60b32125c68301c610e400b86a10f7e0ff434c80e309fa1a0c21c80170d421efc3b687bd06461ab4125834a89fb368c0cb44f98192035c19189391e6a24ea1fec9f107fa27ea071cd8301c513de35086b50f7d038e34180170d421efc3c6869901c6077a096c5150259038e0718ece84ab372c76a81b304a90a3670b828d1da90d2e49d893714fe24e2066c2570ae6260c0d9839f01990c2e1a6834b0fdd0b36003804e83470b64166412589ba049205ec1a3017907d615d81f48003023c00041ef8af607ba060c30b018113b63488a9689d719ec33042e384f2189a0fac21f03e9090e2fb897e819b033412181b08197138413f836d019637bc25740cb86da368c0658def002e20046e58f0709d606cc06486a10f7e1db412b82e306a62402275c6810d0623941a9881c89c3200406582d91e62051226fc81506a6237a25ec8f5105d092e2b9824a85c721444df8858849711dc35f824a83d723c41a9882a81972004065405f8bfa017c4a040cb85c612f42e580cb09420b0477189f3058e004c16c8f0705ce0d6c3ac860f027a0ebc325816989220f84734850a819712f42e5801705b20db46f782cd1e0e372c7988013002200342bc81b31bae100c832807d0102184415781eb024e0ebc06582290922142c3f381090a8e05a42068017099e381a1cdc39b1c0d10361d686ad081a062c5a140e3900e038a267d07b01c112fe0d98256897b09bc171cdcb1c02070416b869303da03c417e8e050cf60b8c1178bbb0eb112de00b8a6b110e293a257ca4f09b2290a137c69904dd12ae06f86ff09d90e6e1cd8d8287db343c0f08cfa858f11741f6408d811a0b1a1f6c8d3001e0fb2252c0df1efd0b361668f068947064c7c8816b969205ac08b44a183923d6209ac3510269124e0c98118816f046405b8116887f37b44df8ab0885310fc26e8a108247048c214400b801606fc43341378bf604dc3d8438d85b20e3478340a38cce028a0fcc1f9045112165698dd6823b194c341867f137604744d942618cfe0982237c3170b762752074c0e90fc60d2c3ee423d9b960b6411e4435858208ac114861905260dea20ec64b1c2a16ba201c2d91b960f7c5928dd687bf0b641ef8dca87ff0e8c20143df9da20d021bac35d1da909ae1d7837b07fe193200bc017083909863408683138505fe09b826a80c337bc1264017802e05fc6f7806082ff0c5c4d841478bfa3ab204fc09f0fe60d3c40140e781ce11bc1a9880e823f195c24c40e986a60d3443740e580fa0d7402e4017928e1a7c00b80e504c21e8a072c435002f03942e28317002e03a408f82d9028e3c1c6e580c91bae05fc0a2804d0fa60c9c3b789df137e278208fc31705b2419408f417f85b20be47838035019e08bc2db89f31dc60b041f682e7027a123c1df83e10c1e0e74323864b08220eb208fc04d10e2227c1ba811f0fc9051e02689a711c226a440b811f828e1d12074c0170f4605fc18b85b713e60b040538f931dc605240b8860f0c9611444d8804d01d2027c19187cf1299039608f80e504c30c5c34c826f086a20041c4411f81ca0c5c34c826f086a077a072c11f06da039208fc69f023e039418b869904de005c0ef86910b6e0d6c1608381014e052430783df0786098477e83af0c9619bc33886630bf22afc73484d313923ad405f411f81ca0c5c34c826f13e6077a072c0e50b6e1a640118317023e385c246838905cf0d740a4818f13a1047e0bf831705f20bfc06d811e82ff171443c832302fd039607281cf1daa401c01a8f0681cb039424282ff05cd1216242869900460c5c2db8341051a120c246c60f078616ba242c699090a008a072c31701ca036c08f82f882ff0c5c441411f8cf616dc05183c108b9039634c8023062e12340bf86910b6e0d041a180b906f60ac411f800b0af603941ef811f030a377a246c3170d32008c0bf84858b6e1a4433883df09070dec1be81811bb90ad615a80490455052e0188035029503e624680f888df0ba41a780e688c715a4085856488b70df473b856688af0a7c6cb43b391720eca22ac46908c23a821b2c7eb069a226a079c0f306ca0c5221fcef5153d10e650a8a0909b227f207cc69501f104de09b826c886b3b642db843390d62acc05582a488570d4454e441f80ee107a214c4910a251086009800d03a106ae54781aa862f0c5c20ec5bb14cd0dd647e8a4b06ea22821ffc0ab07010f7e30783c30b5501de03b8dd2879b041418d43b39162136c45943a986c60d94041402d8cf63f9c0164317862e1fd2196c523065a129425183a902990cb62918485090e05341d584aa80b3))) (q (q (ReplayFast.packedGroup 6 0x31cc73e9007049501c61b482e9060223ec485900707d9006e6978091041a0da4174824100e20a3467d827505421c84389873100360ccc610830701fa31ca038c091041a0da417483011c020ccc07e87310e6a31cc39086d300e20a82056c18f06ee0a1476a4055803a0a0c00b82e900aa032c0e080ad022e04ac2578bb1016e3302095c22917360de205bc1fd06d2098c10a82ad17f6291409583ed19160c0479d40ad80aa07140e081c9003a032c0d986990cf613cc7088f9104c603046ea82f7015a395c3ba8696815b1a642798e11055a065406581fd04de1a642798f910182040426a801705060da4174830106c2185c05680b70bfe3bb428a82aa815b02b419940b78006234c1eb8082815b1ccc36887310e0e152c2ae8e37027224c40b24055803a19ec15c8117023202dc01a81e11c223e442518289062607ac0e882cb0026370405680551ca107ae70881b304a209947768515095e0aaa0f0c2b9023200d405b8117003a0a0c00b869906d20ba402b8bb103d6401c73e8d0f19f6080c0f083010606284c69b41eb83d60de4166c35902d507ae120801d002e0a0c34c80571762098c5fd81eb075a0fcc4e041eb80ae2fec5d881eb1a8e1b3436b8eaf1cc635bc1f9846a857300740d984d5096d0aae00b818285071a642e880cb0bb10986639824b99f60c1c1f6416582ca2b640bd8bd0841f2ec456c8bfa83d7015c2798bfb1d362ec20ebc43d15a1007600e8a70814b0bfc01481090097029402541af9d520052088c11702be2d22071c1eb041d007600e81af02221a9433682f91f9a3e5c0fb81d701c5083e0b2820501b1038e30b80e3115a2ed41028b8283d7084c10180b51a02177467841d78c2e038c4568213040634020e6c8f715a506be05881ea822304446e5419d94aa0e8452f4183948628d47018a548223060c34586a702221d0c6fa4111833a060c345801d0cf60ddc14480c105ee033c06d822f02223cfc30e828505960d1c0e1820e82230ddc06080cf01b608bc088807b057239f40e8801309fd04461bb80c1019e036c11782f705121a2c33d82850596070c088808306c2385c57a85b48223030406d80cf0d1619ec03f822f0fd2049c1a340c185f60304088419d83061a2c0e686a6832f3a045cc85dd1709026e1d68db1082e026a0c1c01d0ba504ce6648f9919a102666ff82d70d1e0f3200ec01d0d4a19b417c82fb00ba0262071ce6514dd03664d58b78814308a4593837a8133007405086a50cda0be40e482fb02660704334866b1f9a1aac81381fd023a029c08582c70e862c9c6ea8099123611ac51180d907ae0d1c1ce8ad308223f4a04cc36905d20cdc39986d101323a6c0228093011e2f2a04cc36905d20cdc396870f0e5e1d4417c8dd507020bec30b900f01ca23a4569842509ea0f840b280990306000c0ee8a310b7228b204cc383073a0eb41f983d10b1e2de40ce8b86803b092c00e8043a04e246c08e84a103ae11ac06c86a7087619ac33482c701c60e7200ec09903fa0da417484a1014e0cdc39986d11d36010c022801d032e2004033419781262fa410f8bd48133075c0d7821f035e07141b4837b1baa1a9c33682fb070238ac0b081c9204e185c0fe82e9014e0b1c19b83830e5e1cdc3a8873b1bae23a4569842509ea0f840cb809907e60eb40ee409987a22ea404c8b9084bf087c0e6417b811e05ea126cb2906f500e63688733066d00de01b803905fd092e11081eb835e043417f41d7839a087c6e541cd8702042c6fa4197975a2e8c2ee8b8882cb2e9c5c585dd176904e66be8d130bba35a2099ce2b063e019a046c08d1af634bc3148d6e823b384407584f1035e087425140e38822103c6d440d995a2412c1c040618cf616d449e8e151f3901760848f72809f059451f4031955a381a013c68109b6381a003c79d049a005c0308007049a009c018804f00ba075a018c007004e017401881d680c3230c83d404f82660362003c24d004e1ab400b804f000e1f4c3c78138809f013c12680270d5a005c02e8061023a267419885731dee038c44487cd092a1a7435f8848823b009c126804f002e017403084dd01c71ab483d8e070366194c17f80c91bf501864cb83311002221202ec9930d320d346d188010fc1013e126804f004e005c02e80611b02038a003c00703ad01863408699106a1384130404f849a005c0138061032e0cc4356804f039a1a6483d81b305fe03243188027002e381c08e8aad09c222120e6cdef0399075e18584de839b065c1a688211032049440d4197933a26540928996830f1efc3e0878d15cd009e1938027144101ae229862d0ab240bc31988f904f2054c7114027864e009a027cda30499009e126804f004e034c1374027804e013c126805d0d06005c175824a80bb148c545404f864e009c02781cd032e00c425286ad002e05143d98781140a25dc4fc4031830e035c75d82ff006201ac03c825f00b9073619381cc832f0c9c13787a3032e013c00b812d10020ca4155888f112a11e478380c915c9065e0cb804f004e0a0c1cf80171ded065e02780271b8612943bf404f864e065c34c8357059a0b440138197009e135435683230f661d7449a80df05aa3bec1cf81d7104d013e193804f097a13746f781ea85a30c9c0cb80271b860baa166c24d032e0c9c6f783290556137440088968557) (ReplayFast.packedGroup 6 0x98c7e682870d56040434c85db06d20ba445680e3016a000403982310e2e1c4c3988335010a021c1838b66810b080c74d8bde80df294c2f5402985b200142ed867b0bb2174c2c585770d163c1c4bd86a70cea00d405d8af31daa0dd41a3898d01861414093835b1c2e0cec08e810b005213d432e848f00de11ac1c085f1106e0b2c04288ad0152077451a40a9840602a46718ceb049233ba054c72701523ae46468ce9037a339a054ccdf1866275c670402381521cfa00dc023003502de74585ea805315dc2fb87b7073217ba00ec5cb0499001600e8005005200fe02e8f06800b372c00e8005013600fc7c98ee30582070408586ab00ae02dc0508195002e29c205bc9f3058208a41498ee30302070405382f7109200d406789b5057a020c6eb83bf0c1e04f420e83af02d1026e17d866d0d4a01c40c0819309e60362038c0c106f900fe002801d007e10cc038837b05620f7a038c01d000a00fc08586ab032603f401a82e9086637541bb805706d239f41198261002e231a01fc2f7019e00d4002801d06d219ec76c838106fa0ac401f86ab022e01c404d80b700ae04e430d8621089a15aa09cc6ab00ae04e44bc8e508273115402b40b78d560ba405e80b681370c4c18782b1058a026c3078ea0813716bc0f781ae807f00741c08ed905ee033c080803f023a026c33d801d070200fc002837d0272053c08e84d503660edc1dd856902de02f46ee85370305053e00e8005019e3b641c0803f05ea047408082f7006a19ec09c814f013718d404d8dd682a700043938d4f084e35ca0a7c5af077615a422481d100260f1209cc6411fd900fe080801d06fa0e0413182c51db2375401a800506d219ec2798f971ec222b45358111007e3d4c6dd8621084a0004071c213040a021e5b48b7716c22dec3798b7e8003021c1018cf719da33f46478c390966000201fc6450196074400983c9007e084c1028b6916ee2dd45c18b5516c22dc45bd8385085a163413e814f134100fe2fc80e3160a3f5c2128087040633dc67e8c8f0aa224c401f41119d3a18ec0718089880e1ed2043cb8117162dac5af8b67081209ec04483070df901d65ef8cfd191e33c46658d01010e054c2ee83d504fa01d2025cb9d1a76352c2c988c0800b0074002813900530bfc01481091dc6012a002c01d000a0b042e581111d4a04ce17c82db0499044600281b3003a173c7c98057096e29c2002c0051b9503667008164800b001406c8e1109e6015c1bd81cd06b2385a06ccf07003a07d431f82bb000a16dc067811101b2026c080813281b303f406c413386fa0d640384111803a0aec17b8dd681b301340c983770216015c18a80b3135e238440b89ad13520d4c013403f811e05ec38387131d3600fc00f8bd881370df408b84f302ce248477640059b9629ac00e85c90cf6001426a8dff0d4e00ac33682fb006a026c1c0837b031e03f408881d10196401c7158013079222b406c86371b760a5c22381330402000c1018b6303ba04de18389a48267000c0ac8cd3199a333c6188cd107ea12c451440d98b92036409b81330c9217e41008203171a2e4c5c78b9916ae0fec73c41378402080c0cb40d98c46036409986490bf23f5c5828425026e05661068b7516aa2dfc5bd8b7716c22dc41238258826f334c6668b7317ae30c46648cd7012615341fd892702b21162099c1370c79036606c820d026504de2038abe82230dec26a86a70cda0bec1c0818f030219a433585c9023a16dc33d85fb0f6e04dc040883102fe072c11681d50c023d4c1ce839f0749026e26a86a70cda0bec01a8dff057604441bb90071da9001600e809b1bfe1a9c015866d05f600d40028071200e03940e6c8ad039a08041018b94839b2df41068cd481cb0ddc76a40b381660c1c1818c50816730d466e40058d4e19b417d86690cd637fc01585c9023a1a6431183690cf60ba412082bb1db217ec15287b70302063c07e8137010220c40bf80b3039607547a99033073a0eb41f9800516fa27045ed4005800a09d410080e5054500165ca8c471a4634b45f582030009072e334866b012a38f4133417f82fe07341a341378bf60aec7d4829704da05fc56281d48137026c6fa40e58e460cda04dc01d0d46172404d867b006a042c17b81d10702069431f86b901ca375c11e85010ce9026e00e82bb1db2070c0e585fb054a063c08588d305f619cc3388339132204dc04d826d0826102c0ea80b19ea60e72052c0b1014906560e284a103fa0da417483011c020ccc39986d1041e019c715826306fe244411440b7816e2ec20b2c82d022903860708adc81970adc1d8401d803a29aa02ace0105ae242c080831a8057385470b837a803b007402a80cb1b96005c34c836905d200ac10e80211c22015c2798cfb1a5e080405881c502ca0b1c008819506f20424783419599f6375450983ed060e31ca0b2c02106d20ba41808e0107da03fc6ea8314827308840584055803a0154752826e825738441bc84f302d5032e141801c816f0c046ea830f19f6080c1f640ad8cf60b643f4407182d604441bc4055803a005c34c836905d20a0c02a8181031e064c02b84f3003607f406581c903820714033820f0da21ccc1998301058e004407d8c73060e0c1467d8b271a6d006e0c984f300ae2ec40c0836905d202b4697820d00362b0c03880fb1532)) (q (ReplayFast.packedGroup 6 0x38543cd838d0185021617c81ff05b6393a01fc001007e0214028c08900a20bfa044c13305ee07042e886eb0451021601f806d86da001201fc06d05f619ec000866d0ce61764038803f046501b6000806d00ef175c6e581f700e501b60008005019e036c03682f70cf608bc054819f0bb201ce119807080db036c17c82db11a60be433980050d220f04380838080ab0404264405183821744050404b8bb2028a000c0051bd6001406b82c10576000434a8a9106ee1a54752805511b50006002804b00020df40288449077a3c1c07e810b01b6033c266801505f2068476a40518096035c000837d1bde0ac415d80050cf600dc29e85291e460f7a01bc01905f619cc3368e4c803303f408584ca8003012c03f80d7000a0aec1608dcb1e0e00d400083c30886112c1de88d31bb217540ba80771d69000606b8005009601fc7838dcb006a0b6400080cf003214f401b8ad31d16403a00cc0d7058a0aec025807f1e0e37bc1588dcb000203240d982c103520ddc00c806d0532113c31c860d0c1e3b440288101009a021405e8089002e01ca044c1b9011102f652e83291359014634d80bd02a6229c44f86871139000606b80050576012c03f8f071b9600d40d982d9058206a41bb84251bde00640368299088a111c067807501820d1c56983e50baa02f44568089000204040dc883d11fe296451c8a2b06a60144076815c81830aec16089431ba901d6348822f0b69012e06b82c50292120a01bc07f089a14f45698f51201d00a601b84fa8033035c16280051c7a105400c83771e0e1d0c839401981ae0b14236843b0c86006420a86410cf6030400282bb05620b04256837d0352372c783848d006a37bc06785290052266c768811b018214a427a80c9058a11b4212843b0c86006420a8e3d08a20aec03682c100960e7c03a87e5113a0b3c43840758222210451782cf1201012e05e80d9009601d4672838719e1012e1018af1009503665af8b9f174e2e841fc87ca81af0e040c7837b02c2001416c82e71e0e372c06d810b01fa035c06c83c308960ef432582c70ba9036626585b3089a14f445f81d50909035e71e84150995030e026807104de211451982951205030674e846a817715b42b5853b124102d60d284b8816715dc05440ab8be61932054c77d067e0052052c0bd0baa11ac1378071135e024c7698a64813717e4776840f0c9a1674324407184de22aa002c09b00e2001417f821d1c51026e06b8004813311ac077409394da28cc2298a5c811f0ebc1c080ab06f501c6002818501ae01c203bc6b7075e1914158873d1cf500166f7800480df0134137890314662264422404588663b6201fc93306f500e62a0819d1ab62ebc6bc8cf904060792002cdcb007e001200fc3dd058d006e4228a4112060ffc51940059b96006c002801f0be63b8c05381810072183477e40399dc606040538f93058217cc25085cf09e6036406782c70c1a3a2c3fb8fff117e1b0200fc01b03821284002801f00723844114804509e6015c037812b031e0604163837b0afa0a4c5938083049e0efc1f185ab1ffe19ac133406f838201144da8076808b3f3481380a08073007c00d821500720114037819303020ddc02b80d905ee03f404780b304de26ba047d05100ef157c0ca406f808a0b341be4045803600e414c81c503660014279897304121dd403b40398036085413182bf003e12840fe80050bb60da417486991f9a409c08e86a50d5619ac3368669058e0bec1c1810b0e860404037809b01260eb41f985f51ffe3f4c1488dbb033a109401c80a5008a2b640478bce8127000c1ce83cb1e423d4c21285e90be21adc19e850d033a00e404981dd16ca04dc5bf40938132024c02240999a86358c65c8cf5191231bc5fb83f903b501be23580191ffd007e00d8219043e384400f85d109e60e040c080d905ee03f4431804384de29c200fc01b043e384410c81c5038212840fe80050bb60da417486990086409c1c08099014e0dec03382c7070615f403786a7003e0eb446283f30bea3f4c1488dbd084a067401c80b5014b2e941e983370e6a1d5200fc011142615f403381810d320da40528dbf1e423d4c14080030be21adc19e836f033a007c0548039016a077409b8b64816b2fa402240a999ae33bc5ee8c79186e33fc1fb815505c5007e67a8bab1a8632246378be9003e1eea052c66b0afa0e7404dc3e3029101be12f801b814a372c00d806f0136033c06d80050be602a40c781810866183401440a9803601bc04d80cf01b600142f98ed906fa00a430582e681132ecc1018cfc810f17cc32280890bd101be002801b1b9602a433d8f2300de063c0c9818112e6036401a80cf016a17542f98609010e1b9a05ac5f3057618e401440a99b9617cc037818f030237d408586a70cd218344bd85ea810f0224324406f8be60e040388ed90c7200d40678029a00e02da00dcdcb005201bc783810b0d56006a042c04d0fca21c412d889c80df01bc0028f07006a033c74582d9036619ec4bd8ed506ea0d1c4c6816b15a604ac2798a730532145435c85f700ef01341378073908a28cc12d890280df00147838035019e3a2c0148f9706fa0d6c4bd806f0bee074400983c900523e5c1be835b070200147838035019e3a2c4bd806f0bee0b2c08e807703a2066433d835d05b20d1c569827708d6) (ReplayFast.packedGroup 6 0x3c1c0648def1002128433d84d509e21574744800708062c1c03c806700060e7c044406d8002001402e851f100219ec03e8072806f139c758808700c1001602a805d0346004c7838dcb1bde200416c84a10002001404c807d00fe1dec091806f08063ffc01b821d04420084084806d122a1fe430f406d8afa015c04d866b073a0e7c139806c8137015c2d8819d1aee356c65f8d2d19f216441b989e68133004416c80610a32123c2858547010211347ff840280df3c1c26a800500aa03240d18def1002000403e84030afa01bc335839d073e290c0a2804d12cd01be0d1880100ba01546f782d91e0e386433d839100de000a04bc8d1155101be27988e3144500162508f070346004416c805500ba03246f7880100020014334868d0f4a0e7c037810d0092021c0308fb90106008c1f78007160e0226555814512cd008e11d802280df00042508801034601740028f0700262b6c02a801105b201bc04380610a32142c262811703c6217c2b082a70805021e3bd8fba80df01540d180010942200402e80050cd21e941cf868d0cfa19ec783801315b6004416c852d09aa12ec037892b00c101be00081a3002601546e581b31bde2004250812300da07cc1dc846e80db2aac0a2819b1591015602e81a30022200416c84a10002007c1ed840300fa0182002cf0700262b6c16c867b0722015433a877b0afa2c34201814100f21ae403385f91b5e001202ec06f00ba0224036405d80de372c0d988010002017479c808680bb37bc6e581b3100200042db80970b9a01340a28a431b8a017204bcdcb100206cc0008087809a09cc4818845146627b4536829f04b501be0d180131e0e37bc40082d9000219ec037806d11c624542e7866b0cd21a34345810d075a1bac11482af0586100c7918529010e0f9c058406d800201b2037c8011e0e37bc000806f0086025c064809880bb01742c44099809a05143dc8a430ee61aac02684d509d2127c6fd8477074628a204bc001100216dc6f78f070192372c0d9804d028a1ecc3dc87810ee6290c04b865b093a017602e9045074628b204bc04d1c89024e1f3839c80df00044008def1e0e03240d1801305b2128433d836d0af201bc34587f9015a19d426a8475009a06740a286c51bf61e0c06285551471023e4848aa91536115c502406f86da00046f784f300ae0eb40374037806e05840b5408989e22452042d07b1b8e062c51e40778fa61e3c79b8a668063085c01840759d16182414740739d12100a038c5711c8901be139809880db09cc5384061824e2c3202ec5891e6e0e8c5434051880202fc08b404b85823c8c04780aa807f0e8c64e403785b20d0c79d8401022d00ae3c685888053281c6bf836e80470f7474f401b9e6e2b5a00cc5b915950006783800100ba372a002c48b1f7e19d4001857d0bfd00066d1800103260064000800509ce236a00cc0011c2200040c98dcb000a000400c82bb06fa0ac416084e70232045c17b803508aa006a00cc0011c2200046e5801904ba0994776851501ca3c1c17b8001000a139c08b80bf068d00660008e110002001400c84e70925006e8038ac309ce02ec1a340199b9600641bb800105ee06cc00284e509ce033c08b845b01ea147c4908347045a01ba00ccf91000300146f5801b0001003e16b867b11f63a940e084b50afa0b1a000c019000217e40e9802304d600a42ea8f07003200a40118133038a003c71a800106f60e0404d8e2b0006119c22f814880533c1c00280010032008c1c0810b01fa00a417b80350bf23f4c09e837b0cf600ac6db8dd9015100a61bd83810bf23f4c17c802b0999008e00c800f00020b0415d80231c6a00dc17f82fb04c600a401f8002806f008c00c82bb058200040078def0fda372c01a8037007f10846d240379c6a032c00140239e0e006416082bb001e00141e18ddd02be19ec6e5803505ee07440c080b5022d006600c802300a201da011cf07000a003c00c8037006a008c1e087b70bb239f40394037800a0f0404440238cf6008c01a82f7038202a42cc85a50451008e11585a10445006678380011bde003c0eb80191c6a008c13180350f92000a011c0711c6a0ab415987ed010a07243e48003144639ea00cc00f1bde0004002867b0d220f0c1e08ad100da0224131803505ee00640e180b31cae108a00cc2f7006a098c1e18ad10cf62b0c065822f0a5a000c25c84890982374408b85f50045003e0008005008617e47e9800f070200641bd402b8bf2406c6d38648801f3c1c6f780430002003c01582bb058a372c01a82630842401c01b845f047100de2fc85d50842401c06586450006111c11c402b8bf23f4c0028ee3058227cc00ccf070bf2006480d870b1b91003e0028691000200fc2fc8fd306da00dc17d82f9006a00ac049800f034a01d42d886390c1e301a01bc0050d2219cc338804b0e02060401b82ff005639242da404b814619c41c0837d0c72018201fc0050d2201b401f804b05f600d404981a5033e025a025c06d0095024e33d82f70689021617c82db0ba2028415680a4807f012c17c40018002006e00283591e0100060008deb0009000601f8085056600046f7804d04de024c00d405580aa134a052c2f9044e0b6c0fd408985f2036c22e4085807e02240008287014901c62eb808500e10226002803f053200042ec8071010a)))) (q (q (ReplayFast.packedGroup 6 0x194453c8581115e138c0ab805a801701bc120807d06d2002c52f804d03fa1ecc3dc86c50d8e1e1c0358a6f006205cc01f406b80d621a2005c2b30bf61cac75b89f3014e0114111800b0b9627dc59340738376233a037c06f00a500fe3c187ad164618b447c803e80df262446740538006255a018c2450ab2193c239401d803a251c03e83eb00e60074018835110d2022c4254031919e014c53a82f30061014e0378053148501ce00e8003149a000c03e898512de04944b0401d80fa1a641f7807d00f2021c00e80a713ee0b040478134803b27dc03e8079010e0b0446781bb00e617ec3958045014e007203cc2c10b6e005c03c85f308c9021e4fb807d00061a641608aed010e029c04f808f8bf61cac022801d80163adc00e408793ee000c82380870d4101fe001807e8117035442b407d80fa02260c98774810f061c4b783a312c1021616085cb123101fe45480e680fb0b94137407980920afc1154011802203e2019c0030d75003e03c895c801b2b3c0928aa6801308dc1218033001e0024006817900fa19c48418eea80fb29f442a83e880f70d641524079930204944b54073922e241c092890880df0e8c521405380a61efc350864f10ed014e3b6805280cf20cc11a406188720cc41d9405d8a86145c02dc48109c61a5407b854480b3135402b818511b5015602a832f0ebd015643c8329124900ce12180331581014e08f86c480a3000c01cc8b709b222f201bc00100060e22017c05b16a500b618d81011c0100ae24884ea8053000c4bd401f9762014c5fd401588fe0e9a002c0eb14e1000e039800300de0014347831d0d1e0b5c18d81011bfd001653888010009003e121802f158100160008005001e172c27080030d2607b41da400f800a19ec00182d7001e372c7838dd70382072405c801500aa007c34a8fbf102227641b18e0500ba00a428c85f9012a1062014c0031c0a37bc0078003003e372c0d9831700022a5410c840d028a021200fc00f00060b5c6e581c100aa3c1c6eb80b903920054002867b003e17e4069835500ba14641ed84910056142a00fcdef003d008e35087bf0f1a095c79b8a60803f000c7028003000a003c16b8dcb038201547838dd70172072400a81b3062e19ec02e880509220eb400f8921004618f423484610752020c016831501fe2512011cdd7017224842318f210a0e14dc1ce8ad510b619a432588110442315c1d4401f835a1a6402b86a10f7e1db43c682571e6e2adc542887b1541003e00182110052000c00781ad00de07240e080050be6176c18b86991e0e068c069801f019215f47ff80230c1600dc07980950106151c02c80570d421efc3b6843f148500de1c183f303fa085410c80211ea6015c2798d6517623574697842f01220f4c36787528053000c007821100de000c70288050392070416b80050d3219ec03980cf006e068c0798e8b0052182c306885b009208a431b8f53075a02bc7918067032214a2014c3831d1603cc2f98301005202dc2f48ad3047623bc26883e30686020c42d854906260124616869b09e600e201bc07300de000c0e481c1000a085410c802100c2182c0678e8b034638142f982d70cf63c8c3268f53075a019c294803708d201441d4834280cf12440494061800a17cc10a82190c8d00fe13c8e3280533a2c0b68014800b000c1088061000600140f682d70dde12ba002c00500c2135400182d70cf6381417e8dcb1e0e068c0e0805d092200a434a8ea9124500a600280031b9638140d98061062e00040a284ce800b19ec00182d7062e01846e58f07038207240d98699000238140d1857d096a00a4105822d007e17d400f8fff0522001422080671b72015a01fc145011e136455c8a79007e2ac2014c001000638140a28dcb0392070400080610cf6000c16b8317034615f425a879708523c1c067851500f21f4c359878f0e3a372c0d9813b0052006a03ccdcb0366195409d85830f2a1c740148a0d157900a66e581b3053e1e7c12a822d005101d64fa83a313fd01ce700800280c3000c108806080df3a94001406180063814030406d8ae21652030c0031b96000478380c903660c5c0a28f69155a025a02ec75915a6015603e823f0ab500de33d8fec80571dac20f40039b46000a003c7b312ce3dac3c08496800b01e403d861e8007000433d84a105b220040d1801100ba0154002838b0056147c7448007080601e403e806700c2000c758891b204e29c2015c2d90cf6068c0028ea9072a015402e8011100200040158fff080601f403080990a32130c285402b800a068c16c867b089600ac3bd8f4d0a8d00ae0d18005072a015402e892b0002200402a805d034600141c5867b09420b6478380111d52169c01b80030516112c00985a900560e546f7806100fa100c30f89150c6e01d40fc84ad098e04241f7806d14ce16ec538406d9aee35946398cfb17f633046978431060e022c13a86fc806f019c70c8fc504ee0182015c2d90cf63aa41cb84b9013201f42018fff0b4e3d4a002c05500ba068c00882d90002001428f80d3006e01b403080fb091e142c037807300fe3ffc40080010346123c6e581b300861aac3fc86a70b6e19a41ce839f00561eb45358a6713de24140bb8a6e80ff1f54819834080e701240c8811680df0174002851f00aa068c000801105b201b4030848f0a16) (q (ReplayFast.packedGroup 6 0xc00483170022226a007c7a30006003400783310071003e00487a30006381419880e9062e003a008c8ed036e0514467400f9186233a006c2110f45002600680090cf6005c55a800100120c5c7008ea503860044010867b006a003406780170006006c00781b3019200740158051003d0086001808e803f1b2412b80951bda294200ec1ad00a2095c530805314d1006e28f818c802f002400083170012380475281c30022033c702800f001a06cc01a80c90006006c045812d0056005a00dc0091c0a003400d812d004d006e18b80091c023a940e18011019e381400781b3006a005c0158026802f000c0d680510d421efc3c6858902fa2bc4029833100e9003e00684ab001100360048001001e17f42fb800c801f002470080df1d4a070c0648003062e004400788f700c10046067803505ae19ec0198adb0a59003e007800d862e00240018ea50366381470080df001a41ec014803f06ca049419889f8801f002470080cf1d4a00d4745838f05ae19ec2f180df0192000c18b8eed001e09dc030400f8012380406f80cf1d4a00d4745838f1c0a14a41f38a7c80131e8c04480170f4609fc03c87a3056602144578045062e002400d801d004208ac023800f203a0042007c04f075a003c0be801f1a8e0bcc0868c1680430024022804f062e06cc00f8ad7036607a415988af06d2090418b85710cfe3ec412b87bf0f8a1e343c88585073e008c07b86950092008404180f116de21d403183d70e31008e33f84ad03fa0c5c11481d90b2e01b421b8963172e09e4151871f0e821812008c1e901ee0dfc0088fb90105007e027803102fa07ca00ec7a3003607a407b807905660214457801d003e0ad41158083008e3ee480e80118d2a00448368544803f1e8c00d807900120acc34c88af062e06cc00f805300fa021a00ec7a3003601e4004802300aa0072011c31700621a6415988af0366007c4b48022803f07a407b84d500220dfc00f8021022a016480c401f81ee1bbc5b784cd12460f1c1de8082803701e43d180090d32011415981fd06d2090418b8301035a015c27986a11a5e2d3c3e287c10f22007c00d8225198e076456b806d04f20a8c390873100ee0cca00dc01f00f21e8c0048045062e06cc34c81ad00ae006a00fc0790f4600ec2fe80090d320c5c0d680570d421f143c887bf0f8213cc5a782b3169a007c0d9822504e205440ec804100da1804386808c80831f4c0378986803f01e43d1803b0d320c5c0d6800900ae1a843df878d09e60acc45781fd048216241cf804b0252010403281b11fba0d7c00f80491c6d012e18b86a10f7e1e8c02d806a80770acc004869900ae0c5c279804508d60eb46a3817d012202340c280411afe286c52f4009856622bc02e8009062e06b41598085065a135435087bf0f1a0acc042832d0a4619e4025803b044a08ac2438107021a043c254821b073e0c44184820680970acc042832d0cf206cc0e385830b12121c2b7839f1fe6042c3f380d1029a0de41888309035e012a004c2b300fa0acc457805d035a011418b800903660244588801b8d421efc3c6801a812300240d981ad062e2c4435087bf0f1a411400481b3010f0c34468408583ce06fc1124063963e1bbc03182268077011c01d407f81060aa44644079812201e40438ea509da00ca03cc087000201fc0428091010e04b475281b31c02037c0648e0500f20c5c1c780970117203404c808b0ee21b243c086811ef62aea04cc6990f2e03842b98e45069a058a04bc7990dcd02565008331116901463cb833100a1024e3d7831a8123021c16b82f90386380401a867b012200cc1c78adb103d02460438e01019e037c16b82f9038600d4064867b00f20c5c0428693045e00043f4806180c2023e3408a0f066222f2030c0610d421efc3b6808b887e281419888b6810f01e403f807b0809021634c80790ba901fe03c86990bb101e603c80030f4500c633f803080fb0d6402040798d3227dc13f85d080c7011c170403b80c603741d5803a80ef0bbc3e9406f85de016a035c31704ae25a44c5405b8eda1e3479b85831ece196c1a882f10936213a02ac2b31c5100360068a8c806300c4544405392e23ec2005c00b1781012e477839c806f00dc3ef403f943a0d34430403195960494551402990ae0d3450240279e0e00a416c80cc80170bb4722400980163a943bc800913dd002e004838900121a6400181de801300240058ea5002f22b419789568017002401b80548013002434f800b002e014c7cf800b0d32009c029804d131201da013c5d1003b0acc115822506f63adc13483591b0d005e13f826e8017002426a80170006027c03e800900a6007426d804d00160c8c0dd89b1010a01da00ec00313ee20a200bc72b1d6e1ec41608ed9054a011411181430b96069c5cd811480170b0400e807d10da23f404288af00b9002600e8679001600242db80170b82012c03f4009801600740138351069e1ffc004886506460bbc412825706b209fc16f8ef10359009e013800b000601f44c7898512c2204c1a988dd05660dec1c0835902e2411c2398558804f002c00e805306a20d3c42587ff001227dc3d8852f10ca2094116885d0ae61a0c1e78ecc8017002c18b807d00f209ba005c01d00fa014c03782b30016009c35680091519009e54187b30646381c0138781136e) (ReplayFast.packedGroup 5 0x5200cc0050032228c4f2832b1299006616481cf115a00642e18953065627aa00cc01900370cac4ab401993d623b414e8b2b0ed241ec7b38d951e2e39143d6822d163615bc31789dd150227a200ac04d00e2279a006c0050311001e3ba80051bfe04140068359000d004600288ac800f37a42418081000d00360028fcd0ba60d646ff8105031e0c540f8837a800f1a3c33b81ab0629001600480050022001c0068015002f37fc34782df06b225b43ba401584fe002400a807b12d22c742e8855f0c2e00f427980571af50056001800912060d3c4aa400d8012006c004800d1bd629c2006c009000e000c01082b3115e00745388dff00aa029c1c084d500fe05c40118a6f001a21840268a47129a11dc215400d803e0e7c584804d1bfa1f3c0ce84510a320f647434007802e00240068007000637ac09f400780120064006839f000e000c3b4877f0a4e01940d88fdd0876288c2388ad12096151c02f802f1f4a1f0c0a581bf0242031c19e819d20be0a6c12989ec801b00346f58014804b24140dd8956802b007400c80070022000c537801514ce002c527401587e62a8c0268a37002a2522010c01d14de000c011804d0f661e0453390451d1a002e2dc804d08ee1a144ab8571001500562dc85710d0a391401281b505da2f0423e8014803b2ba40064019804237ac00c80110042001c001801d15d2009c0148a5f02261e4c3b980030062214c1f840319f9e127c178894a8053000c014401d8cee000c4de8066803300846f5802100462ba400e8019003f013482487b90ee6007c23b8a48803f126426b8a48803b00440108ae9003d006600c801d14ad008e0088a42804300240108003027d00860048021004601348248a64804700440048a410022000c004804d0f661f4c3c0876f004641844aa40238f42015a010c00915bd001e00880071612290a003c00d0006001c5748023005216e4089878d0f5a00840ad89e4804300841b889ee8053279c1a4894e804f28141a4896e8047000c4f5834912a5001e006801115d237ac00f804d0046371c01384d5000d008e00187b30fa641243c0876f0046009c26a8a3b20c2253a011c7d30ede1ecc3c090490b02196c0148a3b093a0bcc01140298b02196c24c8a3a803f013400187b30fa61e043b78a631faa009c26a801e804f16dc354855e80470fc44be4021964628d200fca3f20c2254a003c04d0f661e0400385870ae228ea00ec04d12bd006e4ac8a70802f2564006401198b200365388009801a00040048089001900260068b1d00120c5c5888957120a0d3c039400d801a00243d18a95001f000c58c400d8f460034702800f0f2e))) (q (q (ReplayFast.packedGroup 3 0x4e00289b0802300340008957127e29bc52186a50d1a293c33e8f97000a013423b89b114ce0b4c2b88a0b020500360068957001f27bc002809c801b00144d8800313de0c944564009922a173c771810f0869001e01b8005801229c4075868f001a00143538e010002032470284d509d2003c4f2804d000d003e1088a9e800f20f40988a46800b1a3c3538007001a3a941c780131c02036c067868f000a13542748101001e00ac0088e05009a06741c98846802300044f7400f85ae024c18c400d802e00444ab832b13dd001e003868f0d4e0b5c347800f0059001e003800d003237a434786a50b6e001445687690036) (ReplayFast.packedGroup 2 0x409c45683211361002e537800d002200540098a670d120b4c2db8001009a13bc521847700160bbc723401594ce00442e9800d14de004c2db804d0ae200543c5812f08ee11ec5218a551406106c423839f06a2257a00ac6a70cd600040899045073e06cc17780250016015452180a7028e129c78e806920f1)) (q (ReplayFast.packedGroup 1 0xe0018001915a00340008013064a27ba006c0130642255a005c6230015002681380088017002c002804280170034005800112ad002e1b380050016) (ReplayFast.packedGroup 0 0x312ae003c0058a6f000a0004004800714e1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24197 : (runProg 6 (evenMask 217) (s24197,get4 s24197 0) p24197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h54 h63 h64 h76 h93 h94 h100 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4509 u36 36) u63 63) u100 100) u127 127)
  have u67 := (R (R (R (R Z4510 u36 36) u63 63) u100 100) u127 127)
  have u5 := (R (R (R (R Z4511 u36 36) u63 63) u100 100) u127 127)
  have u69 := (R (R (R (R Z4512 u36 36) u63 63) u100 100) u127 127)
  have u50 := (R (R (R (R (R Z5697 u36 36) u63 63) u100 100) u114 114) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24197 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4939,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z975 28),Z5613,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7052,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2825⟩,⟨⟨(R u71 Z332 71),Z5089,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z5736,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z7376,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z576 76),(R (R Z5254 u36 36) u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1341,Z6090,Z1341,Z1341⟩,⟨Z2328,Z7632,Z2328,Z2328⟩,Z3458⟩,⟨⟨(R u76 Z790 76),Z5400,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6816,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R (R (R u50 Z2581 50) u54 54) u58 58),Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4959,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1012,(R (R Z5649 u63 63) u127 127),Z1012,Z1012⟩,⟨Z1975,Z7168,Z1975,Z1975⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z364 71),(R (R Z5129 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1203,Z5779,Z1203,Z1203⟩,⟨Z2171,Z7453,Z2171,Z2171⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u93 Z635 93),(R (R Z5312 u63 63) u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u28 Z1396 28),Z6203,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2390 126),Z7713,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3547⟩,⟨⟨(R u65 Z843 65),Z5440,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u50 Z1720 50),Z6867,(R u50 Z1720 50),(R u50 Z1720 50)⟩,Z2649,Z3808⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z4998 u36 36) u100 100),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1076,(R (R Z5670 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z7240,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2920⟩,⟨⟨(R u65 Z427 65),Z5183,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1226,(R (R Z5822 u63 63) u127 127),Z1226,Z1226⟩,⟨Z2230,Z7484,Z2230,Z2230⟩,Z3326⟩,⟨⟨Z685,Z5348,Z685,Z685⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6619,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2448 u127 127),Z7808,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3620⟩,⟨⟨Z892,(R (R Z5472 u63 63) u127 127),Z892,Z892⟩,⟨Z1805,Z6912,Z1805,Z1805⟩,(R u50 Z2677 50),Z3860⟩⟩,⟨⟨⟨Z291,(R (R Z5041 u63 63) u127 127),Z291,Z291⟩,⟨Z1108,(R (R Z5698 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2064,Z7273,Z2064,Z2064⟩,(R u121 Z2949 121)⟩,⟨⟨Z484,(R (R Z5210 u36 36) u100 100),Z484,Z484⟩,⟨(R u121 Z1276 121),Z5883,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,Z7606,Z2271,Z2271⟩,Z3384⟩,⟨⟨(R u71 Z739 71),(R (R Z5372 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1585,Z6751,Z1585,Z1585⟩,⟨Z2489,Z7831,Z2489,Z2489⟩,Z3689⟩,⟨⟨(R Z938 u3 3),(R (R Z5589 u36 36) u100 100),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1908,Z6971,Z1908,Z1908⟩,(R Z2741 u54 54),Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4944,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z985 28),Z5618,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1954,Z7107,Z1954,Z1954⟩,Z2852⟩,⟨⟨(R u7 Z336 7),Z5095,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R (R Z5746 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),Z7389,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z583 76),(R (R Z5276 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1378,Z6111,Z1378,Z1378⟩,⟨Z2339,Z7639,Z2339,Z2339⟩,Z3472⟩,⟨⟨Z798,Z5413,Z798,Z798⟩,⟨(R u1 Z1672 1),Z6824,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u50 Z2586 50) u54 54) u58 58),Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4980,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1021 u92 92),(R (R Z5654 u36 36) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1984 7),Z7197,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2888⟩,⟨⟨(R u71 Z368 71),(R (R Z5135 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R (R Z5787 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2187,Z7461,Z2187,Z2187⟩,(R Z3121 u92 92)⟩,⟨⟨Z652,Z5317,Z652,Z652⟩,⟨(R u28 Z1403 28),Z6342,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2396,Z7719,Z2396,Z2396⟩,Z3569⟩,⟨⟨(R u65 Z851 65),(R (R Z5445 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z6873,Z1743,Z1743⟩,Z2658,Z3823⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5010,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1081,(R (R Z5675 u36 36) u100 100),Z1081,Z1081⟩,⟨(R u71 Z2021 71),Z7247,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2928 u128 128)⟩,⟨⟨Z440,Z5193,Z440,Z440⟩,⟨Z1230,(R (R Z5837 u63 63) u127 127),Z1230,Z1230⟩,⟨Z2236,Z7567,Z2236,Z2236⟩,Z3337⟩,⟨⟨(R Z703 u94 94),(R (R Z5353 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1513 62),Z6682,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2453 u127 127),Z7814,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3645⟩,⟨⟨Z904,Z5481,Z904,Z904⟩,⟨(R (R Z1815 u67 67) u100 100),Z6939,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2697,Z3866⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5055 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1123 u94 94),(R (R Z5702 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2076,Z7278,Z2076,Z2076⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5218,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1288,Z5962,Z1288,Z1288⟩,⟨(R u76 Z2278 76),Z7613,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3390⟩,⟨⟨(R u71 Z746 71),Z5378,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z6780,Z1606,Z1606⟩,⟨(R Z2504 u128 128),Z7840,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3696⟩,⟨⟨Z948,(R (R Z5594 u36 36) u100 100),Z948,Z948⟩,⟨(R Z1919 u69 69),Z6987,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2766 u125 125),Z4919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4950,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z5628,Z989,Z989⟩,⟨Z1962,Z7124,Z1962,Z1962⟩,Z2858⟩,⟨⟨(R u7 Z340 7),Z5117,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),Z5753,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z7423,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5290,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1385,Z6134,Z1385,Z1385⟩,⟨(R Z2346 u125 125),Z7684,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3503⟩,⟨⟨(R u76 Z802 76),(R (R Z5417 u63 63) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1695 65),Z6833,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2623,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4987,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1049 u5 5) u29 29),(R (R Z5660 u36 36) u100 100),(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨(R u7 Z1992 7),Z7216,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u1 Z389 1),Z5148,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,(R (R Z5795 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2198,Z7469,Z2198,Z2198⟩,(R u62 Z3183 62)⟩,⟨⟨Z663,Z5323,Z663,Z663⟩,⟨(R u28 Z1412 28),Z6503,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2405,Z7729,Z2405,Z2405⟩,Z3583⟩,⟨⟨Z859,(R (R (R (R Z5453 u36 36) u63 63) u100 100) u127 127),Z859,Z859⟩,⟨(R (R Z1762 u100 100) u114 114),Z6879,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2663,Z3830⟩⟩,⟨⟨⟨Z267,Z5017,Z267,Z267⟩,⟨Z1088,(R (R Z5683 u36 36) u100 100),Z1088,Z1088⟩,⟨Z2030,Z7261,Z2030,Z2030⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z470 76),Z5199,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,(R (R Z5851 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2240,Z7582,Z2240,Z2240⟩,Z3355⟩,⟨⟨(R u7 Z713 7),(R (R Z5359 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1519 62),Z6702,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2463,Z7821,Z2463,Z2463⟩,Z3663⟩,⟨⟨(R Z913 u114 114),Z5492,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1893 u5 5),Z6944,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R (R Z2713 u100 100) u114 114),Z3875⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5061 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1128 u94 94),(R (R (R (R Z5707 u36 36) u63 63) u100 100) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2081 u100 100),Z7286,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z522 76),Z5237,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1300 28),Z6042,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u76 Z2287 76),Z7621,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3427⟩,⟨⟨Z758,Z5382,Z758,Z758⟩,⟨(R u28 Z1617 28),Z6806,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7845,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3712⟩,⟨⟨Z961,Z5599,Z961,Z961⟩,⟨(R Z1923 u69 69),Z7018,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R Z2771 u125 125),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4955,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,Z5634,Z1000,Z1000⟩,⟨Z1971,Z7153,Z1971,Z1971⟩,(R Z2873 u127 127)⟩,⟨⟨(R u7 Z344 7),Z5123,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5766,Z1182,Z1182⟩,⟨(R (R Z2157 u46 46) u58 58),Z7437,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3071⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5306 u63 63) u127 127),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1390 u92 92),Z6151,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2382 126),Z7702,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3527⟩,⟨⟨Z811,Z5434,Z811,Z811⟩,⟨(R u65 Z1703 65),Z6838,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2642,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4992 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1060 93),(R (R Z5665 u36 36) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1997 7),Z7225,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2911⟩,⟨⟨(R u65 Z418 65),Z5158,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,(R (R Z5810 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2217,Z7480,Z2217,Z2217⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R Z677 u46 46),Z5342,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u93 Z1484 93),Z6603,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2431,Z7793,Z2431,Z2431⟩,Z3611⟩,⟨⟨(R u50 Z879 50),Z5466,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R (R Z1790 u3 3) u36 36),Z6906,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,(R u50 Z2667 50),Z3840⟩⟩,⟨⟨⟨Z286,Z5025,Z286,Z286⟩,⟨(R Z1101 u54 54),(R (R Z5689 u36 36) u100 100),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2054,Z7267,Z2054,Z2054⟩,(R u57 Z2944 57)⟩,⟨⟨(R u76 Z479 76),Z5205,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5868 u63 63) u127 127),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2245,Z7586,Z2245,Z2245⟩,Z3375⟩,⟨⟨(R u7 Z723 7),Z5366,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1580 93),Z6723,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7826,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3671⟩,⟨⟨Z917,(R (R Z5507 u63 63) u127 127),Z917,Z917⟩,⟨Z1899,Z6963,Z1899,Z1899⟩,(R (R Z2718 u100 100) u114 114),Z3879⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5076 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z5724 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z7329,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z535,(R (R Z5246 u63 63) u127 127),Z535,Z535⟩,⟨(R (R Z1336 u92 92) u94 94),Z6075,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2316 u46 46),Z7627,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3452⟩,⟨⟨(R Z780 u12 12),Z5393,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6812,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u121 Z2547 121),Z7850,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩,⟨⟨(R Z968 u67 67),(R (R Z5607 u63 63) u127 127),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1931,Z7030,Z1931,Z1931⟩,(R u126 Z2812 126),Z4933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4940 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z978 28),Z5615,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7065,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2826⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5090 u36 36) u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z7378,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z577 76),(R (R Z5256 u36 36) u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1346 28),Z6094,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2330,Z7634,Z2330,Z2330⟩,Z3469⟩,⟨⟨(R u76 Z795 76),Z5401,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1659,Z6817,Z1659,Z1659⟩,(R (R (R u50 Z2582 50) u54 54) u58 58),Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4964,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1017 u92 92),(R (R Z5651 u63 63) u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1976,Z7191,Z1976,Z1976⟩,Z2878⟩,⟨⟨(R u71 Z365 71),(R (R Z5131 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1204,(R (R Z5782 u63 63) u127 127),Z1204,Z1204⟩,⟨Z2183,Z7454,Z2183,Z2183⟩,Z3105⟩,⟨⟨(R u93 Z641 93),Z5314,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u28 Z1398 28),Z6294,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2391 126),Z7714,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3548⟩,⟨⟨(R u65 Z845 65),(R (R Z5442 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u50 Z1729 50),Z6869,(R u50 Z1729 50),(R u50 Z1729 50)⟩,Z2652,Z3809⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R (R Z4999 u36 36) u100 100),(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨Z1077,(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z7241,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2923⟩,⟨⟨(R u65 Z428 65),Z5188,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1227,(R (R Z5831 u63 63) u127 127),Z1227,Z1227⟩,⟨Z2232,Z7485,Z2232,Z2232⟩,Z3328⟩,⟨⟨Z689,Z5349,Z689,Z689⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6623,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2450 u127 127),Z7809,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3632⟩,⟨⟨Z895,Z5476,Z895,Z895⟩,⟨Z1808,Z6916,Z1808,Z1808⟩,(R u50 Z2679 50),Z3861⟩⟩,⟨⟨⟨Z292,Z5052,Z292,Z292⟩,⟨Z1114,(R (R Z5699 u36 36) u100 100),Z1114,Z1114⟩,⟨Z2070,Z7274,Z2070,Z2070⟩,(R u121 Z2951 121)⟩,⟨⟨Z485,Z5211,Z485,Z485⟩,⟨(R u121 Z1277 121),Z5923,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2272 76),Z7609,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3385⟩,⟨⟨(R u71 Z740 71),Z5373,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1590 93),Z6753,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2491,Z7834,Z2491,Z2491⟩,Z3690⟩,⟨⟨(R Z940 u3 3),(R (R Z5590 u36 36) u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1909,Z6981,Z1909,Z1909⟩,(R Z2744 u54 54),Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4945,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,Z5621,Z986,Z986⟩,⟨Z1959,Z7117,Z1959,Z1959⟩,Z2854⟩,⟨⟨(R u7 Z337 7),(R (R Z5101 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5748,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z7393,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z585 76),Z5277,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1379,Z6114,Z1379,Z1379⟩,⟨(R Z2342 u125 125),Z7665,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3475⟩,⟨⟨Z799,(R (R Z5414 u63 63) u127 127),Z799,Z799⟩,⟨(R u65 Z1689 65),Z6827,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2613,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4981,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1022 u92 92),(R (R Z5656 u36 36) u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1986 7),Z7198,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2897⟩,⟨⟨(R u71 Z369 71),(R (R Z5136 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,(R (R Z5788 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2188,Z7464,Z2188,Z2188⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z653,Z5318,Z653,Z653⟩,⟨(R u28 Z1405 28),Z6359,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2401,Z7723,Z2401,Z2401⟩,Z3570⟩,⟨⟨(R u65 Z853 65),(R (R Z5446 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z6875,Z1756,Z1756⟩,Z2660,Z3826⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z5011 u63 63) u127 127),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1082,(R (R Z5676 u36 36) u100 100),Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z7257,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2929 u128 128)⟩,⟨⟨Z450,Z5195,Z450,Z450⟩,⟨Z1231,(R (R Z5846 u63 63) u127 127),Z1231,Z1231⟩,⟨Z2237,Z7576,Z2237,Z2237⟩,Z3351⟩,⟨⟨(R Z704 u94 94),(R (R Z5354 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 Z1515 62),Z6683,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2454,Z7817,Z2454,Z2454⟩,Z3647⟩,⟨⟨Z907,Z5484,Z907,Z907⟩,⟨(R (R Z1816 u67 67) u100 100),Z6941,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2699,Z3868⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5056 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1124 u94 94),(R (R (R (R Z5704 u36 36) u63 63) u100 100) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2077 u100 100),Z7282,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5221 u63 63) u127 127),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u28 Z1289 28),Z5970,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2280,Z7615,Z2280,Z2280⟩,Z3422⟩,⟨⟨(R u71 Z748 71),Z5379,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u28 Z1611 28),Z6791,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2505 u128 128),Z7842,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3707⟩,⟨⟨Z950,(R (R Z5595 u36 36) u100 100),Z950,Z950⟩,⟨(R Z1920 u69 69),Z6988,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2767 u125 125),(R (R Z4920 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4951 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z990 28),Z5630,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1965,Z7127,Z1965,Z1965⟩,Z2863⟩,⟨⟨(R u7 Z341 7),Z5118,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z5759,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2131,Z7433,Z2131,Z2131⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5291 u63 63) u127 127),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1386,Z6139,Z1386,Z1386⟩,⟨(R Z2347 u125 125),Z7685,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3505⟩,⟨⟨(R u76 Z803 76),(R (R Z5431 u36 36) u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1698 65),Z6834,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2632,Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4988,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1051 93),(R (R Z5661 u36 36) u100 100),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1993 7),Z7219,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u1 Z392 1),Z5150,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1219,Z5798,Z1219,Z1219⟩,⟨Z2207,Z7470,Z2207,Z2207⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨Z669,(R (R Z5326 u63 63) u127 127),Z669,Z669⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6526,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2408,Z7777,Z2408,Z2408⟩,Z3585⟩,⟨⟨Z864,Z5459,Z864,Z864⟩,⟨(R (R Z1764 u100 100) u114 114),Z6881,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2664,Z3833⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5018,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1093,(R (R Z5684 u36 36) u100 100),Z1093,Z1093⟩,⟨Z2044,Z7264,Z2044,Z2044⟩,(R u57 Z2940 57)⟩,⟨⟨Z476,Z5200,Z476,Z476⟩,⟨(R u57 Z1239 57),(R (R Z5852 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z7583,Z2241,Z2241⟩,Z3357⟩,⟨⟨(R u7 Z714 7),(R (R Z5360 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1520 62),Z6710,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2472,Z7822,Z2472,Z2472⟩,Z3665⟩,⟨⟨(R Z914 u114 114),(R (R Z5493 u63 63) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1894 u5 5),Z6945,(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R (R Z2715 u100 100) u114 114),Z3876⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5072 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5715,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u100 100),Z7288,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z525 76),Z5238,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1302 28),Z6058,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2289 u100 100),Z7622,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3428⟩,⟨⟨Z762,Z5388,Z762,Z762⟩,⟨(R u28 Z1623 28),Z6807,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7846,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3713⟩,⟨⟨(R Z964 u67 67),Z5601,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1924,Z7021,Z1924,Z1924⟩,(R u126 Z2800 126),(R (R Z4925 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4956,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z5636,Z1002,Z1002⟩,⟨Z1972,Z7154,Z1972,Z1972⟩,Z2874⟩,⟨⟨(R u71 Z361 71),(R (R Z5126 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1193,(R (R Z5767 u63 63) u127 127),Z1193,Z1193⟩,⟨(R (R Z2159 u46 46) u58 58),Z7440,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u28 Z3080 28)⟩,⟨⟨Z599,Z5308,Z599,Z599⟩,⟨(R Z1391 u92 92),Z6158,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2384 126),Z7705,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3531⟩,⟨⟨(R u1 Z817 1),Z5435,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z6857,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2643,Z3803⟩⟩,⟨⟨⟨Z87,(R (R Z4993 u36 36) u100 100),Z87,Z87⟩,⟨(R u93 Z1064 93),(R (R Z5667 u36 36) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2007 71),Z7227,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2914⟩,⟨⟨(R u65 Z421 65),Z5163,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1223,(R (R Z5813 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2221,Z7481,Z2221,Z2221⟩,Z3317⟩,⟨⟨(R Z678 u46 46),Z5343,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u93 Z1485 93),Z6607,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2434,Z7801,Z2434,Z2434⟩,Z3613⟩,⟨⟨(R u50 Z882 50),Z5468,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R Z1791 u3 3),Z6909,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u50 Z2668 50),Z3854⟩⟩,⟨⟨⟨Z287,Z5034,Z287,Z287⟩,⟨(R Z1102 u54 54),(R (R Z5690 u36 36) u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2055 u36 36),Z7269,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z480 76),Z5206,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1270 121),(R (R Z5870 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z7587,Z2248,Z2248⟩,Z3378⟩,⟨⟨(R u7 Z725 7),Z5369,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1581 93),Z6725,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2481,Z7827,Z2481,Z2481⟩,Z3672⟩,⟨⟨Z922,(R (R Z5508 u63 63) u127 127),Z922,Z922⟩,⟨Z1902,Z6967,Z1902,Z1902⟩,Z2719,Z3881⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5085,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5728,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z7346,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z545 u67 67),(R (R Z5248 u36 36) u100 100),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6082,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2318 u46 46),Z7628,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3454⟩,⟨⟨(R Z783 u12 12),(R (R Z5396 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6813,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z7851,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩,⟨⟨(R Z969 u67 67),Z5608,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1937,Z7032,Z1937,Z1937⟩,(R u126 Z2813 126),Z4934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4941,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z979 28),(R (R Z5616 u63 63) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1951,Z7074,Z1951,Z1951⟩,(R Z2849 u63 63)⟩,⟨⟨Z334,Z5092,Z334,Z334⟩,⟨(R u71 Z1158 71),Z5743,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z7382,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z579 76),(R (R (R (R Z5257 u36 36) u63 63) u100 100) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1347 28),Z6098,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2334,Z7636,Z2334,Z2334⟩,Z3470⟩,⟨⟨(R u76 Z796 76),(R (R Z5402 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1663 1),Z6818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u50 Z2584 50) u58 58),Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4965 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1018 u92 92),(R (R Z5652 u63 63) u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1977,Z7194,Z1977,Z1977⟩,Z2884⟩,⟨⟨(R u71 Z366 71),(R (R Z5133 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1205,Z5784,Z1205,Z1205⟩,⟨Z2185,Z7457,Z2185,Z2185⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u93 Z644 93),(R (R Z5315 u36 36) u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u28 Z1399 28),Z6306,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 Z2393 126),Z7715,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3550⟩,⟨⟨(R u65 Z847 65),(R (R Z5443 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u50 Z1732 50),Z6871,(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z2655,Z3818⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),(R (R Z5000 u36 36) u100 100),(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨Z1078,(R (R Z5672 u36 36) u100 100),Z1078,Z1078⟩,⟨(R u71 Z2018 71),Z7243,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2925 u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z5189 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1228,(R (R Z5834 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2234,Z7499,Z2234,Z2234⟩,Z3331⟩,⟨⟨(R Z701 u94 94),Z5350,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6627,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2451 u127 127),Z7812,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3642⟩,⟨⟨Z901,Z5479,Z901,Z901⟩,⟨(R (R Z1813 u67 67) u100 100),Z6931,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u50 Z2681 50),Z3862⟩⟩,⟨⟨⟨Z293,(R (R Z5053 u63 63) u127 127),Z293,Z293⟩,⟨Z1115,(R (R Z5700 u36 36) u100 100),Z1115,Z1115⟩,⟨Z2071,Z7275,Z2071,Z2071⟩,(R u121 Z2952 121)⟩,⟨⟨Z491,Z5213,Z491,Z491⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5954,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2274,Z7610,Z2274,Z2274⟩,Z3386⟩,⟨⟨(R u71 Z742 71),Z5374,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1591 93),Z6761,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2501 u128 128),Z7838,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3691⟩,⟨⟨(R Z942 u3 3),(R (R Z5591 u36 36) u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1911,Z6983,Z1911,Z1911⟩,Z2755,(R (R Z4909 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4948,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z987 28),Z5623,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1960,Z7119,Z1960,Z1960⟩,Z2855⟩,⟨⟨(R u7 Z338 7),(R (R Z5115 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R (R Z5749 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z7416,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z587 76),(R (R Z5284 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1381,Z6118,Z1381,Z1381⟩,⟨(R Z2344 u125 125),Z7672,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3491⟩,⟨⟨Z800,Z5415,Z800,Z800⟩,⟨(R u65 Z1692 65),Z6831,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2619,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4983,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5658 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z7200,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z5137 u36 36) u63 63) u100 100) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1213,Z5792,Z1213,Z1213⟩,⟨Z2189,Z7465,Z2189,Z2189⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z654,Z5319,Z654,Z654⟩,⟨(R u28 Z1407 28),Z6419,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2402,Z7727,Z2402,Z2402⟩,Z3581⟩,⟨⟨(R u65 Z854 65),(R (R Z5447 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6877,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2661,Z3827⟩⟩,⟨⟨⟨Z247,Z5014,Z247,Z247⟩,⟨Z1084,(R (R Z5678 u36 36) u100 100),Z1084,Z1084⟩,⟨(R u71 Z2023 71),Z7258,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2930 u128 128)⟩,⟨⟨Z459,Z5197,Z459,Z459⟩,⟨Z1232,Z5848,Z1232,Z1232⟩,⟨Z2238,Z7580,Z2238,Z2238⟩,Z3352⟩,⟨⟨(R u7 Z707 7),(R (R Z5356 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1516 62),Z6694,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2459,Z7818,Z2459,Z2459⟩,Z3649⟩,⟨⟨Z911,(R (R Z5487 u63 63) u127 127),Z911,Z911⟩,⟨Z1871,Z6942,Z1871,Z1871⟩,Z2701,Z3873⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5057,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1126 u94 94),(R (R Z5705 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2078 u100 100),Z7283,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5235 u36 36) u100 100),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u28 Z1290 28),Z6030,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u76 Z2281 76),Z7616,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3424⟩,⟨⟨(R u71 Z749 71),Z5380,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u28 Z1612 28),Z6793,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2506 u128 128),Z7843,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3708⟩,⟨⟨Z952,(R (R Z5596 u36 36) u100 100),Z952,Z952⟩,⟨(R Z1921 u69 69),Z6991,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R Z2769 u125 125),Z4921⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4953,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z997,(R (R Z5631 u63 63) u127 127),Z997,Z997⟩,⟨Z1966,Z7149,Z1966,Z1966⟩,Z2864⟩,⟨⟨(R u7 Z342 7),Z5119,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R (R Z5760 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2138,Z7435,Z2138,Z2138⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5296,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1388 u92 92),Z6142,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2377 126),Z7700,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3519⟩,⟨⟨Z804,Z5432,Z804,Z804⟩,⟨(R u65 Z1700 65),Z6835,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2635,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4989,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1054 93),(R (R (R (R Z5662 u36 36) u63 63) u100 100) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1995 7),Z7223,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2908⟩,⟨⟨(R u1 Z398 1),Z5153,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1220,(R (R Z5801 u63 63) u127 127),Z1220,Z1220⟩,⟨Z2212,Z7473,Z2212,Z2212⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z675 u46 46),(R (R Z5340 u36 36) u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z6583,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨Z2428,Z7778,Z2428,Z2428⟩,Z3586⟩,⟨⟨(R u50 Z873 50),Z5460,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R (R Z1787 u3 3) u36 36),Z6883,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z2665,Z3835⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5019,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1098 u54 54),(R (R (R (R Z5686 u36 36) u63 63) u100 100) u127 127),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z2052 u36 36),Z7265,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u76 Z477 76),Z5201,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1251 57),(R (R Z5865 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2242,Z7584,Z2242,Z2242⟩,Z3372⟩,⟨⟨(R u7 Z716 7),(R (R Z5361 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z6718,Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),Z7823,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3668⟩,⟨⟨(R Z915 u114 114),(R (R Z5502 u63 63) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1897 u5 5),Z6954,(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R (R Z2716 u100 100) u114 114),Z3877⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5073,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z7289,Z2083,Z2083⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 Z526 76),Z5240,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1313 u58 58),Z6066,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2295,Z7624,Z2295,Z2295⟩,Z3430⟩,⟨⟨Z774,(R (R Z5389 u63 63) u127 127),Z774,Z774⟩,⟨(R Z1630 u64 64),Z6810,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u57 Z2518 57),Z7847,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3719⟩,⟨⟨(R Z966 u67 67),Z5603,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1925,Z7024,Z1925,Z1925⟩,(R u126 Z2806 126),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4957,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R (R Z5637 u63 63) u127 127),Z1008,Z1008⟩,⟨Z1973,Z7157,Z1973,Z1973⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z362 71),(R (R Z5127 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,Z5770,Z1195,Z1195⟩,⟨(R (R Z2161 u46 46) u58 58),Z7441,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u28 Z3081 28)⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R (R Z5309 u63 63) u127 127),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R Z1392 u92 92),Z6159,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2386 126),Z7708,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3534⟩,⟨⟨(R u1 Z823 1),Z5436,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z6858,Z1706,Z1706⟩,Z2645,Z3805⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4995 u36 36) u100 100),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R u93 Z1067 93),(R (R Z5668 u36 36) u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2010 71),Z7237,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2916⟩,⟨⟨(R u65 Z422 65),(R (R Z5164 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R (R Z5815 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2222,Z7482,Z2222,Z2222⟩,Z3320⟩,⟨⟨Z679,Z5344,Z679,Z679⟩,⟨(R u93 Z1487 93),Z6611,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2438,Z7802,Z2438,Z2438⟩,Z3615⟩,⟨⟨Z885,Z5469,Z885,Z885⟩,⟨Z1802,Z6910,Z1802,Z1802⟩,(R u50 Z2670 50),Z3858⟩⟩,⟨⟨⟨Z288,(R (R Z5035 u63 63) u127 127),Z288,Z288⟩,⟨Z1103,(R (R Z5691 u36 36) u100 100),Z1103,Z1103⟩,⟨Z2058,Z7271,Z2058,Z2058⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z481 76),(R (R Z5207 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1271 121),(R (R Z5871 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,Z7601,Z2254,Z2254⟩,Z3380⟩,⟨⟨(R u71 Z733 71),Z5370,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1582 93),Z6726,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2485,Z7828,Z2485,Z2485⟩,Z3675⟩,⟨⟨Z926,(R (R Z5587 u36 36) u100 100),Z926,Z926⟩,⟨Z1903,Z6968,Z1903,Z1903⟩,Z2735,Z4904⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5086,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z5730,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),Z7349,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3018⟩,⟨⟨(R u76 Z573 76),(R (R Z5249 u36 36) u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1339 u94 94),Z6083,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2320 u46 46),Z7630,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3455⟩,⟨⟨(R u76 Z785 76),Z5398,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6814,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2550 121),Z7852,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3738⟩,⟨⟨Z970,Z5610,Z970,Z970⟩,⟨(R (R Z1945 u46 46) u54 54),Z7033,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z2818 126),Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4942,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u28 Z984 28),Z5617,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1952,Z7088,Z1952,Z1952⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z335 7),Z5093,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z5744,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z7388,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z581 76),(R (R Z5267 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1349 28),Z6110,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2336,Z7638,Z2336,Z2336⟩,Z3471⟩,⟨⟨(R u76 Z797 76),(R (R Z5411 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1666 1),Z6823,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R u50 Z2585 50) u54 54) u58 58),Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4979 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1020 u92 92),(R (R Z5653 u36 36) u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1981 7),Z7195,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2885⟩,⟨⟨(R u71 Z367 71),(R (R Z5134 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1206,(R (R Z5785 u63 63) u127 127),Z1206,Z1206⟩,⟨Z2186,Z7458,Z2186,Z2186⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R Z647 u69 69),Z5316,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u28 Z1401 28),Z6318,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2394 126),Z7717,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3566⟩,⟨⟨(R u65 Z849 65),(R (R Z5444 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u36 36),Z6872,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2656,Z3820⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R (R Z5001 u36 36) u63 63) u100 100) u127 127),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1079,(R (R Z5673 u36 36) u100 100),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z7244,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2926 u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z5192 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1229,(R (R Z5836 u63 63) u127 127),Z1229,Z1229⟩,⟨Z2235,Z7562,Z2235,Z2235⟩,Z3335⟩,⟨⟨(R Z702 u94 94),(R (R Z5351 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6679,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2452 u127 127),Z7813,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3644⟩,⟨⟨Z902,(R (R Z5480 u63 63) u127 127),Z902,Z902⟩,⟨(R (R Z1814 u67 67) u100 100),Z6935,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2684,Z3863⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5054,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1121,(R (R (R (R Z5701 u36 36) u63 63) u100 100) u127 127),Z1121,Z1121⟩,⟨Z2072,Z7277,Z2072,Z2072⟩,(R u121 Z2953 121)⟩,⟨⟨Z493,Z5215,Z493,Z493⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5958,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u76 Z2275 76),Z7612,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3388⟩,⟨⟨(R u71 Z745 71),Z5375,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u127 127),Z6762,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2503 u128 128),Z7839,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3692⟩,⟨⟨Z945,(R (R Z5593 u36 36) u100 100),Z945,Z945⟩,⟨Z1914,Z6985,Z1914,Z1914⟩,Z2764,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4949,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z988 28),(R (R Z5624 u63 63) u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1961,Z7121,Z1961,Z1961⟩,Z2857⟩,⟨⟨(R u7 Z339 7),Z5116,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R (R Z5752 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z7421,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z590 76),Z5288,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1384,Z6126,Z1384,Z1384⟩,⟨(R Z2345 u125 125),Z7683,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3498⟩,⟨⟨(R u76 Z801 76),(R (R Z5416 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1694 65),Z6832,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2620,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4984,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1044 u5 5) u29 29),(R (R Z5659 u36 36) u100 100),(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨(R u7 Z1990 7),Z7201,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z386,Z5144,Z386,Z386⟩,⟨Z1215,Z5794,Z1215,Z1215⟩,⟨Z2194,Z7467,Z2194,Z2194⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z660,Z5320,Z660,Z660⟩,⟨(R u28 Z1409 28),Z6463,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2403,Z7728,Z2403,Z2403⟩,Z3582⟩,⟨⟨(R u65 Z856 65),(R (R Z5452 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6878,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2662,Z3829⟩⟩,⟨⟨⟨Z265,Z5016,Z265,Z265⟩,⟨Z1087,(R (R (R (R Z5679 u36 36) u63 63) u100 100) u127 127),Z1087,Z1087⟩,⟨Z2024,Z7260,Z2024,Z2024⟩,(R u57 Z2938 57)⟩,⟨⟨(R u76 Z469 76),Z5198,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1234,(R (R Z5849 u63 63) u127 127),Z1234,Z1234⟩,⟨Z2239,Z7581,Z2239,Z2239⟩,Z3353⟩,⟨⟨(R u7 Z710 7),(R (R Z5358 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1518 62),Z6695,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2461,Z7820,Z2461,Z2461⟩,Z3651⟩,⟨⟨(R Z912 u114 114),Z5490,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1879,Z6943,Z1879,Z1879⟩,Z2710,Z3874⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5060,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1127 u94 94),(R (R (R (R Z5706 u36 36) u63 63) u100 100) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2079 u100 100),Z7284,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5236,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u28 Z1299 28),Z6035,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u76 Z2284 76),Z7620,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3425⟩,⟨⟨(R u71 Z751 71),(R (R Z5381 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,Z6804,Z1614,Z1614⟩,⟨Z2507,Z7844,Z2507,Z2507⟩,Z3710⟩,⟨⟨Z958,(R (R (R (R Z5597 u36 36) u63 63) u100 100) u127 127),Z958,Z958⟩,⟨(R Z1922 u69 69),Z7017,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R Z2770 u125 125),Z4922⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4954 u36 36) u100 100),Z35,Z35⟩,⟨Z999,Z5633,Z999,Z999⟩,⟨Z1968,Z7150,Z1968,Z1968⟩,(R Z2872 u127 127)⟩,⟨⟨(R u7 Z343 7),Z5120,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z5764,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z7436,Z2145,Z2145⟩,(R Z3069 u127 127)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5297 u63 63) u127 127),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1389 u92 92),Z6150,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2380 126),Z7701,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩,⟨⟨Z808,Z5433,Z808,Z808⟩,⟨(R u65 Z1701 65),Z6837,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2637,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4990 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1058 93),(R (R Z5663 u36 36) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1996 7),Z7224,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2910⟩,⟨⟨(R u65 Z415 65),(R (R Z5156 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1221,Z5807,Z1221,Z1221⟩,⟨Z2216,Z7479,Z2216,Z2216⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z676 u46 46),Z5341,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6594,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2429,Z7792,Z2429,Z2429⟩,Z3587⟩,⟨⟨(R u50 Z877 50),(R (R Z5463 u63 63) u127 127),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R (R Z1788 u3 3) u36 36),Z6902,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2666,Z3837⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5020 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1100 u54 54),(R (R Z5688 u36 36) u100 100),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2053 u36 36),Z7266,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u76 Z478 76),Z5204,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1265 121),(R (R Z5867 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,Z7585,Z2243,Z2243⟩,Z3373⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5362 u36 36) u63 63) u100 100) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u29 29),Z6720,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7824,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3670⟩,⟨⟨(R Z916 u114 114),(R (R Z5505 u63 63) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1898,Z6960,Z1898,Z1898⟩,(R Z2717 u100 100),Z3878⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5075,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z5717,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z7300,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 Z529 76),Z5245,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1322,Z6071,Z1322,Z1322⟩,⟨Z2310,Z7625,Z2310,Z2310⟩,Z3443⟩,⟨⟨(R Z779 u12 12),Z5390,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1640,Z6811,Z1640,Z1640⟩,⟨(R u121 Z2544 121),Z7849,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3733⟩,⟨⟨(R Z967 u67 67),Z5606,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1928,Z7028,Z1928,Z1928⟩,(R u126 Z2807 126),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4958,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,Z5648,Z1009,Z1009⟩,⟨Z1974,Z7166,Z1974,Z1974⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z5128 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R (R Z5773 u63 63) u127 127),Z1197,Z1197⟩,⟨(R (R Z2162 u46 46) u58 58),Z7443,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u93 Z628 93),(R (R Z5311 u63 63) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u28 Z1395 28),Z6166,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2388 126),Z7712,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3545⟩,⟨⟨(R u65 Z840 65),Z5439,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z6861,Z1712,Z1712⟩,Z2646,Z3806⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z4997 u36 36) u100 100),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R Z1072 u69 69),(R (R Z5669 u36 36) u100 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2012 71),Z7239,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2917⟩,⟨⟨(R u65 Z424 65),(R (R Z5171 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1225,(R (R Z5816 u63 63) u127 127),Z1225,Z1225⟩,⟨Z2223,Z7483,Z2223,Z2223⟩,Z3321⟩,⟨⟨Z680,Z5345,Z680,Z680⟩,⟨(R u93 Z1490 93),Z6615,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2440,Z7806,Z2440,Z2440⟩,Z3619⟩,⟨⟨Z891,Z5471,Z891,Z891⟩,⟨Z1803,Z6911,Z1803,Z1803⟩,Z2671,Z3859⟩⟩,⟨⟨⟨Z289,Z5040,Z289,Z289⟩,⟨Z1105,(R (R (R (R Z5692 u36 36) u63 63) u100 100) u127 127),Z1105,Z1105⟩,⟨Z2059,Z7272,Z2059,Z2059⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u76 Z482 76),Z5209,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5872 u63 63) u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2269,Z7605,Z2269,Z2269⟩,Z3382⟩,⟨⟨(R u71 Z736 71),Z5371,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1584,Z6729,Z1584,Z1584⟩,⟨Z2487,Z7829,Z2487,Z2487⟩,Z3677⟩,⟨⟨Z935,(R (R Z5588 u36 36) u100 100),Z935,Z935⟩,⟨Z1905,Z6969,Z1905,Z1905⟩,(R Z2740 u54 54),Z4905⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5087 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5731 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z7373,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z574 76),(R (R Z5251 u36 36) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6087,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2325,Z7631,Z2325,Z2325⟩,Z3456⟩,⟨⟨Z788,Z5399,Z788,Z788⟩,⟨(R (R Z1656 u94 94) u128 128),Z6815,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 Z2551 121),Z3739⟩,⟨⟨(R u28 Z972 28),Z5612,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7046,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2821 u114 114),(R (R Z4936 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24197 ok24197)
