import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s37540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 7969930293024530235454) (lf 57349)) (node (lf 12819095703) (lf 15301927012) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028272) (lf 125357211287616) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005191840) (lf 828743704692031500) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 221195) (lf 3227993) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 10469720092) (lf 1368103) (lf 1368103)) (node (lf 1908935) (lf 17046683734) (lf 1908935) (lf 1908935)) (node (lf 15638257893) (lf 7674521155976508391444) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805715081) (lf 85770967367708) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488437388) (lf 139646433181736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 134702523645972) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 6051252716781923729434) (lf 958549) (lf 958549))) (node (node (lf 14564139169) (lf 1116994971229945914) (lf 14564139169) (lf 14564139169)) (node (lf 12819161239) (lf 1026937269984591924) (lf 12819161239) (lf 12819161239)) (node (lf 104576584825608357357895706) (lf 122058139672670) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067201) (lf 8191327236412815376420) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 10805829789) (lf 918820090991149084) (lf 10805829789) (lf 10805829789)) (node (lf 9445602264933595545776) (lf 1117004865827717196) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 59930162520101) (lf 6272586616372495335436) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 112711552868493) (lf 3391845) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112241161) (lf 1008900880973791272) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638077577) (lf 136354475212896) (lf 15638077577) (lf 15638077577)) (node (lf 1941613) (lf 8191102047635353419796) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 9060433960) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 11543150636) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 1103492970118201376) (lf 5839167571) (lf 5839167571)) (node (lf 2089207) (lf 7453277323980437848090) (lf 2089207) (lf 2089207))) (node (node (lf 6862900449933387776138) (lf 112156226453515) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11585104751532957909034) (lf 1035951066443415604) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304989) (lf 1103512764146368586) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 8560081977201117233194) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624773776) (lf 1008892084880834588) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235375299) (lf 1008922871206723668) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 828753600296828940) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647215) (lf 3359091) (lf 647215) (lf 647215)) (node (lf 12550774955) (lf 1026922976333217832) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140365) (lf 1103472077786349576) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718439) (lf 8559982887014198624278) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537312389) (lf 1026915279751708683) (lf 10537312389) (lf 10537312389)) (node (lf 864788446912544912) (lf 9371900847131911159852) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916693) (lf 1103509463061299236) (lf 14295916693) (lf 14295916693)) (node (lf 1007725) (lf 828759099197227040) (lf 1007725) (lf 1007725))) (node (node (lf 86322065875085) (lf 1117009264881107028) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559213) (lf 112162668904506) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424395685918) (lf 6272586614173472079880) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195157) (lf 8560181059691454447664) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 8265060165114212745244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369674885) (lf 126450683035734) (lf 15369674885) (lf 15369674885)) (node (lf 131407143297191) (lf 999900281742016524) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068532859376786243596) (lf 1117004865827602472) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376005711) (lf 1103472078054785036) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 1071957876451164182) (lf 811059) (lf 811059))) (node (node (lf 12416376981) (lf 1105972) (lf 12416376981) (lf 12416376981)) (node (lf 1387172460461703204) (lf 918836583665713204) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769431) (lf 1103503965905731626) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 8560036937906308562980) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846487) (lf 139646433148939) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117051) (lf 9372062984415078187066) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 972878683709308936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 1044943977549987910) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548869) (lf 3309867) (lf 8191327255104513048646) (lf 548869)) (node (lf 1318945) (lf 1144039658738401380) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 954875277229064268) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859683) (lf 7674512144379207122956) (lf 1859683) (lf 1859683))) (node (node (lf 1269899) (lf 3440987) (lf 1269899) (lf 1269899)) (node (lf 10847144904496058220550) (lf 125354795368476) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027382921) (lf 15033172058) (lf 14027382921) (lf 14027382921)) (node (lf 16040960227) (lf 6125012668180596998164) (lf 16040960227) (lf 16040960227))) (node (node (lf 14027071633) (lf 1026906483658555399) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 15301640232) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 1103472078725873686) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007253) (lf 7305631313796454940698) (lf 2007253) (lf 2007253))) (node (node (lf 972878685320429716) (lf 105562176667712) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 855785096216887446) (lf 6040502324) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510321755) (lf 1103490773108179006) (lf 6510321755) (lf 6510321755)) (node (lf 1157564758855778496) (lf 8560081975002093977638) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 15100813471) (lf 1008892084880736284) (lf 15100813471) (lf 15100813471)) (node (lf 9445602263833815416992) (lf 9150593979034708475980) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13134604257418382426148) (lf 7453178237092054122508) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 112711552966797) (lf 3539301) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 1144008871808172072) (lf 57727649128457) (lf 57727649128457)) (node (lf 99739700883462732043010058) (lf 136354743648356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941733) (lf 7674737328758622568468) (lf 1941733) (lf 1941733))) (node (node (lf 14161240211) (lf 1105960) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 102266124582956) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1103509462792863776) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 7453340374375221149722) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1286173) (lf 1117004866834595916) (lf 1286173) (lf 1286173)) (node (lf 105016045559963) (lf 15301640244) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008927826794610844) (lf 1103503968992739416) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3293449) (lf 8560181056392919564330) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 837755298638151708) (lf 2886000675) (lf 2886000675)) (node (lf 14295867587) (lf 8412724220483030745172) (lf 14295867587) (lf 14295867587)) (node (lf 128108608643271) (lf 7305676342096147333132) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (node (lf 6862972516324592599178) (lf 918839882200645672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432139) (lf 134702523547656) (lf 14027432139) (lf 14027432139)) (node (lf 17114718383) (lf 828752501456273430) (lf 17114718383) (lf 17114718383))) (node (node (lf 954848892909928580) (lf 105562176487476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105564995960976) (lf 1144008871808516140) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106587207) (lf 134702523793446) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105589) (lf 999900283084193824) (lf 2105589) (lf 2105589))) (node (node (lf 88521223348365) (lf 123154362794070) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 9371900854828492554298) (lf 1564735) (lf 1564735)) (node (lf 139653010940110) (lf 7969732104954111623176) (lf 139653010940110) (lf 139653010940110)) (node (lf 3227927) (lf 8781587024572645507120) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3293521) (lf 1368199) (lf 1368199)) (node (lf 55528357437477) (lf 954848888681562140) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687948871) (lf 1026943867054456918) (lf 56630687948871) (lf 56630687948871)) (node (lf 8781695141208057757862) (lf 8191210129628363997196) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 3539325) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 14227767336) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 792710508485935116) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 7674737329858134196246) (lf 2007267) (lf 2007267))) (node (node (lf 14563942551) (lf 139647037456436) (lf 14563942551) (lf 14563942551)) (node (lf 12819308723) (lf 918839882200645684) (lf 12819308723) (lf 12819308723)) (node (lf 15101272277) (lf 1103490772168654896) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544365527102) (lf 828759099465662500) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4228112411) (lf 737291) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117039) (lf 112163071557696) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025212113) (lf 8191210127429340741640) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 972891881070067792) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3522861) (lf 8781695123058330501190) (lf 548875)) (node (lf 35736342732817) (lf 1144040758250029158) (lf 35736342732817) (lf 35736342732817)) (node (lf 141300197744817) (lf 9150539935839179931724) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876195) (lf 8781316788803793485836) (lf 1876195) (lf 1876195))) (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503515811) (lf 136349911810076) (lf 15503515811) (lf 15503515811)) (node (lf 1777873) (lf 15435874394) (lf 1777873) (lf 1777873)) (node (lf 16040878251) (lf 8559982885914686996500) (lf 16040878251) (lf 16040878251))) (node (node (lf 1543675923) (lf 1144000076319801372) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 1144040757645852712) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573325) (lf 1103509462121775126) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147479) (lf 8560027925209495666714) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 1026926274868150283) (lf 1269787) (lf 1269787)) (node (lf 1107989974287171734) (lf 136347495612468) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510321749) (lf 1103500669249847366) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 936849888703545382) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 15100813469) (lf 7527046286976412385308) (lf 15100813469) (lf 15100813469)) (node (lf 1630403) (lf 136353133035596) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 8781343810401557757964) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980775231620) (lf 3309929) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90067113590792198824411146) (lf 6040223784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980291) (lf 9372063008604333998182) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 7969930269934786052116) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004465157) (lf 139647037456424) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416622125) (lf 7822338316140471222316) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972369429) (lf 792723702625468452) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854497302812360920) (lf 8191264180520473935898) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18143888187405) (lf 116554273030155) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221098) (lf 16643981364) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701911) (lf 5460866824533992112136) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 909828291610361904) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 11476967587) (lf 864776896402423836) (lf 11476967587) (lf 11476967587)) (node (lf 1876173) (lf 125358553464916) (lf 1876173) (lf 1876173)) (node (lf 131407277777063) (lf 8560054939110678544396) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433739) (lf 3449251) (lf 1433739) (lf 1433739)) (node (lf 24741897609229) (lf 12885426216) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 1103496267042521096) (lf 13758980237) (lf 13758980237)) (node (lf 1007735) (lf 7674611229068567592982) (lf 1007735) (lf 1007735))) (node (node (lf 1252047976952643590) (lf 116553870114827) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 3557187619) (lf 8412724198492798189612) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 1103496269055787046) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007277) (lf 8560181050895361425440) (lf 2007277) (lf 2007277))) (node (node (lf 6936696433977169445004) (lf 125351037157387) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823350956063) (lf 12482986042) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621381278) (lf 7969741112153366380552) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162395) (lf 909831590682116158) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188959098322862084) (lf 3424597) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125905692565667) (lf 116558702215196) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504854511622) (lf 1144037459110920278) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1908841) (lf 7674755338759085572108) (lf 1908841) (lf 1908841))) (node (node (lf 5435957257) (lf 3441023) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 125351037157416) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 1103496267310956556) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 7674755344256643710998) (lf 2023603) (lf 2023603))) (node (node (lf 10805747849) (lf 954865381221548043) (lf 10805747849) (lf 10805747849)) (node (lf 12819308695) (lf 954875276826345524) (lf 12819308695) (lf 12819308695)) (node (lf 16711950553) (lf 1103503966308384816) (lf 16711950553) (lf 16711950553)) (node (lf 140204310388927) (lf 8560081973902582349860) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375858207) (lf 139646433181707) (lf 6375858207) (lf 6375858207)) (node (lf 17114325179) (lf 9371900858127027437632) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490641) (lf 8781650052977196253192) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 999917876880851032) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 8560289168072744091736) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 17046757502) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115288670369) (lf 1117004865827684428) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 7674521151578461880332) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017453136398098442) (lf 3440993) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 22542605918217) (lf 864785690750451752) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777801) (lf 8486529217773582450784) (lf 1777801) (lf 1777801)) (node (lf 130857723248810) (lf 7305631310497920057364) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10134659219) (lf 105557411561483) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 918828887084269612) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 1103478676466827296) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114800375) (lf 6494019610548032061466) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590957989897410068490) (lf 1144019867529101376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2039993) (lf 737332) (lf 2039993) (lf 2039993)) (node (lf 6241820701) (lf 1103496271471706186) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 1071957877524906022) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3309887) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 9150359765465805717532) (lf 12953329809) (lf 12953329809)) (node (lf 13624729795) (lf 1035944469373567060) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 7305631306099873546252) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 253963) (lf 3285391) (lf 253963) (lf 253963)) (node (lf 102816082665643) (lf 139646432870440) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132727140427) (lf 1103463281693196296) (lf 51132727140427) (lf 51132727140427)) (node (lf 1648378493358686254) (lf 5903651740395191353366) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10182981046450943836164) (lf 94563771711499) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11215841098488869093392) (lf 9371864818334892130348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486623764) (lf 1103492970386636836) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445854496202495295672) (lf 8560262112390119358490) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10478164980977407000588) (lf 1035944471588290644) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 855786745484361882) (lf 8412580091001303466042) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364451407) (lf 5903624711100845686792) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 1044936280431722544) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1351813) (lf 3342667) (lf 1351813) (lf 1351813)) (node (lf 12013854883) (lf 9371810766343270563868) (lf 12013854883) (lf 12013854883)) (node (lf 1876101) (lf 136353669906516) (lf 1876101) (lf 1876101)) (node (lf 131407143526567) (lf 8560081960708442816524) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 59926403915789) (lf 112156226453544) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 666609718516678668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007715) (lf 8560081966206000955414) (lf 1007715) (lf 1007715))) (node (node (lf 1302679) (lf 6040223755) (lf 1302679) (lf 1302679)) (node (lf 1466515) (lf 9371972904725949218860) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 1103512761730449446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1941693) (lf 8560262115688654241824) (lf 1941693) (lf 1941693))) (node (node (lf 8117414155484147122316) (lf 704523) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732696719070832476190) (lf 9371972912422530613306) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332690018337) (lf 7969786148149640167432) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326235) (lf 909835988728627270) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122437) (lf 3408215) (lf 1122437) (lf 1122437)) (node (lf 1026915284114751620) (lf 1026906483659030556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 15435874390) (lf 15503843527) (lf 15503843527)) (node (lf 66527500738601) (lf 8191327223218675843084) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9731940489) (lf 136348502523915) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488486564) (lf 139646433148968) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1103472078591655956) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 8191327228716233981974) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563844233) (lf 102260621656075) (lf 14563844233) (lf 14563844233)) (node (lf 16577405079) (lf 13690830900) (lf 16577405079) (lf 16577405079)) (node (lf 52232909905947) (lf 108864000188486) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061708849987774) (lf 999900283352629284) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14966595743) (lf 15033491552) (lf 14966595743) (lf 14966595743)) (node (lf 17114325151) (lf 1144019866924826688) (lf 17114325151) (lf 17114325151)) (node (lf 141302345441441) (lf 6051198665889813790732) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309863) (lf 1071978769453793374) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 8560262132181328658494) (lf 90117)) (node (lf 14966579351) (lf 15301640203) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028256) (lf 126456722931776) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005126304) (lf 7010429357724455305228) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 352267) (lf 3277145) (lf 352267) (lf 352267)) (node (lf 56628003282983) (lf 8412724189696705167388) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630345) (lf 1144050653250650198) (lf 1630345) (lf 1630345)) (node (lf 16712016103) (lf 8191029990041315360788) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879456905) (lf 85767678558219) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 1026943867054456872) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1103490770289606676) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 6125039693076896153626) (lf 958517) (lf 958517))) (node (node (lf 14564139145) (lf 1144016568994218042) (lf 14564139145) (lf 14564139145)) (node (lf 16577454247) (lf 14227767348) (lf 16577454247) (lf 16577454247)) (node (lf 104576584816600607743361050) (lf 134705074077790) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249018081) (lf 828755801064947750) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 106113677910173) (lf 954848888546983964) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595545760) (lf 1144026463994593356) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13134604257418583777378) (lf 828747003226963980) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 95118293049477) (lf 3424613) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786647049) (lf 1026915279751708712) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638143113) (lf 139653010145376) (lf 15638143113) (lf 15638143113)) (node (lf 7315693645) (lf 8560081965106489327636) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 123151745089547) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 1116987273641361452) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1103496268653133856) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 909828290133966874) (lf 2023655) (lf 2023655))) (node (node (lf 711654513434574986) (lf 1026932871938015243) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11585104751532957909018) (lf 15033172020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832804045) (lf 1103503968455868496) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 909828291207708714) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 10469408796) (lf 1335331) (lf 1335331)) (node (lf 1679555) (lf 1026937269984641108) (lf 1679555) (lf 1679555)) (node (lf 61029808136231) (lf 7453232280287582666764) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102816082649251) (lf 12482723880) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928820162573) (lf 1103473177297993736) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911055) (lf 7010483406417541988374) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295474325) (lf 11543830572) (lf 14295474325) (lf 14295474325)) (node (lf 105564995961004) (lf 1008900880974135340) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564368533) (lf 1103512761596231716) (lf 14564368533) (lf 14564368533)) (node (lf 1007709) (lf 891813892027105312) (lf 1007709) (lf 1007709))) (node (node (lf 121506572230805) (lf 1144030862645379156) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559197) (lf 954865381624414266) (lf 12953559197) (lf 12953559197)) (node (lf 105785658223678075989245982) (lf 6125057697579801018376) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227925) (lf 7674755358550294872112) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 8412634117704157593628) (lf 1351717) (lf 1351717)) (node (lf 1026937276964814980) (lf 737366) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 135805189808295) (lf 7305766414088694906892) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 1144026463994478632) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1103473177566429196) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 7674701301061115166742) (lf 679987) (lf 679987))) (node (node (lf 14563860629) (lf 425995) (lf 14563860629) (lf 14563860629)) (node (lf 1387172460461703188) (lf 102260621656116) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769429) (lf 1103509463463952426) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529118) (lf 828755800930730020) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228128799) (lf 123151745499147) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 7822338327135587500096) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517664) (lf 999900281473581064) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522845) (lf 1071965575314260038) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3391789) (lf 8560262136579375169606) (lf 155655)) (node (lf 35736342749213) (lf 15436144742) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691389105) (lf 8265096220299510841420) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 7969660049559096819724) (lf 6913040483) (lf 6913040483))) (node (node (lf 1400971) (lf 3490139) (lf 1400971) (lf 1400971)) (node (lf 10847144907794660253702) (lf 9150611967044938924060) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638143175) (lf 1117015860944044122) (lf 15638143175) (lf 15638143175)) (node (lf 16040960203) (lf 7010456383720266088468) (lf 16040960203) (lf 16040960203))) (node (node (lf 14027202705) (lf 10470088732) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 1117018059967332392) (lf 7449485359) (lf 7449485359)) (node (lf 1513254010252525584) (lf 1103478675795738646) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2023543) (lf 7453205266386399789082) (lf 2023543) (lf 2023543))) (node (node (lf 972878684649324680) (lf 105558888153099) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1107989974287270054) (lf 123151745466420) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6241869909) (lf 1103500668712976446) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 855785095410728998) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 123708011454623) (lf 1026906483658653724) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 125358016593996) (lf 1597507) (lf 1597507)) (node (lf 13134604257418583777316) (lf 7674539165976971395084) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 6346382602072256233604) (lf 3457383) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10920940892388331929636) (lf 105557411659816) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12175202411205714526218) (lf 139653278580836) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941709) (lf 8191246162823429537812) (lf 1941709) (lf 1941709))) (node (node (lf 7748434236364146507923) (lf 327691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 9150422824656682041388) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1103473179177041956) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 7453376403172240179226) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143888236565) (lf 1117004867103031372) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 1117018059967332404) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 1103509466550960216) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 8560262121186212380714) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 3422871587) (lf 8412553052910864777244) (lf 3422871587) (lf 3422871587)) (node (lf 15369609411) (lf 8486511196778003169364) (lf 15369609411) (lf 15369609411)) (node (lf 128108608643239) (lf 7453250294686092181516) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433745) (lf 3375481) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 105558888153128) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 1103486371437723656) (lf 121510062301387) (lf 121510062301387)) (node (lf 140203773452495) (lf 8191093041535610290198) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 105557411659787) (lf 1237015) (lf 1237015)) (node (lf 105564995944592) (lf 1026915279752085548) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775721031) (lf 101166210834470) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105581) (lf 1044936279357980704) (lf 2105581) (lf 2105581))) (node (node (lf 103914654638221) (lf 123151745466379) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244527) (lf 1026922976333447226) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269275294) (lf 8560027915313891016712) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277079) (lf 8191327243009885143088) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (node (lf 55528894308389) (lf 954848888949997596) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027664488512300269574) (lf 1035951066443415638) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076843046387410583718) (lf 7453376395475658784780) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511141) (lf 1117009263874179112) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 134702523580428) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 8191246163922941165590) (lf 2007219) (lf 2007219))) (node (node (lf 12416376969) (lf 139646432870411) (lf 12416376969) (lf 12416376969)) (node (lf 12416606375) (lf 1026926274868150324) (lf 12416606375) (lf 12416606375)) (node (lf 15101272277) (lf 1103492971191943216) (lf 15101272277) (lf 15101272277)) (node (lf 141304358887647) (lf 7305703376888051138596) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6375596059) (lf 1138778) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117023) (lf 8412670166292385923136) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025212065) (lf 8191246156226359771144) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277089) (lf 999913478834339920) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 8560226109981379395658) (lf 286739)) (node (lf 53328528777233) (lf 16644104312) (lf 53328528777233) (lf 53328528777233)) (node (lf 141300197744801) (lf 9371900864724097204300) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 6272568601973985820684) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 3342687) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 139648446742556) (lf 15503581351) (lf 15503581351)) (node (lf 1908945) (lf 16643981402) (lf 1908945) (lf 1908945)) (node (lf 16040681643) (lf 6051252713483388846100) (lf 16040681643) (lf 16040681643))) (node (node (lf 1812111379) (lf 94567328481320) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 16643981352) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 134702523695130) (lf 15101206735) (lf 15101206735)) (node (lf 8523800679) (lf 6272640667264605274138) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738724379) (lf 12886007872) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989973884518550) (lf 139646433148980) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510321741) (lf 1103503967784779846) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 972878685722574886) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 106113677893777) (lf 774704903586414620) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663171) (lf 139651667968076) (lf 1663171) (lf 1663171)) (node (lf 9003074085041039229092) (lf 6051252709085342334988) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 253969) (lf 3162479) (lf 253969) (lf 253969)) (node (lf 10994466657705893576714) (lf 123151745187880) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198019) (lf 139654620758136) (lf 13893198019) (lf 13893198019)) (node (lf 15906480301) (lf 8560226080294565445652) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801187861) (lf 94561490010123) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 918828887755554860) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076821) (lf 134702523777060) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445854497302812360888) (lf 8560199061995336056858) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521685) (lf 1008922873824018516) (lf 51129505521685) (lf 51129505521685)) (node (lf 855787295844221082) (lf 17046683700) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001951) (lf 5682227753418909384712) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326221) (lf 936849889374634032) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155205) (lf 3342663) (lf 1155205) (lf 1155205)) (node (lf 12013838499) (lf 8412580074508629049372) (lf 12013838499) (lf 12013838499)) (node (lf 1679493) (lf 9150611997831264501844) (lf 1679493) (lf 1679493)) (node (lf 135805324288199) (lf 8781415867995595816972) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695883) (lf 3473785) (lf 1695883) (lf 1695883)) (node (lf 59926403964965) (lf 1116998268757737512) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432077) (lf 1103500665089097736) (lf 14027432077) (lf 14027432077)) (node (lf 974947) (lf 8560054944608236683286) (lf 974947) (lf 974947))) (node (node (lf 1252047977422446598) (lf 9060401204) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 3557187603) (lf 123156845821996) (lf 3557187603) (lf 3557187603)) (node (lf 47834326425623) (lf 1103500667102363686) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007261) (lf 7674755349754201849888) (lf 2007261) (lf 2007261))) (node (node (lf 8117288054694580748428) (lf 125353654517846) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 69823216705567) (lf 1144016568389943354) (lf 69823216705567) (lf 69823216705567)) (node (lf 139652943691934) (lf 8191102041038283653128) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195163) (lf 936853188446388286) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740061023700435124228) (lf 3490133) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125905692565637) (lf 9150539909450900865052) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 15301640278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 8191264172823892541452) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 126450683002920) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 1103500665357533196) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 8560199059796312801302) (lf 1859795) (lf 1859795))) (node (node (lf 12416458901) (lf 102263641784378) (lf 12416458901) (lf 12416458901)) (node (lf 16577454265) (lf 112155958018100) (lf 16577454265) (lf 16577454265)) (node (lf 1843417) (lf 1103509463866605616) (lf 1843417) (lf 1843417)) (node (lf 140203773386943) (lf 891813892295540772) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805829787) (lf 1026943867054456839) (lf 10805829787) (lf 10805829787)) (node (lf 140200551866543) (lf 12885606464) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025113761) (lf 5534689831825006821388) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 1044953873154637912) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652048) (lf 17046683659) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197695665) (lf 1008918473160212556) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859779) (lf 8559964867118130970636) (lf 1859779) (lf 1859779))) (node (node (lf 86321394720901) (lf 3490145) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112241189) (lf 954857684640038952) (lf 57727112241189) (lf 57727112241189)) (node (lf 1908873) (lf 125359358771296) (lf 1908873) (lf 1908873)) (node (lf 130857723052202) (lf 7969714097152671875092) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10403094675) (lf 116553870016523) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 94563771777068) (lf 11879702695) (lf 11879702695)) (node (lf 15101206673) (lf 134702523744288) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 828755800259641370) (lf 16712130791) (lf 16712130791))) (node (node (lf 87421711769747) (lf 1144019866924613643) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 136347495645236) (lf 16711688377) (lf 16711688377)) (node (lf 6241755165) (lf 1103500669518282826) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 8191210143922015158310) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 15100813457) (lf 918820090991247388) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 14227783764) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 7969714092754625363980) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385035) (lf 3309935) (lf 385035) (lf 385035)) (node (lf 11745468587) (lf 864793387331960872) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162635) (lf 1103464381204840456) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648386740299874350) (lf 6272586621870053474326) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10537312403) (lf 94567060422700) (lf 10537312403) (lf 10537312403)) (node (lf 11215908654132681310224) (lf 8412670155297269645356) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544308438262509879316) (lf 1103496268921569316) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1040507) (lf 828753601639006240) (lf 1040507) (lf 1040507))) (node (node (lf 10478164982626875768844) (lf 14227767303) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953559227) (lf 7822338323837052616762) (lf 12953559227) (lf 12953559227)) (node (lf 69825364418591) (lf 828744803935240200) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 1071957878195994672) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3391821) (lf 1105927) (lf 1105927)) (node (lf 15235080355) (lf 7822338307344378200092) (lf 15235080355) (lf 15235080355)) (node (lf 15369674957) (lf 139652204838996) (lf 15369674957) (lf 15369674957)) (node (lf 127008828350631) (lf 909828289194442764) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 11068262641749675245580) (lf 1008918473160097832) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 1103463281961631756) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 936849887629803542) (lf 1007699) (lf 1007699))) (node (node (lf 10671546515) (lf 125353386082356) (lf 10671546515) (lf 10671546515)) (node (lf 12550824099) (lf 126455380754476) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1103478677137915946) (lf 1777753) (lf 1777753)) (node (lf 1810621) (lf 6494001601647080685604) (lf 1810621) (lf 1810621))) (node (node (lf 8117414157133615890572) (lf 1138774) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953575611) (lf 126456320278586) (lf 12953575611) (lf 12953575611)) (node (lf 53332689952801) (lf 8560081958509419560968) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 936857586492899398) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1187977) (lf 3424599) (lf 1187977) (lf 1187977)) (node (lf 125355399856260) (lf 10469687324) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177349128326) (lf 1117019159478976598) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621361843598311524) (lf 8560262104693537964044) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10805715085) (lf 85770967089180) (lf 10805715085) (lf 10805715085)) (node (lf 8707655931444491223180) (lf 123151745499176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 1103473178103300116) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 8560262110191096102934) (lf 2007157) (lf 2007157))) (node (node (lf 14564139157) (lf 1026922976333217803) (lf 14564139157) (lf 14564139157)) (node (lf 12819259559) (lf 1117004865827602484) (lf 12819259559) (lf 12819259559)) (node (lf 52232909840411) (lf 134704134553680) (lf 52232909840411) (lf 52232909840411)) (node (lf 1148553160883421374) (lf 1044936279626416164) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671579287) (lf 15033171979) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 8412724209487914467392) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345375905) (lf 6124985642184786214924) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326247) (lf 1071984267011932264) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 8560199086184591867974) (lf 155653)) (node (lf 14966841503) (lf 15301959780) (lf 14966841503) (lf 14966841503)) (node (lf 175926222913568) (lf 136352327729216) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397715736690848) (lf 7305577262904345001996) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 614411) (lf 3359067) (lf 614411) (lf 614411)) (node (lf 10846892702916925472774) (lf 123155772080156) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564335815) (lf 1026943867054456922) (lf 14564335815) (lf 14564335815)) (node (lf 16712016101) (lf 8559964871516177481748) (lf 16712016101) (lf 16712016101))) (node (node (lf 14026940553) (lf 85767946993675) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 15033172008) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 1103500665894404116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040053) (lf 6272613645666841002010) (lf 2040053) (lf 2040053))) (node (node (lf 828750302433935496) (lf 1144016568389681163) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16577454231) (lf 1117009263874179124) (lf 16577454231) (lf 16577454231)) (node (lf 104576584825607806998102042) (lf 134705745166440) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018049) (lf 828759099599880230) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1138823) (lf 3473717) (lf 1138823) (lf 1138823)) (node (lf 123705863954589) (lf 85767678656540) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933595480224) (lf 8412724216084984234060) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 107598678076773038304280612) (lf 7010456379322219577356) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112710479093893) (lf 3457381) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727649128485) (lf 11543085096) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044953874766020744) (lf 9372063005305799114848) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7315693613) (lf 999900282278887444) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 126453166161960) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 1144008871808237612) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 1103500666699710496) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 936849887898239002) (lf 2039929) (lf 2039929))) (node (node (lf 837756402579759242) (lf 13691314252) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 11585104751532957843482) (lf 1117015860944044084) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832803997) (lf 1103509466014089296) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 936849888971980842) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 1116978477548339228) (lf 2617548835) (lf 2617548835)) (node (lf 1745091) (lf 14227816532) (lf 1745091) (lf 1745091)) (node (lf 108203214782563847118798918) (lf 828755799320117260) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187979) (lf 3424627) (lf 1187979) (lf 1187979)) (node (lf 12550791339) (lf 1116994970222805032) (lf 12550791339) (lf 12550791339)) (node (lf 12249124504285601153036) (lf 1103475376321282056) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911023) (lf 7674566193072293806102) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408773) (lf 11543085067) (lf 14295408773) (lf 14295408773)) (node (lf 97318457409680) (lf 1026915279752052780) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832803989) (lf 1103478676869480486) (lf 14832803989) (lf 14832803989)) (node (lf 893021) (lf 909828290536620064) (lf 893021) (lf 893021))) (node (node (lf 103914386186381) (lf 9060434006) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 8412670162993851039802) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862863) (lf 6493992579054663139336) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 7969930285327948841008) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 29139809902627) (lf 112160655638556) (lf 29139809902627) (lf 29139809902627)) (node (lf 1630279) (lf 136347495645270) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 7453340366678639755276) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1140957193) (lf 3473789) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 116554004594728) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1103475376589717516) (lf 5302214727) (lf 5302214727)) (node (lf 111830139851395718072385586) (lf 8191210135125922136086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805764233) (lf 1138740) (lf 10805764233) (lf 10805764233)) (node (lf 11363716796102272647188) (lf 12482723892) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549291054346977364) (lf 134702523875376) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 14093884496544902529086) (lf 7969759141945038684196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375612447) (lf 125351037190155) (lf 6375612447) (lf 6375612447)) (node (lf 12953575583) (lf 918839883140268096) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600452128) (lf 1044936277747367944) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178785) (lf 999910180299456586) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 8781623065464292442182) (lf 155659)) (node (lf 53328528793629) (lf 15435874315) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691389089) (lf 8412670172889455689804) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024035) (lf 8191020978444014092300) (lf 6913024035) (lf 6913024035))) (node (node (lf 1663115) (lf 3539291) (lf 1663115) (lf 1663115)) (node (lf 10847144907794593103878) (lf 9371972895929856196636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564253833) (lf 15301640282) (lf 14564253833) (lf 14564253833)) (node (lf 16040960171) (lf 7305604288900155785236) (lf 16040960171) (lf 16040960171))) (node (node (lf 7674638256168252833928) (lf 10469212171) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 1144039658134208552) (lf 3154468903) (lf 3154468903)) (node (lf 1513262256791076880) (lf 134702523662358) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8523817079) (lf 7969714100451206758426) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878685320429704) (lf 105559156588555) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1107989974287270038) (lf 125351037157428) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6241869901) (lf 1103509464806129726) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 891813892429758502) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 10469310492) (lf 10805813393) (lf 10805813393)) (node (lf 5033746499) (lf 9371972922318135263308) (lf 5033746499) (lf 5033746499)) (node (lf 15369789605) (lf 7969687071156861091852) (lf 15369789605) (lf 15369789605))) (node (node (lf 7526974222789667537028) (lf 3178857) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10920940892388331913224) (lf 112155286732840) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12175256455500754599946) (lf 136354877866086) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941677) (lf 8560181044298291658772) (lf 1941677) (lf 1941677))) (node (node (lf 1220629) (lf 1138728) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 7822284272944942678060) (lf 1450033) (lf 1450033)) (node (lf 116562394103954) (lf 1103475378200330276) (lf 116562394103954) (lf 116562394103954)) (node (lf 1693419988130267224) (lf 8560181047596826542106) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 18143888236557) (lf 116557292945492) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 1144039658134208564) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 1103509466953613406) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 855785096081817648) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122437) (lf 3227975) (lf 1122437) (lf 1122437)) (node (lf 6644097059) (lf 102265050841116) (lf 6644097059) (lf 6644097059)) (node (lf 15369674947) (lf 123159530176596) (lf 15369674947) (lf 15369674947)) (node (lf 135805726957799) (lf 7969759128750899150860) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 1008911876090232872) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1103490769484300296) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 828753600967917590) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1252017190627065862) (lf 112155286732811) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1466419) (lf 11543461932) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1103490771497566246) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105565) (lf 7674737335355692335136) (lf 2105565) (lf 2105565))) (node (node (lf 121506840682637) (lf 123154631229526) (lf 121506840682637) (lf 121506840682637)) (node (lf 69823350956091) (lf 12482953274) (lf 69823350956091) (lf 69823350956091)) (node (lf 139653010940062) (lf 6494001586253917896712) (lf 139653010940062) (lf 139653010940062)) (node (lf 3293463) (lf 8560262124484747264048) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 8265096193911231774748) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 15033172054) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 7674737324360576057356) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 1144030862041055272) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1103490769752735756) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 8560181045397803286550) (lf 2023651) (lf 2023651))) (node (node (lf 14563860617) (lf 918836583665713163) (lf 14563860617) (lf 14563860617)) (node (lf 12416606359) (lf 1116998268757737524) (lf 12416606359) (lf 12416606359)) (node (lf 1777877) (lf 1103496269726875696) (lf 1777877) (lf 1777877)) (node (lf 141304358887615) (lf 7969786163542802956324) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228112407) (lf 136348502523994) (lf 4228112407) (lf 4228112407)) (node (lf 12819325103) (lf 116561118134336) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179345) (lf 8191327221019652587528) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326241) (lf 1044949475108126800) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3211569) (lf 8560262138778398425162) (lf 548883)) (node (lf 53330676293661) (lf 16643981323) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171377) (lf 1008918473160179788) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892579) (lf 7010438364923710062604) (lf 1892579) (lf 1892579))) (node (node (lf 81000833945388945089052676) (lf 3375457) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035923583015338118) (lf 9372062967922403770396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712265) (lf 17046683738) (lf 1712265) (lf 1712265)) (node (lf 15235375275) (lf 6125039689778361270292) (lf 15235375275) (lf 15235375275))) (node (node (lf 1812127763) (lf 3489988619) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 17046683688) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 1103509462390210586) (lf 15101206733) (lf 15101206733)) (node (lf 8523800663) (lf 828753601236353050) (lf 8523800663) (lf 8523800663))) (node (node (lf 85231410240267290920763402) (lf 12885426187) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581241) (lf 123151745499188) (lf 1581241) (lf 1581241)) (node (lf 6510321693) (lf 1103509465343000646) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 999900283486847014) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3244351) (lf 1597587) (lf 1597587)) (node (lf 123705863938193) (lf 774704903854850076) (lf 123705863938193) (lf 123705863938193)) (node (lf 1728707) (lf 1008922871206690900) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 6125039685380314759180) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 3244399) (lf 385041) (lf 385041)) (node (lf 10994520702001000833034) (lf 426024) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 927853687049044106) (lf 134701181263908) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 8191327227616722354196) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122309) (lf 918828887084204043) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737416605737) (lf 918828888023990316) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262711230546) (lf 1103486373316771876) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854497302812229816) (lf 7969930273233320935450) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164982626875818004) (lf 1008922874092453972) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 855787295844155546) (lf 1144050653250650164) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701855) (lf 5903588682303826657288) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162383) (lf 972878686393663536) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 105563585773596) (lf 15235063971) (lf 15235063971)) (node (lf 1876181) (lf 9371972926716181774420) (lf 1876181) (lf 1876181)) (node (lf 128108608413863) (lf 7453277316283856453644) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302663) (lf 3506553) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 954875276826345512) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1103503963624030216) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 828759098526138390) (lf 974931) (lf 974931))) (node (node (lf 10256777031044682629126) (lf 5771788299) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1532083) (lf 125355869110316) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 1103503965637296166) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007229) (lf 7969930276531855818784) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615939732) (lf 126452897726550) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732417495893935505438) (lf 123157785346106) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 972881985465417790) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1188972292462395396) (lf 3539285) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 94569074278532) (lf 85767947468828) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893165251) (lf 1117018059967332438) (lf 13893165251) (lf 13893165251)) (node (lf 57731273498665) (lf 8781559983183671934988) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (node (lf 130303739076749) (lf 704552) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 1103503963892465676) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 7969930271034297679894) (lf 1859763) (lf 1859763))) (node (node (lf 14563942549) (lf 102260353220619) (lf 14563942549) (lf 14563942549)) (node (lf 12416508055) (lf 112156226453556) (lf 12416508055) (lf 12416508055)) (node (lf 16711950553) (lf 1103512762401538096) (lf 16711950553) (lf 16711950553)) (node (lf 1153061708850118878) (lf 936849888569327652) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10805829783) (lf 1026943867054456843) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866527) (lf 1144019866924793920) (lf 140200551866527) (lf 140200551866527)) (node (lf 141302345490593) (lf 5682263784414951669772) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227943) (lf 1071975470918910040) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 1138821) (lf 1138821)) (node (lf 87046201075363972919820304) (lf 1144050653854679160) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197630113) (lf 1026932871938129996) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859747) (lf 6051225687487578062860) (lf 1859747) (lf 1859747))) (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786663433) (lf 94563771711528) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638143185) (lf 9150612004428334268512) (lf 15638143185) (lf 15638143185)) (node (lf 129757540335786) (lf 6493992585651732906004) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 12013707411) (lf 9060401192) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 94564040212524) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 1103486373048336416) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2040055) (lf 7453250302382673575962) (lf 2040055) (lf 2040055))) (node (node (lf 102815008792731) (lf 954875276826345483) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 139646433181748) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 1103503968053215306) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 8191327237512327004198) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 15101075617) (lf 954848888547082268) (lf 15101075617) (lf 15101075617)) (node (lf 15235342531) (lf 1117009263874195540) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 7969732107153134878732) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 954865381221548072) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 1103466580228128776) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584176538181550126) (lf 7010456384819777716246) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14295408787) (lf 94564040146955) (lf 14295408787) (lf 14295408787)) (node (lf 106114751783085) (lf 116559775957036) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262711230484) (lf 1103500666968145956) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1007707) (lf 8191102054232423186464) (lf 1007707) (lf 1007707))) (node (node (lf 88521223397525) (lf 14228185172) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107373) (lf 918836584605384762) (lf 12685107373) (lf 12685107373)) (node (lf 105784551419033653416149022) (lf 8191029983444245594120) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 7674701315354766327856) (lf 3293455) (lf 3293455)))) (node (node (node (lf 73735) (lf 3457357) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 918820091662532636) (lf 12013887651) (lf 12013887651)) (node (lf 14295867525) (lf 9372062998708729348180) (lf 14295867525) (lf 14295867525)) (node (lf 135805726941383) (lf 936849886958714892) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (node (lf 11068532859376786292772) (lf 1026932871938015272) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465227) (lf 666609718919331852) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 999900282413105174) (lf 1007667) (lf 1007667))) (node (node (lf 10805764245) (lf 125351036878859) (lf 10805764245) (lf 10805764245)) (node (lf 12550824083) (lf 136350985551916) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 1103490771766001706) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153055660864929980) (lf 828753601907441700) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1302559) (lf 136348502523990) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 136351925076026) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332555800657) (lf 891813890416492552) (lf 53332555800657) (lf 53332555800657)) (node (lf 3391773) (lf 972886383511928902) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1138699) (lf 3490135) (lf 1138699) (lf 1138699)) (node (lf 1026915284114751620) (lf 1116978477548617756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712327) (lf 1144040757645852758) (lf 1712327) (lf 1712327)) (node (lf 1621353597059760168) (lf 5682272796012252938260) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 11879456909) (lf 85765396856843) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488486540) (lf 125351037190184) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 1103475377126588436) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 8781623039076013375510) (lf 991349) (lf 991349))) (node (node (lf 12416458889) (lf 12483354682) (lf 12416458889) (lf 12416458889)) (node (lf 12819259543) (lf 116554004594740) (lf 12819259543) (lf 12819259543)) (node (lf 104576584825608357357961290) (lf 134704671424600) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249067257) (lf 1071957877390688292) (lf 17249067257) (lf 17249067257))) (node (node (lf 12819095707) (lf 1117015861950873696) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191888) (lf 6272559594774731063308) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408169) (lf 7674737351848366751806) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 8560226107782356140102) (lf 286725)) (node (lf 8191210140627843104918) (lf 1117018060974129252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421873) (lf 139650862661696) (lf 106115691421873) (lf 106115691421873)) (node (lf 9445746396616225063072) (lf 7453151215494289850380) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1155211) (lf 3391835) (lf 1155211) (lf 1155211)) (node (lf 88859811084653856798556166) (lf 9150593952646429409308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077639) (lf 1035951066443415642) (lf 15638077639) (lf 15638077639)) (node (lf 136355080093924) (lf 6051225691885624573972) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879587985) (lf 1008892084880637963) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 1117015860944044072) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1103509461987557396) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 7010483408616565243930) (lf 2007269) (lf 2007269))) (node (node (lf 972865490509791368) (lf 918839882200645643) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 16577257623) (lf 1144030862041055284) (lf 16577257623) (lf 16577257623)) (node (lf 1810525) (lf 134706147819630) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 7969786164642314584102) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 12953329823) (lf 85767947091996) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933327044768) (lf 123158993305676) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13134604255219359170596) (lf 7305604284502109274124) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 112711552835717) (lf 3506533) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727112224777) (lf 1116987273641295912) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 126459138850916) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 8560145015501272629268) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 327687) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 837764094731173932) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 1103503965234642976) (lf 5839151171) (lf 5839151171)) (node (lf 13872496543863466164312) (lf 999900282681540634) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 837756402512576650) (lf 13690830859) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104749883086422042) (lf 1144037459110920244) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832738461) (lf 999917872384557144) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 999900283755282474) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 7527109337371195686940) (lf 2885984291) (lf 2885984291)) (node (lf 1876163) (lf 1144030862041104468) (lf 1876163) (lf 1876163)) (node (lf 131407277777123) (lf 7010528436916257636364) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187975) (lf 3506547) (lf 1187975) (lf 1187975)) (node (lf 12550758563) (lf 1144016568389681192) (lf 12550758563) (lf 12550758563)) (node (lf 12249124504285802504204) (lf 1103478674856214536) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 17114718415) (lf 8191075027137100775446) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108525670533) (lf 102263641554996) (lf 117108525670533) (lf 117108525670533)) (node (lf 864788446912544912) (lf 11543429164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834406036) (lf 101166210785318) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711434936395595868) (lf 972878685319921696) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 121506572230797) (lf 6040502283) (lf 121506572230797) (lf 121506572230797)) (node (lf 864795044787617948) (lf 116560715481146) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 140202833862815) (lf 828752500516749320) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211543) (lf 8560226095687728234544) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3260753) (lf 1237127) (lf 1237127)) (node (lf 29140078370853) (lf 9150503880653881835548) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687883331) (lf 139646433181782) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394278) (lf 7674701295563557027852) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 3506557) (lf 2214731789) (lf 2214731789)) (node (lf 103915460059301) (lf 1008922871206674472) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 1103478675124649996) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 8560145016600784257046) (lf 2023669) (lf 2023669))) (node (node (lf 12416458903) (lf 136348502523956) (lf 12416458903) (lf 12416458903)) (node (lf 1387172460461588500) (lf 1144016568389681204) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1549304248956297302) (lf 1103486374122078256) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 14093884496544902398014) (lf 8560054952304818077732) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080595991) (lf 737287) (lf 2080595991) (lf 2080595991)) (node (lf 17114341567) (lf 8412634137495366893632) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738332016672) (lf 1071957875511640072) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211553) (lf 1071967774337515594) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3506477) (lf 8560289158177139441734) (lf 286731)) (node (lf 53330676293663) (lf 1117019160485757030) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 116561923440716) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 8559955859918876213260) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3277151) (lf 1155085) (lf 1155085)) (node (lf 11745419427) (lf 126454307012636) (lf 11745419427) (lf 11745419427)) (node (lf 15637995657) (lf 1144039658134208602) (lf 15637995657) (lf 15637995657)) (node (lf 16040878283) (lf 7969687075554907602964) (lf 16040878283) (lf 16040878283))) (node (node (lf 1204243) (lf 1116978478555529244) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 15435874344) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 1103486372377247766) (lf 14027448525) (lf 14027448525)) (node (lf 8121147495) (lf 7453223280784909303834) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878685320413320) (lf 1008911876090232843) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1107986675349635222) (lf 704564) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6241869853) (lf 1103492972668338246) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 909828290939273254) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3440955) (lf 1335435) (lf 1335435)) (node (lf 12953329821) (lf 1116978477548240924) (lf 12953329821) (lf 12953329821)) (node (lf 5570617411) (lf 126457528238156) (lf 5570617411) (lf 5570617411)) (node (lf 15638241445) (lf 8191048000041778364428) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046280383705464964) (lf 3228009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 5771788328) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 139653412798566) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 7674755343157132083220) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801122323) (lf 136348502523944) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941189365801) (lf 8412580083304722071596) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 1103478676735262756) (lf 1744981) (lf 1744981)) (node (lf 136904835801273) (lf 7969903251635556663322) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15944730714125) (lf 116557561380948) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 15435874356) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 1103512766159634536) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 891813893100847152) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 11208532131) (lf 7527136358968959959068) (lf 11208532131) (lf 11208532131)) (node (lf 1745101) (lf 9371954912317672259668) (lf 1745101) (lf 1745101)) (node (lf 131407277777095) (lf 8191120057635816423436) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302667) (lf 3424633) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 1026926274868150312) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738507) (lf 1103492968507588616) (lf 14832738507) (lf 14832738507)) (node (lf 1144045712428351662) (lf 8191102048734865047574) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10256777031044682629126) (lf 116557292929076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959857203) (lf 1144008871808548908) (lf 3959857203) (lf 3959857203)) (node (lf 65426915254343) (lf 1103492970520854566) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105533) (lf 8191246169420499304480) (lf 2105533) (lf 2105533))) (node (node (lf 103914386137229) (lf 125353386082390) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956079) (lf 1026922976333479994) (lf 69823350956079) (lf 69823350956079)) (node (lf 1144037465621381278) (lf 828753600028393480) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326231) (lf 891817192172601406) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740061023700435124228) (lf 3391829) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88255274378863047984037892) (lf 8412670146501176623132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 1117015860944044118) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870067985174806694) (lf 8560181039900245147660) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473609) (lf 3408255) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577765) (lf 123151745466408) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1103492968776024076) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 8781541974282720559126) (lf 2023635) (lf 2023635))) (node (node (lf 14564139159) (lf 954865384644313146) (lf 14564139159) (lf 14564139159)) (node (lf 12819308711) (lf 1144019866924613684) (lf 12819308711) (lf 12819308711)) (node (lf 16711885013) (lf 1103500667773452336) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388959) (lf 8191147092427720228900) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596055) (lf 139647037456474) (lf 6375596055) (lf 6375596055)) (node (lf 12819325087) (lf 9150539929242110165056) (lf 12819325087) (lf 12819325087)) (node (lf 123710025179297) (lf 8560262102494514708488) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 1071971072872398928) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548899) (lf 3244337) (lf 8560262142076933308496) (lf 548899)) (node (lf 53330676293649) (lf 16644137080) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557105825) (lf 13690912844) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 7453160222693544607756) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 3408225) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786663461) (lf 837764092583575592) (lf 26940786663461) (lf 26940786663461)) (node (lf 1908953) (lf 1144050653250650202) (lf 1908953) (lf 1908953)) (node (lf 130857723248842) (lf 7010483405318030360596) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5570224147) (lf 102263909990440) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 864785690750517292) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 1103472079396962336) (lf 14027432081) (lf 14027432081)) (node (lf 7986798679) (lf 7453232287984164061210) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 1116998269764829248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 125351037190196) (lf 16711688377) (lf 16711688377)) (node (lf 6241820749) (lf 1103512763877933126) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 1044936279760633894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (node (lf 123708011454621) (lf 94568469331996) (lf 123708011454621) (lf 123708011454621)) (node (lf 1859779) (lf 1026937269984608340) (lf 1859779) (lf 1859779)) (node (lf 57731273482311) (lf 7010483400919983849484) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 647185) (lf 3260783) (lf 647185) (lf 647185)) (node (lf 10994520702000933650442) (lf 136347495333928) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 1103458883646619656) (lf 1679437) (lf 1679437)) (node (lf 1648386740300070990) (lf 8560262109091584475156) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 10182836931262867980292) (lf 954857684640038923) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 91880723694654925561987088) (lf 112161729380396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400632852) (lf 1103490771363348516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9187586568371679461560) (lf 8191327230915257237530) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10478164982626875817996) (lf 1026937269984591883) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 846779546229620890) (lf 7527136375461634375738) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364451415) (lf 5682263782215928414216) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 999900284157935664) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1220741) (lf 3195211) (lf 1220741) (lf 1220741)) (node (lf 11476983971) (lf 9150449837458353291292) (lf 11476983971) (lf 11476983971)) (node (lf 1745029) (lf 126458065109076) (lf 1745029) (lf 1745029)) (node (lf 131407143526599) (lf 7969786150348663422988) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433735) (lf 3539321) (lf 1433735) (lf 1433735)) (node (lf 59926672416781) (lf 112155958018088) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 1103509461182251016) (lf 15906480269) (lf 15906480269)) (node (lf 974899) (lf 7674638250666331865110) (lf 974899) (lf 974899))) (node (node (lf 1237139) (lf 9060433972) (lf 1237139) (lf 1237139)) (node (lf 1466531) (lf 9150611975841031946284) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 1103509463195516966) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941725) (lf 8191327234213792120864) (lf 1941725) (lf 1941725))) (node (node (lf 8117414157133615939724) (lf 1106006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11732696719620923834398) (lf 125356808634426) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690018385) (lf 828759097586614280) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 999903583229689918) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188972292932182022) (lf 3359063) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 125355869642914) (lf 1008892084881113116) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503777987) (lf 1144039658134208598) (lf 15503777987) (lf 15503777987)) (node (lf 66527500754985) (lf 7969930265536739541004) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436219409) (lf 9060024331) (lf 5436219409) (lf 5436219409)) (node (lf 6936768500368374268044) (lf 136347495612456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 1103509461450686476) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 8560226081394077073430) (lf 1728691) (lf 1728691))) (node (node (lf 12416360585) (lf 102263641817146) (lf 12416360585) (lf 12416360585)) (node (lf 16577405095) (lf 1008918473160097844) (lf 16577405095) (lf 16577405095)) (node (lf 2040025) (lf 134703463465030) (lf 2040025) (lf 2040025)) (node (lf 1153061708850118846) (lf 972878685588357156) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12819112095) (lf 15033171975) (lf 12819112095) (lf 12819112095)) (node (lf 17114325167) (lf 12885639232) (lf 17114325167) (lf 17114325167)) (node (lf 123709890896033) (lf 5903624713299868942348) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260711) (lf 1044957171689521246) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516225552) (lf 837755296490520604) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7121298999747529801888) (lf 13690945612) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876069) (lf 6125012663782550487052) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3375461) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727649128487) (lf 94564040146984) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564335753) (lf 126458870415456) (lf 14564335753) (lf 14564335753)) (node (lf 130857051963562) (lf 828753600833699860) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14161191059) (lf 5771689995) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 1008900880973856812) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1103490771094913056) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 8560054946807259938842) (lf 17114783975) (lf 17114783975))) (node (node (lf 102814874558611) (lf 112159246434380) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 1026943867054456884) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 1103509465611436106) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 7969786166841337839658) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454609) (lf 85767947190300) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 1144030862041071700) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 8560027917512914272268) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (node (lf 11611234467) (lf 1008908577555300392) (lf 11611234467) (lf 11611234467)) (node (lf 59928551710733) (lf 1103469878763061256) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584176538181550126) (lf 7674539171474529533974) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117108525670547) (lf 1008900880973791243) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 9150539918246993887276) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530389) (lf 1103503965503078436) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007675) (lf 828755800662294560) (lf 1007675) (lf 1007675))) (node (node (lf 88521223397517) (lf 14227767307) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107357) (lf 8265060181606887161914) (lf 12685107357) (lf 12685107357)) (node (lf 105785658228184424664121374) (lf 5903651732698609958920) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 7674737344151785357360) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 3490125) (lf 188423) (lf 188423)) (node (lf 15235113123) (lf 918820091930968092) (lf 15235113123) (lf 15235113123)) (node (lf 15369609349) (lf 125351037190230) (lf 15369609349) (lf 15369609349)) (node (lf 135805726941351) (lf 972878683977744396) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (node (lf 11068532857727317475340) (lf 13690830888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465223) (lf 1103469879031496716) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 1044936278686892054) (lf 811091) (lf 811091))) (node (node (lf 10134659209) (lf 126452897726516) (lf 10134659209) (lf 10134659209)) (node (lf 29140480991253) (lf 139649520484396) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 1103496269324222506) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 7969741127546529169444) (lf 2089087) (lf 2089087))) (node (node (lf 2214846491) (lf 139647037456470) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405471) (lf 139650460008506) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287299617) (lf 936849886690279432) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440925) (lf 999907981276201030) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106507) (lf 3178841) (lf 106507) (lf 106507)) (node (lf 125355869642884) (lf 1026906483659063324) (lf 125355869642884) (lf 125355869642884)) (node (lf 1777863) (lf 16643981398) (lf 1777863) (lf 1777863)) (node (lf 1621361843598311464) (lf 5903633724897170210836) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 14026940557) (lf 837755296490422283) (lf 14026940557) (lf 14026940557)) (node (lf 8707709974640019669132) (lf 737320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 1103478675661520916) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 8560289131788860375062) (lf 958565) (lf 958565))) (node (node (lf 14563942537) (lf 12482723851) (lf 14563942537) (lf 14563942537)) (node (lf 12013854871) (lf 1008922871206674484) (lf 12013854871) (lf 12013854871)) (node (lf 104576584825608357357961242) (lf 118759604838488) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249067233) (lf 8191246171619522560036) (lf 17249067233) (lf 17249067233))) (node (node (lf 14966579355) (lf 1144037459110920203) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 9371954901322555981888) (lf 35738356162593) (lf 35738356162593)) (node (lf 8302034753247350751392) (lf 6493920523659648335884) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457321) (lf 8560181067388035842110) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p37540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc2729198a34b137402e842d08d9468e02e846ca343002403847bf8f7e030a8cfc05d029d467606480db0689466e8938864a3330aa488ec05d223920de06187bb117220dc1ea51978f6a030a8cac39f07b1464e13f8286a323080c1c948c391c2230c372518f87920e4a8c6c05d05320104037518b873e0f528c4d0db00ed461e076829d060e1fe28c2c3ff0675460e2ed850ca1cf077406480db0ec20f5c1fe83488ff3017488988910ff20a14009800721cd444e02e87a90f9a444a8c0c76107ad45fe45c8836a1e3006406190f10f1d20264488808a08f176c2709046a2fb2184286517b84a20bf2429c83b10a545e62058348a2ef0144174917584a209d23dbc7b7018543ce1cf80c321e60652823c0c30a1a411c3da5173a29210128b8c0fd068145be8948218a2db0dbc212516b80ba0394049807122d3449c3d85167822a0532158c39f056145962c485250b5a15fa8b1c1fd22c30c741fd515381b6454a8afc0830561457689f82ab0ffe234a89fc6fd227d456e19a8404a2b30f34200515791de20b6470882ca2ab1f243f448079172201a8a9c0c90691451e07e9146a2a3041c1a4514f90d620ec3d9514d86360d22055c08701fa0bb4055514b847a181a8a4c8cf1081451e1768344a28b1ca48a1c747119a238446f47ff917e1ffa3cec79d10e5450644c85e2a27f1c34394513d91de221e4708886919f2344467513b8f7a030a859c87d113a23ca437c8e110dd4206381834f06c520064009081066d20ae859882a8ecf1c542d88766a2730d3c1b048eb91da23ac8635137822a055289ac4f701c11e6607c8798a267093c13a51258e060d3c89251318566200e06190f1100544be46c8800a25b0924321828ca25723243fa51298fd2449e46487a4a20f017c0a6415580be030c8838154a24b0d8485383a2a24723b441551218e060d848628728902b200c40a83388f5f236c3d75119a1ba0ce23cfc79f0ecd02ae02880aa8f23030c3dc87910fea0a2a882c8db10051fc603091188f33021c02380aa8f2f214c06187990f7d1e363f887f90f1a1e5c3d088512209447e3dc80c2a23b030c3da87b90f1a1e443d0884d220b4414039511b9192213288cc249050d445e216855508e5445608a9108a22701bc002814ca223024c19b87af102b236c40a510f811a443627880e0a217441c06151098f2a030a3e4c8c90f91441e3e488c90f711e563ca87ba90371e5c40d5105801211b23e2c8d90f89440e1358b20a203017c02080ed21ff01bc86dc0c321b61e8287ec8b90fad43ee1358c688f9721243f247958f2a1f2c0a650f980c2030c3dc87910fea0a12871d0e30fe143de0f3814ca1eb23643f847d391b61f4a424c8d9109143ce3e990f191b61eda877c40f07f543b63f2821aa1d7030c86d87e4834b02240d250e98f9622e43fb50e7829a01bc872c7c521c723643d047c191b61f02870c7970ff109fe3fc80c30f2e1ef213bc277004209fa0d3c089034d437e1248284834f04840d350dd8186204c86dc8d90f694366386876521af40a439350d5804600dc13a479f91d61e7c46ec8dd0e8d434e04481a6a1a313fc2e9502b8e1a40aa867c0dd07f5429e853882aa19b096412d86f88f3b1e7446a50cb8e121d72864c1930369431e38690aaa12f425c41550c5919a208647088208f37233c3cd88410801430e1968400a1831e3485fc8610a1542f610283fb2177037c2e850ad8e8e179485688dea1731c743828785072e1cd285bc843080542d61298038a1671e7c41e50b184a2014413c50af8bc221bc856c8e1112d42ae39d87669047208c201879b108142a647590a791da207a852c36320cf1d1c83388228e571bf439548c5918a1b92851c7df10e323444384885910a23b43ed50a18e321dda84fc88b113a20c284ec86d213723b44425099910a425e47688caa12b08dc303509390da21de4768876a1231f7c847c8d1104542361e1875ca1170c8c16450898bc2226646788d11131421e3be8732a10b094417382c8a1070f841d945f7887217da840c8d9102541fe1de83b6a0fb032406685caa0f713fc83cc2030b9541de3c0907587821d72000c009000a000426f855108d6053c839c84f20e322e43e546538c92194c37c506f8e421722836c0d301b200e2835c6ff0c5641a63a388a320cf2344471425384a6095437c50658e321722831cb5d077a2f72830c50301c1417e08f852ca0bb167c26c505b89ea4162741ceb51d061544755505983f2172a82bc71b0e6d415606380d504811ce63828738a0a71c1438c8734a0a3041c1a3504f820e413620c8348a08f236443045fb863e1b3a2fbc08d09f212d22f8c5fb0bee1d722f4c5f10bd21d722e6c08d0866411a2e4c5cd01ba1722825c1f90be6412627a85cea08f132427884b4a08b1d1c20088df11c220fa821c5a7078a1d72820c5a70eb940fe2be903d8e8e221447688dca077095c16450398dfa1ca431288cd11432384450503785ba40d63a3880d117e2392819c59f0eb916e639e85b90b0a13a43b150318b1215fa817c11f02520752289c5130a360382816c6fd0e1a1cec335866f0ce21ad4815c7290eca40a6465902791da23aa812c129034540868109023989a157c63650218ac2158c61d501f8a5214ac01c501d8dfa1cac36b8360a037162439e85ad0a4a15f2393c6fd0e4d) (ReplayFast.packedGroup 6 0x49462d1875ca49f0e7c0f48194a49b0d541db524b88160c741a443df87be0382924c31d040a474a830c20520c1491e36792458c2a1a72921c5df0a11490635682fea3f7080403391faa47f086c04a923d8f5e1f9a91dc287002e11b2918c503246148e627f847aa46f0c1c31d86b8a0c30cac83052358c221a72919c7c30f6148c63b9921ca45f0d3c1d0522d8bbe086a915c64f08f548a60a79227a1d20a32912c14f003341c400c5223913a1efc3d0885300de00242355221917e04da90fc555029d43b644e90eca43b0cac367521b91221aea90cc43108f5485e0148274a42b206c19d52138c6a11ea908c7730ba51f5e0ca87d7056d483e0779182a41b1e8487a828489ab1354057520b86560bee28080e085ef0bec3ac82f68edb0cac3b683faa4131dcc2e852078d561d72902d2010f59480e8c28070a4031f1487b51ff822a077c3d887c9220d475604987b1236b449c03751ab81fe134c05751a38d5a0bf2400c083059a091c4004815860a20528cfc747108a100a8ccc437086a1be28cbc05105ea135c057519383d622728c3c06f230b439487b518389c6142a829c77d20a545ae3d0912d8f8a441a892c305059a2056123881505654446471889b0bc10e46074804505aa44421c4c3890de20e42400c3051001444603f9110a22f01848c9479180c21e423cfc73b0f3d440607b850aa1b302148cc479789ca1e5a3c6c0630f1940c60f091008feb01843fa42b181060ac2815c4e1230523b618491848b8713bc2e148e9862646d2473c06322592396273911691c301fc8b548df8e7640aa0a6c1e10299236e03591d491b307848cf48d183c2461a464c4df2345231603f91aa917f1cfc89248bd8e764362037c05d00dd01d602e807480e30174038407780ba01da2c2c73d0b09160639e85808afb1cf42be46278dfe189a314c6ff0c5106560408194850b0184142409780fe025a159c0830565065e0408196833302040cc446f80c611ba236c06308d9024e03f809289570214255446b80c611aa239c06308e511c6031847085130184144428d80c20a32143c061050d0a2e030828a829f017c0a7415180be05420a9c05f02a512a604284a8812b01fc04a409980fe02621b2c70306c90d8e381836286cf1c0c1b345398e0214e229ec7010a7914ee380853a8a6f1c0429b43618e060d8215bc083056d12b604284ac8e531bf439447638e761d8a1d0c73f0741160e39e85828aff1cf42bf48bb8e7a40c21d3c73f074d0e9639f83a487471cfc1d1472d8dfa1cb229ac7010a691d9639d87648ed31cec3b442b581060ad2315c6ff0c55188e37f86228c4b1bfc31248b991a2231243dc8d110f5228e46888a29167238446f485b91c2216a405c8e110151f7647087dc915f23244574881919222023e1c8c90f85227646c91968f1723643c5485591b222ca423c8d910a9211642388449067211c4194829908e20a2408c84710211f8e42387e29137227444d488b913a222a43ec89d10f921ce44e887290bf227442f47e1913a1f82455c8bf1155217645f885c914b22fc452479391da1e4a41dc83b1179224e41d889290d720ec4354891912222ea458c89111611fbe44887ee911f22e444748839172220a3f5c8b90fd51e3e46d878e8e8f23a43a348e391ce1d1a46fc8df0e8d231e47287469183238c3a346e5918e1b923c9c8c10dc900663c980188f1f1e3c00c478b8f1600628b7c0ed00ba45ba8e1c061238543de08a805f21ed44e63819138a2cb1cf48b247678e761d9a845c08b2115421e3829086a0af1c1482b50858116421225ac08d096902c604380b0815f021c05746338e0e18ca14ac06905290b2604582c8a077022c81d47318e0a1cc22a3c7090a8d02b604380ac8e671c1439947378e0a1cda39ac7050e6940960449024834702240d141a1811206828fec77f0eb947ee19591349003200415951f98d5e1d728b7d16f00dd47de1658274901b186c01c47a5904a22fc40641d38f4a232440b918483a3074c3ad81d0a3eb0c2407983ff066d459e0f4806122cd416e2f9905a88f701ac23d518b8bde201e0fc85d08faf201c3eb50dfa22620e64488838884f0c4c03081e92316109c86f47f5862607a41cf90df07b2109e3fa88c91069107e213874f083d216641d88588fa323643e851f380fe03a416a804501250536088814ca3e30bfc8f7c0fd069147b608191e8a3d700d423151e9872a0d228f3c08903fe474a8f2c31b0689478e0fa80e0a3c300dc23151df849e09ea8eec0c9019a174a401c803056d476e1ca8422a3b313fc33747bb8baa087a061c7bb0185475e2b98606a3ab042c27980e0a3a7042c8e8c4f501c1473e18f8348a39b08bc214479580ba030c02e8794a3970b2c19c51c9886200e28e3c3ff0431430604181548f6b030c86087b4a38b21243d0479780ba02143cb91a4a2ab455410f51c3861a437a8e0c10b237946fe25b851c90af236c42b51bd81160c6407051bb80ba01ce06187b511b21e8403980072325170e3b085c2a34301748d0484d80ba46ea3dcc0c30f6a1ee446c88c90f4221348ddc071001211aa8dcc0fd236f01a418d80e0a36b07a40409136a367033406f8344a363175428651af8bda173a8d6c5030ba546ae01e8096a3530e4c0b3838a8f7b030c3de889111761af28d3c0cd069120168938804a333)) (q (ReplayFast.packedGroup 6 0x16342c58c1718761aac86553e38efe1c2c9f14603844a180a9f0c77f27c24f8e3608774a7c31d6c3ac83c913b6275c3bf85ab0b8a1dcc070861525221a6425382af074220c444585850afa06440c9858d0b1629ec60b8c3b044a027c0e885190a86181a9efc7110e161c3c63c877f0d821dda98ac3bb26294f760348295005e0382442c8cd1142188a0dbc885036d4f6e1dd875ca7b31c7c3ba50758f0e41d21b2c6e106c94e5e36a86d7272d180e2d08602a7271c841f39392a7af1c3439346df8dbe18a2983c591260d42163089235210a1a5a9eac85f114d4f4e30882bb0d312176463885d098d4f462c485af0af94f3e1e286b301520bf29e6c44708b200e2851c1bb214614ea8f5c01f23d54f2e3528269066a0b829e4c05301614916046808b24894e8638193a08e671e1439953c78f0a15bc39a5275a4ea01ba9e2c8770ab14f0e2ba8734a78309a431553bf861a2272878c42d21e14cde99b85e2a77b00640a653b1811a021c35593b0a7771b949dcc8730a694ede2d384d8a76b1ad43b253b3919a208484053b18a2a13629d7c363275b20a446b872aa757021c00e808b005e09ec17f53a9810e022c17e82f70d623a5a9d3c625104b229441253998786021c0449398a74b3a4c0d68df8a74724b433c8a04a743419c89c539f8f02491a9cec8cd2737208489c53998b4208dc0eb4e7f8a4614da73ece7d1be606b473f53978a6e0d8c9cac82910e94e4e3c087788c8f191c37c53918782021c00e808b005e41dc9c7d29305fd4dee46388a50c454a9627292a49d2f0074017827a9d171cfc4594e379d164dec74b81af1c6d3a2e7458f06a6fb20a49be538d869e42929c5c5af0afd4e2601e807122d223129c3c22f08454e1604380890b4208c40eb4e2b836206ac7155383917223c29c0c0d1018a0d1296fd2df11814dfe97d8534a6fb235c3944e8b9d1606c4712537b835606b47014e3b835e38ea9bcc32104ae0a529bbc31b26d54dd602980aea6e71b4c36f8556a6e31c0c41088b305b20d9a9b7c25d04be1be29b6c083060a44ea9b5c24f05294da697e83c501594d9e2e89365819214729b1c4e9085a190c23953618c8611c29afc08509ce22729aec2a91f2d4d6e18981f1223d4d662eb85c0a6af03f417280aea6ab041c9a9c1f701c14d4620c8342a69f041c9a6c1f901c14d2e18c8344a6930c64171934784a20b229a2c403107e210441088cf203923ae47588caa6874cd40708089076d4a36946846aa27b44f42bf53418d3e1aac25a533f821203ec70452a189be4a84238533d807a4cee25e8094895315ec254533983ce04540ca519ba336142a99bc89b11c54cd6045832301c14cce3558698a6631734703532f822204546fa532d824e434a995c78f0f454ca6167824922bd4c9e02c862f04f54c9602c8038a647185c990c7230df14c7e1828247059a0aca98ec4ed0c7211b2885c1e12216054a98dc3ad21154c661e482af07610d2e07e80ae86870d2c0658342a62f423c420531587b60d541d853138b4e02a40ed531197622ad433c8ba8a61f10a49248606a61b182c312530b8a42157429b53078a424c1a984c89b11e54c1e2ae87670a6e21c447853058f0a1d72981c11b034142161929084a603140c36752ff81fe147297ec0ff015d4bee43988e2a5f321bc45086230dbe14d297bc59709894bd62db8584a5e70f341d252f18b6215842f152ef8f0e17f2976c82f211e4202975c2c120fd4b862af92e10a6d4ba63088696a5cf08dc21152e587920eca971c5af0b014b8643988d50e554b7e4388536a5bb1c3439552db86460fea95ec59525794b6628385e0a5af158c29a52d5877a1d7295bc58b256d4b4e388872b25a345242014225846a089407052cf8286151a0dcc13303714b362af92bea5970b0434c52c98e8e1b4439552c791ba0d3c89183a6a58b450c39352c385820ec2960c34f074d4afe8a1872aa57b020403f8215036d4aee8b288892573233c39552b78a46160a95ac06110a2446c870911f001e0a1a959c08509d22272958c08701f60382957c01f04e948f610c923d01254ab602980aca557015413d52a98f5e212a953c2a9254b10b4951c46d25434714037529f89fe07cc81282350b954a760fc810923a1239602f855511ca4a6e839814ea533010c02f80e7252e05343e287aca52f06c4049529586120ffc1ea52938e0e09ea948c6150d2d20de18483ff106d4a3e2d081daa51b4714038528b9cea190c7355289808e02b2943c1fb02420682942c6390d7118162b985ff8c0a1d342ff5283863a0d12940c093247a086a93fc3ff03c645ba93ec1ed220d49ee08d81f3037a068291ac6a9246949e60858344a4ef0104037480d8c3a203232ec035023a047c23d86578cae197437c443d8b4a1d7221dc43d08761be2879c083061e43ca401c083061e0e7c4015275a1c60a1a939d16721d20a1220ed0e9220d105e0e69273083a105c3ae5273839617c41a4834b01be02a428e44d585e21352938c31d020e103c1a0526f8a4615f28c6c245241a4632936c10b069149ae0d68218a4d3138444e526780ce08040704415882a1d72932d1690129498e435850ca4c31aac34e525f8d8e1dd292ec3fb077e493287cc30d0492020c87c525b863e0d0292cc31f0689478e03391e2a4af0c748a852558622447a929c4e31139) (q (ReplayFast.packedGroup 6 0x426c44a4023804609eaa72c33f06014c163829304a9c74b04853913891d723ac39554e1879a2f32a6fc5b10bc5507e3b39309283d4b86099871125c15376467913ea9b72a440998c58a9b322cc466913ea217017c88550d78c7a435aa6bc395071122fe1e688bea9ab1cec45988cd27ad534e18c8348a9a3233439354cf831212640c254cd842a06d2a65c4870cde1a1aa64c7190ef1531e08d8148a98b085460254c383e60902a5dcd291b5a176c6d24d27a976175c2ef8d26a98314dca5fc6e306c54b1e39f92c6a287450c39654bd8ac615745c854bb9a4a176c6d454b98ac24afa851c599214546d607891b4a7c316849f052a789ca4a9a940c0e7250143ce0f490f2900707a440154b781e25222442c673110948fe073923ea71f1d449c7484d81e2213219dc0f706754d6e030935aa96b03b410d536789ea4d9a9acc4e126b14a8607892a091cb07bc4725195861e4652942c4ed250949ce18992728cbb140432e547989c644023cbc0f10f2d224e3569478808b011444950858eb242120ccc1eb03314d862769360a6ab0c749aa529780864a5a97ac52525e94b8e2c492e285630c3c158502b81ea40aa476c0f311d9170e0f885c291cf0c4447348e1807a238246fc6fd11bd521602c9484a8fb07fca3e54b383fe068aa25c04328954f4e35693d2a763167c9d853c787364f1a985c59126154da607f936889ab03fc26a414d80be0532462c0e51189420e1dd9082a9431e04a5052e98d524ba2a58c1ff28fd51d63259474a1431df4850503b864240eaa53c5890b26268242fc6a91406258ca53807f010a1a8404186ad128a09b416f880f10be1312a57c6430f1952b60408083258152ae281832501c152a613682dea94f1aac4d354a586aa0e2aa51c6ef0e6952861f393eea93f00cc00f827a8f731ee400180112519527625a9234a93718443548632a6834d0434c549981de1e32a4bc6f7071d52568728070a267012c89952a3859a47d23c6d2a30f19524e281820524114f9e12493e69e1b1dfc3bc4e3b80aa052252fc58b0b32165c52f4e2d9c5a38ec7864cb18b3a151a38bc7170e221c5465854918216041c2ff548f8e46183c332548d82060d22a45c133260d475601e91d4a913177c2865487848a0c4c142528981f24a22a42c2e30c5e520e1288278a193163c86454818c3200e286bc70d21ae1d8a8eac0e523a951fe09490d2a8fb13ec2e7547b8d56186c2588696a8f30b0417c5477845e0f0c3c08422a8eb1bb437486f3219a51ce18d829493931a8c31148858e1e182c4428728936727244d98561135927262b1855f139151c630586730e52233445088c30e82188a9fdc64327f551be2d381da8f5b1eb442384aaa8db1e84037546b837e02b2a34c58b0a4614d2a33c58b0a46517aa32c76320521caa91fc043247d518e3cd872ca8c317b42e5523d81ce48f2a2fc86f0a69517629686f89c5b06c40d58e2ca8b70e644ee54598dde1bdc1c9545780ce062aa2ac1ef243d514e1e48388a42f0bac90b41cb83961d72a28c4d10159513e3d78092a89b17b40c352178036485aa25c1b101ce025291fc1b1247d38e602180e71c715126360866ea88f41c40a9489385aa025a2dec5bd11261f3aa22c8570955106ea06841588361052a21c245050951063ce872ca87f0efc0d1543d90520d9aa1dc7110e5550e61228297050950de39490c506c51fc618687f0a31b0a648c6543591d644faa19c1e1043d502e390940a9cff162c73f53ada75a4202a18c2991ee950be36b8362849709341258792a85b213c88d9071223e00340a7542b8ebe1742a14c60f0c65376e6ed8dd4a84f243c10a8996a4670c4c3fc466d90420d9a334c66d0dda19a2784c1e11be538e60d892329c4f389c78481af1c71389e0d881ab1c4d50963868762a7670f34863513783ce44da6dfc8cd1b7320841b04db784d644e26dad3b30e5936ce6d98db91b6206b46db4db39b6636d40d78dbe9b6706c40d58db2a847228413686a50c5548ce04a9233027150864378897283f16442f152a3802e001c95150878e32421a9e0c6a5278150762c4879ea5534aa404a541b8d6241da399c71d072e1ccaa0cc6b10eb9505e29085349bb30a5c14c8dd8a82b20941b054138732504a6dec06b00ce01946f68dbd0aa237aaa09c57728263fc40358fdf00ce3b742a889d6a827036406a94130efa1742a09c0d901aa1cd438c85d0a8231004a07c84511e9376e14b8ddaa6270f14989540d81ae031c1a4540b80d2019c1f883550725424e2ac90930a69502614e82991ed1501e307866aa80b0a747d7540380d2019c1f38388a71f1d549c7484d8f4e213c42654018d261a54332529583c64a523c6c78d050d4ffe1de83b2a7fb09149fdc315050d46d628491b510c94fe630a869ea7ef19549b553f58d86185433253f389a24fc621984b4a7df1c843bb5041877e41020ccc57b03314fb60f38115029d4fae02f81ef2275110622086f8a7d3031c062843300ae00e29f3c30d05194f960f6814ea7c720ec35c52d1a5a21cb29f0c3c503ae4a3c9efc11b21a5432e3888c630e1e1c4463c877f0dae1c2c36a86d10dfa4f7c1e483f707f20fc45e693e127c616ac3b9861521964f94350874711ba20cc84d83a10afa0abc253869ea7cb185436b86d525221a6425382af0afa427c1d050cb8b0e) (ReplayFast.packedGroup 6 0x3202ad5c26d2b55586e16a91d498f71c4c63d56198bfa181c2e28224ac2f1634afe55078a46541ab0ac7230ccd584e622858d181d584633c8ad0ac1f2d741368bb0abd357a446e50b38e2a42cc3b1513d8e2a16dc292913d0ec55836649858b18b1582e1df83f5033a0ecab04c51523ad4ee629193b88a23146428880e0a97316942a354818dfa52e2a0ad4150c49185e30b9480ac0f16dc97250b3a1661562b02c6e30afd228e35288a2a5cb23344658887204e4b942bf5603abee4592475c70d11d556860c892baa5731d9c95c88f0a78b4f1446548a38dfe09b446088a3211e56841b052bb8ac24aea16ec2af05b958069ca853aabff57a440f55fd8e2a14942db913d215557ee644858b18992bee56d858d15f557be3be94c92bde172a052c0a528dd558e1369562abf316b464055f783220752ab1d563164957d60a1856f0a8d57ce1cc8734abbb1644aee55f1a62e0d8aaf7c77d2142140ca6455ed89f6172a28bc50f0a2d0bee03582faa05310ec23d47658e5640a43b252bb8e224aeaaf5c71f0eed57a684d857ea15f42bca3455e781ce1ebc94b55e5911221c4a3455e387925482aa3c34d2a8d57861cc8736abbf547ca0955dd8b123112aedc033006e14b2aecc0cd0ba1575e45988ef0ec556e645988ef0ed15106620938b80a60762990c1912b714b3638892cc983716ac3bc4c0b9836302a5cec57d173a160a844d0890e5531060ea81d901f602ba605cc0b0b2616246044c0b9816163462052c98e0e183c99052bfa59220a41b086dd0dae4afa80ec523271521d643a88731052235480e4539a88214e2aeac3350801515e0329456804b022401295caaba70d741d855d18b6216bc63155cf8dfa22ca841c4fb09fa55625cec19121052e4eae78b9d0b5a2e4aae7c5b10b5e2e22ae6cab50cee2eba8a1c6fd2285572e1d983b501160d72841c5ab21055726044808b07690d761ad835d0071571e044808703b15706189918ca14b1c0c8525083a1065702964c8d7259157161d895c38d221be2ae0c78107c21de239cc56f07361ce288ac05f222952fea5f857e846708cc2125571828655c2a08d4110ec956fe1338360ab7b16dca1255bb8e0e1abc82055b18e0656c2adcc20903a956de1aa83f1076556d61aa83f1076156ce2bb9056aadb1cf4ab655b1916656be41f8404a8431574a10506b84da41aaad6c2d506cd55663be9558ab5744fcad4d039119a1b846dc54158dae5052ad3c88b2b4b1a8c47155a3a9ea1cb2ad0c6e10c51567e38187df0fc6423cacec7470dba0d8aa66c5952999566e2c9858918392a86136826b15413086610858d0b1230a2610cc8b0b2630821b2d08f06c9566639186190df1565e136826b154d56562db85af18dd564e1aa9569aad2046c1db55918dfa4afaac7cf91053a377aac6cc250b1a3212633c70d0e22319aac5c70f0e2231f2962c6fd2589562637a83b0ab0f450439555858e56098ca7a4b0384ce2c0a9d3d3a706cd42de3f090b6ab070d541f683b0ab0315b42a34b7796ee164c2ca8a629453166c5144b77984a166c5414a41ab022ddc2cd8a40ab03164c2ca8a3aa5cb431c0c892e4aaff0cd48224c13988e1634609557d8e0a0d54abdc71d0df155e638188b28f371e6c39453d7a1124f5aabbc3550771556e196955aa773149461e48a7a772229a54cc26d04d62a62abac58b0b2e3072ab9c55b26fd55c611781daaad720a4ab5556f8d464dfa611c58b0b2e308aab6c52326fd55ae36b83609837162c2cb8591183531c62af8c70aad30d541db95370345559e37386e90cc955962aa8e0caac709ac55455618b621d8a861c3c921855446a888c48904b20941b3555f8e761c34a9e555d86aa1c8c1c7541f8b62507a9bfc70126fd556e1048404aab31c643ba44c5898a4f5431440b180a202c2aabc23d0c01110621f8440a87b50f43a355558abe158c634555387760d541ed83b2aaa3158caa7c13329f12986530954f14b6164c536554f8b2a166c6054a618b2e16442cc8a60aa9b01440564a698ac229a2aa5c56329f34e5ca7c554982664e5ca94554784c60d82841c6f121055516413882910e61d1c36d853a910b1a8c442554387e21c843bc5541826654fea5f853aaa7b1c0c95f54218b625084985550faa1e3272a9dc5b1266d49360d1924caa73157c53b553786aa54d61f783b0aa6741fca98c3b12a5f07f40d1552da0d21892a95c2151ead54a6a7a872aaa4f023480f8547086604fc01c55258e2a16dc3cf48998bc6226439352b98e1a4ae2a91c6fd0dfe2eaaa90c77d2991547e50c89f90b62275aa8ec6fd0e06259aa8dc193258152e638894b8aa330c8ca8bc1fd07f554560c892c0a5af158c96b872c8a2f145c0705513865a10128b9d1730e5554462b08c36aa1f157463a550d84420382a85c12d03220762a82c3f12a094b5e466886f25ad542609990c4aa0f148463155058e421dea853d0a7245d540e39f938d8e064e3284bc3cd227e425c91750c5a102431489f55018e420e2aa7fc71f0cdd5376a6e88f0a9fb0e34a7dc1fb0242068aa7cc72b29832334410886f298136fe6df872ca9b31ceca6c542f91662304466908f285e1ca297dd2fb0a7553de1f7838ca9eb19b446654f38a464f42a78c5b718d553be2d79434a9db016413d54eba62e1012a74c0f70f694b8629092e0a9cf)))) (q (q (ReplayFast.packedGroup 6 0x21dc4f78525257615640f390f71bda1f1c1e5933886831c2c395872113be179c37688eb28ca0f441e683cf0d6a37b406b80c7003600a4490897712764b2c19a8267068209d47b74ded8e56235444d88cb10ee233444385890a4a4aec80d85e10ab2020426e911493bf1c2c39588d511365a94378896911f623ac1e683c9128e0efc1d995a112ad179e46b884511aa226c10b85e701ee1012488c3bf076521b625386968dcb5b5439096cf2d825b0c6f6870b0e460e54a6b83c907b62f4c47586fd13be270c50889830a4224441a7886d10e61b9443b88d526e618dc3934ded81b203542e886ef018e019c0328027003615b42278ef91bda4b3c05681a31cf23cdc01e80e524055b5e39189d4adab5b0c4fc856113ad4b3e2d292ceada720b4b6556d18b225ae2a6bc06900ce535a6f8c19322c937ae03580651bd6190c6f856cf8e42547ab66c5a50286560208bc117022214da442c9b3089e267c22a8885139d5b2e1a783a2a903164c3519480ad9315b4488c9f900ce01944e1930b025a04cc0c2822f12215b0639089f912a6036406a85d112d216c4b60806b072a3f7ab60c9f912a625a42d880d901aa1744b6185612d9201a40338ecf12a60e54b6056c9a1ae1c8c4af56c78d6a519286bc64321ad517e290859100d601a47ce90092d8a517c47756c58e161d8c3218723141d5b0e38e8a12ab0f28742d889dca0d341a44e453418b22158cac3493b81b200ac4bb893b05824d0229ec5990a795b0603580691f1a15547ca56bf80d2019c37a86ed071d5af639f834f0f2537766e786431bb95aee2aa88d8ad732334b5bc86f282d5a4e035806900ce1c8cb4d86f507254b0e1de92c2abeb4b2c1609588a5971ab496549fd936627042ae89fcab5b1984b29484d89be213219dc30b067546560f4919491271694afa47398f0a1ce2074c3bd112501160748044a52f039c94b54c98efa5322a91c6b12d252f4e39d8bd2a9d71c0ca9153c38e3a1e0c1cc93c2a1cf0c5c87354718dfe51c2884c05f221120de0f18836882f03fc20b542d80be50b2946c1e12c552366426907111b20054002928ca26f020489b42d785ae56b29b8d4eb21010b5e3a082d726e256baad6c8b3118220fc84795ad08094c262f0930921555ad619f833d01c15ace2c688c0a9931c643ba832b29915ac638f86cd0eed426639490990afd5abe0999080ad5b042489a53398fa64ce2b55d0c92123424484056a98ad632c2b53c31f269d0fae1f583e901c1555e2b59556ad4b08542ca85e2a9cb0274a7256a3ad020d1292ec6ef0de204aa012c3bf0112022c06780d124ba0092b50c0f9015d55b62c5956c98f71c3463d569f8cbe1be2b4ec3c3046e4a3ab4dc7230cd504fe1ae813ead33164ca4056978a56434ab4ad2db03ee07f40eb413f8b4a407c09f8038ad27184c138863298fb00e40cf95ca8e2f1c5c63e56918b624442af2c143046215ac30081d12962151aa79d5e529e55a3e1a79684acdb099cb36568d8e7e2d9a5e9c73d0e7e2f4ab45c6d721555a26166922eacf7022404583b69f3f1d3c0ed4f65879a575272bc08d2cf5173e2e7947d1c9b08141d94e3d9c7a3e7c72b82d11ed938f671e82cd05aa393271ece3d059e3d92b43c2af25e55a161e683a2ad07031c06b8340acff037cb3f568186320c7c34c56598c2218cc02c9658acff03341a0567d83fa434a957c033255d59ee2198038a9ab1bf4a6a562b8222053a21fc43f0969322e308962a98cb565463285b1191559e61e4882390460d82b3bcde11f6a0a747c94c7b8e2e31eab3ac38b2ce705bc1c95671864e0a52b37c3cd080559b6aea931722713f567ea8ff10ec23fd209fd647027e0efcb35c19f025605a40ea56698e46595437c5409807e01c26ebcdd71b8e50247ae566784ce599619a82daacc7099c155566184ce44e2b2fc38f024a1be2b2ec0cb01920feab2dd65507155936b268feaacb3184434e91750c6559561ab9654acaf01a406b962ca357014c8d5564b82ae061a6ebd64b1bad58aeb158698acab0d6401c565386520a523b2c70d0ec951963869464aca33e546f18fb71dba23447a4564f9f263ddc14c8de0874b0f348559157074959367f787611fa5592e15182971b9d59266f28fb9053a3e5ab23c5a5203e00e409f8546ac8b076c0ec822121a52e1e5e49139170d590e05493b6ac831bdc1c552c78e064b1ab1fc2310bfd58f61e683a09baf3e14a048dd68f73018c3dc4769879a0e848ab8768ac77047408f86f8ac7304a437c550d845a5432b1bc1f707f558a6b148f850542375ab1ad139079a429ab19d39d227d58ae35686112c5618cc13880590d3a10cc27e808d078a12d49f985a7279e0c7c1a480c7020e00e4989811b03ad58c61248802ac571ab4317962aac5f1634a92562d80ce03541fd8388a7c30894070809d27c1562e394913f2b1531f63878c7cac570f1417f82f9013a473ab14c29f0552373ab13c7070c221ab416086990d3a13f4b1484b5087e589ab14c3df0c221ab4160869d011a1a641e280a90b4e117c9e784b105fe0c7c1388349018e041c01c819f03ad5376a6e9424ac4f0b041e283552b6a4c8c90e83b087bf0b0498a43dd87ba0f7a611c6ad0b4241d2609cc231825588e1189622a74f09b49d356258abe318ab11c5150c095886291858b2bd1587e386961d8e22) (ReplayFast.packedGroup 6 0x178243dc6a910f539e627786be9bdb37b436994149bdb56a43944deb82661664a7c427d80b2478413e4de989ba142a6e9c05904f936f614882749b4f158495c4c1b894e1ad4157869a943b4e0c8554a1189f612d2507c6ab260922f635a88bc9413089c1f2841e940f0e54117841e93df15ccb1f49ed80b2395a4efc4cd25fd27162d595e30805270e2af96b925b92666321863b1fc1265e1839498931307cc0448109221907360f981a0839707340e5498383ee43ba4bbc1c1034525ce02e90fe9227022c04382f7122525261b58377205124ee0828065040a4742498c4e5085a11aa497c11303be065a487c2c904be1a5a47cc5d903ca52d2475c121296522160f3814e8827104c204875c90f7184434c46e5872a500a2f3d6d3107d11a62bb9052842f42049ca930a822f0f2460d405b81de01ba00cc961025e006408b89d700b6156c4fc943b11ae211446688210e2201a40338469042e24c450883950ada26644e186e506aa0e4ca8f89ef0792179c9a08401041e0ccc6f646e581ae03541fd89832d2644e4340826b1411085e2ad943b0b62519435a821688d304bc00c811713ae016c2ad80d901aa17444fc817b03021b942d896c708d11b962ad89f928762334437856d1386155e2c8941688d301a403380650b6251942348ecf1e7a374c1258ea088d301ac03386431bd63d3c7758eab049703b40a6803f2929085e2ad96d100d601a42b689b90c2a19ba02dc55b042e27e4a1d88cd10de5b24a1d88cb204e01a4033805a842f035c0348067049658b20cac6152595045e08b95df13b9045e00c812f13f201a40338117025a05ec0ca9413143a259c1c4838f07920d543b39307130223bc4e0882d02865b2c487819313d9065600c89f90aee561a08bc019025e27e40ca85770ab62874ac3856d1382164423486e5072a07844cb8217132e15b44e085210b221c5447c855b125e22143b3930911de23c447a886f10f621142008333022e155c44ac4df221122164cb806907920f34b39835513011b9629087152125065600c855b13f2019c03281850412577cac381950ada2702125c355071d065650e806900ce16442f18895204e016ea2987668033019c03281950316065406c80d50ba227e4035806900ce286439d80190dfa1c3402d92dd1196409c37285b10ece40247ce8ef91d060c4c2a990d7022207b4883824b244d21e6870828c8dcb006450c805b032a036406a85d12a3e01ac034806720123e7477c8eb528ca23ac86b84ed08e204440f6929a80b7286400c86fd13f21cec0ca806b00ce01942b089b32a3e27140c385890412113c22a899f139e1a8c85694d90a0e19c4252401993f2286406c80d50ba200644eb85b12826259c2ae89c100d6019c00d802908aa281c497827b04d63dfc2a88eca803328640ca80d901aa1744a2d89f90e7601ac034806700ca016c2d88715282636f48048f9d1df23a0c6d388f9007e154c0888187041227b42c485e3112e225444390270496406c8b28767085a00648b344698b6216442f196b7112d065650c812d01b203542e889f900d2019c013801b005206540a481a913ae16c46de941313fa3e7477c8ff102e63d5c0768469062623448c68fcb1f0209d416582ed11c239e2234c5b111d64c1c4e043418b22552a0cac0d901aa174409789f92a3e504c0ca89dd138a16240348067068211a41e4839306aa25cc1e68395131111a60358065218e50d44798671113612940a183950a0e24044c482150bc90d06035806900ce3f7c7ca83892d7e0f24a1a902d0c7a27520cad51f01b203542e8819501b203542e88341028611a21a0c06b00ce0d0476e4469a826036406a85d113f205cc1ca942710f23d5a1a0cff10aa23f7a0cac3411b7a1c544fc812d01aa01a403380270ac23e7477c81950352068c79b90f70f9a438447595290532521a0cac71513f215840338ef9068204b406a80270286068c79b81e7022a43dc3e387d3275a06521a0d41313f2259c2b08341028623ea1a0c95713f2035401381a903463cdc0c989472aa64154a958948825f1c744fc812f0682158444296d6868304bc37286ef13f211a41a09426918742a484044698dca04bc23490550e4221e64ee89f901b2035403580672b0e174476385511e9d11a609786ef06830d044ee4467a81e59ba1a0c55b259e27f2097c72113be0d044bb941313f21c2c0978ee51382164409ac5210aae5adc43c412f8dca0d044bb89df1bd215b44ef897728260d04372893b01b203542e881350e46283c234806900ce3b3c6f48a1d12ce23e44fc80651382119c1e483cf07a20e240c0817b1e7a3a8410b812f2211119ea0f93071f3608240968373030904d64ef897728260d0450e89672a3a27e477289c10a42164439d88f90e16016c3918a0f08ce190c3208763216623bc479886f1186226c985811706a2178c09a93bc9dcb1b941a0897713be15b46f4c0d901aa1744a098a1d13f224ec377806b00d2517c8048f9d13825b14479889b2d4a4b3c48749df868225dca0989dc92ef1c741a089f90e42561a49dc9f9132e504c38c89990b6226221a0d6cf068124862c988b2868327e437280d901aa275c39085d113261c2c39588d7108a01a4033806506822484201840104120cb4b2883731f3637a44688ee492431c84385872b11aa226cb5285e71196)) (q (ReplayFast.packedGroup 6 0x1bee6688aeb0bbe306437d56c18a025b02b61c70723bd5b06ad68661006e11eab5bc1e10aa2054aa44c4df29115a9e0889108abc7020caf156a5a20a0ac2ac3c1c92b0d5a866d78d950c86355ab3dc55106bd46868d088c8ace70164231538981ca4e22ac3c04f0291478602987070e124782a57c0570291478621994ae96ff1c1c384802123c12a860788aa0960f0d7c575c7050e122bac583855d0ac22e12583caeb0e0a561c5bf4aeb8e0e1c145758b7f0abe32741358b0695d71c1c38287090aba158457556518a9a0d7ab24c50108f535666ac863b0c7a365a6accd590c723532ac3c55f17494e8e8a7850a9eb74de49bb82fe9d1f0554a168de5802a11aa6e3c29b1ef63e5c14c8de485373a3c150829b1b8d3a3e7ae82a71b9d373683f81fd0761372e11486009b8b58a4b244dc383fe0692567cdcb1b9a3d6c6e18dcb1b9a3d6c6e24aab95562a645674dcd9b960a94153829b1b99370e14f8dc29ba71a9c16f44cf899e3e6a4e6c0371ba526d6ac38c6f274526be4d7855f0ac627324d7c9af0ac226d229bc5210abe14da716ce2d1d1d59062d091fcac5b021c045874b0e9e0bfaaf1c30f2211577e1dd967aab571ab492250438d66410a9fcc08d01164fe29d2c6f10dea1992780d2470d353a4e1a493a89d0f4e947434e339c663c040d78e929eb70a8415482a71eb543c627290f0ab5314942bf55a186aa59ea746c08b01120d5483f4e35835e38d2713ce271d19561e3388a172a971c742bb95e0aa57022c04483f12aed547e0d6821aaa3b446c236545f87760ed29a0c71f0c2a4d02a2dc34905ed512633c826b29ea44fa9eac745267319e499c52638b2a164453750fb8c2200d416092cb246a36e627e84b498df022c0469234987b0b041de80e9182b0bfc07e80ac973f4de4a3a869897231c1ca954b7d890235a25a8c7450a692d0e27e921c963f05a41c64b0391422be66dc86e10c4d1bee38287090df62df21afd51f06be1c1463f435f86be158ca2f4af78d4637b2579c0f101de35b20a8c11102a10a26122829905112bae629826b15d52a860388a77a4c61eaa37dd4bd171514ce5598b9f04d22c7a1afc35f171d131e5508b0316a10d7ea8f813328b61d4c3a4835f144a2e4461e856304d629dcb048c1486bf547c382835f0ac631fa1afc12d0ea6156ca8f853328b61c1c3a484c7168630643038c73025a156ca8e818f030e0dd4a8f85330a62516c37486e70e0a1bec1358af715ae1a8c1af94d908fa2bcca248af8983343ec5774b438eaa1d4c0ed870726262d0c5508c6896871d4c3a484d30c0d131e3aa875303b6023c2ad87491686181c269870718e6156c3a987490c0e141c38284c7182a3062263c6a3098e4f543154c159bda1a8c60b4b438e0e1c146348c6f1bda1a943518b4326263052a95c2ed04ed54a63708360aa3f1c2461d551da8b6156c3a987492a3a126c6c2816b092a34443038da5251a07842ef87c90fd23b2c0d48a76aa3b126c69454e1909221fa5bfc7070e123124573826b16fd535e8e28930a7071a949c15471846e18021afc60b0e1e1ca4a3888cd06be228431354d1848a0c1c1434d238ab6349c69185d90bbe368aa57c4d108c5509e25294272553134c9564bab81d624c425e92a895171c1c3828bab02662a2aa4cc48119ad5256305937aa90f041c1804b918e0a2e4261ec707290e2e325c8cb910e0a1c2461e813314f9521e0998a78a8bf31b45c78231026629eaa2dcaf50e0a31fc383867918e5514e07e81daa84f03fc07c84a4a83f1d4c3a4851b186b08ec3034a778e1229dc5c5813318693bae07b8eeaa82b1c8c1c954138d5a185434c540f84d658ca507c5a3141d500e30a93bd8d821a6221ec709078a10f29cad63b00714e0e1368deca5f34be4a6853738df20dec337536f857a41fa9a0c6c10cc94ce61358deca6131b04a5053058d6218ca97fc5032d4d3e2636095589ec3140c27d92909c9b07fc7264ddb8e3e1b0433344d78e0e072c26b86b126e9372e7b08ddb1b953d867b0829d05323dc27b0cf6105463e2277fc1e703d63bfa6eac2a5052e375295cc05d01de0c14061439187fe0c241c8529b806e00bc0148021077e574a916c70d0d4a56aa913c5af284947460d8804301ce024c353944aa2cf011cb50515580a24bf28a6c7550ea6075270fc1b10356387a88ac3130515443637796409e3f020c0408f1ea1df13b4a5750dd8aa24a3286bc0e500dd3ee60f180f50f7d3a6e74d8f7b1f720a5c7cb4e9b9d360a9414d8f849d373da414f8f5c9d3317f408486009d2b2fcca708c809d1b3a347024e899d1237ea747ce0b1d1e06b474d4e8d9d3206b47464e899d1206b474a50a9a15a42a45894ab796162adc1368aa6a167099c1348baaa15b42b45848673161d42b633b8679194d42a6654867519593dfe0208f7ea1270aa403b4819808201c210ec21d0fd6206282ac29506ee4332804c03d01253f2e08a81969f3b4dbc1644f9b89f64fc27c0d36f21153af60f18ebc9eff0a8c0374f6f8aa215927abc42d09ca11b27a7c03d00e13cf62b58395031d3cde2ce856b0c0d3be604180811c413bae18590dd067520066ff8df9100237f2772c1e122aa441a767c4950c0d3b2e07a922c9d8f040c8a64eb589f210e423d4eaba56a11b4750c011002e445a741c31f234e17ea2f0c4ef09c6) (q (ReplayFast.packedGroup 6 0x7840c08df6ae8703d4b5b948910d61f3aba0c103063647a68f48e00ae7f4ddcb818df8ae7b041c8f1573b80d20dfc37c9199024a407c2965739891e383ab9bc42d08d95cd60069106a41726d431e863b1c0a482c708573383da017c914911f02aa44ac009828ca45300340079228ae630c9c33e8dfaae5f0c0c18d8dfb04925bf614690e927d940c60f0972e903b020c3308e0500c6194470780e3019a032406580c5206236c408281012e3238246fb8dff09be0c1416682a522320ce440e886b2df940c63288e0f01c60104153806f0f421ea4818881b1bfe5cae18282cd067140c60858e092062137c2718e050cc23842818c1071bee042c70480e30f8a212431a80832e5638144648015206202f41878e030702441c6f9503180ba40c444e972f9be6078cb96c3811c055cae0838df70216382402096f10f5621aca5b972988fe382ab93d0e300dd5c860858e092e4a038c0818db12e4237ec06597291c0a5c9c14a5729820e37dc0818db103c2020c02e810b1c12038c46c8555103238343d09127113a2b341888e0324623842b93c037019a11eab92c4dd09be5c8e7038eb51c095c86186918ca88707bc0f28df31bee0594a218db0a4230814908571f875a52c466d93790e460dec32d86f8802f005400b814f21d20a1ab8ec84f10a241c4870814f00260a1aa23d447109d5c6e31a86ceae33019408180e0ae2f23ac94783bf034d5c566fb816d00ba01b4071818f06ea0e541b88dfb1c060c4c0f1889d231a020c6fc97139bfa5c461718342ae0b3834b82854b1276382ab86c39d2e1706a40d057059c1a21240b680e308d600440048e0100e20dd41b891271bf64d6c701565b83c60c2444e4acd81060c3c88f416d82da24ec56691c182ce380249dc16f1c0105b60b6893aa35f0c1c1868dff238237f2565c4f70ee646ba49dc1652cb638245658e0309123814276893b06563842b2dc16b00ce137c26e84e31c0a381c708808d08723ad4b8287230cc201e4b2d4acd89b6336c6d8818f06ea0de41b683711bf6380c5668acb0542382470784df09c63814708864f20512b366d880b709b6336c0c7837906da0dc47018acb1c12137c702807720521e8431a970c959737dc0ac80671c165c2c06280cb021604146ff8db1031e0ffc1ba8395073237ec14e8ad3159615842898accae17056403396c91b62063c1ba8dfb2e165c3e23e8e04ae1b43d488a570b816e030426d84e509da381c708808d01c20c9418f8dfd1bfe092414e9709850a5c1e8718076ae0b023427084e31c1a384403d9060ae070a64b80ce0106ea37ea992d19926495b3e0348cdb1efe01bc6fc803b049e5b3ab7fc3751be55bf60f08df329125bd2b7dc86120555bd60b68e0aa88737fc07b82a3008201bc3d090f52dea37ec1839442adeb37fc07b82a3008201bc3d5886b0f52206c3d088492dea18d4b7b8e110a0613f47068e07126215542a58df32df305a470556f79bfe0a8c07b830b26f20ce41668dfcadeb136c07b91a51c0e13f4708833b86761432b79c0412de15a9612b824f05ee382426f806305965b9c6fb80f52de60f0417f875703b65a94b6cc40b1c015a9612b8dfd0106096412180331c060ec4b6c830f03421edcb528df4ade7095c1278ec705ed55968309564927713ac49d8e0cade303c403756ef81ee1432b6cc1e303da5b629b6c67d1bf603dc42a8861116a446c44884ed00c6143419d863526f24dac6fe832726da380cb76c1ed0f6b37cc2d9c3751c010cee27688c9234a11c419d8e070b661ed470656eb86de3802b74d0f71be951b603087bf222e216400b84ac8f230a2c3c890f5000651b2b73c17d1c015b9614f829d1c1e36c433e84a11c1119f618a864309da03dcb6e8db11c02060c0be8e0b1bee522433e8868adc7190c276911b225611b400b93faadc3382cb6fc1831c015b7607b8315053a43bab6dc0f303ca5b5a49dc4e509be381c704808d12754f8eb6d8dfd27c61fc2b6dc4ff040a019499a83ad020237dc0f081a71be55b666f981651bed5b5e31d829f060e5b5c007828727c74f8c3fd56d7860e018433e913aadab408458952758006003c93a56d3810a13748dd56d180ee36c2880c7f91be51ed626f87b510aa218488084b71f351ed618584df0d711aee70183811be50cee2168e070012004418580f709be018c3df87b510d620ec25b86b90d7618d43218dfb06763e6c7065285a6f237f219dc0f70a1a0c2c2eb902b0ec2382c6fb8e0302fe0c9c6d8936b12e60a8c6fc420f861603dc26f80632da2083c19d82a9053e36c47008dfb02fa0dbc6fb8e0303c65b4c98e80110f7e20ec94256d386165b4a107c20f05520a7c6d88e011bf605f41b78df707fe380a107c6390616137c107846d2da721444489284841f0c2c31c84df041e11c4428867d91221ae2107c30b0c72137c10788b50d71083e008830b01ee5b4419c863909be018c66c8cdd115e19f433f86a5250a20ec42a87bf10c244042868593041e16cc2b09336ada30c2c409885525095b3e8cc8038ad9305ac70056c7a5da5b2a10ed1f507fe078c10e464d85da46aa323c64d0c8d5b161e2809d03b54c0eaea93172b7d3cfe2a392cf260537362ed8f3e96731a943518b3897d72fac1e68bc497df03b410c4b6d877a373252bcbef14ae04cc5b6567b9a7a342469b967b19f1) (ReplayFast.packedGroup 6 0x33c6fd806103ea37dc07a82011c060c4c061888f223e446c1018e0d01ba036c24c8e0b0a964d644a4c47126c21d7c31a86cf1c2123a63de8e0909be033c6fd81dd11d237dc07a89490aaa383410281ff21ff380c6fa932f06265d524a4c7bd1c1223a46fb84df01ea23646d889492dc123a63de8e0909be033c6fd96e703e607e40fb8db11bea383470180f10aaa23a24a4c7bd1c12137c0678dfb0aa225246fb96e703e607dc6d88df51c0603c447449498f7a252255fd6c91b611ef6bb087bd143f124c70747bd819e37ec1508a1f01da37dc0fa81f303ee37cc6fa8e030f7a49cc83880070f4e01d250fcabf019e37ec15081dd08fa381431e8eab0626380c40e8a1e910b033c6fd82a119b2383403b87a1224e1f149ad8e03040207f46f98df50a9a4cbc44250e7819e37ec03081dd21fe02046fa81fb2201413630a86930ccd2afe0678dfb054202dc66c8e0d09d6381455f87a100ed33660678dfb03ba080c1028df32466380a55fd0f50182033c6fd8abf0c6a0a2a55fc0b7019e37ec0ee8cd91c062afc7068203246637ca66cc2051c1a2afe2738eb51c0d2aee07980ef152f37dcb738db0943f077410081fd040a37cc997921f1c191ef60fa81f30f791f8e10081fd0f7b5ba46f940cf8b661f8c06747b98caa0a52067cdf30f7a07746d880cf01da1ee49fb8153103b41c43d380768fc75b7c826425989c225ca067cdf703ee380c0fc8e0d03e637d43de80cf2ec6384487b84ef062e1f34ba9883901de439a067cdf703ee380c0f98df50f7a037406d80d5019e336466e8259049e095c6fc8dfd07720e7c114950d044e2afc50f8abb0b2a06ec3f187e10e8e210c1698a972a260bda3dccdb10f7a03b491b8e112ec6093c12b8df91bfa010403787a10f521f1440d881d1c061ee49519240903b07740fe881d265e053a91bcdb101da0774bac97250006001402091091bf20c2c18893271bfe48dc6fe57258f7a03b40ee972500de00348b5572580ba1ef40ee80ed230e43fc6fa831703fa380a9fbcdb10f7a036c705854d0aa2383470281ff03f25d9c6fa8df71c1e03b49fb9187008237e2826d6e71bee1ef40c4836f072a380cba08dff07fe2b423ded04d1be65b243de504da09a1ef2b81c7cf10a611c2826d6e71bee38040c18e0b090612547028949ae8638223dec1dd01b636c43de936b26f237e4baf8dfd05465c0c7088083062237fc6f98e012eda0dbc93689491c1237dcb9280f103e64cbc88447bda09a383c6d8805d03ba18d432886551c22381427697691be608040fd820303ea380c6fa8e0d1bee0c5c3b0808101da1ef2bb4d04d1c1e194470886551c0a13b4bb48e0d040a07e4bb5576d9b6238041518dff0832102cbb5c9491bed5da670285550c6a07740a997658f9e214c885504d9b62032406d82a91c0237fc1ba836f1be61ee48268df6aec7036c14a86512b5a3814bb29762aecf080c10281f91be61ee46fb57659c1e05646f997650aaa383410281f91bee5b7c3dc576581b605646f982950c6a07740a987cf20e2214c3d396df1b6201d4004846eaec7036c14a95ad1c0a18d40ee8e0b02b237cc2a881530f9e41c442987a708de11c400484df00ea3824bb0c4951b615d7e6fc82a70546490670792411bfd5d6e447884eaeb313b42718e05090a3822873d0e71bfd442e2aa847092931ee47078db101da380c06e8cdb264e37e41518dff1c024904708910b1c0a19544a452418192036c328925906924de41e09240a217077418b84ed2216155470681ff1bea4cbcbaac0812211442ea16910b01065d460088dfd08e618d49bc53278f72383c400c24f264d1ee66d880ed1c065d4470888012eaa0a9c6fc93772eb218d470287b91c1a07fc6fa90f70f9e41c442987a700e20024464846d1c12139499857559b6203b40ee97551bf201048c3806f1bea1e840ff87c51c1a054c2aa854d2e523812baad7511c2236c40768e032eb238143dc80771c1a1e840ff87c52dd12006ba88e111b6203b470181dd01ba036c6ff830907fe0aa486f91130ebe20e440d929523ea0e74165903b0d9e37f4330839f1c0a20046fa87b903fe3832ba8cdb101da380c0ee97512eaa37d40ff8e0d0ec25d6c86f8dfeaebb3dfc6fc575b9b6203b4baa8df503fe383470180d5019e336cbad82a71bf2380412787b926ee0ddc1b58e050cb61be40949324aeb7380c70680ed03ba444c41c90e6a1bf03b41ff82a921be0f5abacc0db0cc24daa3dcc0ed03ba032406d855509d61ee4184830f1bfe37f4babc2e306895d56ba88db12eaa38142769752aeab5d446d8975309c611f47045753822a02040ee8794aea336c405a8311062e0c2c6fe8e031bfe08040fe8df31bea48dc6fc8041054e461a91bc3ef2691482e03589b501c24cd41818327063a37f46fd8dff0492482c14387fb107648dab90c3150542136c27f84f309f21af47068e091c0e03c4b6985b50a195596b6f8db0903b095c6fe824f1bf200bc01497210cc22074ab28e04ae43095c6fe824f1bf200dc01780292c9238142aa85511c1a382c28190610ee60814b90918b15960432ba6c2571bfa093c6fc8037005e00a41888e112e9a418470685551c0a5d3e3309648ae9b0c4470883051bfe2074b90574b936a5d1cba4d6eb1c055d1e18483171bfe384408584f7236d5d162a891071c16))))) (q (q (q (ReplayFast.packedGroup 6 0x37f2331c6cf0d1e1dbc37c45c3804e00b406780e30fc6038427b8e088b7f04846fa81e90b6637ec0cc810f004e00b40678e110cc6038c3f180e11c1213cc27a84f11c0a383470386430ec215ec2e1854b1c1616fc45b8e788b7f1f8c70484f51c1a13c4703857b016e43f444781970b7e084c0b48df68b874d8cbad85c28cc7384433181211bea02040cc81e90b6637ec03084e92276224435f8e0d1ec2190c31d88e91c093d863b081991cf11afe27480352472381470085b31bf6190c03081211bea02040cc81e9223e449c88d816b129236c2274c4ed09d25c8a331ce110b6637ec0308121004e00b406786630dda1c7c35f84db09de138c7068e090a26174235fc6351c2237d40f483c90102066401a801f004e00cc89d88910d7e1d84706921109f63d8434f87590d5a572c1645211819e174a331c1250246336c30a86f88cb7196c33186f8a35f382408581051bfe424c6d84199a35e38449088e050332030408780cf19b60d64ae186350d821b0c3ec81251be6174c706976528a9570e0cc830300660a528d7c317235e380a908c1992e92066401a83172e9e38428d7d6eb033141ce0a790731261260e4728df28fb31964b4f41999bf60c4c7018983062a38440cc92111c1906666fd830d1bfa0c5470886931c0e0c4c70191af075a37d41ce83071bfe033c016830313065c646d8802726aa37dc060810f0af606643ea87d9224e21642568009243d46be6fd83071bfe033c016830313065c646d883131c06009c9aa8df701c246bc704830d1bfa0c5470880c1016a00d40198cdb21160cfc96d83590ee61dc43608e0d024a59246f996bb1c09260e0138dfb235e38241868dfd060e37fc1898e03062a384405a8303021e033c66d85031c1a570cb90898307f60d646fb83fd08161a442ed965f070a3b946f95721862a384427e8e070a02381421685031c1a0c346fe83131c060304087839d075a37d42bd81990fb2216425655c3862a1b1c70851af862a384406784f7235d1dc63b895c2ae1707c41b88e02adfb07bc0f28df32dd347046fb4259806e11ec75a964909fe381c70880852dd237ec24082571bfa0c441278df91c1a1f8c70784831b620a9c02082590d7707bc0f886baadd3021427f8e0d0fc6090c03083150902383cab28db12dce37dcb6fc1e5208d559631d831505420a1c3fd886b10765c82a89c6b50c321c8c14884810ccd4fde34390a91c1d4d8618a85550c865bf29adc4e309da13a47048e051c0e023446d50df863e03841a4850327250f5e3af8df703c2038c0628dff0652033c036810d1c020dbc701974707fe437c1eb8e0f106a1944893936b2eb945be0f0810f000a4cbcb85916ea6b307b4893805f0fc62b346fe87a11092003400a889d06260c246fd8dff2e8236c49bc86350cc22324702528583da017c3f1935126b21e8489388490f8a441c0068015264e3844b608e0509be2324566863525094d663f18070a6a307b402f87e3000600240028041220e37e43e787c926ee214c31a88c91c0a1984708932789c60c5c88f52a380c237f404187a1113a3804939ce0303da37cc0f1925782ce37da920c29d00b548de28080cf063e5c644da9738a26b0c7c89a521f81da01c28d0c6b51c02413c9a88319282543fe87f81f103ca380c6fb96d924ad43fe3f184ed00c60c4404180c3113a1efc83887a110a643fc8d086431bf64ddc6fc804100de5cfc6f985551bcb3794a2a51a181060c4427680630fc61efc429889d0f42468287fc0630fc61efc429889d0f4218d48d042b386220aca66cc63519b237ec18d8349068a0f047ad86b10d0e0e5c7004cd98c6a137c3f18063019e190c7088503063e17ec918875f1c0633648de80e11bfa022412488031be9336618980671be607b4a0683fd07ae20d48bf87c92e6a030a40ec083059a44623ded42d08d51706067830306165c646ff4283a1c24f9a067c7bd1c121f8c2e08e05019e37ec14184e11c1a20746d88cd921cf0a84474c4811c1d20762e08e0521ce1ef4704828309c238341028e03040637cc0fc8df703fe4cbc3f185df246e3b92141c7bd1c12077440e8df70506380c10081fd040a37cc9978e0d11d2382c2a6814f152e1f3a474c8e92ac90a0e3de8e090fc60a0c4748db121fe20746fb80cf1bf601840ee831301861fac90f8df3040638342ed821f246f032406d83fd07fe0d246ff521f819e37ec03087bd1c121f8c87f81dd0626447c895828d0026442287fc7bd1c121f8c2e08e05019e37ec04080bb1bea07ec0fe81ff1be6380c70697330a9a439e2468e0a91d320746fb87bd1c121f8c0678dfb11d2383c1508cd91c1a01dc3d58a9790d640aa474c5c1110b1204702481d8f7a38243f180cf1bf607740fa81f303ee43fc6f947e381e203d454b42838b82381414184831b610a0e44280cf1bf60c4c1418e03103a1f8a442c5c11c0a033c6fd88e91c16120470782a1110a000c87348e98b8211fc70245c18f7a38240678dfb09be23a46f98201040607d47018e0d1bee0c4c07a921f1b6217042a58e0b248218f491b52418f1a0a8491bc4971c1d2526038800908d917060678dfb11d237cc1008e03062607740fd8df501021ef470481f51bee03d41018e0d00c2137c061888f223e446c2ed80dd01b625242e0521f8f7a382426f88e91be607ec6fa808103ba) (ReplayFast.packedGroup 6 0x4a40938199021e336c4728155010602146fe8e070d2a0e0c37c48e580662392329c5c31bf600cc3298abb1bfe0c6c472c8e50c6a0a52329ce030ca6074c702810f024637cc0f7855510b237d4093819902aa2afc708838d0e421d844f0465383a6381408781231be651543e788530f92170c6fd81ef0aaa017c0cc865302aa2b34ba8465390b237d40948cdb157637fc18d90550c6a23922e1cea11bfe074c70285c31c22190c32981231be607bc2aa8199021e239491481548ca7074c70281231be6043c18c8dfd0ca65152873d7331c06380420591508b873a846ff81231be607bc0e98e050aaa0664087831f0b86439a750c1231be607bc0e98e050aaa06640878abb1d423844873cabf02a93a8655d81231be607bc0e98e050aaa066432196e508e52afe04180851bfa1a4c7034895821e0552239d2b51d4211ca42cc859157e38440918df303ce02040e98e050332043c013802d019e0c7c2e190e701c2042c44a8e08a1cf2afc70881231be6079c04081d31c0a017c0cc84db09fa140c3df8e071c1a214c216855508d5216642c8dfe916f48c47064859a1ce2aec42c8dfb116e074c70281231be6009c01680cf09b6137c0708e09020a4cfc6d888d11bed439e55d8abf1c22074c70280cf01be22dc2758e0d0d92174a55fd0e71bfe2aec55f50e7a1ce037c0e98e0510b237ec32181231be6033c18c8dfd04925cbc9b08551157e383470587e328c2382255fc1d3157e3812873c1d31c0a13b442c8dfb0c86048c6f981e701020664087910911cb074c70281231be6043c013802d019e038c3f180e11c1213d42788e0d11ca381a42cc03310b2439c55d94731bfd439e45b81d31c0a048c6f98027005a033c26d84ed09d6137c7088e0d1c120ca4b5691d301c204146d883d723b92166b7588589ec31dcc8ee48598246064492e88591c1e3d843f18abb1c1237fc18d849b24da0d641c68db1083203b46fb4f6190b2383c32881d31c0a384455fc4ed116f048c6f9808103ce223e087819922112166701819103a638140918df3004e00b4067867110b20ca42e1888f09b6137c0709185235d223e09181d3032219c442c83290b8618d46f981e70102381402f8199021e033c89d87bf018620e4429907128aa3834281846d085a381c447875f0ba5223e8ca86be90b349749d286650de604aa274c4f31c110ade1d68dfc83a7074c27f8e0d024637cc26d81ef09e638243f1810f033213e470380852211074e27490710f4e120c6d888591bf6074c6ff8abb212623a20e9c033019e074c18d82b690b3120c6d884e920e21e9c3e690e1033221644478dff016e074a447c19921ce001e003806e90b30a749208007800e0a12274c1231be600d40678cdb10b2380c44780b3017e07bc0f081e703a638346fb8df51bfe5b9c09381291b6213a46fd829d08f622dc32b8e09267e3844243920b1c1d22de0cc8035019e336c23d86350cae0a2c70887fb10d620ec28686bd0baa50aa274c32709d1223e0918df3021e441a42cc1231be6043c93e465b925625ca2dfc2a10f21074e0918df300be066408780350b7e0c7c18d831d063238446fd8e031bfa07b404181d3223e1f8c70484871c1e18ec9f390e10f9a49f2329d0e927cd16fe0918df30332043c013802d019e0384b8c80e3020e36c46fb81e1220e442483880030f4e01c2274c02d004e033c07081231be600cc66d81ef03c2079c7068df71bea4a7c093865b05290ade9ad8e110cc20a520e9d12b24264f9a091c5bf0246384418f8dff065237ec15b832b1c062aec0cc8e0102d636c40b3807703a637da15bc29d157d048e44785bf024237d404081250246066466d88591bfe0c6418d8dfd1bf60adc3f984e90c6a1fc4b648db10542383c45b86531c0922de6fd806109da1edc07691a11bed13a615b85bf10b237fc18d8dfb00c204846fa888f0102066427487b72d9238046d880ed24ad0ade0908df50b7e21646ff831d1c060c646fe839f063637ec1248199056d2166b808859053a5b9414f8db12e72381242cc85909c613b4b878e0890b3018455d888f0b7e04846fa8081024a048c0cc80352276206c87088591c0622dc6d896e711da37da45bc88f00c204846fa80810332447c2df80df006a22dcb718e04916f11ec31a91ba90b3037c06583231bfa09249fd88591c09223e2df80df019604846fa81250246066401a8027005a02cc05f81eb03be07a47068df71c064184b739355064e38446d88dff1bf60a7442c90ef1c0921660678cdb2416383c329847a8b7f16fc331ce0306e23802323c2a100ed16fe2d98dfb00c204846fa8081033207a42df85c30c8e136c280850309fa1efc7028e0d1c0e21642bd842d0959191e2df85c3024237d40f485b31bf602040928123033200b40678cdb0cc618d432b86471c0a383c44888b71bfa223c3498e0d1c0e13ac2bd946c916f0664124839f0fe21fcc15bd105056d2246067829f054237fcb8c8db0911f1a4445b86f88cc700d42df888f0b8604846fa85b31bf6048c092866300c2033c66d88b70df21a4444848b78ede174a447c5bf0b8604846fa8081033207a42d98dfb00c200d409181250cc61efc42c8e0d116e381c2bd84ad085a223a45bcdf500c21a4c448d6311bf9198e3318e0d09d6223eb248e048cc7336cb248e050cc6139470346bf8d26)) (q (ReplayFast.packedGroup 6 0x38221ecc0610936383c4da80650246205c409912b25660a1c9fe8e07048637e421c804b00710f5624d8e0f136a170403280cf020646f4b8c8dfd063a380c3f887f722fe048c06783d5084e1fd477283d8884f0ff43f887f3220a09241e687ba87ab048c067842707aa3b966fa839d21a52afe18384df0c7a5bbc432911b225648ea33ec4df03c2154433e80111d1d265e27e831f2e31245e6fb80cf03ca077c7068df509f65c5c2e54895adce37dc2ef96f4911f06846fa467d83c215443de43d7adce37dc26f85031c1a176cb7740079c0a37ec18380630fc6136c33e8e1109fa140c7038e0d010a10b41eb8eab2276227488f863d21c21e8488d8e0f08d6152c7058007094636c21ebc1e503de37dc6f996e707ae36c449888530f5601da40ec32d1c22140c70680630fc6136c12782571bf237f41829443103920e66ff8abb052a093c12b8df91bfa0a9489247b9906a383427087e326ee37e402082591c1e0a9c03787ab10d614342eb972884b309643dc483589fe48621cfc0cf111e46da1c3d0311bfe2aec09180cf2dd6380c1ff839f070e38041ba837706d637ccb67916f22d50e7e7018dfd011237d4abb839f122d0e1e8188abb02460e741aa9295106a20e489391132d9e0e1c6f9488f8216216670487cd9c021e561ba836f1be64a14701476f853a2aec89380768c9737cc0f691008b870ca432893dc8997380c1fe918088e703b4b7443d78a965be200bc9b5157637fc3f18e09019e01b420d88db1c0a03b46fb8df3002e154470581811c01005e6f989b5157637fc3f18e09019e01b420d88db1c0a02dc05980b507ae38348e984f500d237ec448863d002e5c7423643d79be626d455d8dff0fc63824067806d0836236c70280b70166511c1eb910b00d218f46fd441b9b6203b46fb91c11be62aec6ff831b1bf60a8418f8e110c760c646fe87f121ea1e843fb90710166441c002807487af033c07187e31c1226d455d8dff226a384446d80e11c0a13c498e842d1c0d0a0e356830083a707949af4199821644d20aacdf71b6206640aa8dff00d638142728e07016e03040348dfb1c02035c06384db19b646346fc8345242e0bbc20d85e9099614720ccc1d3019e066418f91d283a702344da8e071c1e13942438e0482ab01a40aa41999bee36c46ff8199016e02fc26d80cf01c223446fd81d31c060ffc1eb82830baa3b9410f800507071fa4893921e8507136c06785d083a7136c06787730ba2052ca264199865205564688dfa8247033c66d802d004e00d40918df303a6381442c8df5024e04a40aa84db09da13ac27284df1c2238347038e09096a1a3c37c876f209651f46fb851106520c7c6fd8dff092a23446d84155833205546fb419983a638143258dfb005a009c2398e110706383497f8dff0f9a5b9c6d889970c6a048c6f9819900be1e5414185c3157e488c0f692311c051f362398e110c9637ec1c18e0d004e00b40aa8df72dce4bfc6d8829d1bfd055614184731c222afc1c18e0d0b861e540918df30332043c0f0815488e70e0c70682830b861e5442c8df503a638140918df30332043c013802d019e11cc6ff91e71c121f346fb81e111b236c4b8c84fb1c0e02140aa47cd85060e0c70684731bfe1e540918df30c9637ec2e1819903a6381432190e688e7074c702864b1bf6190c1c18e0d0506170c3ca81231be60664013802d2dca11cc0f08df72dce4a746d896dd1c110a0e3ca864b1bf6074c70281231be60664141888f1c22190cb998e03063a0c8c6ff8dfd2dca5cc43f88e090ff6214c9b1933085071e543258dfb03a638140918df3021e02cc55d8dff063e0c640a78e111bfa1f343218282911f1e540918df30332043c19583251c0637f40f690c08f2b0e0c70681d31c0a048c6f980cf0aa2382c3ca87e30b86382406f94608f2b074c70281231be61544705864b1bf60e0c706810f004e00b43ca81e103da37dc70196e70bde41546d88ea11c22381c321842d111e4a7470488c9109e41c4ba28e00911f17bc06f90588f77457c16583428f2b048c6f98199021e43a43ca81231be60664087910903a638143258dfb0c861ad41c18e0d004e00b40678083010a28346fe8e0709f603848ee869529fd1e563258dfb070638340e98e05019e037c3ca8083010a37f470383251c22174c34a864329fe28323cac123111e37ca329c08304ff09fc9f3464b8706383432583211bfa020c0cc831b1bfe2aec0918df300be0c9c70181ed113a1f9406f80cf0ca637dc1ff81ed0f76172a329c64b024637cc06f83831c1a074c70286530aa2382c2f790588ca7192c18d8dff1576048c6f983271c0607b41908dfd0106066444a464b8ca60e0c70685c3024637cc0cc810f0f2a36c4b738df703c2192c874ce11157e4422325c8591bea04a40e98e05006a007c013802d0066336c14a96690c9623967079741041e37fa3cac1231be6194c1c18e0d0b86066408788e50f2a07b4ba450558a061dcc8c54ea189f64162472c3831c1a00d406780850006381c03884fb096a1eac2e584b710d617542844653870638342e181d31c0a048c6f98027005a033c704929d09ea37dc0f086530aa251847054653824637cc0cc810f02aa021499845c3804e00b406780e30fc6038427a8e088707170c6fd8653064e048c6f981ef03a638142aa88591bea) (q (ReplayFast.packedGroup 6 0xb8c7038df90532010403787a1109224c42a585771c150ce670687e3009a36c402e8083061a0924b6c8e0303e244c2137ce090596005c707804d1b62187c137862f1bf109be14c824500825bc413787ef0f510bee31a80171c1e0c6c9bb937905f63824936834507820bfc35893f7093a42e217dc635002e383c9bc8dfd019e0bec708831b27ba0ce4702804d1b6243fc66c8e0c85f70c6c92c834907821ab47ad4017809a36c44da80170c6a1fcc17d8dfb073e4ddc2398df900820ce470286391c2201bc27e85030f42381c7068849126238042aa96fe86730c6c0268db10f7213a217dc017136a033c31d863d1c22381418f82fa85130a240209726802f380419c801701ae45e200bc04d1b6201a46fd82a100ce005c70183130c950ce64da804d1b62048c66d83d705420a9c6fd8df91c02093c1bb833887af0f5c70889b5009a36c406784cb1bf6191c8de80e11bfa106c35dd7070fe1132e3fd83d71c2226d433880cf236e136c23c8e05274a1ed470484f109ea5d2c7038e0d009a36c4216931d109e45fc042831b0d76447407680171bee0e0426591508f6b26d40918cdb0fc61ed46fc824f0e464c923fdc9b5009a36c406787fb1bf60e7c18d93771bf211cc3da8e0511b61ee47044813a19a0a523dac04d1b62010426d92a500de381c3d084fb1092383488587b48ff70f5c70889b5009a033c32391bd01c237f420d87f121ea1e843fac04d2da1191e18a89b5009a36c406780df09b611cc3c68e0511b613fc27c8e091c1a381cb69956503d607c41248df51c0637f41d69349048a37e2239c04d1b6211cc00b43d7936a01346d880cf03320c7c70480e10fc6140427e8e051c0e469442987ab0c8e1fcc95280411bf24ddc1eb8dfa8fe701346d882a1054e37ec9bb8df88c8f033c4da81991c1201346d884fd1c0e140470291a510a61eac2818e0d0fc60f5c6fd865f00e201346d8812319b600140208df9049e4c941bf898287af01343238db087ab103c6fb404d907618d402683d5122e37fa1eac7f3009a20ec31a87f51c0a0f54708849b1c1e26d403280cf09be1fec19480e109fa0f5c7038865085a5472026c83b07aa384424d8e0f136a01940918cdb020637fc4728dfb0cbe01341528df91c02093c19cc36b264901364728dfb020637fc0828e090fea381426f96e71bee01346f988952dde21a440d88ed2e5901364728dfb020637fc0828e090fea381426f80e3107618d403196e71bee019409181e106725bbc432886910c2446c40d846d08e223b4008842d1c062274703804d2e9a395a19cc83b07aa38440828e09020637fc07180cd0c6a1fd4702849b1c1e5b9c6fb80cf19ba17542ed8e0d06720c24285d2091c050ce60f084df00c60ce4424889d002211b219cc1e109be204c43088ad0672142c33f86a72d3250b423848e58fea381424d8e0f020a382426f81031bfe038c06680cb107618d44da96e71bee22441838997157d20ee3fa8e050936383c4da96e71bee20ec6fd863d11ca032c06680e3020604144488dff1c122afc18384df132f22547848eaa91cb1fd4702849b1c1e20ec6fd863d07aa38444da96e71bee019406787fb11ca37fa3fdcdfb0fea0f54708849b1c1e26d403280cf053e1fec07084f7000e38223fdc49b1c1e0a7c3fa8e050c7a0f5470896e71bee0c941958dfd1c061fec3f849178fea38141ea8e110936383c4da96e71bee019406788e583320c7c4cb83491c12038470383fd0fc6137c281842d1c1a11b40f285db109e1fac10f483b8fea38141ea8e110936383c4da96e71bee0194067832926f2594c9b590311bfa37e441d80e109ee5a94b738df707aa384427b8e090a0638342ed87e309b6020c3fa8e0500c614348238867060a1fac6ff821f07fa59fa41dc0830fea3814031849b1c1e038c08181051bfe382418282cd054a137c88c4817809645d23fac07b07aa384491b8dff0a02126c70789b52dce37dc03280cf01c20c0c1948325065637ec6fe8e03053e09243fa8635050e1fee895881711d91fd6b738df707aa38441958e0303c60c946fe8083246e37fc24d8e0f065237ec14f806106062aec2448e0911da204c44e84dd1c0e10e4b2443d58936383c1ea8639090638121eac3d50fe7125470447bb9bfe37e42e0c3192ead109e185911e87b30d1416582b287ab5b841ec8a0d07aa381424d8e0f0fc613b403189b52dce37dca44886510d6446c2368471085a152c2a88e071c1a37cc48b84fb0b821efa1ecc3d51c0a1ad424d8669093623921eac3d508f20f542798e092dce37dc27f8e0d0bb6327c24685fe87ab126c70789b500ca048c1ea83d91bfe0a7c1528dfb1bf2012c12791c887b3126c70789b50b825b9c6fb8065019e040c8de9719236e37f418e8dfb01060924701806103c61224704828d0fc644ac99343d58936383c4da80cf07aa37ec1ec8dff020646da1ecc3d51bf65b9c6fb96eb1c06078c1ff84891c12138c704892b124e3baa1eac49b1c1e26d42e096e71bee0f5470681e5084e380c3dd8dff15760f6447647bb87aa38342138e030ec2126c70789b50b8201940678103237a37f43f887fb107639e2213c4ef0936383c4da96e71bee033cb6d8dff063a5c621eac49b1c1e26d42e096e71bee0f5405f81e303be380c9f18df487ab126c70783d51bfe2aecb6b84e30912) (ReplayFast.packedGroup 6 0x334065804d1b6216cc6fd8313231a37e401d86350c8618f47088e0f2e3618bc9fb84970732414a01dc00701c601346d88313231a37e40838df703c601742df8e0f290a106c6fe4017927605b400380e3019a01346d88cdb002e382499f810b1bee063c6ff837506e20de41b68dfb1c0640a414e830703c618d43c8401782da001c07180cd009a36c466d803b1c22005c6ff81071bee063c3ca837106f20db46fd8e0320520c4c0f186350c9e16fc707403b8076005c6ff403b809a36c4091800701c6033406380c519b6041c0c7837906da5c54814843b0f42544c01c803b00e1005e0268507000e0cb48e0810c800f001c7028073002e13fcb7e8e0c802f001c7028017041e37ec183804d1b620a7413f87a121ea0a2c1cfc635243109fe0268db1002e083c6fd829d157601da039c39f1bfa022c03980071c0a01ac00b820f1bf60c1c0268db1053a2aec02e80cf04fe447c0428e0709f203841928e1107aa18d493a43d5800e38141078dfb0902283431d8e0e873f01cc00b820f1bf601346d8829d157643e213fc04d1b62005c107876f1bf501ce039827f1c1101ce0398e0d002e083c6fd8307157601346d8829d02da192c70180071c0a01ac27184dd1c22381c046906084ff001cb874073802e083c6fd8307157601346d8829d02da192c70180071c0a01ac06784e109de139c7048e111c0e0cac8874007800e02fc0b68072800f083c6fd80071c1209640268db1002e0a741838abb0f19096631e8a1e80e7001c7048017041e37ec183804d1b620a7455d80cf1be63804039863504b2384427b878d09d638340aa85f304fe142c14e91150fee43d483887a127ca0014920427f8aa206047054259809a36c400b820f1bf60c1c14e8abb21dd01ce00b820f1bf60c1c0268db1053a2aec02e82591c22190c2768a0d00e509660038e09002e083c6fd8307009a36c414e8abb143e18f486c8e070d261aec6fe400788ca005c1078dfb060e01346d8829d1576033cb6e800709be38443c6863504b237f4045832501c2019c6f9827f11ee09ba13fc1ed1c0607bc45b426f80ba462212cc20f1bf609240268db1002e083c6fd8307053a2aecb84420f841e0ca4708801704fe38241908dfd01060c9c701830301a22aec0268db105f637e413784e3157601346d88259049e01a4091803b067700e4223827a84df01346d88017055209bc70743158be63a8217dc041054601bc3d4881b2e5509fe10783211bfa005c55d804d1b62124c70782a904fe44946fc427f80d2048c12789ed049e083c190832901a201a40918059007210dc34f426f809a36c415188011bf10966b768972841f01a4067820f1c12443c703826f04b23812137c20f1c1201a406784f301c226d42438e0e84b3083c7048069019e096470684f501c226d450f4259841e38240348a1f002e01346d880cf136a038427b8e110c720c2cb7e90d8841f01a400b832d019e096470789b501c220e4707820f08f23812107c635009a36c400b8abb041e384427e8e07234a214c3d5909284b3005c0268db104b2381426f826f0c6a1944708830b04fe0bec1518df926da1ae217dcabb009a36c4b78803b001201044648df910a218bc127881b239609e213fc4df009a36c455d87a10f562124435833a84df09647028017065a01346d880cf26d637e402082a32de21ea440d96f7052a20749ee42598caa096200bc04d1b6237fc00b8e0f05f60e7c704826f1bf60c6c32a87b884df0e7c7048dff05f601ac06783d504de138c26e8e111c0e0c7c04680e084df0f5c18a8dfd061a020c0268db1073e38243f18dff04de017413f43d79c0237fc925927287ab0c546fe8249061a01346d88e01073e38243f18dff05f6017406f84db09fe14047068e1107aa5c2c0f78df287ab020c89d880907b10c560268db1062a0a643dd4315873e38243f18dff05f601ac13780cf1c020f5c8de83d509b613fc27c85011bf238347038e11048a02149fe831521c2132c88b43d79c020e7c70487e31bfe0bec035826f002e383c0268db100ba033c6fe8083061a1fc489590e108e60f5c07084db09fe44ec70684cbae164fac6f943d7811a0f5c49244739bfa020c3f1804d1b62017418f831d1c22380c939932687af1924327869e87ab17046ff439f9bfe005c707848705f7005c50f83d71c0a09bc0678e09073e381c2658dfd011646f48db8dfb08e6019c6f9804d1b620bec3cb831307a90bee0f081ed05f5132e702826f009a36c4704839f1c0e469442890e109964f9c6fd44cb855e0e7c1eb80171c1e033ca3a85c30d3d0e7e7028e0909be01346d887e307ae0174067808d236e37ec1cf84731bfa0d248e78e01063a38447019273159a44ac4734473819e50348de439f87ae033c04691b71bf63814137839f1c221afc26f804d1b621f8c02e8e010816380c939841b959a44ac9f3439f89be01346d887e304de017418a839f053237e47008419081637dc70181e30b8237f49518acd223625221ebc0df23d10f56b6c8e02873f01346d887e321dd0ce602687cd1b610bee1ea8e0284df09bc8e78e1105f637ec32183391c0909be17d8dfb002e383c13792591c22190c442426f802e383c13788848673005c474426f802e0bec6fd8a1f1c121f8c16586351c1e01346d8864309be33647088e0d04de4fdc19c8dfd0d26)))) (q (q (ReplayFast.packedGroup 6 0x10460fe9334880f101c208875c9bf71bbca4b4df98b26158c97c4df78ade57ca3fac7810fe937d68a0943a9be70e6450f47f187861fc21bcc7870b420f0c98783789b634f143934cdd8ad64b3a66dc59f23f933662c781932bd1321e2d0909498cf04b4afb4c618dfa53625f8c5a128e12fbe3839418957f13dc1224abb8b3a555a52cd1492cdd287e34195b28a7b04cc29e4997826616640da4983992a064c549497797e204cc52c49738122166c81a82e09293099c1348ba892771b04948869f0d5a40ea492c69d0d2e245e19286ce91ef020c89848e9819a032c3ec86ce91cf0b1c1304825904a4c32472c38d071e0c9c40948d98e324f1a45bc525097615f484e9416915b1c0496f47f58fea1de244ac6ab2081224637e9144911f177cad7488584d620ea42cc8930ade528a41dc703118e1d1c45288292a521892304c6090da64ed434c4839a73a4b7241bc26f0ccd20d62b0943a903b0f343b348178b4a076c0e883bf2d2d202610287732359200626f88d88ff7078410d47f98e3e171436587748fef19cc38791208feb1e04211842125fe1dda1d1d0c711de20b4443960507451fce3c393da8fe30e549c347ef85c6205a3f1c4eb0bb2152c23594e10ac91f3642587a308d602dc03844e7854649fa1c1c38311f112a627384a88f7703749b247b9810a43c2311c8c10db2188a3dac3bd058243ecb1395328f4b046c0d14795823607cc0d1479181f6013e02780ac8f1b178ca73857c8edf1a7417f84fd27e51afe6328ca48d7700dc164832528f51ae62b192c48cc70eb4a5842798066007c13c464b8d5a0b041de82fe8c93554c98a83db02424de41c9464782b20d54a7b45ef8db240e22e1c3c503a913a62748c668b83167430345bf847618122d9c6d12285142ea1f83b089d3432c64444cb811a13ec9a640bf817e396471f82cd1ca111ce3a587590841109e60f86a31919106e2d78c6c87b331842d88c8687af3224ae88c9487ab0eec211439f83fe57b21c8c6ef0dee0e321c3d6530d310de63c383c325cd05b6034816c86ef0b6c3d2836086db1494b034339858e4f3215bc2050ba10a2e35682c10d390a1e39e87012c410a16359964284df1bd4376838a84b313840f8889c848b0cac9a9420f823625da0aac0f3084d048e0d88390819f0f0c21240bf817e3e841688f70817f0b541678f66817b1d347cf407381ea49a2026c0531cad00ee36784fd0d39005e07e82e52695001e03980cf1bf65d24003810b1c12033c6fd80bf002e37cc0268db10076030405e80e3062e4d44708806f0f424d6489640cf9c02005c6f9804d1b62001c07181551bf2010401d83131c060c346fe80bf0246033c8c38df5075a434a0aac03b0626380c1838dff08160c34b8940bf807601346d880bf1bf60c1c189830d053237fc7018dfd1bf238042059710817f00ec00380c5009a36c406796eb1c060c24ba388591bfd01ce6ff803b0612380c183820e807700ec0398e05017e005c6f9800701c6033406580c5009a36c40aa8dfb048a138c26e8e111c0e10e43fc88912456383a122c0171be6001c0268db11c124cfc0858df711a237fa0aac0731c0a02fc00b8df3000e038c0268db102aa37e41228e09267e042c6fb8dff054609648898387265e206c12b826f2b5a3842137c007048a38240858dff267e37dc0398e0509de23b4706971f1c0509160398e0509c2138c7068e110cc220d20aac007019601cc702824f002e013414a86611c22138cbac933f030d01ce00b8df3000e013426f84ed09d6382499f8e1102aa383201dc0730076083eb758dfa807700ec1078df9048a4834142420f8076001c071820f1bfe09bc1fe8285242a1ea2142c03b051509be1078dff007601cc00b8df3000e032c0268db1019e0a1413781e703de07846fa8e0d1bee4cfc14587a121ea0a1c70296dd1c221dcc1fd91c3056d0a1e003803b019a031c062812300b210c401c8243073e0a1a145c00701c61fd2137c03b000e038c026826f1b610a1600b8df3000e038c0268db101721fe2107c03b002e37cc00380e3009a36c40838df703c21fe201dc0171be6001c07180cd019603140268db100ba0a7444882991bfe383c6fc81071bee078401d889d0f42083c0029108841f001c071804d00e236c2039c0171be6380c0f6800701c6031c0268db1024601cc6fd820f010602140068dfd1c0e095c4f68df90516382408582848517048c0418dfd04ae02147038007018e27b46fc800d002e37cc0f680e3009a36c419c828584b237fa13fc5ef1d41096688390e51efd083e00b8df303da001c071804d1b62017444e911f0fca1f2410780171be607b400380e3009a36c402e8123019e382499f810b1bee37fc87b83ff106e37d4b868bee841f005c6f981ed009a36c400380e3018e03140918cdb067237fc700836b06ee05b46fc8041054625ca0b6c24f264901ce00b8df31c0607b400380e3009a36c402e9233231a0a8414e8df91c1e37fc01d889d22121e8400280708077020ca428dfc802f5c0401d8dff002e381409180cf02da001c07180cd009a36c402e8281053a0c1c039864304b23844086823b045a059c03b876f0f4243d4b8282850ba2003c3b98721223e380ca5281e9111d01ce01d8dff060e01346d8829d002e38140b6800701c61e3201dc663000e005c702816d01c6) (q (ReplayFast.packedGroup 6 0x47949bb90e90cb2552c176831b2d860194a4682eb083208f420781650722386c7799669097a26bc4d54ea39eb2059477d4e9181324ddc874820905d7012c127827b088e040c8f282ef05d61fbc18d8065291a0e54a67838102ae108c4f6906d273d1f3e776816b1fc11e66271850c818313b4b8140b58132126424184950096093c05a8eb3202e401c2a8815104f61f3c22888531262030480940b5849e012c05a93792ca616f643d827a816b1e6424c80650c6a0a4c2de84df1d221f3c42980b5216211c42a88f59203204042654e91a1d2196404c849900965b0c127806521ee09ec74881510aa2380c79c4e919c063a422ded0e90cb21e6404c84990906012cb61824f00ca3d448058ead020205f413d84470c6211442de8e6f9b721a72701c44701124f3409496688b7b111c391814b01161a4c6e093cd2cd240141c6812909ba41847968eff201e15342bd85d70b791e6604c8499090607847018ea326f218d48748eb7029a1f3c3e488530fd23c7c8058ecb035206c473782e90f313c7e31a869301693ade75b8ead09be5adc76fc5512e053a8e24c82090296026476f8ea323da0622751c495090612647018edf26d618d407a81e10412052c04c804b03120dbc7518111029a1f3c429833b016a3ea47ff900509ba578a05ac4df01693b7e24a84830932380c07a81e10132012c1818329064e0c6c7e08ea306763b7c088901520163eac80184e52bc53b7e07a81e100be177c33e8fa91ffe404404183ff09c643aca194e03892a120c8038499202e154404c8eb321ba1f3c42989312026012c19dc24f04f61144060d145222e21ea04cc495013205dc7f640998132046c0878f4b1dbe078424c8483049e012c88387c90fd203048058f2d0bbe3b2c70281a91cde03e4027811588a209ea060c10f03c203d408d83590096093c26f8fcd26f23c7c701409980ca093c4f68edf1e961264241849500960cec04480d126d618d404c9007202613947e34099813201f404481771dbe3d2c24c848301ea04547f0409981a24dac31a808701123b7c7a58499090612540608fc7200e026416591329f8f02d442790712d6e43dc79c40b588e25cdc2a89014813302d473790051e5a12f40d691ff013104560f084df0cfa442408a8f389f833f1c7e04fcd823e4b2413d4edf82be05dc76f4fc79f8e19f47e64f4b82e205dc7a550e9a1d245fa753c55120e53a8e7538eb71d663ab475183090cf945fe02591dea1d3120ca474f0d8c2243a44924abf8efe3c343008abf0bf945e614584fd259545be028827a9453164c514516b847604328afd6af18a12f8639d873f17c1455e8108ca118fe157462c5149993631cc2d88caa9e0f1a8c9634ec38d5a187415f86989d7b3af40f381e103da3c1a75ecebd03be07a47614ebd9d7a3ae2285c3bd0582468a1dcc50b07713c167828a650b2a309a8a2d3790e4650028a0c08b295544ee0409192974f15349f64b8b974e16dc5c551358e124942592c3bb07610126032804927292ae6ab18ab904d209ac5924ffb827607424cccffb13323e5a898c4e329d144b63bb92ff0ef144ae0d381d09c93020c03f8e48a24b0b0443d4b378d4a1a8c59b511d84c644e288cc3c51521445e27e93f084c30afc13045e78322179a88ac24711ed2d8e39e873f16c5427e84f92e2a1931bf4a1750b7a16e4322889c6c12521442e1e683a28c8b1b8432251058e1e19dc39451018d0250a287fc3cd21f143f615291588bcf179c2014f13911a222c41988f31e250cae19583faa1f3100c8a4913ea1e32f043518bd6a1b3006c013806521b143be2749436a123064c0999090a1d31b1494850e7aa464f32872c1932bfe42021d1c1930b1e0e8a86cc14903151f7e2c781b50fbe1f6c847909b297d3c669d991572d1d3c4eb4596849e0b164c2cd8a8491cb1bd44724ebb8b3204cc9c64dc186b24f32468cf191e0a3c4c75d88d11b812fae5f58c5494b3296496e5091a122265a5b2cbc7149a04cc5b243138d2a1be2187c313061e3e0a86bcca1298a2a42461c8c3276522fe13188bea19b06acb3750c195122ea4628954f19511bc637a86f10cce0dec3bb4c97897a4e220a2cc65192d04f609e8145007138160ef8e049277185449d4abf82122afa324c3590c9142d618393289597081456550b189d6442a33ec0f50cf9427607a9488a12b1c54ab04233878608ca849c679281d37561518dd4a0ab020c95c504b81de424a79ec23d1e79411e1e194e4837316640dc5041853a4d7255dc78715752fc63c38bf08b7f146c2df50398baa13a281ac2e9216140c6085925aa053021c8dc4ddb8c2a376a80ec0e51e9d402601e90d698f715cca0f49df89e2277a497c1ab125d28261ca8a0880631d7c63d40258062009238bc7250e2d1fe63bf87f88f2307243c84795837a1e5277cc07f1df1069e0fd81a69f4303fc9544f9f8e024b327bfc7012775173e27d85ce98fb0efc63e4f6786b2597a784c703257d3bae3809544898b1a8c2624ee58b325522755c5a12bc939e635294a89cb31694a934e5181de4a9a012c01d00491c5e38687169c7f167cb044e118b164072707c3572b3138362cc95508b7b16f4b154e0b81f64ab25cdc6fd0e062e6a704c0fb28d5381e02a90b49c0b039ca8f4e03852a0c0c8844e01844e107a6ffc2cf201137f602082a72de1) (ReplayFast.packedGroup 6 0x264c52e80d701aa01a403383c907f6100caae8841119e115485487289047264c104806900ce0e2439083c9071e100c1a695f08f3b297441189670f3a27e4297891d8ae6299a3cec82300ce01942c88563123a08240c28953025a1e7248ec06700d20e241e485631046264c96989529047264c0338065130204b45c5812f031606142ad820917260a6e034806700ca0e241c783c9069a100c41192d11082098c14d88cf287624725c9ca5d14252e2e096857328ad2d7e0f2821a930314bc52e898116be0d044fc8a6780ce01945334b5f932629744c087010a5e019c032802713ba06340c590d90412561c0d4823113f227f42c88de11afe397c16b88e094cf299c0c649818ab62604a7c85910ae627e24c0c9dd0ae627e400c8217281626023ced43b0f3a14da533c23121b1297603480671bf65afcabe84692cad295e7b986431ef926ee0358069135f185436094fe935701ac033900d0aaa3bf24c1c2a31ba122be16383b68fdf015c9c543af8df20ebc7ce43eb87d61fd23f3c6970d3a0c947ce47d99dd60d8c36e86e325f51f3e38e8df68c271c24b1d85411c0d14ce309824f0c65131e26385328f7b3a1c71981b103563872398cb9317162e5235ec8650a19054e2a8815280233a3c00887bc8cf701fc0428e288cbf13ec21f4659832657f219dcb5f066a301a179c4e306161af20f4c33516b9025e26e84bd0a12453c04b414d8cbe29c205bc0b70b95045607a96de81831dfcb584099846216842e14049849e126c04c80492a96594c854937910f502de2e9877f0eed012624d8483049e012c0f4917f088e11446dc827500920ba491a4049849e019424d8099136a45fc9e6810f0096120c0f4844708a236e432c87230c6a045424c84952d860534024817d02ee0dbc70180c11d7a02dc19d8eb08093093c032849b013226d48bf804b090607a422396550cb21c8c08a807b09325b0c1c6804905e6062219dcea91d5e139419d465f94be0f2e2cd8c0e829b126c8bf8065013226d403d81150e46012c24181e9088e59540a6817d071a0bce3618244829b012c12780650936120c0f4917f0cb25b0c701814c85d7296c5338a5d14be3e7a0a6c0650096093c24d8099136a45fc2239655279a045424c814d1f9a06220a6c24f00ca126c04c89b522fe4f347fd82f32a96115424c807b022a012c24181e9088e595413a82930c62187c131817706de0e549ff814d05d60bf219dcedf220d05363918635136a0abc36093f501c2081c2e485d5067638b47138e3709be3a542a88e7d16ca197c1e583cd029a260c75c465f94ae16f62af8bec867729545268a932c6a290a179c49b22fe093c025848303d2111c13a84511b720ef484241f78abe158c57740c1822a12540608e8083d3093ca47827a829b03d4286886510c222bc33d855f137e29c44dd820b1139045624d8099136a093c025806504f6055c9e640c1849e1f3c060814d03d2125402581151d7e3b5c7718ebd1d8a26ac08981ab07fe03cc8b382e904323b443f387d3249d07a624a816502fa3b6a0a6c49507021f62060c49b0f9e02644da8483092a093c025806502064ddc3f791e50b7a18d413d948f059637042238451279a36e483f810f02ae3bc475f8ee91da2386427281af2e6e212c3e987af249e4a5c7718ec503ee103c86f9160816f02dc032804b049e120c04c89b50f9e045424c8495022209eca478dc1088e36e41c6817d1d7a3d547a68ea71ea502de025824f09061f3c08a807b0c6a126424a82091d7a07a417981d11c560cec0a68731016e086432f80c1251a28947338fbd0f8e0cd4af347318222093c8f2827b0596111ca4792991b7239b47538e70867712543e78e2b0412120c02589ab1d7e3ba470c8ee30fde044c03180e706763b4487984e51de10bce025849509321f3c03d81e90412093c08a916725120bcc0ea874d0b4216943989156816f02dc0798fbf0aa25c0c86e40c18222012c24a84990f9e01ec0f482091d7a18d424183ff0cbe3efc06089af20e63f0a0f4c2091d7a400477a8f35035607a473b85bd1f8a0ffc0798219029b1fa43e4814c83d306ac12780e7008607a4902809307fe0b2c8f28fc48cbf197c2a883ff1f7d26ae1278ebf1dae386476281df03d20ffc77187d986de3b6a0a9c4ed2e06054a3e7c24f00ca012c13d862d2d86380c9bc965310f5197e77185511ff9030676b8fc51f7e3f2486e8551018102d660096111809026624a80b501323bdc24a816b1fd916f617691e483d306ac02191f724790266025824f04f616f412796530cb218d432f89ab1d22120c04c80b50f9e137c02596c300ca11440f4808b1c065cec7428ef31db23b04b9b80f710961ebc1bf8e1b05d2459a1bfc043035e4cea0f4c455088e093c2de96530c6a26ac7488483013202d43e784df03d20224043837f1d0a3bcc76c8ed31d82386cb9b80f700860b3c0d7944f10950dfe025802d049e594cb61837f0a5a1f620f4c4470b7a093cb29865913563a4424180b50f9e012cb618065279a07a4092966883d3594c32c863509be018c7798ed91da6380c042973701ee0c14760911b223e077477f81e90a06174c3b98ee69d2326bc2dec24f009643a49bc85bc935f445c228917e9357093c025937704f643a422384511b72012c24c80b51d223a8c04c824f04f6115422884470206))) (q (ReplayFast.packedGroup 6 0x5a6a488cba9161242b46fa89b50ce231cc3888561122220d45eb88cd069e4eb44108361025a56fc1318b551d0e30041e2822f1c3632ac6d38e8107921ad43f88a072826005c05e4e87906a235c42288cb204e2f5c40e8dd112ae32aa488c355077e39f4adb891119560f246d34e7d83224aec64646cd8d9a1b2c0704e1b87ce386a713c5930b2230326facc9b1512389c1ca85951802085463985611bea16b46464e27a15a1c8c71383551cfa3a161ed94fd2aa539f65448c01042a39f485687231612389c2b6864718e61c442b091731e8e0aa4120807b1bc10f961f280e09d0316c42b094649c4f389c64d4e7da4c62a2462895511751389e5448bd718e6389c6464e7798a239f473b8c9a9cfb498c2cc8a829cef1c942b190c09ce30ef4afa4e6d87ba299a733c2810555397e2c585231cb358048404e578b3e181a719c3c51c5b02a42d381d697e316bca0e4609855e18221bcc23727320de45f84e2b8d861b1407044f98d864fd427c92909c530bf4129916e9b97171c6e54df9877e37e24cfc561133d389e0c992ba836f06dc2c14e1d87ce52841ca8199083d386e39083950fe930d661a80e09c330d3ca1b4abf957e1dd2703c19d14b9380e94184229aff1e042078d7e9b773b5476482a31b7537ee1aa83f12c1657ba6fcc1430b4a1dfc118856b03b646ac3034df784c637560968dd081830fdc0604dd1a626556c411495f878a257a6e0d1f105f1009e2d28eab19ba050c2b582310c0e180402984d32962009a324c7212aa64e4c32485c7034526062d089808c271c4444840198032184a6dcc01922810fae00c83ea957f006455f4d7f803244b209ec019027931f600c90e6980f00646e04411803210421bcc01906f11fd600c87f48673006419c44cb8032132a301c0190c05185e00c8616972b0064887404d803201325c9c019264927b600c89ec833300640cc4245803209125c5c0192cd1299e00c95d294bb0064b5a4a1980325ab24c4c0191311284e00c92fe9417006463e4a098032543209fc019027d280600c8e5687bb00641ee49fd8032591a288c0190a2127e600c965493bb00649f045178032145a1aec01906b9275e00c8e5893ab00649e649cf80324d3a4e0c019266926f600c9342937700649584225803208924dcc019253926ce00c9060935b006492440e180320382289c0190a2500e600c80389357006480f4993877a264a4d4c3f12b6a1a3485049a5901a4b2a4cfc5ad1be9264e16095b4930300643bf961892fb1acc83b496f88020abc4b4c32d279d1b569bf86d52b2119ce2cb86730da61b5445389c892cf036c06483451411258635593bc92bf1acc05482fe92b716ac66c4957a682376c2fb893a92a71bbc21f865f24bd253e3639558928f1854360869e92870b04ac4828a92535a048b8491d901a1be2485c2432655203600c880c92031b040ca48ad8d824f62420c3e728ed1b96356875c8be3185436086990e964f62217c58f2bd104be39e903e81b3041ca6940d78522585206ac5211159031e7ee8f930c863fd2035c297198501963568698803700ac21785348033019400d86e50031019600d839500c901a639e889080cf1c242ce91fc80cb15cc00d806700ca08f40c6402b89be11aa014c6b10879009e0ea936903a1006e494802900360354013827b12020e6406b80c700d201941a48687159d009e480899301b2035c063806b003600a40138721025e15cc1a486cf005624a44b08a0b1432275c33b910511a61ffc2f8887b055e425c4be912504ea250c13383352cc6190c7b545f180d6019ca6e89ab0a961534777402b81aa0e64509402781aa0e6450989011416009c4948961220a2334437882100ce019424b845508a226f44d285972a7e04b40998187121608c44fc8563282e275a013c929293618b442085f108aa1c1c37c802b004e14b22f8c0d50732259c22a89c10e0e01ac0338065003600a41a686f5128e277413182750a420d84358882710e611444d48597282e14ec2ad89fd025a04cc2528187223217c2420c06900ce21041e48393069a1bd44b0894704c60d8441488d7220a24724a3c06900ca2b3c9829682923b115448080d7018e01a403289b913aa1c442af872b119a20841b0834904c62b3a420c96113262404034806700ca21046ea8a0b220a233446b8821108a0d9c89c8403025a25f4104940b030e15cc00c4841932624042008841119e4414505490181aa2404391839900d601a450989bb0c2a40b450c490192520f24b49868100d2019ca0a835501aa0e645008a1312c225f484989bb143123ee39e96b290470f1405486b3060102ce05980708f3b1dfcaf546738d4637e214dc6a30c1641a206ac79d13262e4c33980d5135a1c444d9806700ca0a6c0c2812d129e00649d6940b12dd0a6e104894f136604bc14d40d581aa031c03380650ada515c0c68143048119ce4c98b930dfa01a403380650ae6515c0c6812d041208c4339891d12a60e241e4844f1202100c22a899f107e21144e7859b10421a8cace467380ca019c2b9818d04620824a2b812d132601a4411867311f60e24a0583c9128e42dc4ab467390461e744a7882300ca019c2b9818d0412264c5c9806912d20e24b2b83c92aba43e422a895f0ce6256a411cb930e2201940338573031a08c41049457025a01a486c88230712) (q (ReplayFast.packedGroup 6 0xe8c228872b119a208443783610dc62d4431b813483030d5c60340d79da20e8c31889b50746111c768805913f219c43918c4f0c1e047c2b9818101ae548c63e84f304520a4ca479407094a0ca450c44f38ae61c8c62780591f9a592a149cea30e4626d4338847908fa43440708293048a199a06bced1136a0e8c223805913f2183c39187070ce24abc13a853301ae501c2968656848b15cc2df85ff02ce09141c94181823e15cc4da83a3088e01644fc86710302548c7738c7c8303111c02c84510ce209d42798180944737ac516463795d2157c57a441395aa166c51143398b2e288209acab515be2c5457485972abd047e1d18455023e2bbc36281350cee32bc62b870d0e562334437941718f104d6768811f074626d433884510c5a18c419c8717156a2bbc3628ac3160a2c545748b0f15ea1cfc1a785210b623dfc31b813486732c4463e8339082659645a18698962343ec9574413823e26d41d186c513aa0ce494d8412933f0a5418d82f88ecb1c3c588441388262ba2362c6c50cee315c2c88c9e8d8b2c142c88ae888272c1455a955114590e4606580df0a39047e1d18455074640843918671023e313ca4d41f783ee3aca08fc9b50746116422389f908a2183c39187070ce2047ca03866708fe1ad46de82630c621b14209952318fa43ec1c8865d1d720e54b1b964a88270e8c3388723023e111c6de8631280e11e4103c451030312d4b2c411f8746047c2288671030212942fb96c125d106061d184510c1e1c1c22c89b5088e27e4148811f0b9200e40ab82930ce211fca4786b5171604a477786b1260a098c1c8818106de4ffc10386c327e20384923934922ee04321c8c7230746183c3838459088e26d401c963b171611446058157299e0e4410483c908261d944cf93451765267e5fa8bf9133e2ffa209c413045e16a2777c3a308b20a4413a8ed1874636f6338949a91d33b4457444f38c1e1c8c29980d70a02501a08fc3a30e461c1c4da867109e636f4a91849508a231f423e8c0709221474a479407021223a408f964a9b7b0e8c3548dbc89e713cc27b948e9b7b1c8c338942908fa11646de9406827b04f4b544c4b97c61a9c5964387a6f20e1a61cc9b513a92bbe5778c390ac2312a577c5630abe31ac33b8aee9ddb0a541374eeb852a594c9e94c4b989619dc5734c39987219dc5724ee98276592a627c4830092501a61fcc4f0ac230fa773c1570e460e3c0248fcd031529b6a9c8a6c865707f41954ee3aa9a0bf276fc0cd01ba09022e3c72107f2171c3bc4839a5ba235c42288cd105a0f3441c968922b13b6e22289fc92431a8c4904ed98b36303276bc6fd266d2bf6b308afc9da70f0cab848138722204a624c5971891243e487869a8b8315ac11e85c09da316442cb8ada94d716345354ec981925762762c05303b53b0638489ab17153afea5886f89d7b016417f4eb98e460e4c32b81570a593ade29e8aae9d672b942b08ae69d630fdc07043ef87da0fbc0704eaf8b46372c2a384490279372e22e89aa92b70dbc1c0818a8ed70be48b782fc8aaf081407043a38e4a42a41d185570cf22bd43b587870cf20e5411e8e8707aa38fc5168ac315be2bfc39f86a30b3614944ad8ae90abe55ba4adc23d0f0e0e541ea8ac30e7e3a1c51686fd12b62aea3b5c725074602d42ab876b26211fe62db910a8ed719e457a86fd136a1dac5168ea715d2167457f85250b1e030458a8ea30b6e442c56183550ff23abc35292c315491fe639189b50ce20f241f683ef2a4a038435084f881831fe40608c348ed715cc33c86fd136a19c42d082311b962ba466e844f0de614ac2948aff15be115c39e86a30b1a00e4459829101ae23bcb4d86b508fa56f44f786070ed62c526e5c6790abe372c756c58b15fd3aae2db93b29d0b432cb0f4dcbad7250ea66cd3930a0652824b9c589133d24461aa8e848aaf0e8c33c8b0515ea155c1d14841872a21022abc5610e221cac466886f0cf2155c574844f15fe2b7c39e94808aaf15842ab49018a4a20da1d1c725074642a2461c6a712e520de2c790e4874724444da867112020e5411e883707461fe46e543a3920224443c38395047a0f545eb8c7311862a24655823d0f0e38fc6158c8d0a4a16dc39d86fd19b20e8c35383c916aa0f04211490192223aac06087f918e626d43388c350b0e16742cf8c8d18a230ac39e8f9f0d4e2d5448089569d572ea44618a89195630046398b091d5632342db910b17ae0d542928ead07923abc9618b550d4e113c6154eaf8b1e1cec37e88dd025e10bc81384a7032250941d986b50eb24a42756c5b70b1e57f486388ef11ea2084422840108060a940d583669d572a243928c510abe16648604dcb9c361d6c61ac5730efe372c2898c3487ab0f6c1ea483787c60a4c41b841e8cb3163c32c4ea9888a04f2753c59925c13a8e8ee85be906f1c8c18e831f106d2afe89c931722b1230e39288c3215126063bf8abe918726d448888c301822602461cc7312223a1c5848cab180224442d089b50ce208c45d48c8d0b6e230c5eb8355077e3a446288cdd0286113c379852b0a5207546158457007206442c680d70d6a44f2748c5b70a4a157c2c592e52875230e1e688c31e3259b409681910b862d52747d0fd10713a1e1ca857306f126063bf85a10ae626046e585129223244464d4df58522) (ReplayFast.packedGroup 6 0x29ce5438a730aba29f2541ce7b16b90fd61fa8a829f8b3f1464d500b8a224172803c2c12ad1401654885951941400e7d580df1ef916fe2b985bea0030914219923498232cfc608809114e514ce164908b01b6037c3648532834b06940fe81ff0ef139ee3538c309bdf37bc9c48e7a9fff326c3518c269fbb4664a2e4b3996723f727fec6d31f7d3cfe79f85990b162a027facbd70d4a2ca27f1cbc10b2e2f1a7f0d5dd2bf53f7661686a716b12cee46086d516753f3637f94949f9312bc2824fc7814e00e235fc6bf16b93f163528b52982b124c30346898c3a1a22463c6a5146d1a26406868901163722452cc1519511b7e463937f114a1b7a35dc61b0d7612c27d4c0cb019a1b3a344c80d0d221a240688fa8988f1cecaeb4b3b8e761cf4623447596761a8c3528b30887310e423a8924982b1a8c6184c0d982a0be259dcb3b0d4e30327e1c56f0a8e1d3439a4fc18f061cd27dfc6ff2a593ef66138563181d3eae1648f589f53186c6e4906d0d9d12c625892609f3f13ec34d4f9d8e7e2f62632cb3716aa1a9c61546bf8d4a32a20a2cc650d7e05142d68c829f0f1aac7ac4f7f896248d27bed3f112493dae2ce90749ebf3d7c31d863d1fc53d7e7c686391f313d6601d86989eab12cc34b4dd9820e5a8a192c325059117ee6e485fb0076186c8364dc98d321a6c046880c9307260c6ec8dc9053a3db24c1cf8713063d7a7a9c55510013d467ae8e4105a23e0a7a6d417168d2bb6a6a8aec800f00fc01e80069e9703b410f43d79e9631b465185b707ad3d2eae895f907ad3d1e084851c9e7f31142c78a70826b04d4b094a6da6ea4bf48ee85fe947f28fc2cd8a6c946b3cfc2cd858d14693cfe518858f16692f965f2859b0b1a29225f2cbbd0b1e291a528ca5117ca163c5274f399512064c6464f35ad1e43348404f2d8d463182311c729119a233c45086229e3f16acb1f4f198116021c17f4a518b3616345284b498b2622425a0cb410abe2d22781cc550abe31da175c74505d52a0e642858f15053bfe0788070947f28ec2c68a3e9dfb1d3c1df80269df70cd45a34ef7a6263bd641180d912bd2c5e500828495332a645558269162d3bce04e80e0990f15ac6434ef18e065af2339c5630ce526a63ac89a886ff03ac1bf479981ee1e626ffc0e51bfd17be36885ee9db303d476c480181da20022e0c7870b81250e1de89428b8f1dfc2e3467b810219ea777c59125ad0b5e38182d68edf1dbc34c46238dfe188a50ec73b143922de2c688b68f73018c3dc478d8b121e3235cc5910d713bae185913089cf010427345ef8e8217ba773c0f32cb501ce0f2807285130a64144421d81e60872771d6971e7d30f63568c3c89af03ec26b4ed989be490a768c73f27413ae6354965899171ab46454a67ab92299a536c58f16e929a6536856314d13aceacd958c9d53015c23149bd844a07521fac5890b2a29fa1f9c3f507e626f2751c1430b4a170a747c74b0e9e0be209ac58b0269321e0a18787190e2fbe24a8f3c86970bb41a54b718ae62dc24cfcbef0b36267a744cc790cee2bd25b8c787229529ae3c3823d1c7d0f2ea0b8a2485d7297c1e582ea947b163c56c47438e8628f42cb8a3a8e8716642cd8b7085d71d0c52f8a6b05d514de0998536945728ac2cd8adc951f28b433b8a8e9cdb166c5444e35960a158457a4293aa0e0a4a713cc510abe31ca70fcba30ac62e0a6f5d1c51ead376e0c78119031936f64d58c718ada3aa42a34c49840608043bc4c3f987e158c6384c43894a11dc2314c399d12387c71a8f02983b55d4606858d1885298e5318c1c986b5554a8843d987b216bca784c259c4e31246124c1d9db229ba603cc2d0b2e3152514ca2915b616545104a638b32165c5314413877639b219cc4130b320ce25ffc3c52cd52fd677182f897df29fc2c68a62933f163c60e46d5933e1b52588d4691731267e36d85348c2f185c33343a381ae11541d14875878a2fba395d64924721dd2122c87b246a1b1c25a416da6f2267a06bc0d70e420e8c38389b50ce23b4439583f707f22c440b6877f17fe144c577952308a2301cb388c390c221be47b3895325d21b1c91882448d8b2d941b3416d81ae3b44131872107461c1c4da8671204205b4a918bff2b9a1b1460388750c221be428f8bf497ff0e8c06b872b0ce20fc4228895682db035c8108b111da2098c39083a30e0e09d4129851f02da5734362887517eb14d45a8cae90cee315a588c0591da11cae39580d70e420e8c4da86711622548c6038c3902ae3bac1c94b119da2016406b872107461c1c577d2af21aa09d429682529433297411f83c10849053652f814c8e5726d406b8ed100b20e8c383860f088e2e2c4fc84510ce205b463e812927fe255a0b6c9b501ae3b4402c83a30e0e111c4fc86710e424abc0b68dda8caf014402a81da8c6328240ed45bf986a17144c04533816e1dea279c5a10f0e4232103c6b120e9035e1d1845501ad04f64d5813c823f00ec43d40d7823e035c33b820718ae32bc33b8baf18f2157ca1d8deb11ae2a3c4228e8718063a3c5ed8355077e3a4464842078746081c3188ed0840f0e8c338942900b21c8c08f89b508a2111c4fc84f909e619c4223872309f2081a279d52318fa13cc75193f104523c340704293a8d214d409ac597183d035e06b86370e2e3b441318ae9156a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e2164c72d119a20844379417059105ce0b987170746033c39488d7108a23344168821021a2bb462d8bed14e22e0c79a8bc682e705cc1d1810d0abe2bb438b8729119a16ce41082c9971e2f34b578a7a82e705cc067871707461ca4466886f105a04345768c5b17da42345388b8314b25a3c0d590c482e70e8c38b8729119a05344378172846758f41e682af117905cea34941717123ed453a411f92ee2dba086c11f0c22526c354810d02e60fdc1f887bd092e0b2401994af2042256c067834314c20e8c4c18ad90b6608ca164c2c920011b56918865f0d2d043608f93c90c2231bca4d86a9019e1c1c0b987210f7a11642238493068627e437c851f0daa04349bc8387006652bc81080cf0686125c53087250ef6378480c477b819e0d0c71e872507460dd43968187119a235c104886f108a406429a8b4f16590436390910d0726059c0ac810d15f51b5634b865f0ef505ce08f90210da9047e6378459088e27e406783432936124c35486110f7a4f24383916b023e05cc512872107f21dfc57d86f912a61a5a512c6110d523df44cbc0df219d05ce9e486a90c221ef4a4d8493019e0d0c8b58c6f02e6047c1d187170daa2f4c392872905d623344cb88911042405c8348b2915b2157c09996611465265e43788210dfa23a44598c610e7e1b6c29d8bc891d3405ca9f9068823f1aa430887bd2936033c6378459088e27e424b83a30e0e047c1e483f107da3d649bc8bf9132e082438b87250e520bac46688d7119e20844378845080623a46258a552a8241a24cbc1571bb6061c1b9963a823f4f2435486110f7a526c24980cf068645ac637811f02e7171c3bf8afb27dd047e22c949b18de111c4fc86a90c221ef406783a30daa05cc47382c7023d05ce22c8c6f088e27e438b84970c221aa44ea838702ae0e241c986ef0e52233446b88cf108a265c1d9812b0e9e1d6c0b98c14932f1c9417587dd0322531cb25820911d2405c834855f132e29ea474c6fd1166318439e8add15351b5606783a3166e1b52472c6f311c91ef624d863285274c54aa9937905251d960a4818e8e4f169400f81472c8914f62d28ed287971ef471b8db32b8230e2149d4fb0711056e1e183952399033e22a90cd2042184463786a92202116422389f9019e0f0429e9047203e27541c382932942056c57d4293819e1aa41e086112936440480f83870936125c1d1871707961c9c466886f05262ba229ec0cf07821164a4d849b0d52440424b90cd07461c1c60693790b5241dc38b823313061054b2743cb872a593a119c727119a21bc5308ab515d214f41e540cf8d5244048668611144a2a1c0679681068a3eac3b240cf944a2a1c22386a9220243343b2878107ce52849c98245019e08cc0fc8db88ecb302c308949b0d520e8c7be80df1eb24de48368ad911d253543b24a8798de0f6c98a82c717fd23a64748a86944b526c3548611072a28946ec8f769f5741f49c94a25872a1164637844713f21aa488086110e0e3eac86c83bb0812400c0198a250e423f72512c6a90c22526c880845918de111c4fc839521b20eec7d584092006126c24b8a24a0070e1ca8090029d6f3adca5050d9872a526c24d86a9092e433438385a90eba1e0486c4a8795b22a1a7d5c3952936126c3549101092e184420f83e307b60f9c7d58a258c221aa41d18a25130640ec86ec28f1eb143661d18de121621cb2868c497031d433622a86a90e0e13cca4d8395047a3dda830c78707ce528466c85c714322bea3fac3e70e421fd260ac4971829289619c872d20c223344378a24a16f164c6304bff88b2111c50549fd86ba16944fe89ab0072150c5ff4b11919a21bc58850b1957a2b6459dc8cd10de233c37e8b3aa15b41a45cc88fb16f142365e38fe3282e2f32842cbd128d22f1a839c191288141b67be8497093646cc4c14b1196222e0a834cb210d4e2de27dac133272e53043934f778936125c0c78ddb295d37867bb8de105463ed2830cc6122861cfc5634f4da82e3d3275bc22704723b3a3b7c3bd05821dba580c5ff0bfa382c06c875b06012bb661e80530c952b8e0ff80e08dab1cb4466886f15b21b5254dcae311f62c0236ac3390daa2bb2512c7451536505c75b8a2495372a6c3538ad49e9b305c80b86a71e9941769bc828f1b8140fe15f8c8aa05b1d740ed82310f114056161841297f3239c4ea4b4fa2b62cf259bc61129361aa424b849b0686260c9bc8387023f0a3c08f48bd917a21ea56ecbf922b62d3a551cb3715461a9c56e4b29a02a2ca20adc72102b5407e15f876e83d307a45894db18e7e2f1a4b0c7111b6117c630a89610be14066b6a8e3d154902fe04580be9d331d6c3a7856b1d3102fe4da8087017d3a4e06280d11d252b3e28b84a4928f05c425245f18c2a17c437c49138116021c06280d128b502fe05f8acf122517c62f8865f128d3b3e6378afa82b70fe40ad839295c30e449364aa782fa3b3a517ca2f15c2024455341e983d2301257dc6c90d8e03821a5c05106952af655e8afaa02f303c3538b3ca02b1a9c5e0500da01a2c221f4c78107d25ac2617cc2f0d46329a809c3a7256e404615784a72469144e289860698a7543c629500f8d462f024b9c21512e540363518ade95b32a943538ade957b16242c98ad8950f1c9c96288cd0e7e1b6c4378535157929f639e873f164d) (ReplayFast.packedGroup 6 0x10be39e842e8c9316844de4631818a28622d9d5c70c6106de2c781b687bb126c62742fb81be3c32111c0ef05f50696111878107ce0e8c3f88223019e0694324900d0d7228a42d983dd11221c4457a46b984461ae40d24649844652840d280cf0c9216cc36a9339044606941e089651c351b5619c90f10d8209ac1a787f7185d1ae61e086ad20c2022c00e8c0c8c93088c0d283c1019e281470d45b387823a3470d43dd8e7e2b0a19cc6a316f1069606781a5067231941ee933909674e0c55243dd94822ad463284b28673088c0d280cf18ca0ce41ee85b3270628d454e8a7d0c2516ce0d283dd019e319499c43dd819e319451f85ef0b662abc38883dc8b6709a459044b39642101e13485ee87bb28fc0348ab0834b088c06781a506f62c240678c6516ee2ea45eb8ed104ce2d521bdc3bb2b42386a0d2c0cf18ca0dec0d28ac114561cfc448871115e106961bd80cf04462ea4392878107ce1c8413081a50d0e2f5c5aa8f3904ce3c421bdc22306730f8432482618d821e72111c3a306720984111837926722c521bcc6a318650ce613080cf195509861ee8223019e09843988339216e12cc56f433984460f7413085b317aa424c582426186f60ce41bc8261019e08bc7518e7d18e50dee2d980cf19350de61ee85b30e1a1cec11180cf0daa1cc41bc84070d720dea1bcc0cf0e621c3439d8b490e7644fc46683791e5a4f5457346d58b66033c6128c51138631ca1eec33904c21ab4074864b208e021c051836b07ba45e437a880d033e4baa2d9ce8706710dee5df909315b50de62cb837a8673088c06783390b661b541bc87318d4612cc80646d5a27e232c81388cd110e20b45bb8c611ffe1a8487884271e72489c9608c1b25c516ce5768260883f0a2c8bc84b486f331841bc8a28882b29843518fbd14ca3ed4607437b8d4655e219cc787044609841e080cf047a105419c8abb0b5650d41e491da8673107c1bd83390967424c5e0441fa27e23344108a6318c243c48af8a888673403419c44158f0e08f419e44079776424c56a437b8d460ce699c833918c1088e1118bb2867b0e541ea4223819e1c949888b7904c21ef42d986d5019e1d0c111833d0d6a2e8c7408b8e867b1c242d286ad080e105419e8ec30a7a0b9434c94131dd90dae160894328be39c427e8e0684471ab421e962d0d46411c1e082f906020aec15f80a304461ad439894dc844742dc4d587090e4a2acc45e86350c2a3b04391929110da1be4259836b06f60384111841e917b4de434383951d3521b65d087230c2a19bc33392910916275a3dec2610b663a1c36ac6d516f229047964743974619cc5c146d58daa18ae384862a8dab1d0c7968b788c571ab47b545b3819e2ea2130c0cf04c216cc3158b3907464e0c99c8aa88bdf17bc7fe88908c572ecc2d9c261019e16cc63283a3245a2a9489f88cd114209ac31545b384c22ad459083a3227e11d646688a1278111663518475289204cc5184261819e32ac1d1870d0e76033c22c85b318ca098475988908b67033c1d1870d0e7631944cf889088b30e8c0678c65088f307463042618ad609821bccc6126722902130c14306f23cf48b381772d3908ce1188a6d251d04361df95b4819f033c3549100819f115445e80cf10da1ef408683c507461cb41198459088e1c84466882d0d6231bc30889f902da09844ea900116221b540ab82af231e48ba119c10d019e21b41d185b317a6302c39688cd10de20b4119914290db0434b1387bd88aa16cc810886d0e421c1c22c844718de27e430886f90a3e033c1a1949b092e1aa43de85b307461cb4466886f2002302c9bc853513062ba2436c86d117b16cc810486d819e16cc1d1872d166e42c240bd07d1b711b56466886f2109009e3bf8df9004d05b682e816c82570d540cf813b02ae40bc095409781d6025a2dec1411d8916cea4d810d0b4208c42d9877f182916ce08682312936033c1d187170b661b5439488cb204e205c436849313de16ac7f18c13218e4ecc2de8e9490db156c0868c6f2936126c22384591dd221b401c4817819e04341d182310e2e1ca446688210daa156c2d98c6f29361bf440b849b088e1164774803910da40fc4598c610e7e1b745a08b672b7e2b1a436c61118de1aa41aa88bc902f033c08683a304621c5c39488cd10de208436a855b0b6631bca4d886d11d240fc40b48e9819e04341d187170e52232c81388cd10421b542d9949b202e41a4594855f09262fcc56c89ef2cc216ac9d98b4090db0efcb1388e9025a4a3c9ba809b14d91b56067810d046216cc637949b07461b544a9903f10d9254e59b8ae90b2e2b7a45ecbf904ae437236ac72d119a20b443782330da921b624b881789363ba44ea477b8d6a21b236acb3b0e5916ce118861118de1aa4230844d028633742b5813d1efa40fc06e8a6d102d08ce3a285b32c4e322c157823318b6505c6404233a11a08cc5f69097170508ce3a28535282e1b8c1198bf28b671d147a6901685931a9c60f410d88aa04320b9cbc116f23cd4532410d819e0b240868173187616cc2b0855b189a1844637949b0e421ac4383877f20020afc2238459092627544fc838716021be409286d5072516ce164810d02e62bb41d1872d119a20b45388b83178e400462282af2a350b2608683a30e4a2bb417582c90abe16cc46687290e1e)) (q (ReplayFast.packedGroup 6 0xbee91a82fb268d2ab63838aac95db1c0ca1e4ae782863bf4118928e85eb01449b4915505ea17a256ec2e304ed1dee46688cb110e409c3bd4387a6f243741c34adb87564cb256ac083277d2b263e288490aaa13ac6f2472babb6094a21dc43b0e552b1e57a8ac19df62fca559c0df234d2ac622084b4955b1abc8194aa98e3a3f02551c4ef09da3f7a367c4f70d9d2a7628191d895373e342758f9491bf0e8c46f4a9996120cd45aa4a878e421e2206cc2ff01b20c02542c12d2d8929f69bc9671076129ee23089aa94eb04ec1204a718e0a1df4821413d889a04f229bc5990a6d298e81287a52d5105ce118877f2b761c8438381730c221aec04f845f13f23f7437c81291ff5298635484f294bf18447ac4a5b88b6033a52cc6852a9529461278386949f169c8fc4a41951a29045d64a478896117c4fc4a41826631522fdd6810bf528f685486871ee11fd62e387f5047a1d6c70e8b7094770ef4adb4233889e3bf411949218dfe248247ac8f50ecd0fce1e685af07e6064c789429385261c8c4884a39967e04cc51c4a35889e30821b2c6a506c928ce14284a729e528c622788e894570f043fa46298dfe18a2514c3351641289e51391031549289e134826d1569204e3528aa487131c743828813071128963a58759085100c601890aa944333642e59392914f16943f7429b8dfe165c14d43d586aa0f6c58f83d48dbf1cecb4846d986aa4b0a314c6df0db21b6c453862893072e94a5e8b8484531c844c1415982b208a40c64a199522166c61849ef8ade42e21b2c73b04da0d924ebc4af121d0d9637f836493a71a9483549bd8c3e2a621a3c34720a2514a177c6b305de01a2474c6ad0b4a050c1e296cd08ae1114379852b135623a480f472781461c9a361d4130d3a1b0c21f498387e25292119c569004e050c22b823292ef168411891d6814b0efc2d380a492e7208441688e6928702a41e286ab0b4e3bd44af88232626075c15d82bf24da046c1a493e9276d04ae8b49008814b0294095894288ef19bc245866686cb23041b28fbe887311dc21c495b935624721b5c36b0a15254e66988e119e5250ea3d9333058e00e2052c141014923a6356841f2c8a0ba434e869909fa10fa011c0370045239e8408c672d951fde3fb8a0a90bb09dc0d243f383263842053c6ab077a0b0432580a7014212c4043835d14ce54d41f98afb095e1a6a40ac64b11d2029c1ae47f7858e299a3bdd2270ef64f423bac7750b12163c5424775991216545404621867217ba034c0cf00d230ac217c0cf00d210bc3108b7707461fdc3ba479d8ac2326a217c0cf00d239b40678069074618843ce842f0fef1c44448873d191910be1d18c610dfa31dc4e98b8d0efe1c843988173025a04cc61b856b04761674658898118be181c28f85ab0e7a10bc28381af10b91e761d18a790e22224439e8a7e8dab0d6c35c4621819e188406780690daa0e8c54487750e221ca4466888717ae3ffc6f884268eeb01a40678c728dab033c31080cf00d21b545eb83a30e8a1a8403480cf0eea2a243ce877f00ce3a145028c730e5205cc79c8c8d119a1494443857f0b563a623cecbad18ee0d3c38894370e5204b446696a9105a221c647851f0de6064c2c183a7094e0abc34e46d58e1a0e8c39486d500d2033c3ce87f70f360ce23fbc0cf00d22f5a3cec8cb204e29e45258eab14fd1e6e46688d7104220b44228f348eeb033c03487450e871c9471390c08dab069406780691801184e39d8f9c88b30d5447444158efe05ca203c77f0e4216fc06581738b8e1c8457d877527de1714758406980d205cc203933914521d0a203c7f716f105ce3fb806914ca1fdc0d280cf17d23ffc2138973182d01a60b984070fee0e8c20a845915da01a222cc7f7080e05cc20a83a308b24ce45108a3d0da511661d18b610e7e2dcc51f861280d32de49c18b330e2201a220ac0cf0c42033c19c83a308b21ca446688cb104243c420a908088b3432c619417388b205cc57683a30da905ce1d1845918c21fdc0d28a51227e235c42288cd105a20840b94459819e1164310caed18c911663fb8407074644fc46b8845119a20b441081a502e644fc466882111961c345b48bb7218a105689c812d0c423bc428f96a8880f101c53083a30da6101c1d180cf082a0ce2203c7f7080e11642c785991811116652f8a5a880f1fdc1d180cf08b21e6c1aa881518ca1e7420393830e6204cc5984407880e2ab23cec79d1475205661e92eb2586007ca97479b87461b4c1d18a650672303c5e08c33219604cc70c44598fee0e8c0d280cf0e1a318489f86a511ae211440a83550f36239c4748aa308b22c62474d2c3218603a2473cbe316d204cca248ac88f3706945278a31258603a41e4832d0f3520561d1913f11ae2114466882d1042318435287f7034a20540b98be316d254245db4815a27e235c42288cd1042293c5238a3b22b259bc84b9093227203cc40a486d8e222e3a3fbc6a310da4ce43fb859b0b1a289a45ec6151715182684b83cd0c1121b651f87f78d461d0e1d186d2880f19e458c8743080d1ef6157963c8da71bf431186d30da24dea034d383146a01a459a479da70628c219cc33917511d0e35286a316311cc686486d10dba50da36ad13f18c2233451a9423147d17c638f85f08d73187447342fb8d520bea258c61b0961) (q (ReplayFast.packedGroup 6 0x3e1427081d3059e3e0c3498f9906163baca3c85b5243621a20e9c0c90196033400c8f910bb63cec4dd8e410202373c27080e32746231208ac0191f22176c79d80c9019603344dd8e4109c210b400c8f91097a038c2558847217d025e00c8f911f2a13842f68f8d03a6390408a8f3b0202041c6e78f85007a09547c784bd04b2025c19791b484ab04046e781071f0a095400c8f9109c2038c3d2850910c61ebc19888c48f4b0334254c4b727e10c160ae8ecc822b01fc03180191f22045412a80191f2213845db8dcf02063e1418483051f163e0c3d2886510c6446c42b86931f1e10b425e89310952155478a8ecd075a069a12acf9904aa3e140818dcf020e3cec00c8f912056219453bd1272039095603f806300323e441858799022a219479d9127020209520e9c5ed1f1a3e540e98f951f1e021407d8f3b01fa3e1403180191f2229dc7c18305022929de02980fd01f200647c88a77174a0ba4a41862f1d712e966e78dd72de63d7253bc0191f2213840718a7683a703f47c280191f221384b7780fb1e7603e46e780191f22038c0e98ba08bdb3e542f68ba51f1e2f2472081d381fa074a5e4cf950bda2e947c78bb71b9e040c0e9cf8506160c140e98f98976f00647c884e101c629dc80e4ba580323e442708ba510ca449c5db8f8501fa040c12a8e40976f2edc720848117762efe2418dce977741048044bb781f2373c240904b1f2d2e9600c8f9101c6142425e8e4101fa5bbc7c245ed80323e447ca84e10bda390407c80fd01f63e143d28dcf1e7600647c880e3174301744328861224e01cc00180708f4b0064b778f908bdb00647c88f9509c2038c03f87a51d9a017c0f7889d0bd92e2e25b84bd0bee3e3a3d6c47f1f251e9600c8f911f2a138407180cd019603143d28f3b02025cf46e78f85007a1eb40378acb8f5621acb7747ad9b9e3e14240904084b3373c01e805d1f0a01fc00c8f9109c2038c06584bd012e14248da82cb059e21846eb8f83227609649a38f15075a3e2a3d2c07f00323e447ca87a500e6017403d8dce8f4b038c2f6c7a109063d3c6e744ed86fa3a7a242c7ad0089006607180ff020a39046e7803d003201c21c2d4831f0500662e6801886fb06a40d687a51e290cde9c48331859e074e3498f8280333e3c00c847d1f1900660e98f930f42212400c8f99020a373c02e80ff1c8201fc0848f3b02163e1427289311eae3b9c2a586351f1648c47ca41d382123cec00c8f9906fa038c283810b1f0a03fc72081051b9e156c0e98e9f090a0cda0e9c7a70fd61e8c3d787a100ba351c6a581b1252e512c8e8821b043237fc2c983311f061a4c88881d31f1d0df60f281e31f2a2b2c7c543379f1a1e9c3f580191f3204146e7805d02123cec07f8e4102163e14071833709ca2a6c7c785ed15960e7c7c58f1507fe49aa19bc7a100fe3b9c7c58acb1f2a2b240b18ecc84ab40746e7401982163e1418581051b9e017407f8e41007a01fc0848f3b01c6352423e8f8d09da124490f87a10f461ea4773889d0f5e206c7c581df03c23c5476680191eba47cc16a820b1bae0cda00cc1050212063c09080c506fa0e145c9919904aa094c00c95da97132184a5b4b859a0e1d725b7c7050efa22525b6d0d5255e14b25b5c6d728212c2e19a82670e8a233446b880b10422c2c1704a4f8e0e293a5b4c1d9055e545251cc34f0e5a36d46df8a3911ad208e840881f22460d3c1e2895f10460abc19683a726e206441048e2c96cf0e8ca1a4973841225ca5b0c20320912c2eadf836706a62114aea915b03c638e42c8923e816f27046dc80b6956f536c5d847f18f0e1fc21ead62707a929f6b57881f2136448c95b901125812986b408bf49473098c4228dd492df1d343a583c5013a521cb6245e78bce04b4840881f1042448c41f896f245d179e2d380a9078a4c4c0ec82090bcd22fe1e680a9117e20fc410882d2102542cb6548bfacde4564104832d1c5a208c0c888be8fb31c043ec45178a2e114c58b4a078e0e2982492c5ad0b12238c99b888b0412580a488c7031d15155e07690ec8a7b4914715447389ea155a225c08324a90d1651c8b22867b09dc6a08293868a2ada052c45f0895005e1ed839505260eec1aa95df1c360f6c1ca83df262a0b1419e8473002e1a4c1638a7d04de37648d98b57014a3df219ec39507b60cf2239c3db07764c541638355002e29f41ca826f2bbe386c1ef892523660a4e5038292802f4c541aa955307b61c8c30a839512221fc40cf8a070e92005c29e8fdc828f051c4d54345961642ccacb8b22867b1d2c239834504720cf25abc3db072a0a4a585cb0b21662d5a5a7c3bf07e256d4505c45f058e112e2258a0a8b0b1ad43b092e9094e16125a4c7472ad62242533c3550f692076853908087ab184422f8707077a0b04965828b1efe299c1ae8b4325d62db481288bc872f1c743c2839707aa42e23b7c6b10c221dba014c77d0051119e233881c968321bc41085992a812cfe13181a49677098c9cd4b39874648b259bd319206d2cd654c8c0096672d3419a8afe94e70ef4160924c800f001c0384a6994d229ca598c6f904a6049c4f64b2f81da01da596c063010a139488f4aab860e50e231dc63b053e2c3a4dec9bd15562dac1338b2e86330c64a464b018b1a2c0258cc087011a13622f7c3a30bdd2c061d1870d1121) (ReplayFast.packedGroup 6 0x41e200cc54b0a8623e2002cf91025e3e4c05585df1e7605740978f931d9a0014043808d136a39047c78f97093612046e783311f1900167668f91025e3e4c0028f8d0aa20cbc24d80191b9d0cbe0978f93000a3e4405585df128e3cea0f7c50301c100167c880ab025e3e4c2ef8f3b000a3e540fc80570006120427f80e1100e486438f832e81573e44055815d1d9a07bc26f84dd1f1a3e3c2408483011a03146e28b0483df00147ca80ab03f2015c0978f93000607bc2a88f8d0862120427f92391f2e201c38f89b501c20cbe36683e914ea185a0f7c0ab00ae11141978f8d03de079c78a81bd298d0df625e8e40865f00147ca81f900ae3e4400184310902120c27f8f971b9e26d407880e1060644dc78a811b037a49eca619015007107be0978f931f2200040a787a103de3bfc6e741ef82e202ae0978f931f223cec07a80ab0906057c7c68ecd0aa2137c33e81e10606053c3f2886128665bbc1fe948d1f09053e42487c508d600540a740ab9f223cec0028f95025e373c05581cf1c8205d40c6820306f9073e07a8003009e12dc2688f8f09ba14244328863224e215c90f8009801212aa055cdcf1f223cec07a80051f2a04bc7c981a902ea39040e08f1503be3b2c3f587a710323d74055818c82eb03d401e901d0f461ebc04a933d096e0cba055c1a9000a3e540978f931f2211140018d490382073c8cb8f1503be3b2c3f6886b20de41ec7c684a51db218bc25b903504ee1cac1a5876a800b04bc7c98f91015606a40028ecd02be373c0f781751e7507be002830482eb23e40aaca970fd9001605581a91f2204bc7c981ef0a9a05546e781750f8a15040a78f3b000a0e0a0aac0ab03523e442418f8d0f320952055cf91025e3e4c0558f3b02ba3b342a0817502a915063e28ba70a8105d607884e10bae45f2055cf91025e02ac7668209031a120c7c68ac92df502ae7c8812f1f26175c0af8dcf2056079407a886510ce2e8489387eb203a01dc40c8f4b1c820ccc7ae80ab1f0905560b88dce825f04bc23f8f8c825f05d479d81631d9a07840bc8dcf00ba3e4407a84451fc2351c26f88010aaa154c7ca8057092e3e5c4da87cb1e2a020423287b10faa447c0aa8f85109a390401e81ad012a130c7e5933d025d0556001815506123e644d98f8a909b05e46e7805d02ea3cec0b18ecd03c23e4407a88010aaa3e5402b84970f963c5404084df08ca447c1818795230a2cba232cf9708ca373c88d9127203a01c403b8e41001237146e388c91ebe0c7c8a347cb9f2e373c02e839f03fe3e3c3e59127203a01dc7208dc51b8e070405547cb936a137c0018865165a0c0c07085031f32460c225830b096e12f47c18f8526ae39023ccc0f50bb62b243f287fa8f2b451c6e3454589a6132472082f31f1d150e3e589308033213400c90711e764fb42a0c7951e2911162a285431f261e647c8852f0006113c2a08445093612046e78f8d10d23904b66804e90d340743d5886b10d2152c2a88f951d9a057479d8ed9097a28447c74869a03a1e9c44182f30aca3e3c42ac5d70d7b28447ca45458286150c7c987991f2214bc00185451f1a129426f844f255a05c40af8e411e763b3407585df1ede220435e454582863e5c3cc8f910006113c2a08545088a4ab42418e411b9e03ac80e87ab10d6215475a96491f1e3e6425e918290ab26d46388d491c1d1f8e27085d715411eb600187a48f33113c00187990f4b13c428e4799892a373c227800308fa3e342a18f930a5e3e3c3cc8f9509ea14723ccc42d0a961f8c1798f3b0f22390233fd3ed1e290cc62a882f3a9ae407212cd1371d9909560b88f3a83a70c7c27e91e2822b03ac9d1809481f705a476640c589c613847cc8a131f29025e25e84331f1d00662a88800800709547c982f31b9e031472080fb1e7600647c885df01fa3e1402e80e3019204547c684df012e3e64185879915422184001803f113a3a7c0ef820f1e29025e00c8f91022a3e3426f80c51c8209547c982f31b9e03ec79d80fd1f0a025c0e9921f000609647b08f8a84b301747738b8883a700647c881151f1a137c0628e4104aa3e4c07d8f3b0bbe03f45658f84822b0bcc6e780c51c8203f47c28097086248e431a84811f2e371482587a91162074a062c331018a033404b80cb04b23cec4e78f8505e6373c00c8f91203a4e243d582cb05aa0b3c4358f5d1f06483c02c94831f3218bc3498115095313747c74331896e025c00c83311f2109661798dcf007a025c00c8f91243e1e8c3d784a904b10bce17985ed89063e32179c0f91c82025c00c8f91095200647c884df02023cec07c8e4104aa3e4c76c886510c6446c3d7944b1d3e0bcc004846b0b6b1544276c15f1d990bce07c8e410202096479d42558932025c12a847f1f1a39046e780191f22137c0718a7710ca0bcc28484a9896e0cc625e832f9f363e3a179c5d520f9096607180c9289613b404a425581f203f46e78f8504aa412c24b8f9684ab00647c8809708fe3e3407c80fb1e7603f47c284df01c603343d087a90f56215440d886b0a1a175424b8f971b8a23b47c582b70ebe1dcc7cc8f5f05e5074e1d1867e822b00647c880e323362eea04bc097022a3e3400c8f911f2a175c3d64115819a3e5408a8f8f095204547c780c90196033400c8f910bb63cec4dd8e4100fe04046e7805d020e)))) (q (q (ReplayFast.packedGroup 6 0xc055901d096e12f48938f8f0866280450882511f2a3e0c27081191e76074c9388f991f1607c422540979f2202540028e9f02223b342418f8d09be12647c981651e76010c0e780970229005604780031eba00541658f5105aa4d2c7c240159f2203ac0028e9f0086024c3d8911b02ea3e5c062809502263c5404481111d9a005400181650932120c79d8f931f1a177c94084df08da078c0f28f5f1f1626cc7ca41758936031606280fb91c2373a04ac0051d3e010c04a8dcf203a1e8c3e081390a5e238416580ab096e031402c827d0c5a03ec7c2815d859e45d47c140fb8d52000cb5140c58596023c001815d26963d4204ac4831f223e340628f93012a10cc07d85511d9a073c0b28f3a81f73e440628095086603ec24d81751f2e3e447c684df018a3e4c075850d10ca22041d1856682eb12dc42a8f9281f73e447c684df000a3a7c0218114812b03147c880eb000a3a7c0218f8f097a02543d887c30272001474f80431f223e4c7c784bd0156373c07580950f6621ac26e85090aba2eac2f640c59f22001474f80430932373c0628f8f097a02aa062c4991b9e156c7c880eb000a3a7c021808f08fe3e3400380ab0f421e8c3d587c50fa21f04435813902ea3cec0bc80c51f2a515407d40c5800a03ac047847f1f1a001c3d5886b09be10cc06241799e761304261847f1f1a02342ad80031a9605e424b8f951dae3e5c27d918b03f22bec4d790871ebe32b20bacf91000a3a7c02180ab098604640ba8f950baa0e7cab6892f1e2908a60028e9f008602ac25b85f6839f137c0028e9f0086045425e8f8f096e03ac2ef909d10ce1fac10d81e50d7905e68158ac901f63cea0aecdcf1eba3e146eb961a8233001474f81b10bb605d2036c1a90362017e7d08e4080af03cc8e3404f80a63902004c0051d3e080c0fc81ff1d9a3cec78a81ab0ff500160bc804f1f2212546e7806d1f4239040048f8d00ae3e4c80e87a10f4e1f143f58883000a14bc0a4811902363b3478a855127d900160bc8f9300da00142ea8f6f0aca3b342a5811902ba3e54a59834a809f00247c681791f2601b400184df00be21944309127039e3e3c0278e41203a373c0af81711d9a3cec2a881e1029d013e268804e80bf00247c6805f060a05e47c984df0a0e015c03680050baa0cdc6e780f1045209542848e411f1e12dc80e84630f4e1294441862f00d2159c2a586bc86973c547028f3a866f00247c681791f2605c484e8f3a860b05e47c984df00da000c2198f8f039e219412a8dcf02e2110c79d92ad06fa3b6212ac0050baa03c4114837d0a11073e0bc8f9300da00142ea911b224e24c42a885b51d9a373c0ae901d1e76073c720405f80da000c1828035086611247c792ad1c8212f402f82551b9d0c162978f8d00da000c12a8dcf060a2194893901d1c82113c027430581e205e47c984df000a175411485091c8212dc43442558a5e3e340bc8f9309be00142ea85b50aca126c227887f1f2e212449884711f1e445c7af40c589f628449f984b71c8203ac2844009977e0024016c47d1f2100260048e41005a2e2c02fd01d0f5621ac3d387eb01ca01b400285d50a12138427184dd1f2a3e647c794b3011a0cdc78a8f851c0a031479d400980da000c0278fa109a212dc7c88f8f09ba120c6e780f104522194431912710ae0024038402d80da00142ea80030232046c7668f1500be02040f3802d1c82013c7d080771f2108a60368fa11f22000c02780050baa03c40de407789a23e3c26e84830902373c7cb80f1037a21944309127113a01dc18187952c5100b608c8ecd02363c540f3808100be00b40bc8f93000a17540018d49090611f46e78f9101ca407411487a1035a1f1479d8ba71f2a07e427f865d01c23e64181925282f315cc002406d82f239040e48f3b03823c540ef81a9000a01b423e825505eb12546e742558baa03b410d87e90fd6449c12a88191eb909568d584d31a92193417482f51f0a3e0c54d905480db05e472081c91e76070478a81df035200142ea8f9101ea086c3f6886b00da3e3426f850c80db2efc0bc8e4103923cec0e08f1503be00142ea81a91f2203d410d87ed10d61fa4893806d165e20647ae81bd069612046e241bd896e1344254850882f300140d485d502f2373c0de8f3b04aa3e440bac0e5203a05d43d38f950fd62d7a12ac2551e2a06f479d81791b9e0014182832f89223e4a182c08901ca06a42ea8003203a1e8c3d387af0fd6086c47c81e31f2a3e2c27a8411135a3e0c6ff8f8484ab06f479d81791b9e00142ea8e0514ee1fa20dec179037a3c5418292011b9e1e8480e4229807a0394055901d096e12f43d58f8f10d64fc426d850c82f3095424a8f91000a08a40bc8f93035217542418f8d09be13b40f087fb0aa2053c3f2422981ce04be1188f3a8157407407292648033387c4c14005800a124424a847d1f26373c7c680191d9a15440558f8f05e624c4720884f1f4241c40e0867e8157373c7c68f931d9a15442a287ac80330014001801909921e9200cc00502ba3cec23e8f8d092a373c2488f931f1e02ac0fd812f035200647ca84f50b9504be0fd8fa1250e3904179854b1f2a08a482440ab888a0014249815d1e7612447c98f1501563e8472081ad2a9629a2055c00502ba3cec23e8f8d1f1e12546e784911f2606a400c8f9509ea) (q (ReplayFast.packedGroup 6 0x3e4c2a58f950a92153c0098dcf1d3e00fc0d480111f1e10b42728063010a351c6a58087037e3c5408985c920b6414c7c884a5003203c433880710f421e8c3d588490f161f044358f57048618341a8813913aa1e4c2ae855f113e14244e48c9c80570024097401380123cec0b280019f1a002479d8ecd002600042a8817f1f25000600080111f1e3e3421684e500863b3400281511d3d004e7668f8d00223e3c0028e9f1b9e00fc01580131261010ea2287c68057373c0008ecd1f1a15547ca80051d3e00fc0088f8f1f1a13940158f9101e2466c038402b8012416c79d4013909e214c83887ab016658aa000cecd00023e447c680131c820bd40088f8f09220cc47c940139d9a00047c880111f1e3e3427280091e76001474f8d491f4206fc78a81e700263e1424a8dcf007e03bc197855100e2053c3d040139f42014c26a8416800312dc0028e9f022200447c78f8d085a018c0048f3b010a000c25e8e4100a6382c9ba8e0903523c540f3801301e203dc6e78f8502fe0b941768f931f063d742a88001048e4892009c1e7000a3a7c0888f8d00123cec0088f8f00261f1c3e487d3165a065c181857b1f2a07e44dd85031f320c2c1888f8505ca3e0a009c1e7000a3a7c7c680091e7658ac2a88f9302fe373c01f9202801300ac7c68013012e39040048f910bb607940088f8f010a001474f80030906373c02e802d00ee010a015c013012e39040048f910bb603d40f280111f1e000c21680471f26152c015884f22361fac43280931d95011e00980971c8200247c885db01ea07940018499092e11943f488650126086a021c1a92559004e1978013001207940028e9f0bb20bd4016c03f243e44a4a5a4013800a01b474f400980223e3c00484e509ba00b47c6400980863e640098f8b03c6011c7c98f9500223e3c04280051d3e000c0738dcf007e03b490f810f0f461e9c184830f0f5e1fac7c28db9018a002472085df05ca46ac7c840e780863e640098f8b008e3e5410480050006039c08c80eb061e04546dc411980c617b2073cf95008e082400280f501ce03cc7c88e411f0a021c0cc811584060622075cf9500863e6428180131f16078c0238f9300223e3c04280051d3e000c3db889d0f5e1f940628e41010e04540d58f1503fe038418f8f8507fe087c2ef80ea822b078c0088f8f010a22743f28ecb01d503160f180051d3e06c404b929700ae08641658f8507fa40c2021c0131f16078c0088f8f010a001474f8317018a390402180e7012e0bd4087c05d021d03160098f8b062e078c0088f8f010a001474f80c51b9e017401f80ed021f436c90f40c580263e2c18b80471f26120c7c68063018a03ae24a8f90818b078c0088f8f010a000c07a85df1f7243b44358093835206f49564013818a0bd407680051d3e00fc7ca82050006031427a89c11f06487c3d187af002639040d880931bfe0b2c7c2831d24f1004e3d187c10f4244bc89380ed000a3a7c01f805d040a000c27a89c11f060f2404391ab1f4226cc23989ad059606a47cc83031f0a0acc22582b5263e004c0ef9220818b011c7c980051d3e3e442ef80c51b9e00fc55040c5808e3e4c7c880031f2a025c720808713663e642418f8d00223e3c21680c509363e5a062d31d2236219484e4047808e3e5204bc0051d3e06c4005404780223e3c23f8f8d085a139403180051d3e000c2488499092e3e446e78f9701ea00fc03889b508ca1e8442487c508da3d7c4d98f8b03c62b347c18db903fe080c78a8ecd0226441a008c011000a3a7c0238e4108fe3e3404b8f91001603ac0d88f3b02fe373c00387a102d23b34564827f1f29025e2488010808f4fcc04b8011092e12447c8804708fe3e346e780f108ca22d426f8f9709f613f47ca8f991ebe19a41ec86b6812f004424b84911f22011c23f8f8d1b9e03c4232886509be46c2023c49900230044720804709a217da023c0111c82025c023800328a203147ca8f931f1a152c04b80111c8213442e68f910bae126c7cb91171ebe19a4b1f8c6a812f03147ca84a7012d03160088e4109a2197c27d80c5002239040468005000635249ba80530866133c95683c50a8e170c3728463099607e42fa93d315f6174207dc1651b9d03160088e41018a3e5427d93f2818b03147c880111c823e4c2eb810f01f606fc79d81e501ea055410d40fb8022390425380fb012d043e0088e41094e025c0d480fb89a24a22062c0111c8213c49f94011802203ec79d4011800a3a7c0088f15035e0312008c10f094e025c7ca905b094e043c04b8f951b9e3e4c08a8f8d09f603947c8800b035223ac82c80111d990456253810f012e3e546e78005022a3c5418a800b035223ac0c54115800a3a7c0d78228821f120c2e68f8d1f26001474f8f91001603ac0d481af1e2a059476680111d423e542eb810e8023154426f80031a9217540878f95099617d4a5985eb1b860c0c01a8011142207b490383a91f15043e26f8ac922f903ee0028e9f036203162e6800a812f3e4c7c780051d3e373c01f85cd0fc63e4204acdcf1f263e440028e9f007e1f8a00ad4d700e1002e00a8059012e373c0058f85012a37148ea82cb02b902560058f85012e373c00a80590c5e238416582cf0709002e04b80fb0596373c00a8059000a3a7c04a81131e2a02240888ecd0016043c7c880eb0086) (ReplayFast.packedGroup 6 0x95455a8179012a0054013892d0e4a002c1348173162909a635783a3154a2ba404a8ad10432232c1348ac3077e0d5457f8e9115e909a6813870d218a20e430485311de105e60138ae915be005456c85a102f209561cc8b1282f3165c49683a318c2101c58a40158b420f141cc8b130746005438384510d6247f455a80cf162a098cb198a67158500561cc8b130746009c5748b0902f22b7c806801482f30e6458983a3004e2ad4054809516260f142d0823103b604b44a182630c6e568a013c399004e2c4c1d1892d162605e4584844f15fe3a1456f900d0b1a188a0bcc451019e05e466e4027812a0e642d0800b04622b9c2b58efd004e116c2de8a6c812b025455a8255190e2ba204ad3c316262ad412a8ae91576170427a859d012a28b44968a6b0a362b7c034859b04c6115c6de803704a2104c7688ac284ab095412cd3c31625095629786371446168404a82290f0e4f0c589825516121c1c3548a0727b628b475d8ac284ab025412a83a3096509561d1892d20c22c547568c60812b0254535900c812b096404a86a10e0e13cc56c8a2d0f0e4f6c561825515fd09662d0859d0b3e28b4574900d15fe2b6409783df15850956097845b15d108ce1cb8b1284531cf457f421fa8422bd20f3c39b03cd086e37e8b4884330e8c89f4207a93e068a0fac3ef0db1079e3c2938683a7037c25a41cf8e9e1d341a341bd8e0e506a0d9c4cb12762a720ccd00521ae066460295b11761066639d873f1966264c5ee419786762c520caccb3079a30120c5c3c10dc905fe25b842e82f309c453d4175ad0247ba0b4c60f28520544577415d805e00749d4827482ab04cc3ec415180b218ca0a7c59b02731a9c4604137a1aa45d4a4e412f832629f208cc2c32b0504567af899882270a6452b411195722c345ac82671759043e1498d3281f70a4c7bd40f18eba1bac1d840eb8b323ed2073c7550df1035665c8cc1160e334a062c2c70572145a060ce2b032902d638a85b10a42157439d87012a76035436f88e3188e1e7c0f180f510fa138c18b96a70ab102ce444882f202502ae1d18728812f114406740958e0e081a049cb8f01262e0c2af8b112875024e2278b7901262e8c2c9809500d2098c1d184550c422ea204acb8f01262e8c2b0943b119e113c37e896511d242b2049c44f12ca11545d48339012623a4119409396f2290c034859b04c617ba03bc3f106aa0ee203ac3c12756386a036c5a7078a02a45b4895e80bf21e4428404f81460bf2023cde7053a3eea021cddd1bcd00b61e688de80574c34454882906c21b7441d40158b2e1b4a008caaf04d22c6a005c00b001209dc1a18011166a2d546008b091752099c51e8d310e4600543968dbf28c63db4469834d079259d43ff8e66802b2d5400a8c73191a1c4439488910b1a2c2a00aca0518ca00546558e270b4631cc203879c802b31942ad8b5504ce281455f915d1fea0a041aa86b91d5e389a008c00b0012289c0088b21002a2c0c46640158e521c445a340118012002c008801508ea21b439440158012002c9c140138b3e1684034401189662ad2005c3a300132d741a181e904ee0a4c00493111a621afca7580b5001600440098a91143216642278c58802708ccb06400b96261d1c81b957f1da221144088829055e0f245ee915b05c20d9c1aa81b107620efc5484009868609dc0f482931a6228f435f800b195200245ae858703d20d0c7b485d5142e2ec46028b130182508c65987fd107e2afc15682ab22b657545ee82810792078c1aa941502c23a740d9802c801700440058ca8802328d47f0400b868609dc0f482931a621afc004c83b176100161cc846880071d643a58e031449000600080031f290006000847d0016004c04a400380123cec00a84b7000211f47c880111f1e12f47208e0b0862014c0058dcf000a3a7c01f80f100e21e8c3e081a91c123c5408981390a5e118c26b87ab10d612047cb89b509ba004c7c9800303f213fc2fa80e10a1a41ec181855d04b100560058dcf000a3a7c01f800108fa3e4407880710f5621ac0088de91f1d004e23f80008017120c000c0091e7600040b28dcf000a3a7c01f8015002606a400580111f1e3e34216806300123cec0428d4905e624c43e68e4110a61f040df87ab1e2a01d4a04811301de1e3c09b8f8504ca105c7ae805109a900560048f3b1f22000400a80f101f500560088f8f00163e3449888530f56002479d8001000a3a7ca0480fa8027002c0008f8d00123cec0088f8f000a3a7c0098f9102ca373c01f80f10029004e00580091e7600040088f8f1f1a05946e782f300bd002e0048f3b1f1a004c7c9854b1f2a002c82d8f9080173e3400080091e76002c0b28dcf00223e3c0028e9f007e03c403887a10f461ebc42384e5085a055c0158e411c1612dc255402b80123cec00081f500223e3c0028e9f06fe068c78a401380123cec0b480008017002479d800102d206a47c68f930a963e54009800b009d004e0048f3b000207d40098f8d1f26152c7ca802b1b9e001474f803f035200447c7842d00c602140ab8043221a002c7208087037e3c5408980471f2203c421a8071121600e2023d04907ee26e2005c0091e76416c00540439f1a3e4c2a58f950026373c0028e9f007e06a400180431c82002c05584f5237d010e00294b900123cec00081571f1a))) (q (ReplayFast.packedGroup 6 0x2c140148a2d018a084c1068ab50b2a02f4096892b124e16c438a80d9162620d46d38e810ac242244659327275e21dc3e486e306a6441c2ac40d981b21acc00a8b05005228b40628209014e0f0455a87850736108c1e4948b226a2ba206cc015160a00a40628209014e0f0455a80bd025a036458987850736108c1e4930713de2ba206cc71500d21584ac240c5814e2ad405e812d018a420400b8ac2818b02f40968015160a209c43980c505562ba2062c0bd025a00a45168015160a165441387e1036a06ec41488d71136207c84d80a7018a2b7c06c84bf0986179457f81930b5e15e45618b9d1629036656f908f156a1c0c47d8afe818b1c2405383c10b4625f458a8a0f04322c4a053c0c5014e03641708ad881b3036401480bd077a0b04ac940a781b203143508ab5005202f40968015160a2ba41a08b130e0a046458a877d02c60ef496a90070b520474053416395d22bfc29180c50e8200545828029145a2b4410a8ab50b2a02f40968aa505ae428a08ccaff002a2c1455a80bd025a00a45168ae906822c4c06c80c515a208542d787df06aa06449758a5910262c2206cc029156a2b4400a8b05145a085405e812d15865aac57f40c5802a2c1455a8029145a165405e812d018a540c56140c5956a00a451680bd025a00545828ad1042a1654acf81bb011e53340c880c5154a0ef416092eb0c960ed41a682632cf1031605e8029156a2b4400a8b05145a08542ca812d04520b5a014c0c501b21df4382802915860efc05e95b7038626a43ae40d982322c4a062c0c5162a058c806873b002a2af456f80bd025a2ad438190a511c61b8c439827501b1058e58a873b002a031455e80bd025a2ad4381816315b222cc46088cd211e08641b38b1304c6079e342949a82c700a4b138ac2805300540628abd017a04b455a873f069e058c5689081214a207c8068ad9224600a458a87bd191500a608c8b13018a005455e80bd025a2ad41a7873f160a429456c900d005205e20b1cab5002a02f40968b050786050c57483411626079c1cd83c915ea4c1c2348b14818b00545828ab5017a04b4062814315d2058c561417995d2058e10b8af4818b02f40968015018a2ba408c8b1316de2c541aa81790e3a2c141cc8af50b624c1c1e485c9071a058c7f84179802a2c142ae8af482332ad405e812d002a2c141a080d982862ba2062c143017b0b0c49680c502f207dc17282f3201a2bd456f8355077e2ad438180bd00b209ec128810d07622c541e4962f15fd02f61618179017a069411940bd925a03140bc81f705ca00541df85a50e121b941aa83bf0e1225bc08c80bd00a627f44d58437233255f454340bd8e96036405e4119857a04641a48e8e85e70efc2d28875089a11844fe82bd04e20464747931512de0d22172caf5002a2c140bc81f705862b6455e83bf018a2ad43818aff0b4a1cf446e909b20e64592170c813056b116c58441f782f20d5415a8b13074603142278aff0e7a005455a8a2d160a165403481f704c6086a15aca2d02f2031400a8b05072e1c741aa8ad1042a15bc3e783990c8e414c3a78fc3204a0edc1d983230b920f5c7528f491e4e06bc76f89bb1cc105e606282b5162615bc16180c508aa40345848aff002a2af45618ab5125a3b441318a2705c228b413e83c529723b6c379817885c30b0c0628455201a005455e8ac30e7e2ad43818b0511ba426c6f88af4856b0b0c56182b5002a2af455a83a30e7e450c396900d119a2cec06742c3889e031215cc45b00150ad600a8e3483ef40343da8ad8818b0314589801515d207dc1d1872d119a21bca348afe818b031410fc5772171031600a8005162a2ba455a8b0515a2031451682150266087a062c0c51be62c3a062c0c514b22c22062cab5000a2c5439d80151fc22ba415a80c51026289c159883a856b2b7c14d82b38ce2552a062c3c50c3e2ad4568892d0b4e4c4c0548ef7117e0764a4f8ac3033a03149e7958322a10aae9858af480af078c02b404f878a013a140c3dd220109fe0308ad484fb0f1439342758b2e14ea0b9c6ed02e509a63848f6a812b1e1c04a42598b1649ba08ec11d1c75095630c8df4831f024c5d8418983fa2b6a0bcc6ad203d05ce37488e48297186c21c40b78c2a1a2204ac0c90c61005657f8015145a02dc5618193012a2c540a58ae915ea14942ce87210b1e24b49e1856b1626260486583a30b56426205bc14b15d2025458a85c7002a28b457f858f0e7a4f0c5318b13016e432c1d18890816f1dfcaa185c507e2171c3909577147602dc11d8f370a322b620a5cab5002a28b457a8ea704b1045e0998523032620dc08b96c6812b00545168aff0b1e0254568814b1586064c1e695fd15e9052e00a8a2d15fe163c04a835527862c4c10c8af51196409c46688870b6e14941b695bd0afa0ef435a84a7004f4ba40054015804e2c540b993c316261c3400a8ab5025a0e8ca1b86e3025a0e8c57486370a71005600a823127862c4c1d1857302e62ba40c7818915ea18dc0a585211fe625842508f1e82e705e4589817315fd05e600a878310b105ce0138b150e761154227900d16022b7a013c5a1125a1dfc118802715d215a4303851b0829009e00a802716262ad48658af504622bfc39e877f0b42162c2af953d0d4215cc71f89770c0235f456c83c50bd1009e2b89052802b) (q (ReplayFast.packedGroup 6 0x198c7c040af801e11143be8705038a071c3ae868b073e5562007c77d001a1c1400780b9015e07140e381fd0eba217c7f09697112502be05c800d001e020404280831e3a422c19180210176556448786ab20fa02ba05dc0850102020c78e800d0172422c1288f0f04be097481d8f170efa003c38287730d1a1b0479881cb12523c2c79082971e4602ec79785d9124502ee506877d0e321c14040808508761cbc795863d1e6502e6006800f0efa1c1404080850106428405c8f1d1e5240ec192868d0d223c5c12881cb12523c3c7858f21052e0ffc48c40b9aa420034007877d0e0a07140e394b10eba217c4498fe0801f1c64382808500fe020c725867b001e548485094b10d1a1a443f3400f8efa1c6403f80850106392c33d870521163e0412e86631ce63e2472d843b06e239ac1a18e170aaa3954560891e801b1c14042807f0106030422484390336392c33d800d2a425564b3e818902521dc2006c1f30182066c33d807f010a020c7258449001a3994b2e8410801b02140cd807f0182003473a84490872112c739400d818201fc042819b089219ec1958e6503e6069c70b84391ce6079c2aa8e6b001a01fc0428083122e392a006c07f010a003c00680b9017618d43308e43083a0a320f9c4490182066c21c894f00fe021406f867b034e385c73995171cca07cc28084131cd507ce042807f1ce6112c73a419b88921c140cd80df01ba420c27e83fb062607cc996947f0d2a55ea0cdc43908920304382819b1df20c4c1b4871914e254840c48ab086d30f1477c836900fe020c1958e4708624f3c8a983e48863020c03f8ef9034e384c72785f71c92104e2aa81e687cb434c01a811b22a24c4c25a4369863e468a189c0c11df210e422483c52ab20c4c8b191a2862701fc06080831ca610e4aac8e4f0892112c723419b8e3a10e422486932ab21c140cd92db03e64cb4a3f831283e710e4aac84490182020403f8e2f1c62112c712419b88721124349955901820f14040807f06d2169cb4a819b1c5e38c40ec8e250ec204b41f2419b878a51ec76180c100fa07cc0cd946f007201544a143698872556422480c10e0a17dc25a8ab1006a0da40d3967d08ca10c4209898e88cb01fc7348e631c2a15544e589e10b5e271a1b4c4392ab21124060808100fe38bc718844b1c4a0da4711444b8ec2079c4ff85ad13e110e6060808100fe020c21c81ff040a19ec71086932142172221cc449018257b483287050cf6434c99694b100661be42e5807f010a037c28184ff0c2a10e4506444985820304222c07f01060e647224439a5160a5472143e5930a0f944b5441393fe0f345ea41e7931627841e6897481830304209877d01520f1438281e70872169437244399fc202040418445087226844bc8f0712b110e604080850e7a10e495b44458102020c4ce89711e0e254221cc6ff111610e4ad2894c88732234419888b0dfe52b4ad2896c83cf0304209877d0152020404281e712f627d44f2895d294e52b442f8831087a222c95b89b683cf104c054900105d2079a060c41301820f14adb44138182104a21bc5b71395104e4fd843106aa4baa060c4130efa03044fd8431810202140418995143625fc4f4909f25e5030606084130efa1d2c051819f085f02dc1454127906623d2060c9fb08261df409382e9191602a40608a1b294e0204217899112f627944e883cd2bf910be174874b0e0a10bc506871b0c2a1b0c598442f84c61c4ca5380810106276421785b1130e0e944b640c1813a028c03e819d033e03044d28b430db110be042807f0c16131220bc09d014602a40ce819f058203a40608037016e17ea093c07d082602a421981271d1e2acc25a4127837e071c05183c50e0a0afc34a8039205e049cabd4413838e1c1410644078aea42e21fbc21f14290f9697694ac87c71944b2943dd84ce248a0efc1df03ca3c9a13ec6f30a5614a401b841f04fa00e21ecc72500150f56356800a8753037c4eb42ab87460aaa1cdc5151cad0e161f183e487070124000427584ea2e8a068c08b011a03440698f0086db00741b6437f9c520be21bec6711f990d2e8bd8300806f00dc1a5436d805e31bc19b434b8d5a18741a5436581160cc21a5c2bf06610d1e01c835d26dd0cee1b0818e866f1d5c13d8f18866339bc34c432f944e2d52109c21317450c567d78fcf07fe3d0a187c747214a20a41a78367158a099c59543058e1e1ca446688d3104222ac3228360860745b421441f99a021d720f7c1f903dd0bd6133826b16a90bce135867510490b0e30a864f0bee1a5a008c2c300222e32161c26b05850b8e1e0842105c62c92172c179182d0b868ce8e00847708ec28c8f3685af0e543fa42c384ce2d1215ac721077a56dc1f895b52a8607fc40b877685574e0c0494275a1022f52119d4311bbd08a619a8b52842744e45ea40658c22019452f8fa914c108361e286e483ef15b476d41c38dae02aa0ddc99307a906d62c485af2b7105e635185931109058e450826b15f104762d08874802b036405380c5154a2ad40148a2d002a2c142ca80bd025a236439c8b150ce20d9422a8b088233029c06c8397158602f40968ab5002a2c144f7817881b303145528ab5005228b400a8b050b2a02f40968b1306822ba41d1873127060ad456c40c595ea029c1e0892d018a386c58a40c5802a) (ReplayFast.packedGroup 6 0x6220cdc45113260f64067826307e20d545a68c1f17ee1a9c0cd90390b8e02ac466880b255e2ccc16e83b883372e64644859318c61584784418997322d349c18c8c827f1ca446688212272292409f8bc28303032c06689dc80db01b44158dd082bb33649c9839505ae28ac4b385ca827f04cc706836709d24df2060c6e31ddd02fe1af8d02815f02bc16882d51ab502be69682cf1a5d02161af8d008107057405f40818e3a578203fc4f515c501f6096806c802b519c519889725b1003e5bd8a4501222c8a006c00d0e4a063c03e800d001e23340ce80ab0e1e283400a883f010a10041e4826101020e8c39686d700fe020c1bb826304ce296c4918563123502160ce80af0029020600a800d001e23340558711074627449c18954802b003400788cd01561c4400a8939001a003c46680ab0e220204041807d132625d448f89d1037e255203ec0c100190056006800f119a02ac388821913c21aa4383800d001e2334055870f141a1c2c03e91130d02060422884f91561003e00a800f001a04fc4c98219010a02aa09fc00f105a0034055871112aa52b44ba4015801a00540cd8189027e071404b419b801a098c04b813f002b00540cd894512c609b4501419b802a202c03f808303120b7c3528a02802b202c0068a5b04c600520c4c00f1042003449981c306c1021638889e0802b067403f8083128a599400a400f92c620b4a56897f03120214006800f119e202c37e807f0106066c0678a031cf224d435188fb1279066e4058263034e11540cd41a7801a20841b086e1114207ca0cdc9410396268a0c4c085033a003400783fd0e4a0ae2042c19d001e235c422882100fa0b0404284b1102a0ef40ce81890582098c1b38361025a0d3497592c32a6a0f2420182092626081a042c19d11ae2114042826308b10216410800f0312221c1b086e3010a269c00683a315ed021604080851346071c4f241898ede098c1b0834d08b61ed2007c82d00fa069c0c4800f133a06dc4b8819b037626da0cdc00d001e0e8c0c488d7108a26c44a88887104200340408085039e098c1b08ded0dc61d142c1400f834e062446b8845110e20843ee8081010a01fc04192b7039e098c0f3800f033606e41b382c1077a2414096958301524f3c989904f1c8907ce1d1862683cf02140408887256e26820e7c19d08b2066a0e2c26310160674006872500fe020c16d833501b104fe405819d00fe280c09f89372796246a09fca031016067403f8083027e39e49e58914827f02140408887027d06264438081010a0624405819d00fe020c0e289512cce246a0e2c0850102221c0e241a7801a12dc0d381cf03ce07cc0678a0283e702140408887256e202c13181cb1279079e0f38887001d079e0e780850102221c95b84b7105a52b44f28a6712fd073e25b882d101600344db80cf04c6072c49b8951295a299c4b841cb80fe020c6e941a790b6069c00686a3119e1bf447d89b0838f16342c140c18102021450d8219119a221c06089e8838b4adc4f4419d838a067400682190156432c50d41c593d2003404089fb257627620dfc26b29c506760ce8994836f52b44a841a7810a01fc35192f68337221c4168081010a003c0d394ad0335069e443882d12e252b4007419d802e25fc466882d295a024c006419ba56e25e2007c081010a003a032c2c1037601920c4c937027f4adc49e400f92a24adc4ac400d87ee2654007800d1289003e00789630177099c08c40b990564562007c963001e02be19a8118801f02ec50a808100fe020c16d880f0fc24af40dc80af0f9e26fa006ca15001a0214007877d027e02e4482890711fa240c80d888d106652b415a88fe8173003c50a813f0efa0fdc05c818913c6263495e87db224652b415a897883130fdc4ca800f027e28544fd858f0102021495e82150fb61f8484d8843138a160205cc081010a01fc4ac894b1746255410a8525036d003e00780b8827f4f0c50a40c1a5ea2762007c0bb07ee0204042807f001e27c44cd8215036e14944f0400f8102021400792bd0fb6426c97189e88177003448640b9942a4f0c4fd40af8f0627ea007c3f71329003650a83f72786003c382871d06aa02bc05d80c1001a110409f400d810a01fc00683991cb50036057800f03120eb405d8fe110be02e41628995001a0efc3828085038e06fc3ae81cf07323f447a283ff1f610626040808503120e64791418981821c1400783550e3a110405d80af027f1a54296957c8183003c1df8081033e56dc2e4839907ae3c9a05dc00f015e0b1c1aa871d0e0a01f405d813f006a256a05dc053001e37ec2e4807f07320f5c73040b9801e02e41cc8081010a01fc7918e5b033a083a05cc00f015e0b1c1aa871d0e0a01f422086952afa58ec0a3852c815f003c006839906aa0efc1db810d010a01fc0418fa31c8a173c0df8fa70176014c0418f63010a3e8c03f8e45017202bc49f83dd174502ee04180851f4601fc7228051017202bc4ff843713c502be6e68fa4801f003c0408083015e286c4ca897f074a1c544ec40b9899a4bf2057c00f13f6286c2d889d8801f003c84180af01725484aac94c90d260fe403e80e10102020c77c8f1b137603e407e837106de234205cc0af001e020404180b907323c6a05cd0830d26428410285ca815f003c38c800d0e0a02bc34995592142))))) (q (q (q (ReplayFast.packedGroup 6 0x254c621865104ba00643bb88e10b9233846918aeb183109763838cbf0df63302122ccc911c233aa11cc2bb2d02468a11ac5ff2c7e382a00ac5af002901b6096806c80cb03441de80648433027405186d906aa0fbc9759179033e20320d9d0ff041206ca0fec1430b6506ce1e688e6817b0d0c7b4407780ee02f405588cd104218443838721012e098c049913906ce0d841a686f916ca264c5b641a3a11640eca2c4077815623344108077012a02f473b82ab0126068c053899304d636dc5b2866c831330d415a41358116023493040e786b622ba05ec0950e4a02f44c9800b021a0b144c983bf2b6e1c843838611075e0974065d52b169d02f605e8451017a02540658bed01ce02ac46b8845119a20840498bc7227237dc84040e7967a0aac62840cb8e4a063c05e80ab119a20b441080771fc2032c131813501ce3f145ea807d04e9039e04a8077017a032c13180ab11ae21144668563068204b407394671ba22fda09ac0ab119a1bf44888bd511661b6c1d18eee819702ac46688210183084c05588cd10420e8c0608360817b04d405588cd104201dc05e82630426158c4378fe10432024a05ec13500ee3f840678189017a06cc39f80ca836702ac466886f1ffe1a8c2b19469191902f60c4873f019e02ac46688210dfa22cc7ff8339227230ac06786fd11660ce41a0812d04d602f20c4c0cf17aa2f041d1867317ad04d603b8c4d1b6202ac46688210e4a063c5e3913904c6033c607892118a1032e05588cd1fc2573a04fd661023101de03b809f078a4e144c985c70302105204fc0770efe02ac4668887013e550c1df95b70b56064406580050afe56a42918c3a8197024c03b809f077e0e8c3bf81350366293c0c493830b16314204fc0ab012a027c04980cb096e06cc11a81fd17ed08d6055858b17da07f6585811883672cf42c58b4c819704d404fc0e70156233403b86fd01962d8c45990690e0e171c390861118de105411a809f148e097c7ee40cb81ce02d40d980cb17a102d605588cd10420e8c0678263016906ce05588cd10de032c5e68bc70abe51a2065c0e70156233441080770e424204096845f18de1c1c3bf84150c221aec06580cd046a146404f89f90c063afc0e840e7812a0f6203bc09503fa1dfc03b80e7155a0f1ca9581b283472cf45a38ea7146d039e05588cd03fa039c3a280930e86231c3528b411679039e0fe80ab119a1bf479f88b30e7a062203bc09300d207f43bf87210472171c1f88777048a0d543908279139a01dc0d1852d0d22039cadb424583fa01a4390823906aa1c1c3088b6d0df108e639282eb047102d614680b4847307f411c88cd015508e603482630dfa20841b0828d0dba22ca0fec0ab119a264c11c8725031e01a413181fc84734ec40d9c4150196167c39085be8317168410640fb81f608e438f87810d821ddc206840907c24fe4456861507d206cc1f541378e7a57a207dceb7026e0e5412290a907ce0b5c04a87810842361407d872103160db46bf42d7812a0f0407dc27701f5091609b8eb70d0d04de75b819d0e65025604a8c6f048a418409b425f9ff64cb4b1c4245826e02549848611048a033c358878114a2098c05588cd10421c9412f8a20848b114404a4137812a11441bd8721012a1c1c06781370e5614cc1224137812a33640678461026d08fe6ed8764845708fc115859f0a22402c26592ee848b435412241d783ae4f7c0ed42d1990a519c62642cf8ef2140c3bb40959082025453586ab07ce28841ca807505c1025605594a10d92233466c80170ebe047439e8069059e025413b42cf80d2098c41086fd1e0a0ae445983392272403a15cc06904c6208437e88b306720a0689c8bd684bf0a0412f42b59512024c0758c50812b0f041f385c7012a0384017801d066e4ea41779390851b41a489c8b2885030d3419d425f8e420fe48c8877881870efc3fb405783c60c2402b87eb018509765b680ce8437438c146421986c21b8c29a420f8156081e46681fd904207ce89c86c482d3024c05588cd1042025c13191390d0211443918367025a05a422a86b1050207cc7f0857318de299c63e8be50462592a0f9c0ab119a208404b826301261a040b48455227211445338957178e2f7c4e18bcc82d31a0422a86a90e461c1c0b441e7815623341d186fd1166318439e8c94815702ac1d1872d03ce07cc3888725219631cc22a915683e7079c1d1872d0ab602ac38787110da21c948658c790126455c4ed8c6d05561b045a38ec31d5e0b9457a41e7874644fcb0e80aa839f04e461941cb84e6117c06740b584361b4436e9120801b003405a41c7801a155a0e2c00d1dcd01ce00680728387003499341bf801a1efa061c00d018506e6006889c836f003488f4085810a35f20d3d4030ea217c20cec21f0d0d066e2538258824f049c917413f96662fda08ecc95000b04740028c92823b04fc08e415d9c1a311209fc9eb02b904760cd819d17322f440db90390efe047409f8c8d034e2e6209fc0cf04c644e441488d70155047681c8c1f084e1a9c0678b4d04c6115408e83a3027d06de5e88b99191206dc21380cf04c644e441488d7106a318a0dbcc1f1912164c7688263019e32340d3d339014d06760cd845117322f445fb8189069e0e8c2278c45033a2a04b128a38833b383409990ee8337264c0cd81898746) (ReplayFast.packedGroup 6 0x1d2438487511a52078c0a084e51b3e478421984c919ee3aa40918b848283335c0038d7301de196a09dcd592d41043e00382a1053e331a085c63d1959041e383825e81e318d485440858ed609da017c9b307250076383949f04ee001c3aa87090ea215441af846f1972213c9558e3b20e20d2c9f681c11979006e383870908661324231400980b2001c38387550e121d4413b80232526118c269834a800f001c00e808b005e021c9c79380800f006c00383951a3602143aa874908460e0468681e100121c1c0ce86350ca219546c38d7702a6125c6be40d58e0a0362042c085000e0024383819c810b001c00d80090ea61ba437386eb0eaa1d24083842301aa123c25084a30cde2dc4a49838f1afa35dc6c1815f0a96021206ac1070c6a001c06a80c9019a038c13c800119920a2469940d58216006c08380f101aa1d5400387490846002437486e70ea2043c100926708f214f4337410f8eaa1d2421186e90dce063424584772926346c6648d7b1aee34347a98d828217006c3aa80070e92041c21180090e0e1ba4373870502161274a6591fb0319041e1ca8006820730d462940f1800e006c3aa8749063a476a06ac7530e9215cc0ac8512800f006c3a9874922a6001c18d80d50ae6144a06ac009000e0c6c936870500361c1ca468687069247bc32880e301e2082c06a40f18e0a1c1c005831b23de2acca46801901e2125c6c5836f1af903c6165810304c61c141968707079203c408388a50331040e25b8102820f05fc081c49719e64e2466940f186361d4c3aa813b0b65035668b8d33198234ec6708d4306ea0dbc02e901d1a1234d489381e10385001e00480f1000e1b9c3a985bf01aa1c243828707291a1a1c1a4863501c6041c08191571a79040e00c8102820f125c00440d58e0a1c1c375825d034e1a1a003c00901e249b400d87070e0a0d0c165948d0d0e0d248f7863501c631ec76480d504ba001c65f8cc319aa334466281e500c213841868652800f1c1ca4f810f000e35546b0810719e9043e6a88d5f19e2041e124830d04364072003c007092e349a003c4e10e123f845d18c4d000e337c9c484c302a9001e02e81e5000e071c4708ce3061a3392003c709035204cc71d8cfb19fa001c13f87a081ab03c41a1834918f647bca4691530036192c06a410399a60a246a940d581c61b9c37587050e1259741c596750726055c0b0912b01aa068414883cb14d103c618f86e70dd2002438387050d0e1204337401b8036454418e831b0dce1bac8d4401b88320024062801b199103160b2848f094605c46868d771afa1544042401b845e103c20c87530e0e1bac3aa87490e121d4400d8d33172209dca4f82e31c7633ac16581cd03f223840d78d12803708f420784190dce1bac00c8b1f1af9006638387050e120064b6a8aeb04d630d463a40098012006c0628103020e042c07e8c7b094a156c07881b10e0e1c1413b8293021e330468b817b02de05020d8c7050e0e1b9c3aa875105960b5c0d890a904aa500475e938e83631d4c3aa87490ea2335c6948cf71b0a23840bd81b11709051633590a881e31c247f080fd0216040c06680c90e0e1c1419f82790d7e0a4c13a8cc119c232d469b8d3b18b242a480e84df0c6a1e84424846d08e2149c9bf40c5818a0b94062801b00121d4c38386e90dce1c1485493110c6a19acab380f109ee1b2c27e850316e205146ce8d931b463d5c42987ab03ae34fc105c0592d85075e38387050e1237f466a84991b52314c13596d481e30314113801b80360e8c17280c58dd21d44b40834880371c2403b80090206041c08580fd18f63b24252855b0e123f841d180ab1b2a335c67b8da52976233480e8c4d10de1e84a0b88490035002638386e90e121d44b4082eb22a62accb8c80e101fa002403b814b018a59cc382870700160b2c25b83a305c10316384810701fa1c14383800b059631ec8a980c502fe11fc1d191571bdd03163aa864b0ea6075a004c6e90ea25a0417591531566038463d971911b603f408380e30e0e1ba43a882d7018a3ad4131949f04ba1a64a0196c11d9200246948cd719ee36946b18d571b5a017480e830d00e61e82004c7050e0e4c44004810722a61d4419687530eaa1d24602820b17ba03c41e48401107e20845398a8506cd082e3828abf19650316383870500121b9c3aa87510c960bfc15782bf041642a49888bdd209a092c6998cc9054e031216bc7530e0e1c143a882df09b22292125c6e70e9256b41b783750eee0b5c6658d1d1a1e092c40e42d78e0a0652105c7050e0e00243a8875505fe0b2c3738d2919ae0b5c67b8d851b4a301402e901d1d6a413434988e10416449c1b78daf03863632175c2eb0ea21c1c373870505ca42a427c82278eaa1d241ca810f067e29741c2822708450bae1d182e5872a3612170ccd7271233da16fc7090e0a1c1c00482cb05ae4c4462c87050e0e00243848fe1018a32a48ab826b0c5105560aa88e085af335c6d28d9f192e33da15ac3a31b5509b61368a8a852334946a98d8b1a7a03b4ae042798e0e3a5c52e8276821f1c1c3828277021d09d638387050679097e38290a884bb1c1c56e4029a12600a2122c0dd0c910506684824b19f104ee0a0813b06363b1c0d487530e0e1b9c3aa87490e0a1c243a882cb24da47bcb618f5b05222c5c122817b0c0e)) (q (ReplayFast.packedGroup 6 0x355c31a87070e1212048f096731a9a353c05491a50292214c02b8cfa80b701143a880070eaa1c1c007804104ee1dac01082fd0046527c01f863500121c246b68cc71a8a2bcc0878d7316fa4784b398d6b015246940a4885319fe015e3d59408808b0114128805925250116007870501b20106020804519820a746954045854601aa020c007198e34bc14c8d44807f003c00387070e0a1a1c8548cd71ae6355c14e80d8801f001c38387550e0a1d44007868721524de466b8d73007e01046a082f905462a92020c0070e0e1d543a8824f010900fe38382cb04ee001c6b98d41059a358a007c7070e0a011401f8277001e330400dc18f05ea0462007c00f008a00fc00d80090e0a1c1c00582770c6a1c2402b86b50ca236946ca82751a82137c03b81a50546010408884b725423a048da40578e0a1c1c00582770dd21b9c332849702320a8c69e87530e0a1c245b89156808b006c007865519ae0464151820b1a8100fe00780070dd21d543a8803f19ae1944105830123c21a5a01fc01b007e0464151820b1a6d00fe00d800f0c6a002400387550ea200fc3288da504160c046a091e10082016c0228d9e807f006c31a8009000e1d543a8820b0602478401f8d3b1b3201046f5805a807f00fc6a18da10082016c022d1c5234900fe1858119054634e4699879706de0dd469a81ed1a11006e00786350012001c6b98d6d198e19543288d691aea00fc6738d6506de0dd46b38d0b062e07b43cb801a807f001c6b9820b1a5e1d4c38387550e921c143848751011e0c04005829300ee069408884b71632125c9c482d9015e31841908fe104560c0a007c20b000e003c66387051a5e0a9c06c401ba3c235aa007c00f02320a941058cc0801f0aa406a4009892201bc004847d0106041c007801b007e366a00dc0071ade34f43aa875123c2132400d830119e601a409d403f8922003c66980071ade002469e804108fa36440378e510c6a022a007c06f08fa020c08389b5000e048c0078045007e04ac0768d191372057c6b8403f8eaa00240a0806f0ce211f42489427035203fc022800f0246020c08389b5007e010402d80f10f4e1fac02b80bf00fe364c47c8d1f04622baa03fc4f500fe192428e4057835203fc0e48d1f09ce23e46c484731b2500fe07781a901fe017423e8107136a34dc27280f1007e33e40e48d172096015c3d38d350fd611cc47c8d3e828301140078123001201bc23e81590256050469b8ce1007a03c20a0c751000e1d5418087070e1247ac382804100b61e8c3d780f119da0b548f981a9295e01a41a28d0281e31c1c38280f11ca104ae004806f000e1c1c3828d691a5e0a9c02080f12549011638287090a2a455a007c1230012001c00784b70992134c69c8d6b008a33ba007c123001201bc23e8083020e12444da8671000e1c1c384800f01fe509c8f080530352363c69c8d6b08c6010402d842b0f421e9c42487eb263a368427b851d01c2175411281dd296a3482007c7070e1247ac091800900de11f40418107000e1d543828751060204aca578069028234bc6738cff1822003c1368344828300240348751000e1d5418087070e0a05041498ce0828301bc154800900d21c14517413b8e0a0b545ae412b82b2001c0d4801b1a7235ac67782a524ee45a48f9401b8ea61c1c3aa87090866006c754813a82470024037847d0106041c3a987070eaa1c240918ccf08664784264801b1d5204ac09dc7ef1312076a083c6710dd21b9c1948665020d048e091806f000e331c0048cc1054a124423e8155136a19c43a98749027603fca1391ab0a3a03840d482cb0baa089465f8601043a0814665413b824611f466680091982001c663806f0e0e1c1465b812b035247cc3d8911b01e23d5a095ccc1000e331c65b82d50ea21d5418087070e1247ac38294af00d20d1465c412388fa333421684e5001233040038cc7096e134c2428cb68117041c037408380de19c438386e90dce1c140a2406f89221ba43a8814102de04ac09180090106124c037405b8546016a037c0071ae6350415180ef008201bc3d087a30f8a43d43d794d11aae05941938d41000e35cc3aa875104ae022c08480ff1a520c0467b931b23e606b468a408b811611cc93384111b5a34445d38d14810711f40a980091a8218d409180070ea61b9c3aa80190a2a2dfcb38808302764874918898082a718d40a941558dd21d440a0c4f109ee1a5a091c0090246124c6a04123824604ae2498cd6824711f40a08635000e1c1c3aa87490e0a01040918d691b2a362415180ef061201bc3d087a921ea206ca688d4d0ca2365c111812b1aba364c0458321137210940aa8d1e824701040a0847d0c6a001c37486e7092635cc6c6866b2ace0a8c077830902460ca4037816102121e846d6884909963d5c6cf416183e205820b7c4931b5505060a0800902a636b46c681f119ae350402080071ae60a8c18480ef02c211f46ca41658446358a0b0c4eb0cb5057e00380ef02b235a43c8854b06be33fa095c1f109de196a022c2a3025601120acc00701de039467341418dd21d440a0808d8116023434e4155a3ea0b2c00541538e0e1c14343414188fa124c004800719ae35cc6a08d8d1b2a03bc1518041024626e42f9839100de12dc26987a319ee1ebc022412399ae01040038d7305460c243a987070eaa) (q (ReplayFast.packedGroup 6 0x250c5e8949f0db2142c16083ed22a23a0c2de8dc880d708643254057acda0462025c01927863234017804b169a047464483fd1916589c1578bd1079a049c631404b85960ff400c8c8d009604fc1a1811904ce0e643178f68809732344f58005192a0b2c1fe802f027e04641338abf17a21aa43088eb9293605442199175018621ec1e486b516d64c0a016c267066a1c0c59b9044805344fc46b88451196409c466882d2d1e425c87f93b322b200b40f5831101e613bc47b401980ae32340178019192602ac466882108a2589c0678263173244e45e84019969a00a400586110d5204fc64980ab119a202c02580cf04c64354198801905b9012e64980ab005201b40058c6f119a2084017806b192a2d3c053804b173101b60148bf680d7324c0178029001631bc09f80ab11ae21148ac840107922f441df835514160ec202bc0570052029c1358b9880af2e6402b80290c3e002c64980ab119a20843369139025a00a401783c51d261ab430f8c93014e32445e893390c2a0864285842704724544a374057992602ac46688a10746182c313402980ae324c04a8c95005e2e6400b802917a1015e02b801717a1015e02b8b9880b718443548331268e074c17d405799260e8c6468c93012a3254b198263012d012630886a9246a10cc1984045800e1c8c45e963b0252076201fc06d104500be01f8c93278600ba01fcb9901560114540803f1199011602280ab07462334227806904c62c0c51f8b750d4617ba022cb991502323422d8045005e01a4139827113d604f2022c45b00d2098c05588cd119e20841b086dd0dfa2d340a78c1e807f2d04622402f807e00bc6444041a27220a446b80aa805f2f440178bf71502085408e846718c500fe0208b4d007e324c00287751732325439d88a314b23232020cc89007e324c38e8005192a0d5402083c927fe53ec1cc838c808300bc5fb8a81042a100c41e90270ece318a01fc005192a00bc5408c890156235444d859517ee08549788c62805f00fc6448b99008200bc6498095192a1cec05588cf07462e6c022806904c658cc00b8bbd1492053c5934045973201040178c93015623344108095192a015c00b8049015623344108b390089015e003859f0d5e2d3406c87f3009759845e8404595fa2f3a020c03f005e324c05588cd1042005c6448b9915022f4431596af188900fe2ea802f192602541eb802f19260e8c04a8c9529ba2d9c18b8b57007e0b2c2ea80ab11aa226c466882d0e1a2e645e88a8113ce318c3ba834f218a58cc1e9856127ae22642f081ab01ea44541d3403f8baa00bc64980ab119a208404a8017008200fc0348f0504c60a340f34041805e324c04a8c9500820114024cb4b164e424c54f40458baa00bc64980ab11aa226c466882d012a32541d18b3907ea2f3c53f8c5f03ce0d3c86296330ac2537c0d582d3074d010658e82ab172d00fe5cc845b005e324c0ae8a80805f2e641cb93c3191200bc6318bd1042e04cc540402f93de311200cc2c91699003e01982c706b654c40734009919a235c410884506ce06ac8ad4007800e156c00780090ea61c1c3a487050e12126c2419567215236145539156800f002424d80190e0a36ac38390a9001e001c6b78dab00121ba43738667009234f41528118803b21ac0df401989320022007c0090936003c00c8009003a1d443aa8177030605ac3a98749170a36ac68896511b59003e3388009001e1c1c02486e90dce1c1485484830cd50066004801d0ea21d54007870704ee012c9498007069605ac07c8e9700921b9c375802e801f007400481830012120c01f8019001e002424d8daa801f003c00e8009000e1c14338804100b635bc69e8045054a0dbc0be839500ae2b4a02dc03f00820066096801d00121d4c3a48aa7003205acb3d40418906002201fc01d007e0102022cd531b561ba437387051b2219ac08540418012060c022403f8ab6007400487530e9205dc67c8aa70031003e00e800902fa1ba43a8808d007e010409680ab119a208400e8395001201ec0b581830d6a16ac1d194dd0a061c2403b86e70dd61d543a489b30726012419480e11c9a07fc8a68069023e0e6c02b800f160e2e1a02bc0071b1635bc1ff8d2480830e8c020801d00b6341401f85ab0e1201dc35a80090ea61d543a48751170a53742508607187d0106020801c808b05dc682403f807e0074004805b008a128424f848900ae0e8c6d68dab1b2a152c1af40578ea61c1c3aa87490e0a1c243a88d05170a040c33c96d4808b00740048183007e0114691805680b705dc00440578e12408a022c00909360ad2020c183001100fe00e80090ea61d240c18600803b002400e803f008212346c280071aca002438386e90dce1c1485481190cd60a940248d32808300fc6c280071aca002438287091afa5b5400c829f070634ca01fc49b0011007600e80090ea61d2401f8d8509460314303403f801212640038d65003a26d400487530e921c1430385fd020207bc1948001053e036200ec4950011003e2af835e80131c1406c8045007e18d40078009000e1c1c3aa8751008209dc17e805b00ae33446618cc9021e335c38380230e12526424b91e12ce633346698ccf096e10b47ab801d223632ec43281671db232fa02bc751000e1d5438382770ed6008417e8023293e2bcc154829d1aa2) (ReplayFast.packedGroup 6 0x48c639800900da02ac466812300ce264c5eb888719362a246f8800480cf002403686ad00ee019c1de877f012a024c05588cd0282208420a823b00d244740ae406d80da002435681230156005c4668613016a09a42278b77057102d6091806d012600243568145016a2a3453789c314f102d605588cd10de208400b83a3024602d45e2913904c601a408e8188816b048c29b96af179501b60498123074602d405f806d151a315478180ea817f02ac466886f0126048c0af80bf149614dc5e540bf8156057c46688210126048c84096af1482032452940b5815623344108123012602d4062810f017e2ee2087c0ab0246024c064879b17ad032605588cd10420e8c0498009059604640918909149644e41328028818b024c0918bd9017f44e4131844f00d102d60918cab00db002436c83c9077a0b0405588d7108a048c35688df0d6a3b0c3b5832d08023002004c0930012017605588cd10420464091872500162d5400b966117ad002608c806d04ce002402e845b015623344109139178229342cd80b480bb002408c806d04ce083a004c06d0232099c05588cd10420d9c1b0835106a61b5c37188d7108a232c81388d30ffe221c40583a3002e0e7430886a9017e031425b845b000a3cfc0048a9314aa1dec19a95d522b60ab41e783d1247e017416d87d70b71002608c8267119a20841b0835106a61b8c1b388d7108a221c00981330262315c5f68c5b2baa456c00483cf07a208442c185850f720c12062c06d0232099c05588cd10420d9c05f83610dba233c1d186fd08aa05340e78c610272405c0998a64817f115403b406d80260464036809716b628dc22d8263220a043ca7a406d80d2098c009811916b628dc88288cd10420d9c22a810e808b2d6c19a8c02806f167c062401382d218543928723006e1bdc0228013012a0984360877f017e1bc400586ad024a0b0a009c169026a01b40918169008a00dc1aa95ab026a184c1ac8357069a02ac466882d104218540ae814906720d841b18263025a06940348013078a0544b2282af0576028c1d389f9032209140644149800a02ac4659027119a20b441088cf0746048c37e88b311f6161c4cf814f185a2f9c1e28148819356ac06486ad0c2a27747158f5482bf048c62a8bed170205945374045808a04d601b8615026a1bdc221845301fd04962278076808b05a4036803706aa02ac466882102d2048c02281a504c60a040494045806e0d540b481230156233402281250c260ae41e286ad069a20b441086150e4a1bf45eb8789116610f419c80052272098c0a882af07422fac291816a824b00dc1aa8045015623340b481230d5a0d641ab834d00ee500c88982af02ce2f5c39f82b9105a0e9c0c888a7140101160b481231d6500de0b48037008a01b6392885d001501162278077006e1854391806f0156232c813816902461c9422180450d6a32ac0369424808b185499995db0a5a04940948045034501b60b4844f00ee048c6558c730b6e0012022d553001500de01b844f00da00dc0b48077023a048c2cf86150e4601bc2218453000a14b4094804525d632ac5448c7318021fe45eb4045ab5618541e280a9008900de0af816f02d2048c01b8e2682bf0e8c0b481230e8a00dc03b815f180d05be30a8723018600dc0b740c380de45e421f828a806f56ac30a872300de14ac0a98037018601a20b7c1690d5a1854391806f0a3e02ac466816f0d860abc1d1812300ee184c8a1833917ae58cc84b8263034a30020b3c2e7078a01a2036c6ad0c2a1c8c037851f015605a4036816700ee3f840b5416f80ee05a4091886f0a6a31520b5c8cb204e23344438123000a45242be84a725221ad4a128caa82cf1854391806f01562334091852902a6001420f8eb30e7a0ae2036c169089e1854391806f0a3e02ac46a889b119a221c0918077186a059c1e285a7010a00148a482d120be01b20b3c1231ced04f605588cd1042033c131828d074602d409e405d80ba071a0b2c79b1789058689f88cd105a2084b19807d167d057e091844682bb048c5eb41598b5a00120aac45b00ed054e29486f30d5a0d9413e41518d5a0be40ba82fe829f53b40d241499d5606cc5b9408b811603fa07ac12d01e905162c3808d1fc1032606481808247048c04941419d2e244a077c3c30b4e03ba09fc58b000904f637e88b318c25a3209dced104c600fa027c19f058210bc145869b009e185474140b981725a3a095c3bd2b063702093d1650009048e05588cd0746058c08c411f81520daa08ec6b30b3e0232087cb2102662cf2085cc7915e22b5c14d8ae480fb44e4840826300f9001e003818a820f001c4ad4103800e0dfa080c007041903fe00388bc81f3001c37240f5800e40b2079c007123903c6003844081df001c90340ed800e5902073c00719b50386003897c81b3001c3f340d5800e2252062c0070fe5030e0038b92817f001c9b940af800e3d9a047c0072b89023600390748117001c9914085800e4662041c00720ed01fe003825280f7001c3ae406f800e1be2036c58911764c842f1404b8d5a3a3436c82c103ea26cc7cf4019800e308a002c0050032087c5fb402f8ae22aa2002cb9900320e649e1871d0096001464a873b0c3e0ff40178c892a9615dc341867102321cd40bc874b0e9a1d3c60f844f1fc2274c5a680a9117e)))) (q (q (ReplayFast.packedGroup 6 0x9c02e80b7021e063c2d28721010a00143a6809d07920b3c0208a09009e098c17494e3032207440968e5e809f1c843a682cf14121d5c01380052936397c096804f22560292027c7210e9a0b3c504804f1892029624b80a4813b169439080050eb62074917882f106220b48478871111620fc89c84010806098c196820905060274020949b025a1d3412c9469094e156c9748ecf1892029624d81868113028c04486a3001218440428757004e16942d38005031e048c03580410156017464583cd069e0abc917876910621ad4445819b0d2d028e2d080050b4a01048ab956c8113169c04a40858b42001403685ad0169009e047807b004e114409240278112010438080050b161cf41aa83bf004e0ecc1e480252aa602ac06b9044804f005c05580270322001404480410b1601ec035818f010a0f24afe80b48113063c04480bb00f5022603d808901460492044c005014602242c680948147116c0474089800a1cf4044812d15da063a044c08f004a009c06885a5077e11342308c41033e1844044409b8b4a04dc0c887ee811f009400b800a811300e41638e6f1b91021e25a8f00810b00142c5873d010a228c004408586aa0efc1d880050b161cf4042802d805a0462042c02701a21a9c16380a5012901ee0128028804f00941df80ed021a0b14ad0801700f60b1cadb819f0e420d54083960b010a54141cf8026810b1b1c57d809b02c901ee03d9505077e1c841f88355011e56dc0cf80850a5901ee1df80252b6e00140c885ab010e032c07a807a810f048c03d404f810e3bca012c993077e022400c85a1004a028c0cf86d900260eac356804f01aa0fb40b0850b22a20d249478657101a26947ac88090e46022ca4880f10a7e14b208fc06b016a585c04a40d58d5a009420b864a814702240518cdd011205bc0448231011216842e1812d2c4e0014087818f012a01042c687d8814710d437b8089003200941df907f057a168406a80a3068e08c481740d58b4207640a3905e81130014035873b2c4e002437f83bf0112035416092eb076a1bd41e492cb00da043c35a81b481ab022406a81710f11022603696270012022408f806b0e76162437f95a6823f064403592e3094e1ab400b804e8113022404a80d50f120f6c08f4171845e38ca0b7c2311c6505ae3af805d028a02ac2f3818e82d3426c813861500da02d40b384a70d2e444c35a909500d5056e768805c82671cf4002411d82b6047485481390012000c07a813282b7002408781190272000c179818e8267182c01493a7031d03f600186a1006e016e03b805d120202d2024c05b02660122001c1690006101c09e4003825a5a743f883c3046e16843c380030816056a03dc2870081000e214807b01fa0bc40014169825a2fbc2e0416780da406c05a40c18182019c2d68068812716242c6809282cb16940fe4161810e08620afc6ab0751057639e8924801b1644006415598de06ea0a8c7030291053e002858f00ed01fe03f94ec81cf1acc073414d904220b403e4009801232a20a4c009061d0516004819482830024610413d80122ada09cc009195904d6004960e82630024a6d4125801239ea091c0091505043e00488a481eb002435f40eb80122f8206bc00903d1033e00490d68193002488c40c580124ee2060c0092b2902fe0049062816f002450b40b5801231fa055c0091809025e0048b7a812b00246184093801230a203bc009152101b60048ca080d7002465940698012320a033c009194901960048c5c80bb00245ee405b80122ed2024c009152901060048c58805300245ae4013875a5462004c09300b60024014801308a2033c13881cb18de07da014c04101ae00a4024801308a2033c1319633178d01060098451019e098c032804900822f7a014c0ab119a2084009800900b611440678263078a1ab4032872500521684503809319160ba407a836680531c940c7801301562334410804908a2033c13180c0802700a402d80650092002400981230e4a42a46558bd702c2063a014c00500ce017401480490026048c39290a917ae30041e694ee80bb00242d0805c8053016c1658049002604640918c9913e62f545fd8ba30cee425cb1982470051019e09180651955017609180490012016c1e2806500261c948548cab17ae063c600958b079a43fc4b988cc80b7017402d845f0092004c04b806500b6001417d84af094e098c30880ab1196409c4668887104200248ba887b1f0e1ad406d85d32c46084c80d92271901016e0248065012e098c02d83a3027a01940248fe3012658cc609405b80b6017602e809280b701940248a5b08b6435402d40658e4a025403b806500ce002c354861114b6055486a91750661019e03280950e4a002c230807680cb01dc0048095078a3a4c51840498092264c0248077012a1c9422a800a809301942288065012e0024b138c6f00920b1c95789d480cb00241df801306aa5684034806700c901a6392801707a9019e160806b25d6560c0cf8f5900b202da032c01707b10026033845500121ab4009806700ee019405a806904c6024c05f8a8f00d902fe03b80130e2e0024356806700ca02d40348263012607cc05f88291dca235c2af8e890e5102fe00486ad0026019c03b8065016a01a4131809316a201dcac588cd27362f1a05ac45100cd01b6103958a80cf) (q (ReplayFast.packedGroup 6 0x2d40c7852100063962012c78701dd003608c8025002a010404a85970e02003c003806b0e761d1c414802d003201b400680b4805b063c020801500ee5abc1ef805c804b063c02080950b2e1c04007800700d61cec3a38829002a00a4b30801700b900560c78015026201040a7800f0fb100560078041015600540358007027e063c013805d02760092013c6ab004d00960c78041027e003c768818f017600a200ac18f01561d7c39d80410e02003c00a805d028a009404a859711c6540c43980910069009602e85e700ae00a200ac73b00f6009c1df83550d5602542cb802c801f00540918005031e0054007802500ba043c02080a5140e08bc72f812d007e44e4131949b072a126c868403f8082209c439915728d1009600a8a67021d003e00a8025001e017400a802500d6010400a803f00da063c00a8025028a043c0528c8b055e026c40e403f8baa02ac1f980c9004a1e2403b804f01f100c6029805c802b1144350801501ea01d400a845101ea00c400a80ab0d42114400486a50e42063c02080f5009201b405a8217025a04f4989814d041208b441f803f12d21012024c0e70efe00140648117017d005622886a1016a03d4035805300ba00542cf808d000a05ac0a28050802b114407a80b500821d14036915700920054002405387be003a028c65900ed01260368041031e04c410b4035808202d48ab9416800f001400385d5031e00d40a080250e7e0d3c852812d0e06237484d80b51be201dc0518083019205742ad915702a652e2003c0b5012a00142c6818f0e0600d439f802520ce001c014818f013e00d2003c06d0efe001c03680050a4a02542c68035031e1c0c05b802500ee064ca81812d027a15acb54859d0dde26042d58136806b00c402e809506f6035401a83430052063c08c80770e06099c4618085016234c201ac37b01ad00c64c9805c804b001409186a1013a0104024882710e601441e280ed004a04b4029402580a2048c024809d0082063c35083c501da00c407d810f004a01741a7908f0166064440f909b0c2200d40e891770d3a129c0b340318092209c439809d0082063c350805102460f14076810f004a01741a7908f01660644308808900aa04b401a81d503b208b41109177006101560208053a2ae39fa028c049104e21cc04e80410a461d1409e853a8093027402087210246043c0c780490efe001c03b80cb025e0172024c12300a20f140244051813a01043908123021e063c03b85a9037a033c065909100b901260c780d500ba0d3c04e80410a46043c3a2836106c6098c0968035032202cc43891570a6900d60878123006a210402740358c221a8408081d512de088401f80319d9e1a6200fc76b049e3a3a007c02506aa4bac007864b0062046c02a801e8063003c16083bd0c961b641aa92eb2a6e029c012803106e6409403f4031801e142c16083bd2b0652340189151030900c6007864b06aa4bac012812100b2007a007c053004a003c1aa92eb05820ef4ac186ad01a2007c0948121011605cc7ac401f86aa4bac16083bd2b0654dc35680d1101a3d64812808a801f0b041de95830d5a0344012800f003e00d401880ad019a021a018c6ad01a2003c01a835525d604a400f80ff000a1b640c883c905820ef4ac19537014e00940a780a107de012c257869b09ee140402885a30b3e0314060857f1112222c43888f300620194034806700924c2a028c6ad01a203fc07c87890c0a17e40be8687159d003e1608025077a014400784b11f8d01461aa82c10db20dcc35680c3101a014409540a782aa299a048c005096e04b411885a101aa02440208efd15ce33742b581d502a652c48d58234812303542c684b70462168409987010a46024404d80a9014e1d3c0788191021a55cc303410d846204b48d581d081e3148c2c6857f0b5618042ad956c814f00a4001812d046216840ea81910afe16ac053874b0ae61802053c05d015604cc07688b300d620fc7b280a68153000c06a805d015604b411885a102660f1435685c301da0644035874710665a3c0c7409b825a0354001805d046216843508123078a170c0768191028a047a048c0d500ba000c055812d04621684446809110661a84091810f078a170c076819100d65a1c64540918e0204cc81e408581220d0c06b80848107048c04a870300520504041800b02320d0c06b86a904ce3b4402e802700ee4f24048808599d2230a041c141024600a408c8267002e056a01fc745078a03b403680b5007e00142d285a70b5a01048ab8095116e42ba01fc0b7059601ec02e818f078a03b403682af016a0214041803f0082455c2908217025a170c0ec8209044202a457d810f25d2129c00285ad0f1902160c892c11062222c093403f878a03b403680b5007e056404d403f816e0afc078803f021e184405b8461089a021201fc0ab031e0b2c03d805d007e114422e827a81e3372c0a9409b80da0f140c78703016e03c428f80050a5614a42c4809b057e00e2078c06d009e0b2c03d805d031e0d3c39f80f1020f113c04a40f18b264294096958081ab023c35480268197184406195470edd0226027810f0246063c04482c100ba027400280a580ee04bc020409d88aa043a042c72101090226800810e810b27e4037404f8b4e028c044810f0156400405185a70112048c15d82af0eae) (ReplayFast.packedGroup 6 0x1dac6328fe1010e02142a78c4680430174010800f06523fe2010c05326f20a540108033009e00c401a874b005e3722004c00700ba0034029800300aa01ac08c8029009a01940008075003a00240438551011901d600783271fad01963218c9f008232bc5d785dd0e761c0c8cf8075185d01360298119001a01741e480650aa202340048041195e01341e68bdb009e5292046c053000e00a403986b500ba18e4321800126f201340418ec9005a01da041cff7006e09dc0418a271ef10136029937900ba00740078fe51dba055c14789ed009a0bda032c3c90d6a021c738806480e701747a48f45001e13ec00cc2b700321742014c1190d6a014c02e800d0bbe2e8c6518c6d0052327c38180150a920ffc114863f0c863b0c50e8001069a0d3cb3892c317a901ae7d88fb709f63b249b3802d01020adc2e880071e823eec7d68203062e19f476a4055800600342a580551f6201a400384f11e8e3d042ec8c6c80ab014c001800d0a9631e40438055000e01a62eb8c6c80ab014c02e83910d9e007400081150c8612840238118803b4de49b5804f1d1e00c2001c003000e124c0344003801a017400185d70b923f7a001c1191f5e03dc02e8ca3184e31b401489f7066601547a1800309c216ec00e850c800701746bc8fdf1d9200b47ec807500d6000c25c84bb19360df464f405582323ebc0148333045227dc07b805d04120c540398fdf1d92012c02a407389c201cc8be408b8a96021a006c00d00a700fc02940778d361a7c3a586ed0061003602e800d0b923fc200cc20300ed003602e801918f20034657401981163fcc00c811900ba00bc033849b2ced00be02e937907c60ca4027825b00761d2c01840198b56017404680c700323f54b38825b009e00c43a583868033022c7f9803700321d2c017401980ba0064017c04f006100663a79379003200bc9bb801e811b022c2408ff2811719c40224081801e4c02022c04f0069002600480448007020400140898012265a043c009158d004e0048012810b00240cb408380122cd203fc009156501f6004915280f72aa400140778712000a03aca59000501b60048ae080d7287c0014069aa96000a033c0091d0501960048e9480bb414c001405b8012545a02bc0090ed9015600490bc80a7415c00140518aee000a027c71d00050126004824080830024601403f8d06000a01cc009068500de3428002806b1cdc00140318e6a000a014c00917f9009e1cc8002804b106c640402380122fca003c003004a1a140118f750aee414c08c8007004e09ac6554027800615dc8298bb3000f000c00481190aee414c012868300463dd4003826b0052009c7f78e830d5a3ecc14b8031000100a60018009004a1a140118f75068626f45148fb2804f000c012802302321ad42bb90531d8600d400180250d0659c414a8027001e5932003c0030012046401286850d06008c7ba803912922ea46008b551d8600a47d980e9052e001c00083cd2ce23f4a014c0030012009434280231eea25245aa86ad18022ea4341802903220cb45cf80b90002001c01b812a8073000c00481190aee414c01286850d06008c7ba8e831f660a5c59a80010d5a00c61f1825b070d00960188fec8047000c50f800308d2000c9e18025000600242bb8fe900623fb434280230072152c7ed848f08f6037c559936b1f66563c08c403980064f0c64095d118d900c615980028053000c2bb80810006002434280291eea00c41a189bd1f66289c54c403780123dd414b823306323eca018c029023200c401ac001093608ca018c003005215dc50f86ad005e1d3c38e8734805f00240b6402980061a1474b8023293e09dc02c83470072090c128824f1f4a126c08c800300120b2c2bb90531e4a377cac78fb322a60bb48b08e5d1fa6039401e82b1100a01c2013c02f0005006e00481970179006600482770222065c1a18f6c802f009c63840158e261c5463c400d8b62327a004c21f0005001e08c826b17ad000e00a8019000e003400b8003001216943c481008033003400b808f001216940a1823119ba15ac04c8ee303f652c40c384950c09005e00480190036005c03b80050cb202d200dc019000e000c0a24019800e00c200bc00700d5002e1ae80f28013002c001c003000f006c0034003800a002400180b5002e063c00c802900d616dc02d402987be005e0148037006a1cf40048003029e005c01f812302a2025a01fc009002e053c39e8003031e1c0c0a480b5001201ac2db80fc806f00346438008806b1634353873d0012005c0018151031d00b600784ca8013005c004800d089e063c3568082801303ac00d80150011009e22b89aa80130014049810f29d600240b488dc804b17247f5401b889e0032004c009002b11540064009801a42a400a80070b46038400d818f027200243058007001a168c07080f50c4a22a4414913906f6017200ac06b0e760474854818f00120034036811902f2041a007c0db2175003605b8015005a0eec0068e1b00d50036006802d004e00940368fe100821c04007873b11c621cc05a813d261500b60c7805d008200b403b873f001e3aea016c05d0e7e00947f0800d00821c040078747105220cc016807d031d00b6012802d001201747f0800f031e04d4768402d88a20032012c00d002a0104012805d0d5600da012c025029e))) (q (ReplayFast.packedGroup 5 0xd4017838b07920e3c000803704ee1b54069867100621d3c3a6807b0072006c39d86f30d22186c00283b70322048400b800b1fc201e422995fd1bae042a009c07b00ba1724282400980f60082001c0df009e00c43a5807b000200e4001890f02be129c004400380ba022402780310e9600d4000802f09fa443413780d88003006c39d801d009e01ec0008031006a00343388053006e005400f80dd09b601fc00986b509ee14042818007004a0024001842d00521d8c6c08fb711de23c418388a100461524015805707160d3445c8641049a017c236402ba2f203a430e94ec804703dc183842d002a01840118c7908d6190442588512236215c87081b7095612b455583d10c4e12ec5f88c688053152c0344025809e004c00f84fd09ee0374066803500f6113c14284530936012411f401380f6006c02e8013000a16dc0124013809e00d4240807b00ba004c2e48ff8802700a402e801f01120334009850f00963f22009c01f00fe033403d80090096004a014c04f0062007c03f874b00f6007413786970043129c2578008803f013c01a80210926007a010c04f093600d200fc01f0042013c01a803700a600c43a7874b003a017490e8917221a040a010c01f009e00d401b801d1d860464a768dd6803f013c02980310e96017400f814b08f5007e02e804f0062014c0338007006a00dc3a5801d0002046400f80430226527c02c94851b91007e0278035006e014c653832d00a6013c01a867100f600345d78041193e058c447401d803a007c03e807f2051007e010804f00621d3c3a58035006e007a010c04f004200d200ec04f006200d43a5874f003a008601f9378803b0bfc17e803f26ed006e022805300ba32bc02e807b006e19c400e8119176632ac6518c8104d6157462d844f00360de4010802a803b01ec006401b80ba0464003806d0722014c3678029003600740008045090e12840238caf0086190ca024029806e011200dc05d04ee044400d40218bba0032009c6b5094e014c7db802100260002010c1190c760a747fb849b1bc5004e9bc80768013000c0318053001a017402a806b00124d9c1c887bb1fca00cc5ca89df15460c2c0718105021239846f18073007a01c43d0912f037207140f081df1fae3b74009805b07023e9c1ce90b50001002602e800d00a6000c02a806b000e03dc26f800900420004183802900663b240408fe7005a13ec03985d10cfa080c77040339ff23f94345868f0d2600ea014c05d001a014c03580210002018c06d800f1ff236047f2868b0d1e1a4c5a18fa71fae09244018f2700ba013c05794a5221a0e2c018803503420d5c3a780372d9a) (q (ReplayFast.packedGroup 2 0x160008277007200440438f688007013c01a84810002013c01a80370ce201ec01c80070006001400480831f6d002603d805d001e0062002c00104ee003401c85d7098e3dcc0458f688007034c000804f006a00dc13b80310e9a00e400183550012004c01786d5000a02bc0378017086a14b2002c355009e) (ReplayFast.packedGroup 1 0x13805100f601740038003000200340228037090e128413b8119000a00247b985510a9636ec5b08f78801325241974007800200e2001c0530005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37540 : (runProg 6 (evenMask 217) (s37540,get4 s37540 0) p37540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h84 h90 h91 h98 h100 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,Z7787,(R u1 Z3 1)⟩,⟨(R u71 Z748 71),(R (R Z4682 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5640 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2503,(R Z6891 u28 28),Z2503,Z2503⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3727,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,(R (R (R Z5033 u56 56) u109 109) u120 120),Z917,Z917⟩,⟨(R u100 (R u98 Z1847 98) 100),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨(R u100 Z2695 100),Z7048,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4086 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1128,(R (R Z5171 u84 84) u109 109),Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R Z6130 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7293,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z591 76),Z4414,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u91 Z1384 91),(R Z5376 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2319,(R Z6557 u28 28),Z2319,Z2319⟩,⟨(R u126 Z3294 126),Z7561,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),(R Z4910 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1654,(R Z5730 u109 109),Z1654,Z1654⟩,⟨Z2567,Z6920,Z2567,Z2567⟩⟩,⟨⟨Z289,Z3776,Z289,Z289⟩,⟨Z980,(R Z5066 u84 84),Z980,Z980⟩,⟨(R u100 Z1863 100),(R (R Z5850 u56 56) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2772,Z7104,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4158 u84 84) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z6326,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7347,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z646,(R Z4523 u109 109),Z646,Z646⟩,⟨(R Z1469 u30 30),(R Z5398 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2390 126),Z6670,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,Z7641,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,(R Z4945 u90 90),Z808,Z808⟩,⟨(R u65 Z1704 65),(R Z5761 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,(R Z6961 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z316 7),Z3833,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1058 117),(R Z5109 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1939,Z5974,Z1939,Z1939⟩,⟨(R u117 Z2862 117),Z7186,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u76 Z477 76),Z4231,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1229 u84 84),Z5276,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u98 Z2171 98),Z6394,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u62 Z3181 62),(R Z7434 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z683,Z4582,Z683,Z683⟩,⟨(R u126 Z1541 126),(R (R Z5539 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2426,Z6767,Z2426,Z2426⟩,⟨Z3413,Z7716,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,Z5005,Z859,Z859⟩,⟨(R u98 Z1758 98),(R (R Z5791 u107 107) u109 109),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2658,(R Z6998 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z333 71),Z3875,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1102 u30 30),(R Z5146 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1986 7),Z6046,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z7256 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5329 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2248,Z6482,Z2248,Z2248⟩,⟨Z3231,Z7499,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z710 7),(R Z4619 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1583,Z5586,Z1583,Z1583⟩,⟨(R Z2475 u64 64),(R Z6844 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3456,(R Z7752 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3524,Z7827,(R u1 Z7 1)⟩,⟨Z758,Z4690,Z758,Z758⟩,⟨Z1635,(R Z5709 u109 109),Z1635,Z1635⟩,⟨Z2507,Z6896,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3737,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z941 u27 27),(R (R Z5044 u56 56) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u100 Z1851 100),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u117 Z2746 117),Z7055,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4097,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u36 36),Z6178,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7300,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4434 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u91 Z1388 91),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u62 Z2351 62),Z6574,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3315 u120 120),Z7586,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z791 76),(R Z4914 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1658,Z5736,Z1658,Z1658⟩,⟨(R Z2585 u34 34),Z6926,(R Z2585 u34 34),(R Z2585 u34 34)⟩⟩,⟨⟨Z293,Z3783,Z293,Z293⟩,⟨Z989,(R Z5072 u84 84),Z989,Z989⟩,⟨Z1893,(R (R Z5860 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7153,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R (R Z5232 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6342,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7364,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z652,Z4546,Z652,Z652⟩,⟨Z1476,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1476,Z1476⟩,⟨(R Z2396 u109 109),Z6690,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3357,Z7671,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R Z4971 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1743 98),Z5768,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2642,Z6975,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z320 71),Z3854,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1070,(R Z5116 u84 84),Z1070,Z1070⟩,⟨(R u98 Z1951 98),(R Z5990 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u117 Z2866 117),(R Z7205 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4262 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5284 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2191,(R Z6410 u28 28),Z2191,Z2191⟩,⟨(R u126 Z3200 126),(R Z7450 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z689,(R Z4594 u107 107),Z689,Z689⟩,⟨Z1553,Z5550,Z1553,Z1553⟩,⟨(R (R Z2448 u107 107) u109 109),Z6802,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3425,Z7726,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3694,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z877,(R Z5012 u107 107),Z877,Z877⟩,⟨Z1782,(R Z5796 u107 107),Z1782,Z1782⟩,⟨Z2662,Z7006,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z337 7),Z3879,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6059,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z7273,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4310 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1368 91),(R Z5341 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u100 Z2279 100),Z6506,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3235 u64 64),(R Z7512 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1588,(R (R Z5605 u56 56) u120 120),Z1588,Z1588⟩,⟨Z2482,Z6853,Z2482,Z2482⟩,⟨Z3471,(R Z7759 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3534,Z7832,(R u1 Z14 1)⟩,⟨Z772,Z4706,Z772,Z772⟩,⟨Z1641,Z5715,Z1641,Z1641⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6900,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z267,Z3756,Z267,Z267⟩,⟨(R u91 Z958 91),(R (R Z5054 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u100 (R u98 Z1855 98) 100),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u100 (R u98 Z1855 98) 100),(R u100 (R u98 Z1855 98) 100)⟩,⟨(R u117 Z2758 117),Z7066,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4118,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R Z5186 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2058,Z6226,Z2058,Z2058⟩,⟨(R u57 Z3021 57),Z7318,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,Z4447,Z599,Z599⟩,⟨(R u91 Z1392 91),(R (R Z5388 u90 90) u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u62 Z2360 62),Z6638,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3322,(R Z7592 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z797 76),Z4926,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5750 u56 56) u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u98 Z2605 98),Z6931,(R u98 Z2605 98),(R u98 Z2605 98)⟩⟩,⟨⟨Z298,Z3799,Z298,Z298⟩,⟨Z1044,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1044,Z1044⟩,⟨(R u117 Z1903 117),Z5868,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z2816 126),Z7163,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z457,(R Z4186 u84 84),Z457,Z457⟩,⟨Z1184,Z5258,Z1184,Z1184⟩,⟨Z2140,Z6359,Z2140,Z2140⟩,⟨Z3118,Z7385,Z3118,Z3118⟩⟩,⟨⟨Z663,(R Z4559 u109 109),Z663,Z663⟩,⟨(R Z1495 u125 125),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2407,Z6713,Z2407,Z2407⟩,⟨Z3375,(R Z7691 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z843 65),(R Z4983 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 (R u98 Z1750 98) 100),(R (R Z5776 u56 56) u120 120),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨Z2646,Z6980,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z325 71),Z3861,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1082,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨(R u98 Z1957 98),Z6010,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2938 57),Z7233,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4275 u90 90),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u57 Z1244 57),Z5292,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,Z6430,Z2198,Z2198⟩,⟨(R u126 Z3204 126),Z7472,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z699,(R Z4599 u107 107),Z699,Z699⟩,⟨Z1563,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1563,Z1563⟩,⟨(R Z2452 u107 107),Z6814,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3441,(R Z7735 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3710,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z897,(R (R Z5018 u56 56) u120 120),Z897,Z897⟩,⟨(R Z1790 u36 36),(R Z5801 u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2666,Z7022,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z341 7),Z3883,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,(R (R Z5159 u84 84) u107 107),Z1118,Z1118⟩,⟨(R u71 Z2007 71),Z6082,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z7278,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4383,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u91 Z1373 91),(R Z5363 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u100 Z2285 100),Z6522,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3255,Z7520,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z725 7),(R Z4647 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1592 91),Z5616,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2488,Z6882,Z2488,Z2488⟩,⟨Z3498,(R Z7763 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,Z7849,(R u1 Z18 1)⟩,⟨(R Z779 u12 12),(R (R Z4726 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1649,(R Z5723 u107 107),Z1649,Z1649⟩,⟨(R u121 Z2548 121),Z6912,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z271,Z3760,Z271,Z271⟩,⟨Z973,(R Z5060 u84 84),Z973,Z973⟩,⟨(R u100 (R u98 Z1859 98) 100),Z5838,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7075,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4139 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R Z5197 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,Z6306,Z2071,Z2071⟩,⟨(R u121 Z3045 121),Z7332,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z625,Z4466,Z625,Z625⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u62 Z2367 62),Z6654,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3328,(R Z7596 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3611,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z801 76),Z4935,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1698 65),(R Z5756 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z6939,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z308 7),Z3823,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1051,(R (R Z5087 u84 84) u90 90),Z1051,Z1051⟩,⟨Z1926,Z5958,Z1926,Z1926⟩,⟨(R (R Z2848 u53 53) u56 56),Z7173,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4219 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1205 u56 56),Z5267,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2160 u34 34),Z6378,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z3123,Z7393,Z3123,Z3123⟩⟩,⟨⟨(R Z677 u30 30),Z4570,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1499 u125 125),Z5515,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2415,Z6733,Z2415,Z2415⟩,⟨Z3385,(R Z7695 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3670,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u65 Z851 65),Z4990,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 (R u98 Z1754 98) 100),(R (R Z5786 u56 56) u120 120),(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,⟨Z2652,Z6990,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z329 71),Z3866,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1095,(R (R Z5140 u84 84) u109 109),Z1095,Z1095⟩,⟨Z1974,Z6029,Z1974,Z1974⟩,⟨(R u57 Z2942 57),Z7246,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z4283 u90 90) u109 109),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5302,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2212,Z6446,Z2212,Z2212⟩,⟨(R u126 Z3208 126),Z7484,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z703,(R (R (R Z4611 u56 56) u107 107) u120 120),Z703,Z703⟩,⟨(R Z1579 u27 27),Z5576,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2461,Z6835,Z2461,Z2461⟩,⟨Z3449,(R Z7748 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3718,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z913 u84 84),(R Z5023 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1797 100),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2681,Z7031,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z361 71),Z3967,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1124,(R (R Z5164 u84 84) u107 107),Z1124,Z1124⟩,⟨(R u71 Z2016 71),Z6114,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7287,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4391 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u91 Z1377 91),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2308,(R Z6543 u28 28),Z2308,Z2308⟩,⟨(R Z3260 u125 125),(R Z7528 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4662 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1598 91),(R Z5631 u109 109),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2499,Z6887,Z2499,Z2499⟩,⟨Z3505,(R Z7767 u28 28),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,Z7792,(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R (R Z4683 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5644 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z6892,Z2504,Z2504⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3729,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z924,Z5036,Z924,Z924⟩,⟨(R u100 (R u98 Z1848 98) 100),(R Z5816 u107 107),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R u100 Z2700 100),Z7050,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4087 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,(R Z5172 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6142,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7294,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z592 76),Z4418,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u91 Z1385 91),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2320,(R Z6558 u28 28),Z2320,Z2320⟩,⟨(R u126 Z3302 126),(R Z7568 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,(R Z4911 u84 84),Z787,Z787⟩,⟨Z1655,(R Z5731 u109 109),Z1655,Z1655⟩,⟨(R Z2581 u34 34),(R Z6922 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩⟩,⟨⟨Z290,Z3778,Z290,Z290⟩,⟨Z982,(R Z5067 u84 84),Z982,Z982⟩,⟨(R u100 Z1864 100),(R (R Z5851 u56 56) u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u62 Z2789 62),Z7126,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4163 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R Z5206 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z6330,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7356 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z647 u109 109),Z4531,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1470 u30 30),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2391 126),Z6678,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,(R Z7646 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,(R (R (R Z4949 u56 56) u90 90) u120 120),Z811,Z811⟩,⟨(R u100 (R u98 Z1739 98) 100),(R Z5762 u109 109),(R u100 (R u98 Z1739 98) 100),(R u100 (R u98 Z1739 98) 100)⟩,⟨Z2632,Z6965,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z3835,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1060,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1060,Z1060⟩,⟨Z1940,Z5978,Z1940,Z1940⟩,⟨(R u117 Z2863 117),Z7193,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4242 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5278 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u98 Z2177 98),Z6398,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u62 Z3182 62),(R Z7446 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z685,Z4586,Z685,Z685⟩,⟨(R u126 Z1542 126),(R Z5543 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2427,Z6793,Z2427,Z2427⟩,⟨Z3415,Z7718,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,Z5006,Z864,Z864⟩,⟨(R u98 Z1763 98),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2659,Z7002,Z2659,Z2659⟩⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨Z1103,(R Z5147 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z6050,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z7260,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5332 u90 90) u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2254,Z6486,Z2254,Z2254⟩,⟨(R Z3232 u64 64),(R Z7502 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4623 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u91 Z1584 91),Z5598,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2477 u64 64),(R Z6845 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3458,(R Z7753 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3528,Z7828,(R u1 Z9 1)⟩,⟨Z761,(R (R Z4698 u56 56) u120 120),Z761,Z761⟩,⟨Z1637,Z5710,Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z6897,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3739,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z942 u27 27),Z5045,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u100 Z1852 100),(R Z5821 u109 109),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u117 Z2748 117),Z7059,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4110 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),(R Z5181 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6190,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3018,Z7301,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z596 76),(R Z4435 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u91 Z1389 91),(R (R Z5383 u90 90) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u62 Z2354 62),Z6586,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3317,(R Z7588 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z794,(R Z4915 u84 84),Z794,Z794⟩,⟨Z1659,(R (R Z5740 u56 56) u120 120),Z1659,Z1659⟩,⟨(R Z2586 u34 34),Z6927,(R Z2586 u34 34),(R Z2586 u34 34)⟩⟩,⟨⟨Z294,Z3789,Z294,Z294⟩,⟨(R Z992 u28 28),(R (R Z5075 u84 84) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1894 u53 53),(R (R Z5861 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7155,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z436,(R (R (R Z4179 u56 56) u84 84) u120 120),Z436,Z436⟩,⟨(R u71 Z1175 71),Z5233,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6350,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7377,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z653,Z4548,Z653,Z653⟩,⟨Z1485,(R Z5406 u90 90),Z1485,Z1485⟩,⟨Z2401,Z6694,Z2401,Z2401⟩,⟨Z3359,Z7683,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z825 1),Z4973,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1744 98),Z5769,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2643,Z6976,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z321 71),Z3858,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R (R Z5118 u84 84) u107 107),Z1076,Z1076⟩,⟨Z1952,Z5994,Z1952,Z1952⟩,⟨Z2868,Z7212,Z2868,Z2868⟩⟩,⟨⟨Z493,(R Z4263 u90 90),Z493,Z493⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5286 u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2194,(R Z6411 u28 28),Z2194,Z2194⟩,⟨(R u126 Z3201 126),(R Z7451 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z692,(R Z4595 u107 107),Z692,Z692⟩,⟨Z1555,(R Z5553 u107 107),Z1555,Z1555⟩,⟨(R (R Z2449 u107 107) u109 109),Z6804,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3427,Z7727,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z879,(R Z5013 u109 109),Z879,Z879⟩,⟨(R Z1787 u36 36),(R Z5797 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2663,Z7016,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z338 7),Z3880,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1113,(R Z5155 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1995 7),(R Z6062 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),Z7275,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4311 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u91 Z1369 91),(R Z5346 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u76 Z2281 76),Z6510,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3245,Z7515,Z3245,Z3245⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1589,Z5611,Z1589,Z1589⟩,⟨Z2484,Z6866,Z2484,Z2484⟩,⟨Z3472,(R Z7760 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,Z7835,(R u1 Z15 1)⟩,⟨Z773,(R (R Z4722 u56 56) u120 120),Z773,Z773⟩,⟨Z1642,Z5716,Z1642,Z1642⟩,⟨(R u121 Z2542 121),Z6905,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z3757,Z268,Z268⟩,⟨(R u91 Z961 91),(R (R Z5055 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u100 (R u98 Z1856 98) 100),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨(R u117 Z2761 117),Z7068,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4124 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2061 100),(R Z6254 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3029 57),Z7320,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z609,(R (R Z4458 u56 56) u120 120),Z609,Z609⟩,⟨(R u91 Z1393 91),(R (R Z5389 u90 90) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u62 Z2362 62),Z6642,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3323,(R Z7593 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z798,(R Z4928 u107 107),Z798,Z798⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5751 u56 56) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2608,Z6932,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z304 7),Z3818,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1046 u53 53),(R (R Z5081 u84 84) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1909 117),(R (R Z5872 u56 56) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 Z2818 126),Z7165,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z459,(R Z4191 u90 90),Z459,Z459⟩,⟨Z1187,(R Z5259 u107 107),Z1187,Z1187⟩,⟨Z2149,(R Z6362 u28 28),Z2149,Z2149⟩,⟨Z3119,Z7386,Z3119,Z3119⟩⟩,⟨⟨Z665,Z4562,Z665,Z665⟩,⟨(R Z1496 u125 125),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2408,Z6715,Z2408,Z2408⟩,⟨Z3380,(R Z7692 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3651,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u65 Z845 65),Z4985,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 (R u98 Z1751 98) 100),Z5777,(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨Z2647,Z6981,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z326 71),Z3862,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1083,(R Z5125 u84 84),Z1083,Z1083⟩,⟨(R u98 Z1963 98),Z6014,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z2939 57),Z7236,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4278 u90 90) u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u57 Z1245 57),(R (R Z5295 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2204,Z6434,Z2204,Z2204⟩,⟨(R u126 Z3205 126),Z7474,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z700,(R Z4600 u107 107),Z700,Z700⟩,⟨Z1569,(R Z5565 u109 109),Z1569,Z1569⟩,⟨(R (R Z2453 u107 107) u109 109),Z6815,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3443,(R Z7736 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3713,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z909,Z5019,Z909,Z909⟩,⟨Z1791,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1791,Z1791⟩,⟨Z2668,Z7024,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z342 7),Z3885,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1119,(R (R Z5160 u84 84) u107 107),Z1119,Z1119⟩,⟨(R u71 Z2010 71),Z6086,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z7281,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4386 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 Z1374 91),(R (R Z5364 u90 90) u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6526,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3257,(R Z7524 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z733 71),Z4649,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1594,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1594,Z1594⟩,⟨Z2489,Z6884,Z2489,Z2489⟩,⟨Z3500,(R Z7764 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z780 u12 12),(R (R Z4727 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1650,(R Z5725 u109 109),Z1650,Z1650⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6915,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z284,Z3762,Z284,Z284⟩,⟨Z974,(R Z5063 u84 84),Z974,Z974⟩,⟨(R u100 (R u98 Z1860 98) 100),(R (R Z5840 u56 56) u120 120),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7078,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4151 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2074 100),(R Z6310 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z3046 121),(R Z7333 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z626,Z4467,Z626,Z626⟩,⟨(R u76 Z1439 76),(R (R Z5395 u90 90) u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2368 62),Z6658,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3333,Z7602,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u76 Z802 76),(R Z4941 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1700 65),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6942,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z309 7),Z3824,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u117 Z1053 117),(R Z5102 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1927,Z5962,Z1927,Z1927⟩,⟨(R (R Z2849 u53 53) u56 56),Z7176,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4222 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1207 u56 56),Z5271,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2161 u34 34),Z6382,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4577 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u126 Z1530 126),Z5532,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2420,(R Z6754 u28 28),Z2420,Z2420⟩,⟨Z3386,(R Z7696 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z88,Z88⟩,⟨(R u65 Z853 65),Z5002,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1755 98),(R (R Z5787 u56 56) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2655,(R Z6995 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1097 u30 30),(R Z5141 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R u57 Z2943 57),(R Z7252 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4290 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 Z1279 121),(R (R Z5304 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6450,Z2242,Z2242⟩,⟨(R u126 Z3209 126),Z7490,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z704,(R (R (R Z4612 u56 56) u107 107) u120 120),Z704,Z704⟩,⟨(R u91 Z1580 91),(R (R Z5578 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2463,Z6837,Z2463,Z2463⟩,⟨Z3451,(R Z7749 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3719,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R Z5809 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2687 u36 36) u56 56),Z7032,(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4058 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1125,(R (R Z5165 u84 84) u109 109),Z1125,Z1125⟩,⟨(R u71 Z2018 71),Z6118,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2965,Z7288,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z588 76),Z4399,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 Z1378 91),(R Z5371 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2310,(R Z6550 u28 28),Z2310,Z2310⟩,⟨(R Z3263 u125 125),(R Z7529 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4663 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1603,Z5632,Z1603,Z1603⟩,⟨Z2500,Z6888,Z2500,Z2500⟩,⟨Z3506,(R Z7768 u28 28),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,Z7821,(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R (R Z4684 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5650 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2505,Z6894,Z2505,Z2505⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3733,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u27 27),(R (R Z5039 u56 56) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u100 Z1849 100),(R Z5817 u109 109),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u100 Z2706 100),Z7051,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4091 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,Z6154,Z2024,Z2024⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7295,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4419,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u91 Z1386 91),(R Z5380 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2321,(R Z6562 u28 28),Z2321,Z2321⟩,⟨(R u126 Z3303 126),(R Z7578 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3568,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z788,(R (R Z4912 u84 84) u107 107),Z788,Z788⟩,⟨Z1656,Z5732,Z1656,Z1656⟩,⟨Z2582,Z6923,Z2582,Z2582⟩⟩,⟨⟨Z291,Z3780,Z291,Z291⟩,⟨Z983,(R (R (R Z5070 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨(R u100 Z1869 100),Z5852,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u62 Z2790 62),(R Z7134 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4172 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R Z5207 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z6334,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z7357 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4542 u56 56) u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1471 u30 30),(R Z5401 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2393 126),Z6682,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,(R Z7647 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),(R Z4950 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 (R u98 Z1740 98) 100),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,⟨Z2634,(R Z6972 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z318 71),Z3837,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1064 117),(R Z5113 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1949 u34 34),Z5982,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u117 Z2864 117),Z7197,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4243 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5279 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u98 Z2180 98),Z6406,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u62 Z3191 62),(R Z7447 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z686,(R (R Z4590 u107 107) u109 109),Z686,Z686⟩,⟨(R u126 Z1546 126),Z5545,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2435,Z6795,Z2435,Z2435⟩,⟨Z3422,Z7723,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z866,(R (R Z5009 u56 56) u120 120),Z866,Z866⟩,⟨Z1765,(R (R Z5794 u107 107) u109 109),Z1765,Z1765⟩,⟨Z2660,Z7003,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z335 7),Z3877,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R (R Z5148 u84 84) u107 107),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6054,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2948 57),Z7262,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1312 u28 28),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6494 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3233 u64 64),Z7508,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4627 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1585 91),(R Z5600 u109 109),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2478 u64 64),(R Z6846 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3469,(R Z7756 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,Z7829,(R u1 Z12 1)⟩,⟨Z762,(R (R Z4699 u56 56) u120 120),Z762,Z762⟩,⟨Z1638,Z5711,Z1638,Z1638⟩,⟨(R u57 Z2522 57),Z6898,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3741,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z943 u27 27),Z5046,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u100 Z1853 100),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u117 Z2749 117),Z7061,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z386,(R (R Z4111 u56 56) u120 120),Z386,Z386⟩,⟨(R u7 Z1141 7),(R Z5182 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z6194 u28 28),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u57 Z3019 57),Z7303,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4439 u109 109),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u91 Z1390 91),(R (R Z5384 u90 90) u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u62 Z2356 62),Z6594,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3318,(R Z7590 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z795 76),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1672 1),Z5742,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u98 Z2596 98),Z6928,(R u98 Z2596 98),(R u98 Z2596 98)⟩⟩,⟨⟨Z295,Z3793,Z295,Z295⟩,⟨(R Z996 u28 28),(R (R Z5077 u84 84) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1897 u53 53),(R (R Z5866 u56 56) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7156,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z440,(R (R (R Z4180 u56 56) u84 84) u120 120),Z440,Z440⟩,⟨Z1182,Z5237,Z1182,Z1182⟩,⟨(R (R Z2131 u107 107) u109 109),Z6354,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7381,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z654,(R Z4554 u107 107),Z654,Z654⟩,⟨Z1487,(R Z5407 u90 90),Z1487,Z1487⟩,⟨Z2402,Z6702,Z2402,Z2402⟩,⟨Z3372,(R Z7688 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3645,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u1 Z827 1),(R (R Z4976 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1746 98),(R (R Z5771 u56 56) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2644,Z6978,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z322 71),Z3859,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,(R Z5120 u84 84),Z1077,Z1077⟩,⟨Z1954,Z6002,Z1954,Z1954⟩,⟨Z2869,(R Z7217 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4271 u90 90),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1235,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1235,Z1235⟩,⟨Z2196,Z6422,Z2196,Z2196⟩,⟨(R u126 Z3202 126),Z7469,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z693,(R Z4596 u107 107),Z693,Z693⟩,⟨Z1557,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1557,Z1557⟩,⟨(R (R Z2450 u107 107) u109 109),Z6807,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3428,Z7728,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨Z882,Z5014,Z882,Z882⟩,⟨(R Z1788 u36 36),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2664,Z7017,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,(R Z5156 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6074,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z7276,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4379,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u91 Z1370 91),(R Z5350 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6514,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3246,Z7518,Z3246,Z3246⟩⟩,⟨⟨(R u7 Z722 7),(R Z4642 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u91 Z1590 91),(R (R Z5614 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2485,Z6878,Z2485,Z2485⟩,⟨Z3475,(R Z7761 u28 28),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,Z7838,(R u1 Z16 1)⟩,⟨Z774,(R (R Z4723 u56 56) u120 120),Z774,Z774⟩,⟨Z1643,(R Z5718 u107 107),Z1643,Z1643⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6908,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z269,Z3758,Z269,Z269⟩,⟨(R Z966 u84 84),Z5056,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 (R u98 Z1857 98) 100),(R (R (R Z5836 u56 56) u109 109) u120 120),(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R u117 Z2764 117),Z7069,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4127 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2067 100),Z6286,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3030 57),(R Z7322 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z620,(R (R Z4459 u56 56) u120 120),Z620,Z620⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z5390 u90 90) u109 109),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u62 Z2364 62),Z6646,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3324,(R Z7594 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3609,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z799,(R Z4929 u109 109),Z799,Z799⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5754 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2613,Z6933,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z3821,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1047 u53 53),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1919 u109 109),Z5899,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2825,Z7167,Z2825,Z2825⟩⟩,⟨⟨Z460,Z4211,Z460,Z460⟩,⟨Z1193,(R Z5260 u109 109),Z1193,Z1193⟩,⟨(R Z2157 u34 34),Z6366,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3120,Z7388,Z3120,Z3120⟩⟩,⟨⟨(R Z675 u30 30),Z4564,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1497 u125 125),(R Z5417 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2411,Z6716,Z2411,Z2411⟩,⟨Z3382,(R Z7693 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),(R (R Z4988 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 (R u98 Z1752 98) 100),Z5778,(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,⟨Z2649,Z6986,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z327 71),Z3863,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,(R Z5138 u84 84),Z1088,Z1088⟩,⟨Z1966,Z6018,Z1966,Z1966⟩,⟨(R u57 Z2940 57),(R Z7238 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4279 u90 90) u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5300 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2207,Z6438,Z2207,Z2207⟩,⟨(R u126 Z3206 126),Z7479,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z701,(R Z4602 u107 107),Z701,Z701⟩,⟨(R Z1574 u27 27),(R (R Z5569 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2454,Z6816,Z2454,Z2454⟩,⟨Z3445,(R Z7737 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3715,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5021 u107 107) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1792 100),(R Z5805 u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2670,Z7026,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z343 7),Z3886,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1121,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1121,Z1121⟩,⟨(R u71 Z2012 71),Z6090,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z7283,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4387 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1375 91),(R (R Z5365 u90 90) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u76 Z2287 76),Z6530,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3258 u125 125),(R Z7526 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z736 71),Z4651,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1595,(R Z5624 u107 107),Z1595,Z1595⟩,⟨Z2490,Z6885,Z2490,Z2490⟩,⟨Z3501,(R Z7765 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z782,Z4730,Z782,Z782⟩,⟨Z1652,(R Z5726 u109 109),Z1652,Z1652⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6918,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z287,Z3763,Z287,Z287⟩,⟨Z976,(R (R Z5064 u84 84) u107 107),Z976,Z976⟩,⟨(R u100 Z1861 100),Z5841,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7084,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4154 u84 84) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R (R Z5200 u90 90) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),Z6314,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7337,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z628,Z4515,Z628,Z628⟩,⟨Z1447,(R (R Z5396 u90 90) u109 109),Z1447,Z1447⟩,⟨(R u126 Z2386 126),Z6662,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,Z7627,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z803 76),(R Z4942 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1701 65),(R Z5759 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z6955,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z314 7),Z3825,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1054,(R Z5105 u84 84),Z1054,Z1054⟩,⟨Z1928,Z5966,Z1928,Z1928⟩,⟨(R Z2850 u56 56),Z7179,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4223 u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1210,(R (R Z5274 u56 56) u120 120),Z1210,Z1210⟩,⟨(R Z2162 u34 34),Z6386,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7420,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z679,(R (R Z4578 u56 56) u120 120),Z679,Z679⟩,⟨(R u126 Z1535 126),(R Z5534 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2423,Z6761,Z2423,Z2423⟩,⟨Z3388,Z7700,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R Z5003 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1756 98),Z5788,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2656,(R Z6996 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z331 71),Z3873,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1098 u30 30),(R Z5142 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1981 7),Z6031,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),(R Z7254 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4291 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1280 121),(R (R Z5310 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z6466,Z2243,Z2243⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7491 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z705,(R Z4614 u107 107),Z705,Z705⟩,⟨Z1581,(R (R Z5584 u56 56) u120 120),Z1581,Z1581⟩,⟨Z2465,(R Z6841 u28 28),Z2465,Z2465⟩,⟨Z3452,(R Z7750 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z194,Z3722,Z194,Z194⟩,⟨(R Z915 u90 90),(R Z5027 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 (R u98 Z1845 98) 100),(R Z5810 u107 107),(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨(R (R Z2689 u36 36) u56 56),Z7037,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4059 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1126,(R (R Z5166 u84 84) u109 109),Z1126,Z1126⟩,⟨(R u71 Z2019 71),Z6122,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7289,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4410 u56 56) u120 120),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u91 Z1379 91),(R (R Z5373 u90 90) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2316,(R Z6554 u28 28),Z2316,Z2316⟩,⟨(R u126 Z3291 126),(R Z7530 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4666,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R (R Z5635 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2501,Z6889,Z2501,Z2501⟩,⟨Z3509,Z7777,Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,Z7825,(R u1 Z6 1)⟩,⟨Z754,Z4686,Z754,Z754⟩,⟨Z1634,(R (R Z5651 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2506,Z6895,Z2506,Z2506⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3735,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z940,Z5040,Z940,Z940⟩,⟨(R u100 Z1850 100),(R Z5818 u109 109),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7054,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4095,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z5176 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6162,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7298,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z594 76),Z4427,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u91 Z1387 91),(R Z5381 u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,(R Z6566 u28 28),Z2348,Z2348⟩,⟨(R u126 Z3306 126),Z7584,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z790 76),(R (R Z4913 u84 84) u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1657,(R (R Z5735 u56 56) u120 120),Z1657,Z1657⟩,⟨(R Z2584 u34 34),Z6925,(R Z2584 u34 34),(R Z2584 u34 34)⟩⟩,⟨⟨Z292,Z3782,Z292,Z292⟩,⟨Z986,(R Z5071 u84 84),Z986,Z986⟩,⟨Z1871,(R (R Z5854 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u62 Z2792 62),Z7143,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R Z5227 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),Z6338,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3092 u64 64),(R Z7359 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4543 u56 56) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1472 u30 30),(R Z5402 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2394 126),Z6689,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3355,(R Z7649 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),Z4968,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 (R u98 Z1741 98) 100),(R Z5767 u109 109),(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,⟨Z2640,Z6973,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z319 71),Z3840,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1067 117),(R Z5114 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u34 34),Z5986,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u117 Z2865 117),Z7199,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z484,(R Z4258 u90 90),Z484,Z484⟩,⟨(R Z1232 u120 120),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2185,(R Z6409 u28 28),Z2185,Z2185⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7449 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z687,(R (R Z4591 u107 107) u109 109),Z687,Z687⟩,⟨(R Z1547 u90 90),(R (R Z5548 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2437,(R Z6796 u28 28),Z2437,Z2437⟩,⟨Z3424,Z7725,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3692,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z875,Z5010,Z875,Z875⟩,⟨Z1779,(R (R Z5795 u107 107) u109 109),Z1779,Z1779⟩,⟨Z2661,Z7004,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z336 7),Z3878,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1107,(R Z5150 u84 84),Z1107,Z1107⟩,⟨(R u7 Z1992 7),Z6058,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z7263,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4306 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5339 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6498,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R Z3234 u64 64),Z7510,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4637 u56 56) u109 109) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1586 91),Z5602,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2479 u64 64),(R Z6847 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3470,(R Z7758 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3533,Z7830,(R u1 Z13 1)⟩,⟨Z768,Z4702,Z768,Z768⟩,⟨Z1640,(R (R Z5714 u56 56) u120 120),Z1640,Z1640⟩,⟨(R u121 Z2535 121),Z6899,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,Z3754,Z247,Z247⟩,⟨(R u91 Z954 91),(R (R Z5048 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u100 Z1854 100),(R Z5827 u109 109),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u117 Z2757 117),Z7064,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z387,Z4114,Z387,Z387⟩,⟨(R u7 Z1143 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2057 100),Z6198,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3020 57),Z7314,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4443,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u91 Z1391 91),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u62 Z2358 62),Z6630,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3319,(R Z7591 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z796 76),(R Z4919 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1674 1),(R (R Z5744 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u98 Z2602 98),Z6929,(R u98 Z2602 98),(R u98 Z2602 98)⟩⟩,⟨⟨Z296,Z3795,Z296,Z296⟩,⟨Z1023,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1023,Z1023⟩,⟨(R u117 Z1900 117),(R (R Z5867 u56 56) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z2815 126),Z7158,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z450,(R Z4182 u84 84),Z450,Z450⟩,⟨Z1183,Z5241,Z1183,Z1183⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,⟨Z3117,Z7384,Z3117,Z3117⟩⟩,⟨⟨Z657,(R Z4556 u107 107),Z657,Z657⟩,⟨Z1490,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1490,Z1490⟩,⟨Z2404,Z6710,Z2404,Z2404⟩,⟨Z3373,(R Z7690 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z840 65),Z4980,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 (R u98 Z1749 98) 100),Z5773,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z2645,Z6979,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z324 71),Z3860,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,(R Z5121 u84 84),Z1079,Z1079⟩,⟨(R u98 Z1955 98),Z6006,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2876 u120 120),Z7224,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4274 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5291 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2197,Z6426,Z2197,Z2197⟩,⟨(R u126 Z3203 126),Z7471,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z695,(R Z4598 u107 107),Z695,Z695⟩,⟨Z1562,(R Z5560 u109 109),Z1562,Z1562⟩,⟨(R Z2451 u109 109),(R Z6808 u28 28),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3430,(R Z7734 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3708,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z887,Z5015,Z887,Z887⟩,⟨(R Z1789 u36 36),(R Z5800 u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,Z7020,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z340 7),Z3882,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1115,(R (R Z5158 u84 84) u107 107),Z1115,Z1115⟩,⟨(R u7 Z1997 7),Z6078,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z7277,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4382,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1372 91),(R Z5351 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u76 Z2284 76),Z6518,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3254,Z7519,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z723 7),(R Z4646 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u91 Z1591 91),Z5615,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2487,Z6879,Z2487,Z2487⟩,⟨Z3495,(R Z7762 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3547,Z7844,(R u1 Z17 1)⟩,⟨Z778,(R (R Z4724 u56 56) u120 120),Z778,Z778⟩,⟨Z1646,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1646,Z1646⟩,⟨(R u121 Z2547 121),Z6911,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z3759,Z270,Z270⟩,⟨Z971,(R Z5059 u84 84),Z971,Z971⟩,⟨(R u100 (R u98 Z1858 98) 100),(R Z5837 u109 109),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7073,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4136 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),(R Z5195 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2069 100),Z6294,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3032 57),Z7326,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z621,Z4462,Z621,Z621⟩,⟨(R u91 Z1427 91),(R (R Z5391 u90 90) u109 109),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2365 62),Z6650,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3326,(R Z7595 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z800,(R (R Z4934 u56 56) u120 120),Z800,Z800⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5755 u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2616,Z6937,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z306 7),Z3822,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1049 u53 53),(R (R Z5086 u84 84) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R (R Z2846 u53 53) u56 56),Z7168,(R (R Z2846 u53 53) u56 56),(R (R Z2846 u53 53) u56 56)⟩⟩,⟨⟨(R Z461 u12 12),Z4215,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1203,(R (R Z5265 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2159,Z6374,Z2159,Z2159⟩,⟨Z3121,Z7392,Z3121,Z3121⟩⟩,⟨⟨(R Z676 u30 30),Z4567,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1498 u125 125),Z5510,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2413,Z6732,Z2413,Z2413⟩,⟨Z3384,(R Z7694 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3663,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u65 Z849 65),Z4989,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 (R u98 Z1753 98) 100),(R (R Z5780 u56 56) u120 120),(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨Z2651,Z6988,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z328 71),Z3864,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1092,(R (R Z5139 u84 84) u107 107),Z1092,Z1092⟩,⟨(R u98 Z1969 98),Z6022,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u57 Z2941 57),Z7243,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z4282 u90 90) u109 109),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5301,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2210,Z6442,Z2210,Z2210⟩,⟨(R u126 Z3207 126),Z7483,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z702,(R (R (R Z4610 u56 56) u107 107) u120 120),Z702,Z702⟩,⟨(R Z1578 u27 27),(R (R Z5574 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2459,(R Z6829 u28 28),Z2459,Z2459⟩,⟨Z3446,(R Z7738 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3716,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5022 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1794 100),(R Z5806 u107 107),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2675,Z7027,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z344 7),(R Z3903 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1123,(R (R Z5163 u84 84) u107 107),Z1123,Z1123⟩,⟨(R u71 Z2013 71),Z6094,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z7285,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4390 u109 109),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u91 Z1376 91),(R Z5366 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6542 u28 28),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R Z3259 u125 125),(R Z7527 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4661 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u91 Z1597 91),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2495,Z6886,Z2495,Z2495⟩,⟨Z3503,(R Z7766 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z783 u12 12),(R Z4907 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1653,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1653,Z1653⟩,⟨Z2560,Z6919,Z2560,Z2560⟩⟩,⟨⟨Z288,Z3775,Z288,Z288⟩,⟨Z977,(R (R Z5065 u84 84) u109 109),Z977,Z977⟩,⟨(R u100 Z1862 100),(R (R Z5844 u56 56) u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7097 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4155 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R Z5201 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z6322,Z2083,Z2083⟩,⟨(R u121 Z3055 121),Z7341,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z631,(R Z4518 u107 107),Z631,Z631⟩,⟨Z1461,(R Z5397 u90 90),Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6666,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3341,Z7639,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z804,(R (R Z4944 u90 90) u109 109),Z804,Z804⟩,⟨(R u65 Z1703 65),(R Z5760 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,Z6957,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z315 7),Z3830,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1056 117),(R Z5108 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1934,Z5970,Z1934,Z1934⟩,⟨(R Z2851 u53 53),Z7183,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z473,Z4227,Z473,Z473⟩,⟨Z1222,Z5275,Z1222,Z1222⟩,⟨Z2166,Z6390,Z2166,Z2166⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7424 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z680,(R (R Z4579 u56 56) u120 120),Z680,Z680⟩,⟨(R u126 Z1536 126),Z5535,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2425,Z6764,Z2425,Z2425⟩,⟨Z3390,Z7713,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R Z5004 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1757 98),(R (R Z5790 u107 107) u109 109),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2657,(R Z6997 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z332 71),Z3874,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1984 7),Z6042,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R Z7255 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4294 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1296,(R (R Z5311 u56 56) u120 120),Z1296,Z1296⟩,⟨Z2245,Z6474,Z2245,Z2245⟩,⟨Z3211,Z7497,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z707 7),(R Z4618 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1582,(R (R Z5585 u56 56) u120 120),Z1582,Z1582⟩,⟨Z2472,(R Z6843 u28 28),Z2472,Z2472⟩,⟨Z3454,(R Z7751 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3725,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5030 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 (R u98 Z1846 98) 100),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨(R (R Z2691 u36 36) u56 56),Z7038,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4067,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1127,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z1127,Z1127⟩,⟨(R u71 Z2021 71),Z6126,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7290,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4411 u56 56) u120 120),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u91 Z1381 91),(R Z5375 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2318,(R Z6555 u28 28),Z2318,Z2318⟩,⟨(R u126 Z3293 126),Z7549,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4671,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,Z5637,Z1614,Z1614⟩,⟨Z2502,Z6890,Z2502,Z2502⟩,⟨Z3512,Z7780,Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37540 ok37540)
