import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33739 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 88521223348365) (lf 1080983767806246940) (lf 88521223348365) (lf 88521223348365)) (node (lf 860289795624386718) (lf 1117009263874195540) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457250336) (lf 999876090070286348) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 614411) (lf 125356808953956) (lf 614411) (lf 614411)) (node (lf 12013854883) (lf 112162266251316) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 15705342052) (lf 57730333745221) (lf 57730333745221)) (node (lf 129207784521898) (lf 891813891356016662) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879456905) (lf 15301959780) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 1080973874214862920) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 5903624711100845686792) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 891800694129475616) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 9150503878454858579992) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 9150666030031676768320) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 999873890375729160) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522871) (lf 972888582535184458) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 1026904286984699928) (lf 1335431) (lf 1335431)) (node (lf 6375858207) (lf 9150666010240467468316) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 9150621005030519259220) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 8191075026037589147668) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479093893) (lf 1035937874518523976) (lf 112710479093893) (lf 112710479093893)) (node (lf 1026919682631024772) (lf 123157382692916) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 972891882211819656) (lf 108860778528776) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8855513644349823500462) (lf 8781541974282720559126) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013756563) (lf 7822122132363240767512) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 136351925076054) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 675614715459846152) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211535) (lf 7674737338654227218470) (lf 3211535) (lf 3211535))) (node (node (lf 84122774184073) (lf 1117012564556840984) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 1117002666804428872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 999873891047030792) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293511) (lf 8191327250706466537534) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 10469212171) (lf 9463472261) (lf 9463472261)) (node (lf 53330676293661) (lf 900814489246040108) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681115943860034904068) (lf 15435874390) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 909808493555908628) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81605370723245044590002182) (lf 14228185172) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879637129) (lf 7379562420672666271798) (lf 11879637129) (lf 11879637129)) (node (lf 8634058124478159274122) (lf 114359276273686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16174948529) (lf 7674737332057157451802) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108525670547) (lf 8855247886883911794712) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686383) (lf 1917114) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906966672) (lf 8191075019440519381000) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3195163) (lf 101166881472560) (lf 3195163) (lf 3195163))) (node (node (lf 7969822190145161576596) (lf 1117021360649863192) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614280857) (lf 15705112648) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117012018828214424) (lf 7305604284502109274124) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3539285) (lf 130849266532420) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9739988966106397196292) (lf 864791193073483830) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 123705863938193) (lf 15704883244) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035941177416278150) (lf 1117024663613931632) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755045) (lf 7305604289999667413014) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187857) (lf 1785867) (lf 1187857) (lf 1187857)) (node (lf 6862972516324592599178) (lf 12214517814) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 1507432) (lf 5436465223) (lf 5436465223)) (node (lf 25233924184) (lf 855785095008075808) (lf 25233924184) (lf 25233924184))) (node (node (lf 7822230220957683957892) (lf 7822284261949826400280) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 1116998268757917760) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 855785093397463048) (lf 119311307530389) (lf 119311307530389)) (node (lf 3391789) (lf 909831590682116158) (lf 3391789) (lf 3391789))) (node (node (lf 6862900449933387776138) (lf 8486367050803601473564) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893667069982) (lf 123158993305676) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1576312102153994270) (lf 909828289194442764) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3244399) (lf 999917871512141912) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286731) (lf 83571943604235) (lf 286731) (lf 286731)) (node (lf 86321998758028) (lf 1053965468576776220) (lf 86321998758028) (lf 86321998758028)) (node (lf 175926223028256) (lf 8412724220483030745172) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321433) (lf 828744804740546580) (lf 15101321433) (lf 15101321433))) (node (node (lf 1663115) (lf 1523847) (lf 1663115) (lf 1663115)) (node (lf 1417379) (lf 8855392017465150701620) (lf 1417379) (lf 1417379)) (node (lf 48933703852041) (lf 1080992568865325158) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503521126143398363182) (lf 999900282413105174) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14027202705) (lf 15436144742) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 112162668986444) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 666607516205088776) (lf 1712209) (lf 1712209)) (node (lf 3514795) (lf 999887085186564128) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 8412670144302153367576) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505339063) (lf 8855355999663247949896) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769431) (lf 7969885227341442498568) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 114361558171728) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 10201653272) (lf 1597579) (lf 1597579)) (node (lf 14966595743) (lf 7084369473998944649260) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 131955623329876) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 8191102047635353419796) (lf 15504007331) (lf 15504007331))) (node (node (lf 7526974222789667537028) (lf 13422362631) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10847144912193109417990) (lf 125356405981236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113813212455107) (lf 96766418878476) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974385) (lf 8191327228716233981974) (lf 1974385) (lf 1974385))) (node (node (lf 46730922074131) (lf 8855139800492854706200) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 136354073100408) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 8191029983444245594120) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326223) (lf 7969930279830390702118) (lf 3326223) (lf 3326223))) (node (node (lf 119307817394327) (lf 1053965468308340760) (lf 119307817394327) (lf 119307817394327)) (node (lf 136901614297269) (lf 9150593976835685220424) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930389) (lf 7674512144379207122956) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293515) (lf 936857579513495620) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1155205) (lf 11543085067) (lf 1155205) (lf 1155205)) (node (lf 53330676293649) (lf 954857684774584364) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687899719) (lf 16643981398) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 7969885233938512265236) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 123151745466379) (lf 1433745) (lf 1433745)) (node (lf 12416589961) (lf 8486367065097252634678) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 12349341728) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 8781587012478017601562) (lf 2023603) (lf 2023603))) (node (node (lf 117108525703317) (lf 7822239225953552613400) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766673) (lf 7822320312737077985344) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 7305658325498614562824) (lf 14295916739) (lf 14295916739)) (node (lf 3178785) (lf 101166881767472) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (node (lf 9150449853405433594008) (lf 8486457149184428113996) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122610245001371) (lf 828750301761896460) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277151) (lf 936857581124190278) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9731907717) (lf 100064618528822) (lf 9731907717) (lf 9731907717)) (node (lf 7084274890716363292816) (lf 8412535051706494795828) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 48933166964805) (lf 126458870415456) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 7969714098252183502870) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957261) (lf 128657893941344) (lf 5435957261) (lf 5435957261)) (node (lf 8633913991695749628042) (lf 8855464076158700388406) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 114362497499206) (lf 6375989323) (lf 6375989323)) (node (lf 16711884985) (lf 972878685319921696) (lf 16711884985) (lf 16711884985))) (node (node (lf 47832447049751) (lf 8412580072309605793816) (lf 47832447049751) (lf 47832447049751)) (node (lf 6863008549520194945170) (lf 14631305280) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295908500) (lf 972878683709308936) (lf 14295908500) (lf 14295908500)) (node (lf 3522861) (lf 108863999754308) (lf 3522861) (lf 3522861))) (node (node (lf 8043618172539877081226) (lf 105563585773596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405495) (lf 125358016593996) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708908190) (lf 891789696731480076) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645113813434392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 8486529180390187106332) (lf 2214846487) (lf 2214846487)) (node (lf 12953575609) (lf 9150593983432754987092) (lf 12953575609) (lf 12953575609)) (node (lf 15101321377) (lf 675621314945531924) (lf 15101321377) (lf 15101321377))) (node (node (lf 81000833945388945089052676) (lf 1035933476472012864) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482925) (lf 1080962874132316212) (lf 1482925) (lf 1482925)) (node (lf 119311039013063) (lf 136354877866086) (lf 119311039013063) (lf 119311039013063)) (node (lf 132507192090831) (lf 855766399552307222) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812127763) (lf 1916939) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 13691732044) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 8191020976244990836744) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227913) (lf 909828290939273254) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233365) (lf 116558433779736) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642742935) (lf 8265096218100487585864) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882073) (lf 909801898499457032) (lf 66526426882073) (lf 66526426882073)) (node (lf 3506497) (lf 1071975470918910040) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 954848891969896476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819095703) (lf 12483657772) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1026943867054456918) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 936849887495585812) (lf 1876069) (lf 1876069))) (node (node (lf 139275) (lf 13690830859) (lf 139275) (lf 139275)) (node (lf 15503515811) (lf 15704948788) (lf 15503515811) (lf 15503515811)) (node (lf 129206375243971) (lf 82473304375316) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454063665) (lf 7969714100451206758426) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 774702704563159064) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446957) (lf 15033909344) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556881) (lf 7453178234893030866952) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227927) (lf 999890383721447462) (lf 3227927) (lf 3227927))) (node (node (lf 119307817394325) (lf 8486529178191163850776) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416639129) (lf 8855464086054305038408) (lf 12416639129) (lf 12416639129)) (node (lf 136903762026649) (lf 675616914483101708) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260753) (lf 1071965570347876420) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 98965106901044) (lf 188423) (lf 188423)) (node (lf 88521357631641) (lf 1116987273641639980) (lf 88521357631641) (lf 88521357631641)) (node (lf 98531217821735768159698950) (lf 128658163056740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 7969930269934786052116) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 131950455947350) (lf 1695883) (lf 1695883)) (node (lf 1342097980609806346) (lf 8412634131997808754742) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912724082829) (lf 10738270240) (lf 114912724082829) (lf 114912724082829)) (node (lf 135255098540210) (lf 7674593220167616217120) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 99516339626117) (lf 9150404799263056248856) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174817457) (lf 8412634137495366893632) (lf 16174817457) (lf 16174817457)) (node (lf 981901281160872082) (lf 8191102041038283653128) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162407) (lf 891809490222497840) (lf 3162407) (lf 3162407))) (node (node (lf 102815008792731) (lf 8855247889082935050268) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 1008918473160179788) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489179290) (lf 7305658327697637818380) (lf 122060489179290) (lf 122060489179290)) (node (lf 3473761) (lf 999907975907491910) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110511187435657) (lf 1026920779927552054) (lf 110511187435657) (lf 110511187435657)) (node (lf 8265006124671624741008) (lf 12483723316) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57729796874311) (lf 131956428636256) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 7305658333195195957270) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288604689) (lf 15033171979) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510458380) (lf 136351656640566) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449862223) (lf 13959495760) (lf 7449862223) (lf 7449862223)) (node (lf 2040001) (lf 855771897110446112) (lf 2040001) (lf 2040001))) (node (node (lf 100615582834835) (lf 105563317338136) (lf 100615582834835) (lf 100615582834835)) (node (lf 20669964308) (lf 8855446067257749012544) (lf 20669964308) (lf 20669964308)) (node (lf 48934106488855) (lf 855758700554993672) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309873) (lf 12348883012) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 1053954473460334620) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 15705145420) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610177917086) (lf 8191246158425383026700) (lf 122610177917086) (lf 122610177917086)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 900803497418096664) (lf 1335429) (lf 1335429)) (node (lf 4228112411) (lf 125354795368476) (lf 4228112411) (lf 4228112411)) (node (lf 12953526449) (lf 9150611997831264501844) (lf 12953526449) (lf 12953526449)) (node (lf 15101206689) (lf 828750302298767380) (lf 15101206689) (lf 15101206689))) (node (node (lf 95118293082253) (lf 954873081225707592) (lf 95118293082253) (lf 95118293082253)) (node (lf 1876149) (lf 1080983769416859700) (lf 1876149) (lf 1876149)) (node (lf 118761216090310) (lf 136355548954736) (lf 118761216090310) (lf 118761216090310)) (node (lf 131407411994831) (lf 82470351962134) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161191059) (lf 16107044875) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 1080980471284629588) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 6124994647185017716744) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178765) (lf 101166210678822) (lf 3178765) (lf 3178765))) (node (node (lf 10330573011789929414664) (lf 1080947480969527320) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 116561655005256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 8781587002582412951560) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227973) (lf 1071961172301348926) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 1035913685262712860) (lf 4630585349) (lf 4630585349)) (node (lf 1318945) (lf 981890283426283564) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 15033172054) (lf 55531042054213) (lf 55531042054213)) (node (lf 195720049893444) (lf 855765297624760340) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 647179) (lf 1035944471588290644) (lf 647179) (lf 647179)) (node (lf 8486322024707295297670) (lf 918836590779400246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 108861583835156) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792259289136) (lf 765696606027989018) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 86321931657363) (lf 94568200896536) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 15302344804) (lf 11879702701) (lf 11879702701)) (node (lf 132505178546321) (lf 720650711733633032) (lf 132505178546321) (lf 132505178546321)) (node (lf 3424537) (lf 101166479114282) (lf 3424537) (lf 3424537))) (node (node (lf 119307817394313) (lf 1053968766843273240) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115288703129) (lf 9150620998433449492552) (lf 106115288703129) (lf 106115288703129)) (node (lf 136903761928345) (lf 675616916899020812) (lf 136903761928345) (lf 136903761928345)) (node (lf 3391829) (lf 114356189265988) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 12080701492) (lf 1237127) (lf 1237127)) (node (lf 88521223381137) (lf 123156845821996) (lf 88521223381137) (lf 88521223381137)) (node (lf 127007486173379) (lf 15436824678) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071983720075411622) (lf 972858890352525332) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433759) (lf 704523) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 9150539923744552026166) (lf 129204227498147) (lf 129204227498147)) (node (lf 13758972044) (lf 13289062470) (lf 13758972044) (lf 13758972044)) (node (lf 136356019617974) (lf 7305703374689027883040) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 6641530511650192507012) (lf 1080966175351767064) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550840499) (lf 981901279884902464) (lf 12550840499) (lf 12550840499)) (node (lf 186922882998292) (lf 7453277314084833198088) (lf 186922882998292) (lf 186922882998292)) (node (lf 3309863) (lf 8781623053369664536624) (lf 3309863) (lf 3309863))) (node (node (lf 120409073885339) (lf 1026922980091658268) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816283967642) (lf 14631403596) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690001999) (lf 7453250294686092181516) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391845) (lf 8191327260602071187536) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1138699) (lf 116560715898964) (lf 1138699) (lf 1138699)) (node (lf 1400995) (lf 8855337974269622157364) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 9150621013826612281444) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207851638955) (lf 828755799991205910) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715085) (lf 1117018060974129252) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 12886425664) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 7674476113383164837896) (lf 16040730831) (lf 16040730831)) (node (lf 136355549806784) (lf 972865486348386336) (lf 136355549806784) (lf 136355549806784))) (node (node (lf 711652314142883974) (lf 9150485864056349065240) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170901) (lf 125357211287616) (lf 12148170901) (lf 12148170901)) (node (lf 1540279456911376406) (lf 891787497708224520) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3506485) (lf 999907981276201030) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305586188) (lf 116558702215196) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 864796144299327662) (lf 1008922871206690900) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332689952801) (lf 8191264172823892541452) (lf 53332689952801) (lf 53332689952801)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 720662262378037388) (lf 14631010332) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 14227783764) (lf 1581121) (lf 1581121)) (node (lf 12986944728738332016672) (lf 5903633724897170210836) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1155211) (lf 126456320548966) (lf 1155211) (lf 1155211)) (node (lf 15235080355) (lf 954862082821095476) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 9150666049822886068324) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 909828289865531414) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940553) (lf 1080990363466727526) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 1117002671233892424) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 6493920521460625080328) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 8781587015776552484896) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 112160387203096) (lf 18143619768341) (lf 18143619768341)) (node (lf 170428463505430) (lf 131954281152576) (lf 170428463505430) (lf 170428463505430)) (node (lf 66526426882133) (lf 74773770567688) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162431) (lf 111063023288394) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597575) (lf 1035911486239457304) (lf 1597575) (lf 1597575)) (node (lf 10805829787) (lf 131951865233436) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 126458065109076) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 720657311219318804) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552835717) (lf 128656283328584) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239724199971) (lf 8486529193584326639668) (lf 30239724199971) (lf 30239724199971)) (node (lf 118761216090248) (lf 118756383326216) (lf 118761216090248) (lf 118761216090248)) (node (lf 1080995317913600174) (lf 7674755344256643710998) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14161240211) (lf 8412417942723020161048) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 1523798) (lf 16040452263) (lf 16040452263)) (node (lf 132505178595533) (lf 7305586267904576503816) (lf 132505178595533) (lf 132505178595533)) (node (lf 3244303) (lf 7969885243834116915238) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462613) (lf 14630977560) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 13422477384) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769369) (lf 1071931485487693832) (lf 66526963769369) (lf 66526963769369)) (node (lf 3457353) (lf 972881980096708670) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000343173) (lf 819749699241558060) (lf 10000343173) (lf 10000343173)) (node (lf 35736342700049) (lf 8265042159511796252716) (lf 35736342700049) (lf 35736342700049)) (node (lf 1630279) (lf 1917014) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 936830091722784788) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187979) (lf 14227767307) (lf 1187979) (lf 1187979)) (node (lf 1515697) (lf 981890284097372214) (lf 1515697) (lf 1515697)) (node (lf 1679437) (lf 10067181590) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 7674755346455666966554) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117110136283283) (lf 9150395792063801491480) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 1117024661466447984) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609906933904) (lf 720650714149552136) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3391773) (lf 891813893100847152) (lf 3391773) (lf 3391773))) (node (node (lf 7969822186296669536392) (lf 15704719384) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526425) (lf 9150666034429723279432) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867454455960) (lf 7453178237092054122508) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3359063) (lf 909835983359918150) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 900819990092513334) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 106113677861009) (lf 9150666019036560490540) (lf 106113677861009) (lf 106113677861009)) (node (lf 1035941177349128326) (lf 16107913328) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273498697) (lf 6125039690877872898070) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1140957193) (lf 1785995) (lf 1140957193) (lf 1140957193)) (node (lf 8633859947400709554314) (lf 14631223350) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 130854635290686) (lf 6376005711) (lf 6376005711)) (node (lf 206716307046488) (lf 101165807730720) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7822230220957885309060) (lf 864774697110732824) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 12885606464) (lf 12282388627) (lf 12282388627)) (node (lf 14497259730) (lf 101164197117960) (lf 14497259730) (lf 14497259730)) (node (lf 3440941) (lf 936853188446388286) (lf 3440941) (lf 3440941))) (node (node (lf 8043492070650799079562) (lf 1053947876390469660) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1432179870104141854) (lf 8486529206778466173004) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 123710025195727) (lf 936849886958714892) (lf 123710025195727) (lf 123710025195727)) (node (lf 3285391) (lf 1071975465952804952) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 9060401163) (lf 548875) (lf 548875)) (node (lf 87971467526284) (lf 8855446047466539712540) (lf 87971467526284) (lf 87971467526284)) (node (lf 1441187619047604256) (lf 8486511196778003169364) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179297) (lf 7305586274501646270484) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1155085) (lf 1523723) (lf 1155085) (lf 1155085)) (node (lf 1482915) (lf 9150539922645040398388) (lf 1482915) (lf 1482915)) (node (lf 57729796874249) (lf 15705358438) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503521126143398363182) (lf 101165136936982) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7674638256168252833928) (lf 15435874315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243499) (lf 1026932877709574220) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412365) (lf 7305577260705321746440) (lf 53331750412365) (lf 53331750412365)) (node (lf 3547567) (lf 1071944679627227168) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233367) (lf 8486457120597125791768) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802102669463) (lf 9150503904843137646664) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348761) (lf 8191246156226359771144) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408193) (lf 1071971072872398928) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 10200743947) (lf 1335443) (lf 1335443)) (node (lf 10671579287) (lf 8412535047308448284716) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 136353669906516) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 8781397857995132813332) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046280383705464964) (lf 13422878792) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 88859811120685952352403462) (lf 8855473082258443518004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 12349177868) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856913489) (lf 972859989864153110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004497941) (lf 9150287705672744402968) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 1786042) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178579145) (lf 675614717875765256) (lf 132505178579145) (lf 132505178579145)) (node (lf 3195157) (lf 8191291208715307974694) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507017) (lf 8855446045267516456984) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526455) (lf 123158724870216) (lf 12953526455) (lf 12953526455)) (node (lf 123709622493337) (lf 7969660049559096819724) (lf 123709622493337) (lf 123709622493337)) (node (lf 3490125) (lf 972886377069330500) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1220741) (lf 819754097288069172) (lf 1220741) (lf 1220741)) (node (lf 87045020344130017658339344) (lf 8855392013067104190508) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630687948871) (lf 1080987070501879904) (lf 56630687948871) (lf 56630687948871)) (node (lf 127008828350631) (lf 8191246162823429537812) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 125353386082390) (lf 1695889) (lf 1695889)) (node (lf 101166882275464) (lf 8855301946572114755638) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388872717) (lf 108862389141536) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 999883786651680794) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190661) (lf 819738700836945944) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607917) (lf 900825484362317888) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 7453232278088559411208) (lf 14295916691) (lf 14295916691)) (node (lf 3211553) (lf 7305766433879904206896) (lf 3211553) (lf 3211553))) (node (node (lf 10404098780955983101962) (lf 8855211860285916020764) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015911276715) (lf 8855392030659290234956) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 7453205258689818394636) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 8191327255104513048646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778629) (lf 119858981683211) (lf 10268778629) (lf 10268778629)) (node (lf 8264866511433774596240) (lf 100067638165556) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 57729259987013) (lf 1117021365481701472) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 8191075027137100775446) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731785) (lf 1080987063388209163) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 125356540198966) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 118760544075846) (lf 7449731147) (lf 7449731147)) (node (lf 136905708208312) (lf 999900283084193824) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 84022336846697872777953286) (lf 1053947876122034200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 8412724209487914467392) (lf 1482805) (lf 1482805)) (node (lf 14497259668) (lf 999900281473581064) (lf 14497259668) (lf 14497259668)) (node (lf 3178801) (lf 111063023042628) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 8265042150715703230492) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 8855473095452583051340) (lf 106115691405487) (lf 106115691405487)) (node (lf 123160269373598) (lf 7453376395475658784780) (lf 123160269373598) (lf 123160269373598)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 810731504870522904) (lf 1106053) (lf 1106053)) (node (lf 4228128799) (lf 1053967667600064540) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 123159530176596) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101272273) (lf 8781325800401094754324) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000834017446539126980612) (lf 1116998269764829248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417349) (lf 1116991671688151092) (lf 1417349) (lf 1417349)) (node (lf 114912455614601) (lf 1117024664687673456) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192090799) (lf 891795194289618966) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 1917067) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 116560715497556) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395921) (lf 666607518621007880) (lf 53331750395921) (lf 53331750395921)) (node (lf 3260681) (lf 936849888703545382) (lf 3260681) (lf 3260681))) (node (node (lf 48929945329673) (lf 1008889885857857560) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322663) (lf 1053958874459701320) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 7969930263337716285448) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522881) (lf 122058139566174) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 85770967367708) (lf 1089541) (lf 1089541)) (node (lf 14966579351) (lf 7527136367765052981292) (lf 14966579351) (lf 14966579351)) (node (lf 1017928978064261315) (lf 128657893621846) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 195720049893444) (lf 972878684514615316) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 647185) (lf 116557292945492) (lf 647185) (lf 647185)) (node (lf 12282355879) (lf 9150666023434607001652) (lf 12282355879) (lf 12282355879)) (node (lf 129207314784459) (lf 87970862596116) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657386792662138960) (lf 7305658335394219212826) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46732801122309) (lf 8412490000317058220056) (lf 46732801122309) (lf 46732801122309)) (node (lf 11215908654132681342992) (lf 128658162794596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178579089) (lf 7969687068957837836296) (lf 132505178579089) (lf 132505178579089)) (node (lf 3277079) (lf 8781650069469870669862) (lf 3277079) (lf 3277079))) (node (node (lf 101715094446217) (lf 8855464059666025971736) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622839) (lf 9150611991234194735176) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930377) (lf 7305586270103599759372) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293521) (lf 111057654333508) (lf 3293521) (lf 3293521)))) (node (node (node (lf 319495) (lf 1026919680415924276) (lf 319495) (lf 319495)) (node (lf 106113677910173) (lf 11543429164) (lf 106113677910173) (lf 106113677910173)) (node (lf 113812943986883) (lf 1080989269525135460) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805189808295) (lf 8191291198819703324692) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 131948912230411) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 112162400469046) (lf 102816082665643) (lf 102816082665643)) (node (lf 13960323274) (lf 12349390886) (lf 13960323274) (lf 13960323274)) (node (lf 16712130791) (lf 8191102054232423186464) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 918836588766134296) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174686353) (lf 9150503900445091135552) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 747672311913824264) (lf 1744981) (lf 1744981)) (node (lf 3211559) (lf 7969930285327948841008) (lf 3211559) (lf 3211559))) (node (node (lf 120407194837147) (lf 9150395794262824747036) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155454634) (lf 1035940071327055948) (lf 104466155454634) (lf 104466155454634)) (node (lf 120410617757850) (lf 7453232280287582666764) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490145) (lf 8781650087062056714310) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13490069641) (lf 1035927978913873974) (lf 13490069641) (lf 13490069641)) (node (lf 8265006124671490523280) (lf 8412580087702768582708) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 44535120453641) (lf 136354475212896) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 7674593214670058078230) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436088337) (lf 15033524320) (lf 5436088337) (lf 5436088337)) (node (lf 164929764409356) (lf 918839889582719040) (lf 164929764409356) (lf 164929764409356)) (node (lf 14027448523) (lf 130856380121176) (lf 14027448523) (lf 14027448523)) (node (lf 1974497) (lf 8781505950983259668512) (lf 1974497) (lf 1974497))) (node (node (lf 100615985504407) (lf 7822320290746845429784) (lf 100615985504407) (lf 100615985504407)) (node (lf 20669964308) (lf 9150593972437638709312) (lf 20669964308) (lf 20669964308)) (node (lf 52232641372183) (lf 8191210127429340741640) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391797) (lf 130854232637508) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 8412670146501176623132) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 9150666036628746534988) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 891789699013197836) (lf 1843297) (lf 1843297)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 954846692946640920) (lf 1597573) (lf 1597573)) (node (lf 6375596059) (lf 1053968767111708700) (lf 6375596059) (lf 6375596059)) (node (lf 12953526433) (lf 125358553464916) (lf 12953526433) (lf 12953526433)) (node (lf 1013431976446263456) (lf 7305631310497920057364) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 112710479126669) (lf 109960223178824) (lf 112710479126669) (lf 112710479126669)) (node (lf 1876101) (lf 14631206964) (lf 1876101) (lf 1876101)) (node (lf 972891882211819656) (lf 82472499068936) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407411994799) (lf 7674737329858134196246) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403111059) (lf 16644104312) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 14228602964) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 6272568599774962565128) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195149) (lf 1071957877524906022) (lf 3195149) (lf 3195149))) (node (node (lf 10330573015638421454856) (lf 1116976278525362200) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651925142) (lf 1008916274136924232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972287513) (lf 8191327221019652587528) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162439) (lf 7674737351848366751806) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 1080949681536499740) (lf 1409392645) (lf 1409392645)) (node (lf 35736342749209) (lf 9150449846254446313516) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042086981) (lf 1035953265466703958) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876194) (lf 7674701299961603538964) (lf 1876194) (lf 1876194))) (node (node (lf 385055) (lf 128657088634964) (lf 385055) (lf 385055)) (node (lf 1450151) (lf 1026922981836488758) (lf 1450151) (lf 1450151)) (node (lf 129207314768067) (lf 87970996813846) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194321) (lf 7674638252865355120666) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516071190675) (lf 7379508360984463310872) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 128658297012326) (lf 106114751783085) (lf 106114751783085)) (node (lf 8855446076609906966728) (lf 7305631303900850290696) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3490073) (lf 7674737340853250474026) (lf 3490073) (lf 3490073))) (node (node (lf 119309428072601) (lf 8855473066865280729112) (lf 119309428072601) (lf 119309428072601)) (node (lf 136902151184565) (lf 126457259802696) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117015867454554312) (lf 6272586616372495335436) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424597) (lf 999917870841004100) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 12080021515) (lf 1368199) (lf 1368199)) (node (lf 106113677893785) (lf 125355869110316) (lf 106113677893785) (lf 106113677893785)) (node (lf 927851487757353094) (lf 131957100593264) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108012517094375590) (lf 999880488116797460) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695903) (lf 126458468032614) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 116560447045686) (lf 129205167038635) (lf 129205167038635)) (node (lf 13960323212) (lf 13960151120) (lf 13960323212) (lf 13960323212)) (node (lf 2039929) (lf 7674638256163890004000) (lf 2039929) (lf 2039929))) (node (node (lf 7822122132367603810436) (lf 1116994972370796568) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 9150539929242110165056) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522401300) (lf 7674638242969750470664) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162411) (lf 999895881279586352) (lf 3162411) (lf 3162411))) (node (node (lf 102815008776339) (lf 12483526684) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 8486511192379956658252) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 8781415867995595816972) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457381) (lf 972891875701358672) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106507) (lf 12483354710) (lf 106507) (lf 106507)) (node (lf 1466531) (lf 9150485879449511854132) (lf 1466531) (lf 1466531)) (node (lf 48933703852101) (lf 126459138850916) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857656139978) (lf 7969786155846221561878) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 11879456909) (lf 15301640199) (lf 11879456909) (lf 11879456909)) (node (lf 11611234445) (lf 918844287629230152) (lf 11611234445) (lf 11611234445)) (node (lf 13893198023) (lf 7969624018563054534664) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 999887084515262496) (lf 3187075) (lf 3187075))) (node (node (lf 819738705199775878) (lf 109961363914776) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622741) (lf 126456722931776) (lf 12416622741) (lf 12416622741)) (node (lf 12617996333166656798742) (lf 909801896486141960) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3522869) (lf 108864000032838) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 1026906483659030556) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299327646) (lf 1026937269984608340) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332287299617) (lf 909804097522712588) (lf 53332287299617) (lf 53332287299617)) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 87971467575444) (lf 8412724189696705167388) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738356162593) (lf 128657491918932) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401054597152) (lf 6124994653782087483412) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1269899) (lf 15704997899) (lf 1269899) (lf 1269899)) (node (lf 12013887651) (lf 8265096207105371308084) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 131956697071716) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 936849887629803542) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 1117019160485757030) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 13423296584) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 828743704423596040) (lf 16040845519) (lf 16040845519)) (node (lf 3449251) (lf 8191327234213792120864) (lf 3449251) (lf 3449251))) (node (node (lf 13745439023113) (lf 954846689658306584) (lf 13745439023113) (lf 13745439023113)) (node (lf 170427993604118) (lf 136352327729216) (lf 170427993604118) (lf 170427993604118)) (node (lf 48934106603545) (lf 1071931485487398920) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277119) (lf 972891881070067792) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204363) (lf 1080947482513244184) (lf 1204363) (lf 1204363)) (node (lf 10805829783) (lf 136349911810076) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 15705210964) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 8781370836397368541204) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552966797) (lf 1080973870792310856) (lf 112711552966797) (lf 112711552966797)) (node (lf 10846928735012479320070) (lf 8855464075059188760628) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175202411205714526218) (lf 122054918258696) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1080995317645164718) (lf 7969930271034297679894) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7748434236364146507923) (lf 8486204919017992585240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 125358956822628) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573321) (lf 7674521149379438624776) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260687) (lf 8191246172719034187814) (lf 3260687) (lf 3260687))) (node (node (lf 119307280507029) (lf 8412724187497681911832) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639157) (lf 14631370824) (lf 12416639157) (lf 12416639157)) (node (lf 66526426767385) (lf 666609715228344332) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195211) (lf 8781650082664010203198) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122437) (lf 1116987274648551468) (lf 1122437) (lf 1122437)) (node (lf 53328528744465) (lf 109962706092076) (lf 53328528744465) (lf 53328528744465)) (node (lf 47833655337027) (lf 1117024657037197398) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 81370840334356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 14630838358) (lf 1187975) (lf 1187975)) (node (lf 1450121) (lf 8265006136212335362102) (lf 1450121) (lf 1450121)) (node (lf 44535388921925) (lf 91270202834976) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 7969930273233320935450) (lf 2023651) (lf 2023651))) (node (node (lf 86321931657349) (lf 98966247473176) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879686289) (lf 16107651184) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609772716176) (lf 828753600028393480) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3440925) (lf 936849889374634032) (lf 3440925) (lf 3440925))) (node (node (lf 7969822190145161576584) (lf 9150666008041444212760) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711688377) (lf 131954818023496) (lf 16711688377) (lf 16711688377)) (node (lf 9150593986187708924056) (lf 7674539165976971395084) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3162463) (lf 7969930297422576746566) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9740205138888510980100) (lf 918834388602028086) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 123705863905425) (lf 131952938975276) (lf 123705863905425) (lf 123705863905425)) (node (lf 1646665) (lf 16644784248) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 828750302432985110) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731789) (lf 1026943867054456843) (lf 2214731789) (lf 2214731789)) (node (lf 8633913991695816810634) (lf 8412724203990356328502) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 13959299140) (lf 7449747535) (lf 7449747535)) (node (lf 16712130777) (lf 891813892027105312) (lf 16712130777) (lf 16712130777))) (node (node (lf 1237015) (lf 981890282084106264) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 1008926176184107072) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708308) (lf 891813890416492552) (lf 118761551708308) (lf 118761551708308)) (node (lf 3457325) (lf 972881985465417790) (lf 3457325) (lf 3457325))) (node (node (lf 8043618172539944263818) (lf 8855301932278463594524) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732417495893667069982) (lf 8855464088253328293964) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195679) (lf 972878683977744396) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309935) (lf 1071978764487688286) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 126452897726475) (lf 286739) (lf 286739)) (node (lf 1302559) (lf 9150593952646429409308) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 1053965472334872660) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321425) (lf 7969669061156398088212) (lf 15101321425) (lf 15101321425))) (node (node (lf 42334217805837) (lf 1523851) (lf 42334217805837) (lf 42334217805837)) (node (lf 1876131) (lf 116560312827956) (lf 1876131) (lf 1876131)) (node (lf 57730333745161) (lf 9150666050922397696102) (lf 57730333745161) (lf 57730333745161)) (node (lf 1648378493358686254) (lf 1071957876451164182) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1543675923) (lf 15436177510) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 1035940076964331596) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 7674512142180183867400) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178761) (lf 855785095410728998) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 8855392002071987912728) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 112163608428616) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882121) (lf 891787499989942280) (lf 66526426882121) (lf 66526426882121)) (node (lf 3440961) (lf 999917876880851032) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 810733703893778460) (lf 1597587) (lf 1597587)) (node (lf 12819095707) (lf 100067101294636) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 131956025983062) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 8781442893991406600212) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980976582794) (lf 13422362635) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745419427) (lf 9150620987438333214772) (lf 11745419427) (lf 11745419427)) (node (lf 129206509478091) (lf 114358605185036) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856913457) (lf 8781623039076013375510) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46731190542357) (lf 85772107743256) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446959) (lf 1026943872825852000) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724066449) (lf 8781325793804024987656) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162391) (lf 8191327237512327004198) (lf 3162391) (lf 3162391))) (node (node (lf 88520954912905) (lf 9150593950447406153752) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719513) (lf 8486529204579442917448) (lf 106115288719513) (lf 106115288719513)) (node (lf 136903762026697) (lf 6124994649384040972300) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178833) (lf 999907975236206660) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 900818890580885556) (lf 1105927) (lf 1105927)) (node (lf 87046200935750735069642768) (lf 9150539918246993887276) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98530627489893313900199942) (lf 15034171488) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941383) (lf 891794097059708948) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 125351037157387) (lf 1302667) (lf 1302667)) (node (lf 1400875) (lf 9150449851752004452406) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 114359947362336) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859763) (lf 828753601639006240) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235077) (lf 8412535036313332006936) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030833297) (lf 109964048269376) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 7674593206973476683784) (lf 14698569923) (lf 14698569923)) (node (lf 3244321) (lf 96764003123248) (lf 3244321) (lf 3244321))) (node (node (lf 1270031589404983306) (lf 94568469331996) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105015911276699) (lf 9150539935839179931724) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489244874) (lf 7969714092754625363980) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408225) (lf 972886378143219782) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13490004101) (lf 1008906381149601846) (lf 13490004101) (lf 13490004101)) (node (lf 8265006124671624773784) (lf 1026922981702271028) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 40136939708425) (lf 15705309280) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 720658410730946582) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 126456051843126) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 118760812511306) (lf 6375989319) (lf 6375989319)) (node (lf 2040049) (lf 101165808025632) (lf 2040049) (lf 2040049))) (node (node (lf 84023517438318590189256710) (lf 8855301930079440338968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2523189) (lf 8486511185782886891584) (lf 2523189) (lf 2523189)) (node (lf 52232775721031) (lf 101164197412872) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211569) (lf 114361557975108) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236565) (lf 8855337961075482624028) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 9150621000632472748108) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008928926708908190) (lf 7674737324360576057356) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 819738704125280280) (lf 1138821) (lf 1138821)) (node (lf 6375612447) (lf 8855464061865049227292) (lf 6375612447) (lf 6375612447)) (node (lf 12953575601) (lf 8486529211176512684116) (lf 12953575601) (lf 12953575601)) (node (lf 123709622460577) (lf 7969687075554907602964) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 95117487743109) (lf 12886007872) (lf 95117487743109) (lf 95117487743109)) (node (lf 1876141) (lf 12080300084) (lf 1876141) (lf 1876141)) (node (lf 119310502125705) (lf 16108044400) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192058063) (lf 909809593067536406) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403094675) (lf 1117024658043895920) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 1008922877246570580) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 8781316786604770230280) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293449) (lf 972878685722574886) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233353) (lf 1026904284635775000) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322647) (lf 8855392028460266979400) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 8191291192222633558024) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 1071978769453793374) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 1026906486007955484) (lf 872488965) (lf 872488965)) (node (lf 14966841503) (lf 7822284272944942678060) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 1080987063388209238) (lf 46734412161093) (lf 46734412161093)) (node (lf 23891607653) (lf 999900282278887444) (lf 23891607653) (lf 23891607653))) (node (node (lf 253963) (lf 1008922873824018516) (lf 253963) (lf 253963)) (node (lf 15503581351) (lf 131953475846196) (lf 15503581351) (lf 15503581351)) (node (lf 120410416439491) (lf 96766955749396) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792662138928) (lf 8191102050933888303130) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 83417800140907063963435012) (lf 8855211858086892765208) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 1080989267377651812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353737) (lf 6125039683181291503624) (lf 132506252353737) (lf 132506252353737)) (node (lf 3293463) (lf 7305703380186586021930) (lf 3293463) (lf 3293463))) (node (node (lf 119307280490633) (lf 9150611964845915668504) (lf 119307280490633) (lf 119307280490633)) (node (lf 136901614297241) (lf 125357748158536) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709622395033) (lf 7453160222693544607756) (lf 123709622395033) (lf 123709622395033)) (node (lf 3342673) (lf 972891874627551300) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 1116991672695062580) (lf 581639) (lf 581639)) (node (lf 123705863954589) (lf 128657491591212) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007083520195) (lf 15302606948) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720846534) (lf 936830093333495828) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433735) (lf 136348502523990) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 954863182332723254) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260748) (lf 118759067680816) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712130743) (lf 747685506053357600) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136348821) (lf 954865385785163800) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320592) (lf 112163071557696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972254741) (lf 7453250292487068925960) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227943) (lf 8191291214212866113584) (lf 3227943) (lf 3227943))) (node (node (lf 102814874558611) (lf 98966515908636) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454618) (lf 1080976068271849548) (lf 104466155454618) (lf 104466155454618)) (node (lf 999919527894007962) (lf 8191102043237306908684) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 1071965570348154950) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490135177) (lf 1116992772206690358) (lf 13490135177) (lf 13490135177)) (node (lf 2886000675) (lf 8855301945472603127860) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 1053968771943546980) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962027) (lf 8191102048734865047574) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436219409) (lf 1035953267681312868) (lf 5436219409) (lf 5436219409)) (node (lf 164929965760524) (lf 954868686601748544) (lf 164929965760524) (lf 164929965760524)) (node (lf 14027448519) (lf 630578719186059272) (lf 14027448519) (lf 14027448519)) (node (lf 1974465) (lf 891800691847757856) (lf 1974465) (lf 1974465))) (node (node (lf 100615985488019) (lf 900803494129762328) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622771) (lf 123158187999296) (lf 12416622771) (lf 12416622771)) (node (lf 1540282755513507910) (lf 855758702970912776) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3424565) (lf 936857586492899398) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305635348) (lf 8855392004271011168284) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911309471) (lf 131955086458956) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 7674755338759085572108) (lf 53332690018385) (lf 53332690018385)) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 83571944112152) (lf 1138823) (lf 1138823)) (node (lf 4228112407) (lf 126454307012636) (lf 4228112407) (lf 4228112407)) (node (lf 12953460897) (lf 1053968770869805140) (lf 12953460897) (lf 12953460897)) (node (lf 15504023779) (lf 7674566191972782178324) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552868493) (lf 1008916276754251848) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148121733) (lf 1053965470187388980) (lf 12148121733) (lf 12148121733)) (node (lf 114362699792520) (lf 87970057289736) (lf 114362699792520) (lf 114362699792520)) (node (lf 1080995317913796814) (lf 8191246163922941165590) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013723795) (lf 16643981323) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 123157785346134) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461164236816) (lf 6493929528659879837704) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3244301) (lf 891803990382641190) (lf 3244301) (lf 3244301))) (node (node (lf 10330573015638421438472) (lf 10201251864) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076626847213796245654) (lf 128656282927176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865689) (lf 972852293282758664) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211591) (lf 8191246185913173721150) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 1116978478555529244) (lf 4630618117) (lf 4630618117)) (node (lf 35736342732825) (lf 105564659515436) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926090784102505085681668) (lf 1080989262411497558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 8781505944386189901844) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 1080980467862077524) (lf 647199) (lf 647199)) (node (lf 1515687) (lf 1116994974384062518) (lf 1515687) (lf 1515687)) (node (lf 8043708269824413548682) (lf 12349259798) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194289) (lf 972878684917268506) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108257235091) (lf 8412526029114077249560) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 15436562534) (lf 132503030849709) (lf 132503030849709)) (node (lf 8265082710607389065360) (lf 7453205256490795139080) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3522841) (lf 972870984980430890) (lf 3522841) (lf 3522841))) (node (node (lf 6789122479188201341064) (lf 9150620972045170425880) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622745) (lf 1080992566852059208) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627771322520) (lf 828747003226963980) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3473749) (lf 118754235842628) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 102266795638791) (lf 1630343) (lf 1630343)) (node (lf 123705863938201) (lf 126455380754476) (lf 123705863938201) (lf 123705863938201)) (node (lf 8486430125394151096454) (lf 136355147104376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 6125012669280108625942) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695919) (lf 1785863) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 1026920777310191670) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 14497022040) (lf 1695823) (lf 1695823)) (node (lf 206716307046488) (lf 792721502327144480) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7822230220957885309074) (lf 12483493912) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 116561118134336) (lf 12148170899) (lf 12148170899)) (node (lf 186922681532436) (lf 7969786148149640167432) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244331) (lf 104465953226814) (lf 3244331) (lf 3244331))) (node (node (lf 120409073901723) (lf 7379562406379015110684) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356211759) (lf 8855446073854818779212) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393488019486) (lf 7674638245168773726220) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506533) (lf 8781623070961850581072) (lf 3506533) (lf 3506533)))) (node (node (node (lf 221195) (lf 14631256203) (lf 221195) (lf 221195)) (node (lf 1859747) (lf 109963242962996) (lf 1859747) (lf 1859747)) (node (lf 57729796874309) (lf 1080992568731107428) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857656139946) (lf 855785094336987158) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14026940557) (lf 15301927012) (lf 14026940557) (lf 14026940557)) (node (lf 11879686285) (lf 954873084648259656) (lf 11879686285) (lf 11879686285)) (node (lf 14966972619) (lf 630578721601978376) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 87967910101024) (lf 3195139) (lf 3195139))) (node (node (lf 819742003801809030) (lf 8412634115505134338072) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 101167217918100) (lf 1117021363334217792) (lf 101167217918100) (lf 101167217918100)) (node (lf 1777753) (lf 936823494653018120) (lf 1777753) (lf 1777753)) (node (lf 3359031) (lf 1071965575314260038) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397517) (lf 128653330137116) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144299262110) (lf 128657088233556) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457315920) (lf 8781559983183671934988) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 87971467575436) (lf 8486511165991677591580) (lf 87971467575436) (lf 87971467575436)) (node (lf 175926223028272) (lf 14631469140) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179345) (lf 6493929535256949604372) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1400971) (lf 1523719) (lf 1400971) (lf 1400971)) (node (lf 15235113123) (lf 8412670159695316156468) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 136354743648356) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856897071) (lf 972878684648833046) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14027071633) (lf 15435874311) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 954875283671515212) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 7010429355525432049672) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3482023) (lf 972865487422292000) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346069) (lf 8265096191712208519192) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091735) (lf 8486421118188385828936) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348809) (lf 7674737322161552801800) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309887) (lf 999913478834339920) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335435) (lf 1116976279532273688) (lf 1335435) (lf 1335435)) (node (lf 12819112095) (lf 98967589650476) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 9150666041026793046100) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 7305658332095684329492) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 1117002667811340360) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10847144907794593103878) (lf 9150611980239078457396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1486230763019452426) (lf 87970325725196) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1076488969238724782) (lf 936831192845123606) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220629) (lf 1053928084912439320) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 15705260218) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595529) (lf 7969669054559328321544) (lf 132505178595529) (lf 132505178595529)) (node (lf 3293455) (lf 891803992664358950) (lf 3293455) (lf 3293455))) (node (node (lf 88520954929289) (lf 8486511163792654336024) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107974297) (lf 1053965471529566280) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622493385) (lf 7453151215494289850380) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244363) (lf 909835981346619460) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 11543830572) (lf 10000375941) (lf 10000375941)) (node (lf 53330676293657) (lf 112161729380396) (lf 53330676293657) (lf 53330676293657)) (node (lf 47834058006599) (lf 16107044950) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526599) (lf 7674737328758622568468) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 123154362794070) (lf 1302673) (lf 1302673)) (node (lf 1515657) (lf 8412580088802280210486) (lf 1515657) (lf 1515657)) (node (lf 44535388921869) (lf 96767761055776) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 936833391868379162) (lf 2023635) (lf 2023635))) (node (node (lf 99516339658901) (lf 837769596450029592) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686381) (lf 16644522104) (lf 16174686381) (lf 16174686381)) (node (lf 14698586323) (lf 747672309497905160) (lf 14698586323) (lf 14698586323)) (node (lf 3490077) (lf 972878686393663536) (lf 3490077) (lf 3490077))) (node (node (lf 7969822190145161560200) (lf 131951596797976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622809) (lf 136352864600136) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 7969687071156861091852) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244383) (lf 8191291226307494019142) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9740205143287027277830) (lf 954863185621057590) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 123708011454617) (lf 136350985551916) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120453701) (lf 125359358771296) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 7305631311597431685142) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288473613) (lf 1035951068658057312) (lf 3288473613) (lf 3288473613)) (node (lf 8633913990596238000266) (lf 123157516910646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 14496235588) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 936849888300892192) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47832447000599) (lf 8265006119719660945432) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 128657491755072) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708308) (lf 936849886690279432) (lf 118761551708308) (lf 118761551708308)) (node (lf 3506477) (lf 104465953521726) (lf 3506477) (lf 3506477))) (node (node (lf 8043618171440365453450) (lf 9150449837458353291292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1432179319744348190) (lf 9150611993433217990732) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123160269373646) (lf 101164465848332) (lf 123160269373646) (lf 123160269373646)) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 1105931) (lf 548899) (lf 548899)) (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 8855446078252865290324) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025113761) (lf 8191029990041315360788) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 80999653353768227677749252) (lf 900825487650652224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148121763) (lf 1008905279020646452) (lf 12148121763) (lf 12148121763)) (node (lf 99135754527527676485861384) (lf 131956831289446) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507192090855) (lf 7305766419586253045782) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1812111379) (lf 136355146457208) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 1080976073238118476) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 7969660047360073564168) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 9150539907251877609496) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 954873077937373256) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106505241) (lf 7674755336560062316552) (lf 48934106505241) (lf 48934106505241)) (node (lf 3473729) (lf 118759604682840) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597603) (lf 819740903148535836) (lf 1597603) (lf 1597603)) (node (lf 14966579355) (lf 119859251085356) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1785942) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 891813891221798932) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7527046286980775231620) (lf 13422911560) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282290339) (lf 126455917625396) (lf 12282290339) (lf 12282290339)) (node (lf 120410282221763) (lf 9396092940) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856716849) (lf 828750302701420570) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801155093) (lf 7822194189957278826520) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416605713) (lf 1080987068354396256) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353741) (lf 828747002958528520) (lf 132506252353741) (lf 132506252353741)) (node (lf 3211543) (lf 972868785957175334) (lf 3211543) (lf 3211543))) (node (node (lf 101715631349909) (lf 123155503644696) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184567) (lf 1053967670552854600) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311307448473) (lf 828744804203675660) (lf 119311307448473) (lf 119311307448473)) (node (lf 3244369) (lf 108858631045188) (lf 3244369) (lf 3244369)))) (node (node (node (lf 73735) (lf 954862086109429812) (lf 73735) (lf 73735)) (node (lf 87046201075363972919820304) (lf 116559775957036) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 1035953273251348580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 7674755343157132083220) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 126452897726550) (lf 1433739) (lf 1433739)) (node (lf 10994466657705893576714) (lf 105565330604086) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495239061920055308) (lf 118757993938976) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1728691) (lf 7305658338692754096160) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 8855256894083166552088) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460881) (lf 981896881838325824) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 7969741112153366380552) (lf 14698569875) (lf 14698569875)) (node (lf 3277089) (lf 7674737344151785357360) (lf 3277089) (lf 3277089))) (node (node (lf 87421711769747) (lf 8412526031313100505116) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911211163) (lf 116561923440716) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489244826) (lf 6272640659568023879692) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440993) (lf 8781623065464292442182) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10268844169) (lf 1026920779659116598) (lf 10268844169) (lf 10268844169)) (node (lf 8265006124671624773776) (lf 1080966177230815284) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852103) (lf 9150666047623862812768) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 828753600967917590) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957257) (lf 15033491552) (lf 5435957257) (lf 5435957257)) (node (lf 164929965760554) (lf 9150666024534118629430) (lf 164929965760554) (lf 164929965760554)) (node (lf 7449731143) (lf 122059750096976) (lf 7449731143) (lf 7449731143)) (node (lf 2040033) (lf 7674701306558673305632) (lf 2040033) (lf 2040033))) (node (node (lf 87421443301523) (lf 9150449835259330035736) (lf 87421443301523) (lf 87421443301523)) (node (lf 20669964308) (lf 1053965470992695360) (lf 20669964308) (lf 20669964308)) (node (lf 52232775720983) (lf 1071957875511640072) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244337) (lf 118759604551748) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236557) (lf 109961632350236) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 126457528238156) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269275294) (lf 7969885229540465754124) (lf 123160269275294) (lf 123160269275294)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 102264783036440) (lf 1204357) (lf 1204357)) (node (lf 2080595991) (lf 9150611967044938924060) (lf 2080595991) (lf 2080595991)) (node (lf 12953575585) (lf 8855464092651374805076) (lf 12953575585) (lf 12953575585)) (node (lf 15101272225) (lf 6125039689778361270292) (lf 15101272225) (lf 15101272225))) (node (node (lf 112709673787525) (lf 12885426187) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482885) (lf 128657491656756) (lf 1482885) (lf 1482885)) (node (lf 119311039013001) (lf 16644915320) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192058031) (lf 936831191234412566) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 16107233392) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 1026937275756085332) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 5903633718300100444168) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326217) (lf 999900283486847014) (lf 3326217) (lf 3326217))) (node (node (lf 10330573015638421454868) (lf 1035911484024733720) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 7010591510958326464662) (lf 9150539933640156676168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332377) (lf 936823496263729160) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195205) (lf 130854232637544) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 1026906486276390940) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 864785692227010604) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505183301) (lf 1117015860944044118) (lf 55530505183301) (lf 55530505183301)) (node (lf 195720049893444) (lf 101165002719252) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 385035) (lf 1026937272333533268) (lf 385035) (lf 385035)) (node (lf 15503646887) (lf 136351522422836) (lf 15503646887) (lf 15503646887)) (node (lf 129206509461699) (lf 12349243412) (lf 129206509461699) (lf 129206509461699)) (node (lf 1657386792661942320) (lf 7674611231267590848538) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 83418980732527781374738436) (lf 9150359763266782461976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678096) (lf 1117018064396681316) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085524113) (lf 828750301493461000) (lf 123709085524113) (lf 123709085524113)) (node (lf 3408153) (lf 972878685991010346) (lf 3408153) (lf 3408153))) (node (node (lf 119309428007061) (lf 125354526933016) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526453) (lf 8855473093253559795784) (lf 12953526453) (lf 12953526453)) (node (lf 136904298930329) (lf 7674521151578461880332) (lf 136904298930329) (lf 136904298930329)) (node (lf 3375445) (lf 999913472794427460) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122439) (lf 12080021511) (lf 1122439) (lf 1122439)) (node (lf 106113677910169) (lf 14631141420) (lf 106113677910169) (lf 106113677910169)) (node (lf 127007486189767) (lf 128658297274470) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720846502) (lf 8191327227616722354196) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695879) (lf 1106006) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 8412670160794827784246) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362968260748) (lf 1507396) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577781943) (lf 7010555469509138186272) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136283269) (lf 1026922979823222808) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 954868679890862144) (lf 12282405043) (lf 12282405043)) (node (lf 186922882998340) (lf 792708305771692040) (lf 186922882998340) (lf 186922882998340)) (node (lf 3260711) (lf 972874283515314224) (lf 3260711) (lf 3260711))) (node (node (lf 120407060603027) (lf 8412535038512355262492) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155389082) (lf 13690912844) (lf 104466155389082) (lf 104466155389082)) (node (lf 1826911) (lf 7305676342096147333132) (lf 1826911) (lf 1826911)) (node (lf 3539297) (lf 972888577166475338) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7379382255801213173892) (lf 12214919222) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368227) (lf 105565196386356) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 8855473108646722584676) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 747680008495218710) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9731940489) (lf 1080989263955099748) (lf 9731940489) (lf 9731940489)) (node (lf 11879686315) (lf 105565599219776) (lf 11879686315) (lf 11879686315)) (node (lf 14966989007) (lf 7453115184498247565320) (lf 14966989007) (lf 14966989007)) (node (lf 1843393) (lf 936836688792551456) (lf 1843393) (lf 1843393))) (node (node (lf 6715326495144419672198) (lf 8265042148516679974936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740181) (lf 9150611986836148224064) (lf 101716973740181) (lf 101716973740181)) (node (lf 1540282755513507862) (lf 8781505937789120135176) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3473717) (lf 972886383511928902) (lf 3473717) (lf 3473717))) (node (node (lf 1279039888305635340) (lf 9150539909450900865052) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 7084410014100092207262) (lf 136353133035596) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018337) (lf 7969903243938975268876) (lf 53332690018337) (lf 53332690018337)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 1008889888475185176) (lf 1204359) (lf 1204359)) (node (lf 6375596055) (lf 15704752156) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 8855473099850629562452) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772459235) (lf 7969714097152671875092) (lf 15772459235) (lf 15772459235))) (node (node (lf 95118293049477) (lf 1026930675263766600) (lf 95118293049477) (lf 95118293049477)) (node (lf 15369412781) (lf 8855446060660679245876) (lf 15369412781) (lf 15369412781)) (node (lf 118760746303624) (lf 12349145096) (lf 118760746303624) (lf 118760746303624)) (node (lf 1080995317913796782) (lf 891795196571336726) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161207443) (lf 7379400274593406222360) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 131953878499414) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 828744803935240200) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162383) (lf 91266444984358) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929301) (lf 1080983767537811480) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651826838) (lf 1080973869248593992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 8781623031379431981064) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227975) (lf 8781587032269226901566) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 10470088732) (lf 4630683653) (lf 4630683653)) (node (lf 53328528777241) (lf 7822320301741961707564) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681115941660810297348) (lf 15301640278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616135) (lf 891794094777991188) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647215) (lf 1117009264881107028) (lf 647215) (lf 647215)) (node (lf 1368201) (lf 12483739702) (lf 1368201) (lf 1368201)) (node (lf 8634004080183119200394) (lf 108861718052886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507191877809) (lf 101165405372442) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516339626131) (lf 8486313005409049673752) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 136355146842232) (lf 12953460911) (lf 12953460911)) (node (lf 8855378520966094717072) (lf 7969714090555602108424) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3162395) (lf 1071950177185366058) (lf 3162395) (lf 3162395))) (node (node (lf 7969714099905612644488) (lf 126454038577176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622837) (lf 1117021363871088712) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454554264) (lf 693631312992616460) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3490133) (lf 122052770775108) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 102266795638795) (lf 1122313) (lf 1122313)) (node (lf 106113677893777) (lf 1117021361992040492) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035937878814244998) (lf 1917146) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243941) (lf 828747003898052630) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7600842271574581133446) (lf 1785991) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129205167022243) (lf 1116992771199778870) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 14899675230) (lf 5436465227) (lf 5436465227)) (node (lf 25233924200) (lf 8781442900588476366880) (lf 25233924200) (lf 25233924200))) (node (node (lf 7822230218758660702340) (lf 7379562404179991855128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550856883) (lf 119859653034048) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522401300) (lf 792708308187611144) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260715) (lf 891817192172601406) (lf 3260715) (lf 3260715))) (node (node (lf 120409073868947) (lf 8412580074508629049372) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356211743) (lf 9150593979034708475980) (lf 35738356211743) (lf 35738356211743)) (node (lf 1576312652513787934) (lf 101164465553420) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3539301) (lf 999913473465630800) (lf 3539301) (lf 3539301)))) (node (node (node (lf 352267) (lf 125356808634375) (lf 352267) (lf 352267)) (node (lf 11476983971) (lf 981896881033019444) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 1117021365750136932) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857655943338) (lf 101165136642070) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10805715081) (lf 15301640203) (lf 10805715081) (lf 10805715081)) (node (lf 96768634470540) (lf 109963645730888) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714443) (lf 5534689829625983565832) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 7674737335355692335136) (lf 3227907) (lf 3227907))) (node (node (lf 819742003734659206) (lf 8855355973274968883224) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 15705047104) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 972852292208853000) (lf 53332287348821) (lf 53332287348821)) (node (lf 3424567) (lf 936859785516154954) (lf 3424567) (lf 3424567))) (node (node (lf 86322065875085) (lf 1116978477548617756) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144030826654) (lf 1080980466318360660) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315872) (lf 972854492306014220) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p33739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e543bd47698f2a1da239ec7950e791f4e3ea87d28f7f1f543df47ab8faa1eaa3a3c7d50e8d1e8e3f787a28f971fbc3ed47898f121f9a3dac7890f691f263e587e48f2f1f8c3e4474f8fc61d3a37ec8030df91bfe401879680231bfc00846fd8dfa0042853c0eb009e429a10cc21906160f82834c05320d141ee088805120f540ce0439032a05b021c816502f810e40ba811c04b2045401e0839006897b022425e40af810602ba055c083015512fe04484be8573016c15c42e9810e0ba2170c08705c10b8e04382e285cb021c1724ffb810e3fea173c08705cd117602e845c82ef01640bb417f80b205fa03bc05700ed02a604180a8814f020c05340ad810602b20bcc05902f13fbe0428fee83c702140f141e1810a07820f3c08503cd117e02e845e88c3017423050138852404a7f4c05b1fd1437e1929094a1bb068c86c50a7a14e018286dc62b00614366089817b80b205ea86bc7770ecb1fbc3b2506581da4192843c22502fb01640be43e7a10e0f9a231c05d08c5435630590d3845217ba788d01b0bdd1e1e3e587869d073c441c08e828e6b087439a50d18a56134a39fc8010e7d433e11280dea19b05c40925063863e1a9a060c0c10d5e418a153c053054d1c9639280c0a197042427a80dea1930424863c4f701bd431619f80dea1870d0406f50c18f361c3285fc3b107311c0e38180c0a0d30c24834479d8f3a1e9640187a4a17b021c18980de8e3f013c060871f10021c34032800520d50d361a680dea17704141355081818242040b6439187221002260c089098142e602d831501bd42de1c08734812700d4049470181da13b432187008f5b1eb428c47298e52030285ac0c10e3e20043868064a167013c0c4816c8e0311e40278700a13f062484f50b18e3e0302831d063066d41ae83582a6a10f42c406050738e221dba033c04f00cd23260c480eb06061cd23acc5f911911cd602787350f961d64152800d000a41ca39ac04f0e2a1cd484347038e060aa2858c7250f0b1f8c3c250af81ba150a856c059046605e23ccc7f10f3142ae13c82fe8e431c8406050a9a13a1032853d09304954296388871ca14708b4850c31707f90b3e03f82cea13f013c0758211049605ac398874c8ea3020c07d82fd0ea142763fb878c8e131c243df509b8a8a17fa3fbc7f90fed1c9e39380c08f7320143dc50998cc22cca84bc6611ff141f607c907ca12b13e406f46fb81ee1bea3f6c0c7019a1fb23adc8010eb51d563f88754a1271d34388c7f10e2141960299064a123041c30a8270a11f036c200507f86da416e82d86dea02f010c80b5065806e018238dc8030e351e7e83283348ea301240534703a0fe1d5237dc0830082029a003c7510eb21bec381870d0f42001a391c72301811c06060871f0e461bec380870d0f3e001e0038064a11b1fc43cf508b846201641c3817ca113044480a508780c2000c0b5476d8e36200c3b650858112420e27980dea02b405406047318fe21cc2840c73120ff1fc439150158e4a40540b547718e061dc2003c007089d41f604182010fd91cb6400872ca0c3018406090610e191d263cd8748a0df41bc3a8507b842e05aa83cc8010ea11d0640187408f3720043cd507788260ff283ac7490499079604281e48e671ccc3f18756a0e705ac03090718e5a41be400870c8e57200c395501181124042836c7030eb141ae3ac80c10e061c9a834c2750549419e19990658182418e3b5906190021c7a3f6c047014d1c1e064840087f71c1c3f641e9810a07a21fcc3fb01b20fe23c0c0db07f91c2e385878085070a0414186d09d433a8473886411d3d1c2638487fca0bf08fc2ff505d8136136a82dc7f50ee720143b947058fee1c143c68406a0b3041c137505786ae0df282ac23507fa414e06e85eea0a309ec018504f8fa61c24826c7910811412e0a3904a900f091c204477d900e1df2825c35907820df2824c24108111dd63ba84090e0a1e32823c3bd208b0d640a7837ca087059c1c150418e8a1eee3fc87ba8e771c2439d47b78f6e1f0e40387c2a07f0f541eb836505c540f681b86d0a0771d1481cc7f90ee940de015802d0c5d40d604d8261040d40ce143831f05c540c62c581670aed40be18e82e0a05b0c6c171502b8966134a814c6dd0bfa15163fb87f90f9d14ee29d80cb0a89409e2c08556a04b0f541ec808704f20c74171502386f2045c0ac45eb885217aa810c08909f610a42604bed822605625f5d02117d6197c3358bec97d72fcc3308beaa0432f9c5f2866517c5407e80f8d9308e2362280fd0191b2e11d46c3501d8ea220043b5478390021e0a80dc0cb01b609aa80cc48708de363222dc05d08b5405e02b80ff035a01da80ac7e30e6509f606880d7006109ee13d827d0da1404e02e84fb08b5404627e84c0a01f141406f500d8da61baa805c0ff044a069c13547c590021f12804c11302b509ce06280d304dd09b613980c704d9401e307900589ee150a801c0d904dd400608283549fff0c6435245eb811213ec25e45e78bd6036c2f34ffd8b461b827fdc27f05c13fe636f8ff78c6a3fd63fa87d9900a1f627f9c6cf0d8e0ec415b839c8a4b149429b80de9fe316443704fef8246078a607cfef181e160c61a4fef8b1216545ff4fed8a92152c0184feb86621ae27f4c27f06360ae27f3c33105dd2f7e287851517bd) (ReplayFast.packedGroup 6 0x67e0cf817885570c241554a87823e05fa4f9d09d0dc51eee2ac87bb0f1919ce27f8673086212fa49ec93d150e248c09789f2950f04ac0988988927b24f44e7812d150d48ae408881b0262204a416d22b105a04bc418522b825a04ac4275179a2f21fd2820c08d208141ae24f906b094548a63e0855aa44f0e9c82b5225886e488e3378632a44348843e5c7cb0c6948863bb8370a43f089c8dd521d8966136290dc61d0c7548663d587dca42f12b426b5215814a0bfa820c1f920821572909c5ab22f944060448087220145fe8bf87dea4231dcc1b84f619ec20192907c089010e1b143404e97824e15626dbc089010a17426d8ce971b6e13146d84e97898e132474b50f9841e43e2906c1671d11482e044808309b1482621d8632a40f10ec2ab52058b3a480e09791fea40304c48ffc36f0ef647f63ff86e0a3f7169c2b151f98cd63fe21a5c083010e0d2c17f51f782560dba8fad1f310f91c9e34587c90e4d47ce044808523d547c62c28558a3df15643e0c36f0ef61f028f6c083010a081a8f5c5470ba547a628484a08e170e0c370870b0ffd479e2a184d6a3cb020c042825d040d478e3848558a3c33fdc36e51df83e23732838d07102d50a1614282870da14776368828707b1476e03f83010e4d1e762f780c70a81129e3ce84a69f77044484044e9810213a43ca4efb861a08843914ef99df217d42fd8efa9df33eec2fc8ef8a3b308b41e781e0a3af089c06f51d58452037a8e9cf6f08fe3e128e8c50308c1473e18982f7239b09e417051cb808a01da5dbc66f0cd62eda5d8c6650cd219845d851c98cd6471e31c8ff50dbd47168dd80df010a0f626d2c4c7098a36928e1c3fb0ff54706025815ea37f194415c41cb842e072a8ded0a5011d46ee043831d01bd46e60768060a36f1bf4387508180a24202167c275059d46d607f81b900ed46ce31391b18dae1b428d7c349013a0bfa3b6c76d066946b63578336a35708ac08d817ea30b13ec8c251a9845a0f3c18e83f6a34f0f3c81751a581f602aa8d1d0390f1946861f4835f07a5467e052820aa33b0c5c200519b8a0a3ffa8ccc57f0ab1465e3ec863487830f048cac14706f9464e0a783b906f9058e08a81e082bb058c00b815ca32345c42b1518f863a0ffa8c6c5e3097d462e2a38562a3131414352518781fa15028c2c42908b9460e3b087e8a30303f4055517f8ef60db28bec5470ac945ee1ac83d8a2f31f6431951778a8e15a28bac0a522e7076410451718d9618ea8b7c2db07b145b62c1916ba2c215628b4c61f0cf5459e25985cca2cb07642e745458c0a1514370516380ea128a8b0c7bf0ffa1b828afc31d07f945761238604a2b7054c2b451598c46188401851578b121b828aac5950ab2049c10584db04721424302434d8a8e173219ec33d0699454e370909da13a10228a8c26104aa037a8a7c57d0dc145360a48564a2970cc4178514987b610228a3c2db0cf945160db8204a2870b6c1e9514184f20b8a89fd06d0e89133628884cca27b01f403d81f7848207da836c7f70dc11e8602987a1211a41b489dc72300120a9a275c08109d61e5289cc08301f2037a6eec0ef01c603b46ee50c1889e430403250c78452041c863513783e6023a3c3c6250cf50f8618284050e4e1e1c1f05135808202a2899c22b02360782898c5c71fdd44be31286a2a25b16d430d474b811e1d2c126512b82420d640f051298de21bbc1375127880a084c8535125843a0e040b55123822a088c0fd81e083cb07840f281230b99448630c826ca23f089c138511d846205e2877c6a521de1a8a86dc62d21b5446e27b85ee8ebb00b408b811908c6191e323864d0da10b4613a830905a21d743aa838120d14466231849ca22f0c5c1aa506f885a10ac3684f61a0de0a9a741ce831ec1445627a845c84331e1410c511380b208c406f51118c1e09c2887c03508fe132c03190a50121068e0d18158a21b187c31d41cb8222072a884d10907f9433e02c90cea217038c01a8060a2130ffc883c35f07b144161f680dea01f08d480751038d4a1a8c880c6250d0143fe211844ca1fb1a4406f50fb822605fa86fc23100b2437a3a5c71b0e9543e601a81ef214d43de28290e2872b0e541c786d0a1eb1404231500f864a403a879c50108c143c630f8680a1df189432d50eda1260932875c50108b543a627a845aa1cf0db43b9878b080d43963869064a0eb1e5483a47ad8f2a1eb2871c3250d49438601582a0a19704fc1458030a1671a0430f862d054142c6118817c84f709ec150507b8e220192835c4f508c54066118811302ed2326015811d06fa0a82399d0690e6641ea402c71100c1200e083826a900341c4030421b84361e523fcc32507fd1fc6083853c8fdf044c0bc473f8e1a1cfc0e5439f8eaa0a921cbc3970d920e7a3f3c05320d51c0e02987028e030c0c380400780aa001a3f2c05d21951f8e10890b28fb70844464409380f6024a3eac48920310196027806480c3013c0304063809e018a152c0530549072e03e81ca839b01f40e6444f80aa113a047c07b011d113602a844c88a3015422842ab80a60aaa154c053055105b6028816c82d701440b544a581021292048c07b01210b4603f82d0894f0204253477f8ff21dfa39cc7f90e711d8640287608e8720143a140118fe200423cac80121611e4e3ca87928ef7)) (q (ReplayFast.packedGroup 6 0x49046884739997217cc1d4865d08ca017402b87391aca490c6c44cb98be649a239cc3a924ae197483984650752035c062873924f2367c93a8543112249ec3228cb891231a1402e805b0c7e196441182470dea224293ad0730cba49e46cf805b00ae35343228da31971367e23280d7018a015c6cf854324e9367e23283a90b86367a6d1c46b1af936166d1846b1b09367e02b8d930d76367a93dc05b00ae354a65cc685075241cc02e805b0cb232e293cc65d00ae49ec93c8d6ca4f7197402b81b72482366a93cc0570cba49de2358d628e73015c30187cf0fee1ce40ce92770dc2209a93bd2771ad206c469b5277836e06bc69f4893907a090444952759afa11ac6cb527189d61c32937c30d216d197632e926520e60ea493892732052495c937502988ee40a2939d27108ca035c0628059036e49d42368e991f72150c93592731df949d602e80d7018a01647e48e9f0a8649ac7809273831220a2938c4650752123423c924324df035c069805d0bde3f2a936c54324d71bd4924520d8dea09c2814c0d7241a3f8265cd0291209197632e846d08f239123d4c30f0c8a1ea232ec05d1971196632e86c50cb1492606980c52491418601a9060a4d30ea492b52679cfe0624771526580ba498e931848508da3dea931cf6908f23dc2930cf7524bf11b47b6525d8d820b2a92dc6e30fe61f0c2ba4e1b830a386a8bcd1790dc54966259867aa4af167c2c388d4a4ab015c02e8ca0a49f11949275253814a136a928c5470bd1493e1d485c2a49b11941d485baa49306ec1385247a1361b8a921c1b70b853eee10b8fbaa47f1fd48bfc77306d93f4e1c090149f0f060c2ff489d81a603140c082711f41226e02e80571aca11c46b6488f80ba015c68984711a150ea67e9889d1f0e223c44d8167075216b443183b324790ea67e98181113a0ea4284805d00ae12742de489b9f0e0ea4284805d00ae127444d488f9f0e034c37880c51fa6060413883a90a12017402b917f093a223a8bfc0d701a601642f78e6aa183003c00290c09f0f034c1d480d70bde3e1a7e9c3a91fa641ce9208f869fa722ac44e85b910513e8602c80571fa51e6e23f8f68889b1c343cd844c9f0f017402b8f871fa2122c6c54f8788e611c46d0489d913a0ea47c3924100ba015c6cd84731f95207e40f851510493e1e1d485091f3a3e8444e80d3018a016440c8f87078a0ecc138888f10c639a40b3889a9f4322741e392411f1922761d485091f42016402b83c71f3a49040e281c3113a1bc41399073029234a42448898a0e7226c237923e9f433aa47cec05d00ae128244ec89d0afe164c44d489d913a16044634f2da2fe18d2782d07306690ea692083a89d533aa478288c70b42226a782c58b0b1e2272754c81f1032161c40e43a9a4860f141d4805b1f3a3cb402c8ea911ae34a492180d501a6031492382711e0a06241d9881507020ffc7d04f9d8752235c9218f9d24920f1c694805900ba3a7423b80d3018a09c4735888f2497017402b849ea4930f149214f9da4860f1446b8571075234a40c69243248e0ecc02e80d300b63c9406a881507020ffc7ce5247878e490a694c05d00b2015c6cd8d290ae2362a921c3a92482016402e805b1f1a3de47448f170ae21bac36988cf0c863e4a920c0d7241b034c2f74f8781a6031402c81811f0e49040c68195241a3992920cf870302034c06280591d0e06249068ee89f0f060406980c51f0e483637882709f0f3e1c02c8057225f35a40c58d1e8753035c06985ef07513f4e7998fd31a0a016402b8fe58306347a7e9c0591e663e1e02b8d369e673ccc0c4818f1c113cce70c81851cc935ce0c28e8487531ba41d480d7018a3e1c6a0c6ed0a8521860c48eea8777016402b8d291fca35021d4d2410302035c06980c50b5a17bc79983a91fa60f1413843a981a6035c2f78181003e004c6b9815f07760ea44304d7380b2015c6b98d291fcb060c6884d7380b2491c0c78e0e90c3034c06b85ef1fca060406a8059003e004c1ff88611ae6491c0c792451c1d35ce02c80571a520e046b94fd380b2015c6a092471cd53cce79992410b5a034c06b85ef1fca017402d8057247a44bc90692431fa61afc165520d81a6035c2f7805924193cce92080d301ae17bc02c8f330dd248f4897920d90e6483446752478302034c062801f002606140c483c504e23884922c3bf02bd3f960c080d3018a016c02c8057003e004c6a88e75030a062478b8e291da6057c1dd82709e67035c06a805d00b618f43528f319fa63cc4792863f1e653f4e7f28fd10c823f4a7f2c6430c8a3f92921c05d00b63f7c7e386431e55490641483c7225e034c06b85ef0b72490491f512f81ae035402e805b0da6196c32e86ed225d490645589090892235a91fc05d1ef148f606a80d300b601641cb86d5073a1bc41af83fc90db0764102486190da091c430488f913a2064123888e9de30e04778523b82ce48ae7318e6d0c86399a416c82d245548e602e805900ae3a046b281891dc948de02d805906ae0e7291ac05d00b640c630e865a8f6f48cc3db9030a46704bc8cc507b8cee19e432a42a786061f9a003c007054d1ebe1af83d48a2f145c83d87ae8f4f010407b80768f33137c26284a5087a1e643d352318a061172917c6990c4a19521c8c32107211ea625286890f921ea2916c4310da1) (ReplayFast.packedGroup 6 0x7c181830d06123d2c8ec8f3489d7084487641cb83da072a14fc29f0422495402c805d1d3e1214749429fa4aa0a9c23280d7018a0a7c29e85431a1213ac261818f01d600dc02e86c1100a1214030870f0e3602446f44805831e00dc6f98f510122429483244eb81ae031423285430a7a13440c780eb006e017402686c10d76201418784eb090a3e9c938806089d70c3c0c780eb00ba01347e18f5109d64392684d25500ba016c78e84851e4d20167d884851fa90a7e92a82a7031e03ac01b829f100a1d3214fc5f324aa0a9c0c780eb049a0a9c92a829f03e6063c093805900ba36cc02b860d1be2184c0df8d091bdd0a7e0f5818f00ba015c0938059053e3a4c30686131f5a06fc7d58d098ade207214fc0c50026029c093805900ae184c0df856b105a206c21c829f1041239e2fc907291230c24167409183e6024237ec07f04ea1bf2406c03b01230394048479b918a15f48be88b28cbb1b2c2b44451a2e215a2153c46500ba015c32e8ea91c7e3494928879b054e490c68542a788ca035c062854300ba016c02c805709da20346848d471a42360c0db926b043e15cc3218d39054e355c35f86591b0a224447342a78c860c0c07887a108a2002c00782a6901b119427680d7018a150c02d805900ae108c2358d131a5606dc2b9926b043e350c6a986bb00ba016c02b86591b0a0134187864511ce208c4068451211a091439152519c7e391602e80571c9a39146bc4e4d9b46360c2338d969c8b361c23e8d8c9a4b38fc754805d00ae34946bc8d8d00ba015c23e86131b0d349632e8ea91c7e184c692857311ad349602c80571a42119c6924da388e2368a71fcea924a2184c2328e3f090a3914754805d24c6017472692438dd2490a928ce3f090a11fc722805d1f9149161c087daa1db062487680609c7f391402e8e3f1a5334a47d44e3f80ba39147b48ea91c7e0164749846501ae0314922854324a206249358ef4a4a301747d781b724ae1ba4413524580ba39147b48ea91c7e06dc02c8e93003e004c30a8ef50312494492b88270b52491292bc6690cde208c90d8820a4a33914926c05d1f5d391623c847308da3ee4754924d0c2a391423c846d2102062477e524d9c8a060423c847308da3aa4232805924ca49340c48e98a49b034c062924d1dee106c138524d81ae03142a1926b1df9391602e92631d5211b423c924d036e3912926c65d08da11e484092418ae62072840c0591d31416e309853ca05316ec1e385bc8f37119475480d7018a016c02b879b0c261e9692e8542894b1e94252479b80ae1e6c814925f1acd40a63cd847311351e6e02b805d1aca1e6c7ba4eff8e12155a754c7391dfe3aa27e8c4ed009a087c2b9880b1f8f03b4181879521021c3400180609dff396c77f4ea980ba015c814924d0cba11947e38fcb1d5206bc82d805d00b2015c9204fcb80ba015c6c74fc78cba017402b8fc71b120164693857300b6353c6ce8643119e196435d86ef1fa13f1e32e8fcb00ba016402b8d231b1a15bc37786f31f8d493e23a84811af1493602e80571a16343c23a8d12a483348c69d856f0bee231a82dc0570ada11d446385f71a8540a66b28d6908ea35b27e8c65d00b2015c7e58d271b3a15cc7e34fcb8cba15b446b4fc791a219c446a4eff80ba39267248fab091a3eba724c4831c91396e236847908ee3ef239cc05d00ae1ce43ea8eff1cb6361a77fc47508ee365a39cceff0e72396a77fc05d00ae407c6ce4e5584ea1f9a686c4770e7311e42398fda8cbb197439c8d0d00ba395472d860d1f9612347e84e5b80ba223a72ac47308f211dc7f0860d1fb5392e1bf83fe9a1b1ce402e80571a1a407c6c6805d00ae407c6ce805d00ae407c2378d969a1b197439c860d1a1936566c684691b05363e6c48d7f08d636726c5d05b06dd343602e80571b36362c23a8da08e73197430987390cba015c6868d951b42182432e4cf99b1e132467c47af83b21eba6cac05708e218246ca4d0d8e72197402e80570c12362a39cc57d0cba1ce402e80591a1a11fc242846d1c9616ac2d48e551f8e3a6c3058eff0312209c92d881c9cab017472a4e4b88da121423f805d1c9639563038fd09c97017400f801324c206dc1bd815e9a1b19743048d0c9a53122c7d74d0d80ba3eb423984790c263f7a32ec7391a1a197469483a908ca015c92192771ad934a602e847324e6498a32ecd0d0cba11e4814465d8cba035c06988c70bde34a2688cd110dc5343632e83a911da017402b8d0d116a16649268d891f5639262428fcc9a1b392439c8d0d00ba493c0db92629c931ce468683a908ca017402b92431ac9343606b80d300ba34347e592510ac5343632e83a91a1a23b2723d2110fe9223e447848909163f32447cfc5091a3f2239cc05d00ae1ce4685888f1c8e122c7264d118fea1ee42af488f8e72223a686c58d118d223e02b805d1a16392c06b80d31c9a123472486070bdd1ce639c847308f211dc72c8e551cb6181c920473980ae3444232888f0e720ea475485c31a1d1ce602b805919fe34346808d9f0e72343a6cfc18b0ae22072686c60b0c1e343c2378d0c911f015c688805919fe341432e888f1a0206ec687846f0ae2343430788c6911f015c6888059047206fc44787398c0e1ce265cc7090db9223e02b8cb88e73223c686465d80ae17cc32e87391973))) (q (q (ReplayFast.packedGroup 6 0x3943a54e4d846605fa464c29721951e6608988c8884b10943cc4e4b81ea46b2724c0531df51e7627b879c8ebb140c3ae480d8a1220326d1c4791b45391672d8e48976f19845db40e981d2443a34fc22f0d3d024611780908397185c0e5419f844a067a1c8c231072138fe32f86349be70c8c8df4df1846a1fe2049c0e3012537be1ac83d29bdb051c9134de9845e44c26e3c6752065367e18d8ffa9ab335646c280aa9b23012415042c985921b0a6c2c0190036360617180dd097d001e32280069aeb07642e84d7383b235c62e786cf07b1356606480cb05c600bc25f4d578a0a355618f80de9aa740ec1b74d4b8a2217f26a3c7091fe134f633286de9a631fdc36f4d2983b21ce2692c7631a4340e41b64d0d86be0e62685c12f23e13426366865a99fb1ae48e186e298f303b40034bb98d9e0e725d8c18f006e449a5d6c35907a925fe0be90fb038d0aae07e80ac800f4304003427584ea0aaa473c04b02c1231e2c185788c1f183c8ef8eb0916b26cc4bf843b1319226e33686670ce231e2447c0fb05fa0d52406c47309d520163f1901e90030f6417b90248fab1f8c6cb87d51b391f8e686888e8f53197c336866b17711e965d98bb117591bf601a86fc8f3703dc89a47918086044c0d0815a8e73151c2e7472f845e058a38ec62900611c6613f902c8dfb038c8de80608d3f13f42e485ec8d3b18ac258867a88ef00dc8dc444784620ffa222c27705710a9e34e80dd0d3d04de2c2858b0b22304201dc03b116a1624459403b8b2a160c4634011802204dc153803a8823016473642a788f211b4840403b80ae004402c8c9a802304dc222846d08e611e47dc84770076119439c8011054e11140c2813708ee119420882a7088a061409b847908da00dc23b810d0c0e1e6c77e444588ee0a9c01d8137088e060c22244a583fa02a2222c46500ae39342848739088a11ac69c4447802211dc09b8465088e104620885c2888f004423b813700ae393440e86070ae636042358da0888b015c6cb87391a85106e3dc87cd0c09104692083a88397106c924416d8d1e1962048c5c903c500462228477007606ec0c082a7021a04dc23280d7018a016c02b804d0e3a111c39781cb0e320844309853d098613440088d471aae33d418180f103e6203438d816c8023119406b80c50a7a13442618211021a015c0268423007e11ac00880bf016605b438d809119f9004606b80c50a7a134402b8cfd01ae031429e84c300b6015c02680111aa5072e09b8477088a111c397871d007606ec0c082a7021a016c02b804d0396104427384a51a8e34e46ab8d71060608440788fd2894b015c2358d4308d6015c6af846b00b6015c6a980f10422043402b804d060640541c08d748823015c3d241cb826e11dc22284470e5e1c7401d81bb03020a9c086805b00ae013401084111a7a352c6bd8d590422108c01f80f1060605b43a0871b0dfa355425291a7039634c2252c2eb05f644dc67b4411826e00ec23b8445088e1cbc38e81bb03020a9c086861309ce015c208879104221ea425280f11abd1ea602d80571abe0c0c6a9479180ae350a252c46501ae031429e84c3084e139c02684a502d9104606a80d300b6015c2358d471a72355c321821101e20c0c2088e4b0e051cbe397808100ae1e4426887a59af611ac6c8479188ca035c062905a8e5f01ec02b8cf508d633f20b6c72f02da1c82223c4451c8905b6223816c8e3b0b0c01d471980ae34e42358d42888b111409b847908da11dc01d81bb1df9111638c813708f211b4153818108ee119406b80c5009a1e4438e87a50a7a150c26186a9088a13447a686bf1f663f0427384270f51111607580371002119406b80c50a7a130c0268479021a034c40287e3088a111c00885ef1c011e9601b8181021a181c3cdc0eb100220147df4791826e11e4236805b1e3d1c6638c81368e5b11b47dc471d842203ac086906506061c34388872d20f21f8c224844722751c66236847308f23ee2307c1f303da371a23bc1371cb60a9c7e58187026e15c401d8127103a0f1c46a85990f350a8e206860502d71f4c3c8403b854e015c01d816b054606140c38d68854705ac09b805900ae347c23b8e8682d70a9c093803b1f42060402b813708ca01640b58d1f08e60a8c6b9416b80ae00ec1538185024e3e840c0846502d60a8e06b80d3018a185490685428077015c932803b02d7226c6b3403b80ae016c23280d7018a183c3d24011807601ec08682110122039438e87190e6200443ca82a302d5183e4739265026e0a9c093805900ae18543078d69038635ac2b6881c91cf015c02c92651a3e04dc1538127037a34dc6cf881d1ad215cc3038d6a900b087c2b9816c826f017492a9263026e495402e84651c921ce4275475b8662103239cc0d7018a185493644eb9a5211fc2428fc8859f08749374137826e01746654137826e1d6c92a848b059e0a9c075803709d61ce23adc5f311cd1ce602e80591d3d0a7e10890a6826f0b3c14f9255054e01747ba805900ba3a6c108810d031e03ac01b84650e720184876870f0be61cac09b855320510b3e14f9255054e063c07580c500ba016400981eb03e607b46848e9b1bda3b0410880a705d61d4400f805900ba3a6c02d8f211e9e201483290b70e1a3e6c3ad91d9059e3cea684d255091611fc926480580ba) (ReplayFast.packedGroup 6 0x4aec01881d5250d4af695e85910b4a2e6a95ec9770b1a264a95dc36506ce00c295cc0850106082295bc205041203e413851c3a386136295ac0fd0a854ace18982e2a56310cc0184dc787a6371c36852af8b12167c5d1508980a24222956c149255716bc2b552a98dae0adc30e8656a54f196c32b92a58a06116a951c0d9046a40fa942c2cd25094a8609391fea53f0afc32c529d8ec61e34203840d07b608e41e9820b059a022c17847758eea0db25f8cc8108762fc294dc5b920194a5636586569f6304c41b74c7d86623ec25decc5f0a8e4a525d7cbbd0cd619c45d74bbd98fa19bc5de52998db61be294bc33121cd4a562b48563024e15f48ff529383f6078a948c047014d17d62fa8c5ea51f09042ff45f58de61bb42fa4fd5847e07d22fac6f50bea325c2a385cf1a52468c50f8c6d16fe07242a3927b1fa94a362b481490b854a2e36b86290da14a2605084daa50f0f641ea831d05c54a161ed83d69f53121c24084751f514a0e36683d2a503136c37d849ca137426c370527f8b1a30c27facff50db907de04681f6a4fb404c32c527b824e15a293cc35f07e60f4a93bc5af0ac949d62a39273809615a2938c35f0daa1b42937c3ff07a5315e3308c56a4db04bc2ac526b8b2610e42ab5269858a1b0a4fec2b713f949962c18c388beb17d462f4a2d945a294c0b38938a4c703e40535261825a251292fc6c90d9a19522afc55f0fb9452611c91488beb17d4612525da16e302292dc5891505495e1af92558dae0e7270ec5830b322e6a6b8c6d724a9342e2e586d093e3036413445f5a05238744f884ab0bea1bcc9218a1f03b235cc2e786cf07aa0c7417180190042342c90f8205024e35c2839d23f0dc1342e04d820720e608223e0c7c11a15494618f83d2a1870d4c8614a8f8b062a3a4f8c9f118493a7e02480ae93e327c46b98a1f1c3b2ac43768c971e4e1bcc6364d85885e48b26c0c65905761b0a4f8c9f11849356627f80de9a1b0d7c1f483d493fb1b5c68649f18dda325c4f885f50dda36046c28d5915623a7c4fe8e1c9d3f07641048e9f2067049c8b549f193e240a63768c9693e317d46c08d8503d627c45584d81805600b46c04d859b0a40cc25f827904f902a602480a88beb1bb42fa8c249ae340b48b54c6b8b2a45aa54ec6610db917d62fa8d7124a2287c3798c6b153a04c4814916aa4ab0adc32d52518bea35c464b8a1f0b2a4804558524d81fa02a22afc7bf0abd4926218862ea487153c0ef85ce9dff3bfc3704f4f88763d3a920c6610dbd3d3e0988f3586de15762ae877893e327c474fc6f32059387664b89f18dc227c43fa4a13885213ec25f49f18f7215642ab8131142610ec4f84d7183b2173c6b8854f085e0b5c37a84bf0de6032c06d827d013e0824103814504e117d67a78d730de617d479a48e986be0fd41e948bb87a608b40f145f59e9e35c40ee81df095612bc2fa8089117649022facf4f1ae21bd43799243002609cc74f924909a223a42fa8e1ca4930d1c17f4e1d9ae2004c74f86ed1c3a134436082fe9c3b09cc02e80571c3a12742dd524381123d3c2558d7103ba077c2579241867a0bfc0518289006148a62798542a44f090411e89a4a41b3fb42b151df828200c28ecce470db929e6335866f14f1474e36a83b30dd527b6335866f13d9470e26084f309b546fe09e90cc9def3bdc4ef51bd81b60ffa8dcc4ff0d85249e1208926977f19ac3368bbea35b0eac1cb51a38afa158a8bac11502b1455600888aaa277004445351378ac615a42d78158a26b2f146478663190944c611683fca24f00b400d815ea21f00ac0f450fb8b06165461850ed824e0dba82dd05b0dbd439629680dea19742a437050b78b122fea853c25101bd420615b8658a0e709640af50658862130282dc7f50ffa1ee43e99154a0771efc3ee5033886218ea816c5952053160c61950278b0616645cf501f87364056115811b03c53fee08385429fab44fc7584fd38cd61ad27e5c4ff0d4527f62c189fc8abb1efc2ae4f4f9e9e317a7e1c3f507353f0617b82ca9f7f1b4c32a4fb7826204bc4964e578b2e395a7d9c5890b3e2e3a402c1311f651f5640287d49f6709047d8c36f2346103279ac6ed1e6a2a5a6a9cd5303f13e6e8e98d689e9f3d3c04484af014a3ec47d982090b9e153c13c804b1f353ece7d884af03ae3eca4bfc97f03893ece044827905263e6a7d8c0a5095e022416981d905ae45d410385cf0232067c36386cf07aa089c20b8fb10026016c0af81af073a0ffa7d8c04b00613eb606c82709f4f10e4813441b8afe04c4120841b23313e6e17480d500613d3e5588f4f0dde30947cd8131143d3e6e621916d192d3d3e6128c6d143e04c47a74f518b2615fc5ce4f4f98863d2e3e091989e6b3cd46124f3b8b06480279acc9718da287c793c59524013c7e295849c9e3b088c06f4efb875a0e5a426c01110993be63fa86dc9def08fc4b44ec1826248a2451c0111145226600888989c3b016402b81bf105a3872758c24103e92ff62c38bfc863709fc18d82e89d53124432c4e9f822a05825c0c24117013a4e2c985950afe2e8272bc5930afe25d2729c58913093946111826e9c3b387c72885f91cad17ee18f86a28beb15f470e85f50bf63be42aa8e209c3b38747db85f71ded38762aa8e530bee387272dc65f1e59145e07785168e97)) (q (ReplayFast.packedGroup 6 0xc4e18983190cf94e6e18982e0a607031c9815399845605e29cbc27905cd4e561ac837c82ef08ac08d8176a72708b40f44e479c8e2a6a9c8cd0f10314bde1ac92f69c1b03741704d0fa722387c68781891c194e4669f8d27031e39a269fc183030a34fa9c7c31d05d14e3621784bca23b0e7488e8398a68f031c9a3538b828e070a9c4c3250d4d1f6e7838d9d1eae3aac3ed8f2e839f073c102822502493eee2b98fbaa70f37b496d5385895e134a88ad11524621b0a9c1c54f03ae4e0497885d2a70317342e784bf03ae09f29bfc1d30b9d4df69b2814103aa049410281a925954dee7438d691e8e3c543ed8ee8a5871b5c9b486d0a57b4b0c95e5379873a4dde08f86d0a6eb032406383fca6e711c42458d64a6e31a0434982e0a6df04fc018536d86b60d74018536986c24da29b5c0c901961a9a9b4c36300613f1e0298fc6a6cf14343024963918215fc46b496192c2258a9b2cfed006205042b2536384a208da9b0c0a509ad4d7e367839895ff166457f4e579eca3d1c2028ee89737395c5cd535d8db21b429adc1d30ba54d665e2850d17e94d5e36a9104a69f045c08c86d0a69b032c06d8270a20b0d8c1cc50a784b2429a876c22707f940fe10381b104112d86138820296b702641034b578a9e173a54bc3eb220929460e883d6930b02641a482fe92c726145ad496192c2160c4b0859d12c529262c8898c92c32d5c2c889608b372a5c528859b0b0a2e82520cc27138a1614622498596c216144b749318b3216944c24025804a4d3a497c92f0b061674498492f949216444974a3f947e16642c18a40947f29242c68a3e96932d242c68b56a06b462c81a4a979802263c2c78b9694a325e42c0899a949b45046f747f7949a29442c2893685df34843b182ee80474d343fb8a9700461b843fa877321da40fa011c02315614d568d58204a31b19843358aaaa06b14a42b1856b0a92136c26982012022186a54bc7f7231a1fdc81a934d00462a5a99cceed1e9210147b3531183b2174a8c6d18d18bd479e3638562a31b4c542a381d9250e00bc8c65035a62a076469483d5250e0f6481a91e70bc600848dd52e184aa07ec8c7518d9a5246342e952d985c60c7c18986c2a57f032406383fea53b0abc1ce5197956619b453d503f8d9e15a274bd1cb0595008e3fb835902aa0df41db8022991b198c64640238fee0d640aa902503a20df496c92e1052e4ce401192be8fef4c5437b934d0fee0d6454b9197207d316e0b38e868fef1fdc602c6f326292d9e18b83fe94ab41cc55a47f7a69a4c446028b6718b6295419886e10fea1fdc74b929ca6a70f6c8a9535181d601929a2c43b268940fe98a86f706be1b3c0ec91650ba617942f18611011212fc103903f00360324055519786be0d641b386cf262a07648b285d30bca022481f80d5232e184497a534f802a057c95c534da686325a8f3c1d123cd4d2e294934980ea16d42514e978f723a5a9a3c0cb0be14d1621c8b8aa6871bbc98a4c31934a164461853418b124d027c3cf871fe14d062d18994a16f43ec85b533f82ce32f299ec0ab040d1c76313871ca5df18a4977533b83b20f527fbc591135d3e1e3fa87f30ffa1ee43e187d31f0d2a763308ff715394afe1458297074a4afa99cc28b266f3fb42b4533585160a5c01853338dae0adc31384550cb54cc61ff832506421962997c58918054cb68398ab0a657049c8cc4a97a0e62a5a994c075093d478e8f186e2a64f0d4c29c86c2932716742c18992971310ec21c8b88a64b1ee48f853238142082a73dc3311cf5465e0ec84af232e4aea990c12f06dd4c7e2bf9206a63b0efc375531b878e1baa98cc149262f16c42b2531598be4c543679310a3bb4774943531583b245942e991e725a9465e0a280a104111fa68cb87e88af7059c2bd478f86623fac3c78406a6271dcc39b531183b24092987c45308654c3600c802b02bd4c2e0aa820aa61313fc6c284c0a1cb147c8724551805e15428f5c1d923d54c1e8378462a5eb081410392f3808e057a5cdd2f3171e162c4b94977a5ea2e6c2c28976a60b4b542e9478f87f61e3a981c0db0a794c0608f817aa5ff041c13892fd81b6150297dc01111493e1e8f88f870aed4be61de9194a5ef0ee48ca52f58b02166c4c952f38b0e16844c252bf86b24b8401892bf01aa0ffc6f74cb1825e32c28c7c3d9231e0f528a2c3310d691c9609787c0865f06ec8a2432b865e0cac392503f87fe40fa978c4fd097d4bbe158865aa5db196c975c2bf093d2f462c18bd0a5d30f0c0e352e7848e1032972c12f12f14b8e102820901f202aa8d8c61d23614b7e5f0843517554b762ca85990b3a25da951cfb30bdd479e06692a29f6713dc25584d29d27020c04480c301a2479a00ec085003a4b1a608cc111d263ecc96e4fe19fb63c1c2fc8fe0a59f4aec1e94e1d98223a4c961898f026e3002608cc111c3a4b7a95fd2cf257d30465fc8c110b1a2e42970c085004e4a1a39ace871e2a35a47a38e331eca0c341c0818501da1cd296fcba90b0230da96ecc010b0e2e5a96dc179072d4b660ea9024a5af188431d528da51a158a96ac4fd0bdd4b4e32d8655056a1a8a968c4550cb14b3e06a82e2a59b150424e52cba56e0f54964c22704094b1e1ea83d7010e4aea962c085010e0f5a961c5a30b12167c4ba52c18186033413891eca57f) (q (ReplayFast.packedGroup 6 0x383e1d6825b083d381e1d190569ad703d427190669a8313448c34cb180b24b1c08d803098f319143208f7a92c70c0c63c490985ba0b4c98a48a784460214083908290b3089c83b45fb809e42d2172c6ef1a810a1e17282e1050e19ea1e2c6770bf50eee0c781891c0d0ea678a83811ec906fe2eb85fe835f21640d781bf0afa41ca125c625228d06fe46b8859075206fc0d780590496059c008891b115616b465888c084970ea40df81690496246a1d7c05907760ebc71081891c1d0ebe0c2818f1cd5092e43b824b07662272125c3af04950ea60df8181035e007c009815f123616b48aa424b80b601641ce835f111106fe414891b035e16e48aa41af91de016402b81af037e070c12583a91052162c8b843a980b2015c0e188d5103a1bc444e424b80b2015c0e1824b103a168c8b8424b80b2015c0e1858922e220a20dfc1af00b2015c42c824b037e08e41d483c712350ea600888ab11ae23bc02e80570b121b843fe87d31df5092e46b88ef01a6031402c80571052162c6878271078a246c37087f50f7248cc460917d11bd06be06b80d30bde007c0098859114e092c0d78159111234a446f41af91ae06bc09383c723fe246a0d7c8ef00ba01642c4858b123620a41d481af0ade15b42fb8e668497229c46b88ef00b2015c12585890b16246c41486f1029209cc0e2424b91ae035c06985ef1212092a453c8d7024e23bc02c8057003e004c4b188c102c2057c8cc87bf0f721ff43e688a7038a08e448485fe914f035c06985ef01aa2224370891b0de20ed446f83ff22ca1b9e0ec86018d9e0f52125c05d00b23a247c685711ef105a647786c70dce092c0b48601263220a42c588d68c0323bc4b186e682d3237c37388ef0afa05a48be896282d305a4139824b0dce15f402c8057003e004c0ac83c70389092e47786e704961b9c0b486c711de18046b588928c0321540b488ef0dce15f402e805900ae39a413988d50b0e162c4538827037e049c1b7940b0ef21f4c300856f0ada399a734c6e70d8e35ae46a857d11de23b42c5914d104d1b9e46b8d6b0dce246a65ec5731979242602e80591eee15cc74346e782d2225402e805b0da6242400888ab0dce16e41e38f8f1eee190c78a46e78daa23bc43b80d3018a01641388829048e059c73286e71cd13bee8f486049ad741cc42c48618d8e173a3dbc3b1072d1d2607a840c8bfb3a244308d6a82d3237c477940d02d2092e2c488d682d3035c06985ef281e2164477940d0d8e05a446b824b10523fc43fe87d320be5042125d1550b5e4a848be416981ae034c2f7940f10b223bca0686db0806235c46094151df61b648aa88770c7a11943db86e128121fd43f987fd0f721f0c3e991990aae15dc2ba85fd0262108c0b484e101e6092c3a4844e9df73bec7c38828a82b1b1ca0a83e91111505606a80d308024594900883e9df7016c02c8efaa4ef052493b540fa81e235aa09c5a325b9503e444940d11de162400888ab11be175c42c86c722ca20fc8ff8127025604c4414940f118150464449165107d503e2d7917ca127424c031540d8de2246aa05c05d00ae47a2a04c5952135501e1e181c49e2f017402d8f0f0ae63c5aa02c1850306350aa01c6cd0d8a0e728dbd1b700c9500602e805b00b21b5c9e586cd074148de36b9236a7ff017402d8658a7fb451c16d928291db00ec45f857f11d9392e1838e4a87c3029426c419f8226067a109c21307c14fee23f803900c50f069b683c086770d2419d80de9a63010c03b47eb9a621faa9fcc35d06f94fce0839094a72316ac2b252dd825647fa65cc665197148d636b923526660a6c9b451719c6635a40c28e869f67032406586a29133036406d86a282df0a6414a86f322e20a6c146816f25ae18ec36585690282482c8aa803082df05bc37a829b0b8a3ecc00f805700b20314069815f04e2226489d801125ba4e427d9c16f0b8a45c49e386f505360a3490d863b0d961b3436286210c3e0b9c9f58c1127ee00c45ab8fb30bde036411993f320aa4fd29fbc0850112174a6c7ce451b1d4fd61cd82bd07414fce1e483f905723cdc7b28e8705a23c529f8c3890da105be8aa917105360a3431d86cb0d9a18849f5816f006209f49f7c0cd0bde36da0b7c13916ae075c09285d302de12ac2f753ed82e20e729f5d10d18bd4fa615f839ca7cf0d0434b86c2a7cb1b1c3648124a7c70d0434986c2803b021404380cd019e442400e53e18dae0adc95340f781ee02aa9efc18f030634729eec2bb072d4f6e36686c507354e0605592e30416088c1385171853618ec310910d051a45c43799380a7b3080c9ebd1ab03794e068aa8c5f27064e0413e803127ab03342f753d38b062e8a9e8c64f0da14f3e799895ca79b08d41fe53cb8dae196a9e4d0cb16d14f1e8869314a6fb4aec9be53c59a1e268a9e1d2b902924b029becfed26fa00c29e0c0c91f594efe11181e8a77b082c103811523814eee1b181e8a773089c10153b7806207549634fe5844e463a5a5c35723652d265a485830b322d2a799cf331a6e3f9468253b5955e19a453e53b3889231229d8c5490ad14ebe347867ca75b367c93e53ab810a021c1ec510fa21e0b829d4cf371e8e0bb46f253a7a6d61b0a9d2c1e9040d4e8e11a83d4a743075409f8208a373148c8dc539fa23617429cec13f03ae08225abc1d716ad) (ReplayFast.packedGroup 6 0x320c337866918ed320e44d8c8d19054dfe2f2937e991b18c444d8c8ca447488c3378ff4a98b00bc17082e7063e1a72a61c62d295953060da8d30a97f144435954bd8a924f8283dd42703e217ac83d54bb8c760a6c8ac53bb8b721b543754fc382e60d7c7e151d58d1e092a87ec69321f945c629584daa25b08f44f94f55809601140e1426584ca44b26acc02d0036056209bc1371eaa16742d18bf89817022402d83231ab127de4fb8c0a9fbf022427e91d49eab04dc7aa8c369eb714a426d4f55826e165c6004e319d0a38c40c28d669ca7394c7ef86ad1ea9394e35586af1eb5341672989ad131e15fc4cd419386be4eea0c6d171031a38240c98d1e831b06340c38d049ca7394c4c989869ca7165472954b98d8e1b3c1cd54b78482333a72ac3091ca944be08490049c9f44bc72754b586be4b52a59c583240d4d569aa81bca39352cc5508299239152ce36394b318714b568b292d5262152cea599072a3931b1c61c94b30dc2319ca5a8c13189a1b1c61c94b30fea52dc63891c9087631b45f0902b23d2459c27b81d30bdd52de60994b718ce10ec21c8be1175614ac8158c6ca96f1ee42ab8c12a96b1b1c3648c4d166245948f592d5a7464b52a59c5830b1a16446098bab24ee26baa58c2350bdd52be16d8680a95b12cc34054ab814e032407e902b05c552a626984d9252703f4053510f8446443c9ca811525254ee636686c507311e5627182210f29475e19291d6976f08b49dc47a986321afc1aa47a58f4a2edc3d48bc2a94f0a9c35284ff0d0152962568786a94706a40bc54a185d60cd2a4fc6f70a85425623994848e3f042484a400980121c7aa4ec0090e054f461ea82e88c97192c32986d08c9319249e8509586324252a4dc1a921210bde13c82f705c5526601c85faa92f1afc2a15495850a0ba2a49c6250cee195aa48c4911c29523e328948d8a06118aa45c23102fd522636d85c2a6ef04749bb5487835242b2006c00d0549521607780649cab01fc72a501da03a0aa27b0c7c90f65002600080091ec1520e05384daa90301b42515267a0ae012c0ad4c098b3a168c6044e4f9dd234dc0c68e649c072d745ba8595170906560c68193032a380a721cfb7132136a69338d629b4b36947214da79b4e393c2648da89b4f132c2628da6a8ff08940bc547d83ba2eb277dc68f1df549861ec822d07a53ede7db926113a93bc67368ef11da917b636883cb0d0107862f693ef01bd048609081e09a63040c698547b9b5624b2a3cc47308ce360aa3bc47d1f8951d60aa92b8a8e70adc1655471828e4ae2489c8e3011202142e986cb122551be2888604a8db518436593f6a8d7160c2ac4dab8c1e36aaa34c5a70ad5519e2d38564a7df03449f7531b8b724c6aa32d17b1119518e881867e9dc33b840c48e7c89d711e42755107810e02148834d098d923422489c91328c302240438680a7ab03449ea545f8dae517615b865b0d9a0e628bdc087010a45eaa2dc6ed0d455166017802d06d14f7e2e993df0b99515ea2a82d7259d515601881df258d514e192867ca14b13fc8714093a14a024a8c6c0ff23952a968c68aa30cca2a9290cd0b90cad18e616983d2899f133c90c8638a8a30764686544f85b64682a26c4e30a2d4fee07793faa89719944d94c0b9816168c4c549f78b2a16744d349d393ee04bc4e954499832309c32f8c20a88f096c97454458cca19ac60a4c1f982e198460f544386820acc1654a93952604bc4cd54418b3a26524dec9bd025e2ab2060c0f5018150fe36b83a0a87b189433e4de99e323a2c1c08f669b8f0f446f48dc6a8774e641d0543987320e74118937902f11cbe2e9872f0b9950de16b83d8a86b15f48f05433808e00c40a080aea863170c2b1542f81fe09aa6bac4b31ae950b628284fd0f0d4e8e11793a2a85700d42fd51bf809e014402a8d22804f00bc013802100324b3a07bc54706be077c8df4041808203daa11c0492301342e68583d881230b6c1eb83d30d9a04840488680a75f012c811815903be0f520f8c625275d07b6a1181f103d950a608a81190b9d14be29784d2a84f1a3c3c35425810e0c7c9f9542383e607b2786cf5f0c863c32a10c30d0551507e2578432a6bf1b1c9af4eb980fe01f475c400789de001a757c0e300c9387e18f82e89c2b13d42304dbd886e18ca6d5cdab1c2a07bc70f41ed9b9207b46de41f183e23aba3f5c7eb0d71507619286a2a25f44bc0ca81891d0d506e01581589c230a1417041e5845a0f3c0f2430183123842176c2ed06020ccaa0cc6a30cad505e084853e8347044c0d1444f884e139c2275415818e036c29f53df845e0782681c23302f90eee1dd93df1a05030618380c095a728b40468ad31306059c5eb4a079e1e0e047af49e1940e249412389e0a82303fc1128270a81f4adc1128204a733046c9cc4bed80862fb2a06c04302bd1f9e07f82708f4305f40bd80c7002e01da007c4fb0852118a005c7a1089e002c00787e6a817502c5ba8971047e27a2a05d40b141e08f44d7540b848e090449652a189e21a328f4c4b30ba5461e4db8c1b0b56319a8a6c12f242142d61d58399073a0b2c1f7834f22253c160768f0500c91a5634a86569dff160c77f5083a6da00c409d837ca0ef0d643684f878cd64782497c15520ad1fde49787f69df7189432b4e6987e2107a710c4bb0b99))))) (q (q (q (ReplayFast.packedGroup 6 0x15c478a4e7d80b23a3c73e85711ec948f62d981ae9dc348f47704e8f80ba016c02c8e8e9dc3225406a80d3018a016c02c805707fe455437788ef10ee4e2c4148271048e538c77083811cc94e2ea9780d3018a016402b85b92716249a747ca071d1d54be37781aeaa5b0f6c02d80591bd154ae92c86cb22cd54a633e93149d5b15cc75655278d9e3a8ca92c2df07b1548e16d916f07ae1b341af82350ff2451aa3cc5471fdd203636883d11c211cb64068d970e5a3f228c9c05700b2070a6c6c67b0d020c7c7084a15863a2852580d1930d9e053c2b4480d901a51e46c64afbaa462bec2888b00aa47143428a8b0eaa43148c29981e0aa3f16b48c84f59825a51aa63fc02d003e2324a794bbf8d561ac47ac4baf975e31fc5df8c929e3b021478e40c189ca0302a3bc46b28ed545e7de8fcd08ce3f6a76cc0f51db1370e03d80811b85422603e90889ec319eca8f4ed981e63b62682c0cd22f60ff2345d5171ec2139418386af0d1504de09b8d049f7701f47dd4b4b88aa497a2b3d4a30acd052e0448b4b0295547e18d82feaa3b1b44751c54f0a9a00c274acf910d5e3d1a5a5c42f169536c66d88e951b6a132c75142138102084aa8dc22704dd54661dc841eaa2f1394357851a9e173c2c78086451da95456a5784ff228d544e6078c6f188a15fc61355118b86462a6afc0cb018e17ba6adcd5b1abe1abc6cb4d5b8d561ab46ad4d6b8c5a0b6433e4d57843e35aa5f1c2db05fd013e0c2804e9493160c5244bc983be2e1e2a78124879b021c6ab421b80fa086a090c22d079a0482071cb87179210e45f1400781c6001aa87c0c701b6150a73bc62b0c5a528a736c215043e39b2029c05100a639daa86c139040554165c48be495bf4e5482b83f895b32a542c18a8c95ab18ac25d8682929712e4a82494992922b544a8858312952b562c2859d15bd25264a48ad50b222b627eecfdd0d5a3d4aa85cc911932197c643550987f24aec8c753f1a6d24fc2a83c0d1097217442e9900f0d961a0aa82c5e30ba1540e112817e80c300dc075818f00c1540695e8ba90b1625e26ebc07f00f6375aa79c3a520ad531e2a4854b2669157e21d855f24112e8695e899b1742168461b54958d921b3432b4dbd8cc636f28cbc54b02b126a62a589a8a19b0d8c8664fb78b5e462a781c5110d713b7e27c854293f3283c2ca89f899ff13fc25e418b831633fa76dc32507f9390e7db8e4313f204ac5464e23805a006c0b04b6f8026007c02b8b6e97031a6c3c34b6f82c2070a545c7a51f1d274e14482930061250e4a189d3025a04ac5454943931e24ac098894294f329e48cb4b379c4650147364b2d965a3b6c3568f02965b1ac43558ede94131de439d87d3033a122c30249a98146056235ac6b516de282411e89a8962f26ac4b68241125127ae6378b811441277648f89dd048e27aa4ecca6d162e2cb44ec8f27166d285636486cf292927b64f68a14a983139428b54a3827a053401843e584420f92a3cc47128f10bb607382eca22308a48884931805624c281ac5a72069526e2d794f2874f04241d342658a6e09929ddc3b527751ea608487a8a8230894a4d4bed844a528a0d0c1a117d93abe01a8eae834f069ca084859862e21626a0c4f31a810f1627f83c4803b00a400e5383892e53029bcc1fb298d3eee2768fba9a7f0d8c9bc421381e2084a498c01727051e6600b8798830f061c69f401d802a00722cdc9310b35264e2ca8992a5170d84945531f885615a293dcd9f0595355633d86810a063552222c4450595129607c84a4a0a3012c8285129a3160572892c257083d1cc6016817a801b1cc43aa800d22490f9618883e499070c7c33b91408edb039c3b6808e97731b1c5dc472784421c9a4f1c6c50d9a320a4b5c15302821c72493d12912fd1ad635a823f048e278a35ac92712d51a1e93d91fe865b0cb434386b485470904151503ba63e197c81d9208a3bf4b5c31d86cb0c4615a48ad91dea9ff04b465954fda9de155a038c0710132042aa7dc547296953e62d6918aa9ef08a478854f58a8e49daa79c14d0acd53c615b91ac98b7164462d54efa07618ca6a3c12d1a8e51aaa4bc3230595410621d812d20814186a708fe907a53b867708d60809f01ec02780e320c10e9e27c949682970e9c841814b20ad53b65ae813113d153ae0ec92e297f3189431482e88a6b16fc29a85c0973712cc397854f02b6011c90e4b91980616744ce4b8f8d0219ec4c3c31f0d4924c64c3858d1261261e4c385910b3a2e3a4c3c9730b0625d24bbcb9b12ee2e444c3858f17f153a61d883a502b9539e0828270a8b351648374c8d82ce3232a72c1d9250d538e7668e6f03123512a70c3210571537e11683fea9bb52b436591e8a9b74ee432b54d9978e2eac2c48ba29797436c3404283856e193c324828306d12e265c48b95086e2f2a958c15325610a7e0c4829ea9af1b3431d54d58a8e12cc3978568a957187ca56921d04f2012417d94aa9af735f42638d7a9d2b36c474a54d3a0de116a4f8c0c913e153461bd91c0a99f03e4056509589e612f2226d09509c21132a66c207008e0812a65c04b009208229c4c0c3019a09ba831d06327120f4aa64c11503c54936023924ca98f045411181e2a6270d740bd4c8d8256065c989836e990741bc22f4c77a81609b4774489ba6da1b423d2c7a51136) (ReplayFast.packedGroup 6 0x2354449923a8e2715d48aa85a711de54c401d83a5112a034c062824d04d215f414c872b04821c4c84b886e8e57425c41a4713912a016c02c915307b63bc433088fc8e0302ac101416d80ba016c0b6870122761b4c32d862511451c0601d816d0aea180e48d8535877e48f20b6c8d7002205b44554273917a3f4c45b416d8aea05b429a83db280209cc2be88950dc21ff439d824d01ae034c062805d00b60164414880f10ee059c1ef86031182169c47782710bde091c0cd8e631cce39ac38090ca8c07093443b88891052059c37087f30f861fd43dc8f590aee20fc2eb916511bd14d62ba857d0dc21fcc3be86db049a20a429a904310ed14d6126805b00ba196401d80d701aa015c1d286d72a6243bc29a849c82db016c02e8d090aea09340b6882904e6180c8d88ff911f9180e06a80d300b20ffc43b81671d2105b606a857d02da00ec36d824d00420f6ca0083c9111237bc14882e282db016c02e86590d0a342444a86e10ff60fec06a80d302da18949e583ff122e45144239143111117f699288288aeb004492588aa8ae305542b5424d849a45520b6c05d00b605b2205c58921350fde02e80570b5e127a1eec66511e90b3e335865f120909ce36586c700ba016c32d424d80760ef412681ae82d705ac205424d80ba015c2da849e80c716bc0a79192807717f44148063112a40cc12688ef07ba22cc01d91570ffa1f4c16783f710620904139928e87ef23bc45991570fea1dcc02c805707ee06f4093814706de213a1fbc1b107ee213c9ca887887ef00ec83942cfa0660934477806307ba22cc8ab87ff0f261ff43e9803b112a17f402e805b00b2015c0e28f771d0e35a478a82390ae6180c07782cf08110f768aa80d3018a016402b85af232607140a4826e80c73b8448d85fd1052018c477824da2aa04d62da80bd80ae01640e2915500ba015c30c84a080c7225403185fd00b2015c2ca80bd0472090441481bd026a049c38440bd80b2016c05e839707b616544a440bd8b2a17cc03180bd049a0f74428940904e6051c9ca887a84e717f444a805d00b6016402b82731cca3b947668d371fa2432a1eec24d017a16542f988950bfa034c062805d00b6016402b880904e220547328ee51d9a34dc370838128121ffc276821f0f263f1c205424d817a225403185fd0472090409ac05900ae2074428883301d3051c0de40bd8b2a17cc03185530bfa3b8406a80d300b2015c37087f50f72156409380bd047206f440988150b7e4e5474383f70ae102f62ca86e10fea1ee42ac8557007e049c3fe87d30be6018c2a985fd22aa3b8406980c500ba016402b94090c0a15d428493fb09361c3c2df872b037a09bc0f580e9026a04340878daf03fa397a031c8951dc245542fe884b00c602f2099c2f906a902f61b581ae80c704cc098812708ca016c02c85f30e6a15f42da8827103a1b843ff879307ba175c2ba88ed00c63c5c737406380c61c4c3a7880900ba01643a680bd09da0934740889d081123b607580ed21951d3603187130e221d3c7248409042a09322bac05d00b2015c68f85731ac90f762be86e10ffe1e4c3f987c30be6015c2ba857707ba1024203821101e209343a6871100c6327a1eec8090be6016c02c8057009a0f6c10e889d072e351478b88150c16181c1ee8ecd1e2603ac27090748e6b17cc2329193104e1cd440e489d80b601641ed8381072e205239ac05900ae160c3708e871ad21ffc3c98735042203ac849824c8e6b016c02c80572196102419483db0e69212e1b585530bfa4554770801f0026212c4768c6b11de227440e815f0b0638ca44ec05900ae2272476cee122aa17f4425836b0aa6016402b88d5104e07145b7825d11da337244ece8f0389212e2be916b10952156305886c9097235441385b51e9623ba2fecee1112a017402c8057003e004c0c085fd209a154c0af818d1e662274305884b10aa23540978e091c5e15cc71a484b80b2015c0098181003e154c0af818d0afa4274901805700b2004c0c0801f0aa6057c799823900b6212a84ec05900ae004c0c0801f0aa6057c0c6857d0dc21fd43b99321267e2142425c84b10a20e5c7f883db21394136770891b0bfa455402c80571182413472795318b4e06ba826c18122aa035406980c500b6016413885a7209a0dfc1ff932507530ea474353258b22235a826c87701a603140c0805922aa09c42d3805b1772158a4a4d153112917f62fe8949118139f61ac933a9293016402b89491c9e40cc73e8fa0a0673b8448d49499dc2252446a8ee10bfa252445f9033024e08e444a805b00b24c940b38875072e0f6c82687bf23e14c962c28239032e4c9439b494992920dfc06980c5030209a481981fb01aa0ffc5d68888929306048198127047217f4770889500b601644a4839707b6454c2ce859111652526434886712921c22819c0d3018a0604138805900ae185c0c645fd8302455406980c500b2015c2fe827104d2169c0aa818c8bfb4554770889501ae034c02c80571c9e3e8491c85a702aa23bc1238e65206623542b985ef0bf940ce02c88ef048e399402b8e4f0afa48e402d94e32a5e40cc37087fd0fa621a4417857320bd54be1c091528e131b84384946aa71705549a9c5690d9e0df2819d353072d3a3e12e8b6e9cfb15f48194a0780b2015c6d445719cfa017402d8a070702)) (q (ReplayFast.packedGroup 6 0x237a0cdc6610cd6240a0c1c1350afa004405f800106a2229414c8f87113d05b60008351053223da09ac1350afa41cc42641358b6a06ba05fc0bf0269057e37b81ae826b02cc0d74129916e22f471f88b8822300041dc813481d304bc79a40bf8002016c02b83b7059502ce37b80008017002c1be408f82ce36c2026c00100b2015c12d80e88077023417a400b8d9e1592000c24d105214d48aa857500760354069804d0b4e002c11c8001118a023c1d280b306b20ffc99d40b3800221ea047c24d003e004c0af886d10f500062ba9155009a169c46085b30aea15f437087f50f720004005818323e1002e01d85750afa16cc8aa804d0dc2169c04780010016059c43383a5247e213a047c001001616cc2ba857d009a1b843fa87b923e2061402e8057193a328430585731949002e2ba857d0b66455402686e10fea1dcc2d388b300164c84428404d912a23bc12380d3049a031413880010b661b6c29a857501ae16fc0d7804d0ad2002c0598547011d02ce02e80571c3634ea005c00b000216cc2ba857d007622541d2952f10d1023e2f48573075d002e00085b30db614d42ba824d112a034c062805b00ae002c4778271048e34d40c28e17009b16fc0aa81ae801715d4000800b22aa169c2f985b302da15f4008889500ba016c02b804d030608ec0c48d49011e15cc37988cf1166234465c80b2811f015c02d8001009a06242ba86091aa101362ba80010a6a004402d808f017e04440c2804d0c123b4a026c1eb00b6182c71481fb04023ad46ea82170099044602d80571a6a182c6a840bf8aea000400591550b4e17cc2d9816d0afa004410f8573119e22cc37087f50f7202cc09788510532425c46540b38bba1f1c84690ff0ab5023e0f5805d00b6015c6a48ecf030a182c7138f2503f6080410f8eb31ba20136088873f1d5d002e02e805b00ae002c02684e109c6352479281890c163b3a026c05d00b6015c6a68f21031213b4768860b1e55002e12680d300ba016c84886070016062476784ed1da5002e02e805b00ae35442768d488003016c02c80570002346401d8895009a093400f857500164552026c5b30aea15f444a80b30dc21ffc3c987fd0e761fec1fd805b00b2015c0008d1900ba39c429a81eb049a004406980c5009a004c731819704e2424430580370be639cc73a948501de1384386870f0e2e145c38d87b50986146c332875b011e0cb46d6821b094a3972059c05b00b2015c0008d1900ba39c48aa816d0aea15f4126801101a60314026890b0166072c73187f50ffa09c484887b90e76169c7398197117203bc2708037025243048db84230aad02ce02d805900ae000468c889522aa15d4126803b003e002e123818f11de38142d394d0800322542d9915502da15d42be80010336002c12388ef0b4e233c45c86e10fe61f0c46384ed0aed002e0cd80b3017e002c0b680010b661b6c29a85750afa093401d801103961ff439d8197006e0194386907905520dfc1e488830e160d641ed933b11b5072e2d9914f0ae9066e00580010b66093400880d3018a017402c819b039623bc1388e6712c63ff4854889483970004005819b02da22542d991550aea15f400885a7119e22e437087f30f86231c4b190ca833722542d985750afa0044121823b0e260022099c7050dc1002e00085b302da15d42be805d00b2015c6918133119e1b843ff87f30e7a1f0c0cc8577024e13b400541338b6615d42be819b0e7a47f2005c05900ae017469180010a6a004444a80d5018a08e4121823b00163954181830f1a36347469686bd0266082a000c05d00b2015c0008d230c8634aa000c8950396091c11d8243031e000402e8059197e112c46b400191de15d48aa85a70b6615f444a86e10ffe1e4c3fa87b90fb2104432185df0002001401c86370c0616cc36d85750afa093401d804d0e461d54152837f07920a642ad88b68bbf15d42d9857d0dc21fcc3e1801100ca1c343e2872b0bf6202c2ef85768e5715d42d9857d112a1c4e37087ff0f26180e1868303080d1046126803b00ba016400f94d11c15072e2d985750afa225437087ff0f261ff439d87fb07f614d40f5824d0022034c062805d00b201340098197033600dc0e58e6704e2424430585f31d363a7407784e3290a145c386870f0e2e130c38d87b50a3619943ad808f065a36cc10d84a51cc1072e01d85750c86072c20845b3a2aa15d4301803a8a6b45542ba803b0b661c4c29a883c8e2709342d98811106605b441c871301a60314134803b00ba016c02c8735105a1cac1d2923b105d1cd62d98833049a20447f887f50f721c4c8f888308e570934408805900ae063c0c18c9a8b670934389915502da15d42be872b11de16cc39a88271046207440d86e10fea1ee4a35882d0532425c41047358e2645542ba80d3018a0934134872b11de16cc44a816d00ba016c02c823d0e6a22e445f88b3245609342ba857d0076059c43383a5109e20b48ff4735912a08f438980d3018a0934134801f0026056ca7f472b8aea093401d85f3035e0efc2df471381a60314126826922aa05b42ba857d0076004444a805d00b6016402b85ad0b4e54c447783a50e2621cc41188cf120a059c1238e631a2e399c865909b0bb2258a389c57522aa169c477824d2a6216b406980c504d200ec02e805b00b20e943898875104e) (q (ReplayFast.packedGroup 6 0x1bb40f88bab178e2eec120866129b227ca0f2cb05174a02448c5857d03ca2eb453e805d20e608ea0f2cba5178202440f2805c854b1b341af8df10cf9079639c85470ba612e417a409180022f0402e8ba5115e2c1404884b3059e1b2c367868124b20b7c3488ea303ca077415290fc83cb2e945e084b300ba17440f282f58de652c2167cbc100ba2e9404888af160a00048f481dd22ce12cc297902b0a66548487e82dd0cfd0a96299824d812e135a11dc6ed178d07961ea8b0483370b6c94194ae8123017437986ed0121060e33c83d8812330442dd81e480bb00045828ba51782060c02e8547033649cc457823b012212ec2e492c6812300042a3861f24e6090c04890f122d2174c16f82dd1b8e14140ef80310d4a19342194243800207648f584bb258d08ee02e8ba50a8e2f049398183115e2c14921815f06ca0b7c1e9419b974a01742a38183178222bc5828bb5033612cc8b391e923d6077c048921d04760bd412680d6833700045d2805d03062f145e088af160a2e341218bab0a7614440cd82a503b247ac99d84b90976462c95d90d529990a965c68ba500ba151c0c18bc1160a02444f78a45011a32b4139c0af049b011c2b4419b848614ec5c68bc5175614445da8ba500ba151c58292430b9a1ce4677918b03ba15f4126819a84871bbc5da823b978a2e9402e85472346066a02ec18317822e94582805d047612cc16794aa847709cc11d405d960a2e945e0827300ba2f145cc8bab176a090c152818309660b3c0488a4513de1bc45a6902b04820cc4803912f198d0bd68f484b30d02496416e880d0a0a1b4c35242cf8dce4c42152cbc718223e1a121cbc1174a12cc4578b0522ce35d42e886cb13de07743409259295e2e8c16e8a4504861bc45a68241066240ac00093f30f52331a139cbc1221a2e8c5cc8bc5176a1bbc121cbc70b063e1a0e5c31301f60d520c1cbc1174a2c1412182a50a8e060c13983cf23d1060e5d282a50a8e090c11a81cb1756060c5e28b8d0a7614442b18bab17822e9458285b10bde25ec25c91eb13de3c4411f8ccc854b2f048868243046a072c5e08ba5160a01742598273079e4e7c8154273896652b433f862521ed090e0e58bab03062f145e08ba5160a05b45c6853b0a2233bc1218739069a490c0ee918b049b16c45d1901302f233a42b98cc08487072c5828ba5178205b411dc05d043744345e0416da2ce35d4365816c80bb2ed45cc8bab178a2e3429d805c83cb2ed45cc8b8d0876339a0e5c6ef0307060c2be8ba50396462c5cc41cb83064f4c5e341af8a0a17ba0cec85522f9066e7c38bc683072f045e38bc51f0e44345da41358002076409a916502a2549a02ec51100b905b625994ad03ca17420b4c427089e139c2534161972e4d145d9415f80023a8c7108030826b0d640ec8d75299645bc971412981ae1b42088c36706b2056206bc00121b503562a685cc81a704ec062c001266902fe000828b266a18aca8e40bd8fd24512059d5011741018e0b38cba80bb10ec672405ba09e181202cc0011ae6459416b8ea280af4efc105404d840205640ae81190ac50086000815126dd004e9bb8178802335ec67a400180221bc400040118022017402b849f0026000401086f70b7d004e0008013009a4e2c0af404d8022000402e8057076e54c424f401180021bdc00080bf083223bc89d80bf00020d4401083290022209440c881f0ce2167c67e4011802202fc0008415004223bc89d85a300b2016c1cb88630b86016c02c83a880270004009815e803f164496e4013817e00041a8802100ba016c02c83b70026381c14c837d1a12007c413891511aa21d447c8fa102ce0b3c209952d1d21007e05f8001076e004c02d805d06fa34249ca82991c0e05b400f84131ece54b47fc886e803f00847d08816802700041db80bf06a2035c06a801f246e1a9448d816d1f2e007c000805b00b246b41db80bf082648dc0b68013018a02fc0008343014e00844148057009a004491c8de7000e35b2026c05b00b2015ca714007861e001a00fc021003e004c0ad855300020edc06280bf0686029c02e805900ae00440268827108a20f446a887502ce3a0468f8daf006a3abc046870f0dfe39fc211843c809b00842fe80110042007c009815b00020edc06280bf0686029c37087fb0ffa0fec39d87d3009a2054431882f108621a403185a71f3a3794294808d10c9018e06980c500b223bc135905f197a48e2026c021000202fc1a8804d104a0a647c38820809b02cc00880210026049c00083b7018a02fc1a180a701a6016c02c805711de09aca7192390532281c211804d047e39946e4819d0c0a059c01a844c809b02fc0008351065220ec41a8fd30d0a19149ff88388043246c05f800100b2015c02680210772071420e80008043018c05f8001002600841a182a080c7013405f82990002017402d805900ae007c00983510786501c8c980bd0826096c0b08169072e0fdc818801125f6218c45086651bd1013605f81350306044447780010772018c2be832900ba016c1a88299009a049c09486590d0a453c3fa87fb0f720fec0cd919904e5066e4688fd3119504a614c800106a205b477c87d90f7204a48cc88d1119638fc467416d853200041a8819b02da066c1ee404d80020ee402b804d01ae034c02c81bd06fa1b3c89590d50b9e) (ReplayFast.packedGroup 6 0xadc1d888a712264ccc03a880d28e60c5c1d6888f2002233c0a4820a875b1b5c15b83b1114e244c99980c50759233e36d82650cd6544c36b82b70762229c4899333018a2952463c62b0cf521d60a1803084cb3214332826518f521ce1d5834f083d099613288a316711c262c8858313110e8636b82b70756229c1338913266621ec2da80750d9620440e34265874230fa09ec13d04c90e8633883a100b915e689983fd0b9e0c9494a43a190ea21cc4638265118a0e844ef8a73003e25a21d0c875118e21cc13288c50e12306c1d08591136d0e8643982b70dc21fcc3ff87c30f26233c1ed91fb0dae1b2c36793cb0742110c0b28578919f102450c823d136d231615b86d706ae0e941cc88c50739232e49e916a84cb4ccc15b86d712260ec403a88a728e6203418b8355268e099218bc6d7062d231e43a8873027a231c3848c1b1193169c894917c8e13154c2c1893d0e11231e09e82b70dae0d5c1d2839d1156231611881790226415a09ed333056e1b5c48983b10b6a01d4a39813d114e031440688e7038e400418bc3170632536a453c36327d904f62a39213027a204243ac8a710ea3212453cc850ce201749998873114e244c60d85a718aa22fe2a391772516054c29248a7914e22e445f48c186be50ec1ea48bfa40a2aa2453c8730dee26dc338887300ba1f961d8825d056e1b5c48993330b6a01d40e381c528e6051409c81730a2e1c7401890bf2796195c13c8325114e115c3f2910901be186c0ec9346917b075c5c348b98dae37b41ab891318fe0e9415b911c90e721cc64248b780ea05242d79446911349d413d43ad8dae096c1d6807528e60d0c43d86cb0c5209ec6c88145041521ee1d6807528e60cfc15b887b111122ce194813291570adc1cb86d70732441448993330a2e05e403680d9018e51cc406835490e721cc59c48a792264ccc03a947326ea0c5c42c90a306aa223ca86880c90e721cc94c83e90cca228c3d78c4e914b4d044db824722a521ce4398c6691470fa41d589fc9143012c0ac487784da3322439c87319091e5612090cb0dc235a43fe87ff11da019c3e987930e1a18149479049060a1e52439ca191672199443983a5113e31ea439c6650db621dc3d28aa310e622841d888a291432284451d413136122862d78c3b0b12337243bc87707622aa4a0989b690ef2ce44fe83f50dae0d7c15b839d0ce2017443b8c810c4a004a43bc9fd07ea0fcc36b835f056e0e74489817100ea2284a398625279621dc3f28c1b0b5e128a450c2b712262224365871d293621dc60d489f852e0a441af89130dae0adc1ce8799018a1c7483793ca913b04ac504836e91374ccc15b86d712260d5c1488399073a4dd4899823104de0ff4850832528e6420437d8495018a044c6d5489582260e72444c6d70cae22249e54893a79641bc9f0488988ae1a8a43dc9130dae0adca398657067e0d3c34c887b07e2037a441c13123dd21ee48982cb072e0d3c43cc17301bd21de7938aa890eb199463d4873982a2a8c7938a1090df1b3c8ad4869852e219e812939510cb04540ad4863896252a242ace951f09214625d94ae909f14bc2ee419d833a34a2426c4bb0cf5212e0528206908f1a6434d80de908b1a6491784fb0f0d210e9cc8bac907f090441ec08d194d20ee11f858b191920e60b38e8a906b0bd42b24833847a1d6a418c013072d0ce619c834501bd20be064900284d3032c06d826889931324416c82d098e13146ef482d9ed6132c6f04011802233e426284cb19ed13266f18f7f09923db202bc057041120a60aa9394904f145c1ce4825a732503a411c177281d20860aa94f2903f0c64a4b481d8d9652f23c7c66b0f1d206e11692c88bfb029c26a40fb869e17f2056c0fb015900060009526879b00041e6481980023c7240bc0012a3920560008ea2829700040a545678002159a409c0011ced20460009050901f0004a63480d8002274a405c0012945202600095068fd300049f847c7800254223e2c0011aa91d36000896a8e7f00048ef473d8002430a39ac00117951cae00092b08e4700047ef471d80021c7238fc00111351c6e00090fc8e270004842470b80021c7a382c00123ad1b9e00093368d0f0004a2b463780024b0a305c00128a9180e000915883c300040f045fd800243122fdc001286517a6000920c8bbf0004a1245dd80024b3a19dc0010675172600093f28b67000445343c180020f022bbc001210515d600094ba8ab700049db45518002429a29ac00126f914be0008a968a4b00049b2451b80024db228bc00126d1139e00090e489c3000495d44a780024b1a227c001243d113600090bc889700048dd443d8002471219ec0010679109e0009138884700048a844118002431a1fbc00111910f76000900e875f000486440df8002037a196c0010a4900c6000803085eb00047f642cfa7320e6a0f2cbc3171605840f28ba88477160c836421b800202948cf925307c2229c10441e58a223ed2048c02b0aa1017610d8b0500ba2e94048854703ca0b3c8c5857d05ea37bc53e868704750bd60008091174a0bd45e084bb160a07940ef88af05be49d401842f5960a2e940f281d9178202441a6805d284e2eec2eb89ef0dea2d342a38bb50de61bb45d58bc7048219848d19246859f2c145d281d913de01745e086f5169a2ed41ed83cf0de6)))) (q (q (ReplayFast.packedGroup 6 0x2306036849c917319843378bba91671ce427e889e9157067c1cb48a584a6074ca66933c850f0a1c33f489f8a8e1cba1c3c3870739226ea0684a29127286452d808d17d122262a386d090f3149c29c80de80e3154406f833d00e121d61f983f501bd0e1e1ab838702f2044c1be485982ae21d2399c5630a92202c2b545798bde08bc2e943ad8d961d342b2409789ae173404b8814859f0d7c16783d487432e442c18591132103c600f86f50de603c209ed113038903c636d813d01e20e842e192bd112622e443c43a181e204f442c889281e304f41d688450db603c400f86d7056e3bec3998ab106ae0e9444f83a1073a415444d82310af2280a43cc3a518ed1cce99986d7122622e4546888f1536151c8bb874d0da10eb6999801f0dae0adc77d89130762229c0628ab0827b0eb409e8733108b211461c85a3133921162c48ff68e6704f439983db003e1b5c15b8efb18da1b5c15b8efb0dc21ffc3c9880713851f964528c668e6704f400f86d7056e3bec4608b4087434ccc15b86d712264d7c1cc83a10b7e15a44479022827b04f41d6c01f0dae0adc77d8b7e84cb151c444413d803e1b6c09e826529b2167c337927e84cb04f443c83db07621b6c36b82b712261ccc3f285bb036a06ac035839d1a124c7c28b413d90f20f6c1d882b7266601d4a2194730fca0ca41a383530afa101c132878b0ee60dcc09383ac81e3007c37a801f0dae0adc77d884501e20e9455840f181e204f415b86d711260d5c44f8399073a4dd411890a11d2d224e53e866f1551211609e813281e304f400f86d7056e3bec07883a502662ac2078c0f1027a264c36d85530d2b16fc63b413d856e1b5c00f89130762229c43c813d07e20fbc1a8947300de01ac06f871d0d2904f609e86db0aa616ec608801f10f221143378733169921e61d882b70dae244c85f945d072e525428181730d2e037c39e806f28e5211609e88590aa62de44228aa890b30ec415b86d7114e244c44948458db616ec60883b1003e0dac39989fd108a2762399c3b1056e3c5436b88a703023bec1bf891307b61f94037806b0e3a4f849e5865708b241bc34b911306be28548988e871e6e1ccc75e484587620adc36b8913217e51741cb94950a0605cc34b85510e7a395a09ec13d003d03c645c801f027a03c453b8133932641ca078c8b90db6154c00f813d0b7e264c99982b70dae18f4354837f12260e841ed8f1502663d1ca39830300da0aa428b8755073a1dbc1188013034e1b2c774827b01e25282099c329132604ca3f2c8b328e50e8615b8f152666119436b863d06fe3d941cc9105072e508428b817920f200cc03682250e1a35a49a88ee8827b154c99982b70dae244c1d88075114e510ca39834706a6031409e83db04ca239c1d0857d075b546c0e343a186520e844598a76874304cc2a994ed22d5099636b891304ca0d7c7e19315108a10f2132c85907fa05cc1ce81bd028a145a09ec3b1056e1b5c489945d072e115c43c401f91560994335801f027a2a441d2889f163d04f6132866f00ba0e8409e801f0fca07ac15b86d704ca19ac1d688c511b6232454c48db86ae0e941cc839d046205e4089811f28cd231609e801f0fca099433588db074a227c6a38b18874304f400f82650cd625041d2889f12b104f600f87e503d60eb4132866f0db60e841d882b70dae229c489813d14f2224e1ab82970e3a224a00fc2650cd623144518b1f0fca007c47648ef822a079a476c8ed118a228c132866b12b123b646283ad04ca19bc1d0c3a100b923163f2836b03d60eb4132866b0cde23145cf813d133223b42ce8bff119230b2476c66b25ba2662462c2650cde0174132866b0cde0eb43f288c506d607ac4768a490b2223244cf48ed84ca19ac33783ad0fca23141b581eb11da23243f282650cd64b744cf48ed8cde19ac4628f3b25ba2632462c1eb027a3cec5ca85ab103b20742b147e58fca1bdc1d647e584ca1f9445fc66b188d1f961d682650cd61f9445f89ed11da23144e848ed8cd624a42c8836b240627d44648a00917f099433588b9156a0994337805d0cd6244c99990730afa29242c888bf133d237e8a4886c8fcb1f941d682650cd604f44f647e5875a1f9413288cf8cde0172455c2650cd61c2e3308c8e875b0994330866b075a323a2ecc00f09390eb6132866f00ba0994335870b11aa0eb42ec8c351156228c59748ab8cd626ac5b88ff1047a1ffc3c9840907b622ac1d292dd153d1766132866b0e160eb42ec88ed0cd6266411f88d503d609b496e8a91074a33222ecc2650cd6233c1d682b704ca19ac38588d503d60dfc13685d911be2ad22ecc66b0cc2176496e896c8bb3090437090cb21361fd43fe87ff0bb617643a187d30f2644f4302904901ea0c143818cc491db228c58f48df874a227c44d48db9512351c4a048d786be0fa480f8d0c8e171b5c48982b726660ec403a88a728e60c5c062880d0e160d5408488d710f716bc8b1470b92261b5c1d882b700ea51cc43d86cd277242d41f8845721021c2c24e48d78db60994335951314a9223e367915b0a2d0eb61d682650cd6223c51148cf91462d12447c88f04ca19ac46748d591aa30d42c889aa91ab168c2c4899891a30c143cf48cfa6661b5c4898c630a8e45dc0a08810911f099433588b918522ad490289c6875b09943358a230dae) (ReplayFast.packedGroup 6 0x128a0fcc52b21a2462c3cf41cd855607e20e1c05d03860a644c441c380ba2ac4334867112da32244c6898b12da26244c981cd05364b5c33489130b4a0a3417a81c3137107364b6898b1312264c14d92d70cd2244c14682f50386073450d49939316262414d828d12260bd44c586db0ac611442e1498d8db605bc4c4498b80ba25b4334932d0b3230724c4c6690cde25b463a497d913e45f24b6c96d00b913ae2758da31af211f46c34975a6e6359c23c8f7492db486c4b64973845e17ba4b6c66f190125ae2c6859917f525a6083881892c710d45f2495981920ad474b49498e3a195a4a0c0cb06a923d609b88f4927f1f5402e493da3fe2ac249dd34f02b524be024804b041524a62a8820a9237152c48d433586623352078c6651915007e00f910d12521994645867101e2007c5e092a90dae0adc8188503283a244c91a90bf066924a6494910d003d24a60788c9492370a3414d803092070bd40e1479fa042126219ac61d0dae40c432b845706690e7e06480dd0a810cd636b8899283a004ca1f42039f663b7a078c6f301e1070e405939081e3007c489828d0aea005c0e182f501e205c60a0856881e3070c00f89130aea005c14682f501e205c414c89030ad103c6078801f0c761b144898575243600b4a6b8203073e0e7416382c306690e7e15d82bf066b1b0ca46849c840703c400f891329ae18ec36293f5221a149c29c88751681070e00f8295073e007c07886f5122615d400b86db0f3e070c2df83352732044c0ba891b094601040d38202923714e48c08b60866b070c36d85bf066a244c00f80f10aea00b4a6b891a924b4c545a041c3873e1b6c00f80f10dea244c2ba80170f3e535c03a83b102e204e4a2181bd03860964055892521da52e409281d7165524960ea903e873f007c14a839f066a03c400f89130aea0a34a6b891f124a4e6494389130aea047c01680170c3e0e5425349258db616fc016891ba0d60b1c48d491fa21a2d0248dc63b20d61b149f4439f803e0a541cf49178afa128a1cfc01f221a0e7a462c59517a11d0644e8c6b22da30e21cfc0f1003e244c2ba8171076201d437a833529ae0e7c3a0891703791d064628740922f045448ad02516810e7e078801f12260ec403a944310f218ec3628fc316810cd600f89130aea005c14694d70dae187415b88171df6317a002c335000a0e7c3b745678b5e159a3a0c7410d8524160b983f5072d22b60c689a291532c4c2c48b14913b4cbc60947ad9dfe2a523cfd21b0a56134c3cf800f09311e7e295921b221a0a6c14a84db0f3e244c39f85750b7e18ec31086c50a5601d41d88f1f114e0aeca4786c28f3f029c3a893a681e3007c35486db02de1e7c07886f505324af4a0587ad276a22744bd88a913de2eac456810e913b19a44df8a1d113a31a21c5c9e1047a09044d340f1803e0a341c5879f0db605bc48983b10dea03c496b829b05ea202c28b803102e20494482857d0f5a1b843fe87d300ba19a450e8c6917de09049b349058382070c0378e5081e3007c14c86db076203c46088cdc81e315f436d801f0f3e05bc9da89050cd203c2482cc2324022872481c113114123f61168eda91ef4bc42fa4741905e4dac3a086a691db4c0c82c487781520bfa2b3d2d7122618ec36586230acd0e2e3cf86db003e05bc43b88ed257a464414d86f504da23dc016836308be240c1d294e911fa0b1c687939902ea047c1c586d10c3e241414a8d8f122a1b0c9b59482922b14cc0538dab13dd2416489835306820d1c05387e51b561f544f74903803e1b6c0b7887711da1bd495e8c7691fb23f43348925131624fc79d899691fb247c49d89751e7625ca47bc91311ed23e672789a291ef180c31d48ed90ee5222462d3dd06a6546a43bc6db003e11442dd89130c761b34362829505360ec430188a702e20acc15f81c50736070c83e82270fca136a228c91325ae114431d862310151f96299852301bd1eb65bd866916991e7e90d801e8f2b032c3a0c0db04dd03c64f792011731007e00f86f301e11c8681b934e8e131c24a208bfa8477248c4be808d126507e602084a283ef003c94041cda5ba26e2099d06f093903c643b8c6701e219a443b88c5003e1aa45bc88ff11f604cc4db810f14321f941ed8c550f5e2ce2087c5a30dc21ffc3c987fd0fa61fd43a1824720be1814865840909c603d411083050f3e1eb4390808d03ee1d040fc810f039904ce43b88fb11fe23145bc80f10cd22ed40998181076216bc03a8c3f0b121e5450c94f518a904ce43b8c6710ee08ec4db8c1b026630fc7f88aa90fea53cc3dc932a847721dc85b88c511da2de460d823b0dc245ac3ff81270f26237c62a423b90ee30fc4628b7906be0ec450c82411e762aa49ca8291051608ec09387450f9e3ac40fc86050392224c62a850920564a1a46fc8df0f5d23b643b8b38919326942ca898881e321dc0788c7a90ef2314078866111da26fc6348b7b048e23dc4648aaf074a24bc43b48c981e2198447688c911ee31a44df85a325ba2874a7d8c5891ef31a44df85a30db6308c9018aaf074a23d62df8cdc91db198407888c9188231a42c48661118a03c45bd835f0762244c8398aaf272a0a5c1488ded051604ec83680c5024e28743a287cf1d624a3c0e485d7204a316425d88db902a1752464c66101e22cf2462c6f5003d)) (q (ReplayFast.packedGroup 6 0x2724606cc73047e28924ffc99b186e08fc4ff450d8a1a2fca604c0dd211d301611a94b101ba10025ffc083011213525fec1070a812e9e1be804b20112e767be8f1b0c863e5a5c9cbfd173a2e4c2bf8ba697fb2ff47a8858118652ff65fe8c0c97e335a42368f7697a31bc464b4bcba0363fea4bac97516dd2f267c48d67090a3db22afc65f0abd2f160a99176977f4d1c30d49958b4a16344ca4bbd88465332419ca5b190a20cc4db4bbba3661c7431b44c5898a132c6fb4b138b3248024efcb130532277c6404b1380b241fc5584997a256265a3e3c55b0f8e00c257ecafd0b1a2c4a5cacbff0b1a2e525d9c14927562ecc4054bb58186033c1aa4bb386ca0b5c5d1c3d924c253225d0c1271b152e7e25785d2903708f44f245f5a02217d23e3c1d510361f1a5ccc14110192e46a058f06971b11b46b64557886a155a213c9f1084d05f6755817d21ba1e841128e591b3a063c783470182fa46ac86c80c7044a1c02505c3c919c1073e0bd817d023a073a4f2c9e5048e282a5b5c4491ef5248e49192271dee2daa18bc45f0856158a18ac315062d04d66db8134970f041c8884931805a24c25bfc07d1b851cae2b0872a8c174b1430545fb810617ea502d2c51961177696285dc93bf01647fc4823a1b2208a491c9df1246091c5024b6f9ee23dec2338f889437051c50d4b61a1b24fe40bd4b4d83aa03120e6c29103992cee30984da965f10cc363865a963f498493748b3913e12fc06d816311652a3e70f86588d6b108c10241cd85322a3c0e686f50d692c1e21c8437160d1ad60e686f30d692c6658c805c8d6b01645a093150d692c5603a8a1a839b073464a4a9985160a5c1bd883494c3033c6824a1f936e2de48968a18839b073402e8a1f1682411c54c858d0b32300a50fc1cd162a2d0402e8b190dee016436e87ff0f2629844e18b7f0eb6008c11e8a1e963316342d2899c962b073495e8a9895bb502c1368cce954704dc5514ad989f212720e6c1cd15322b4e612858318852a8e2df8f8e94130ef45044a8f877a2a3a0e6c1cd153f51d40aa880f0ad12a667c38c80895312a496941cd839a0edc547c05919c127862a480c4839b2d045478a99208e169c4f08a85039a01646578cc315a6287a54cd17b26660e9482b8a9782860312547cb41208e016435ac26d0d6a3342542c5a70a52462c24c84a320421bec26a4a7d977e3f7253cc291262929262c48adc948b4d046184a1b8786096c9aa4a158aa2159a508c62708aa1534a0f48a5818e2292504c57700560312385c70b1909281e0ec918e94030bf48d249e182f643642a58564933307144fc948a81a70ef406993948b3b29245ff859d13311a1e26d84d301460274255852f0d0d03c60788a01150903c62ca925a80b3278402c921b01e23252500c595151d27f613392e893f3071c08981c48c7318e406f49ef89f21a8a4f0c059192a19ac64047f986063c12116c22d0ff124f61fc826d046d07d675491e70cad01660fa829103ea0164489829305120bd42b485e9024e15f449e49d985ea1d040ac86e68e8316bc2b145278cc22cf2253d46b185d070e5d68def03a2242406f405983ea0a4402c40718d8e10ca02cc1f50e82070c00f86db12260d1c14a80590192031c065853900e64c9c03886f507920b2c4fc936a80b301640e186f30db64cb42be84a300ea04da02cc4a713b2070c0fa85270e82278414986f3122601642f7823513dd278625389e093df074448989ef07ae0bec104820704a24702253c4a70de6227644e859524c9129e2538b408927124c94f4925845607fc0de44a78386149c0fa8741094e0d1c48980df0d2e0ad41698925292a11541ec81d51019129e0fa81c30e820a4c25382350bea27f493082fb176e049c49e49fd92261b3c36684e108aa10ca253c74103a2070c0fa829307aa129c36486cd08aa1aec32a49f98ca212723a0c1f50de60a443a089f891b7077446d49f98dc21fd43b98c2515623ec450f474193f2227456c81310e8127de0ee89f30ba21b3c9d149f383ba174a345c52b0d1527be01680170bba129c16981db01bd27b69d1918e93c3315c62849d9a1322cea4c6d0fb24b907d64c681f48c070a6c36581710c0526ae1db938a934f27dc33088c88acf0ef403a814727b107d6379801f038626ac0fa85670dea0a64136940b0db60f2466441f583ea269a4e9d36b264d07de29581f721a126ae4d589d1a05a30924dccc230b2a31a24d5c1f50dc21fd43dc89a7184a156450f813105322ac24d3cc8b0cc232024d2c3671791232660488c8933f0484116899782c60df24c9c2970516262a4c6cc05168107d637981f49317008428d837c924b244c32c86c3056a21e2345c455093907d64928a1f0de607d2155c0f50d1507d637a82ab0386007c5a0898b077a263442283bd04da0d6489f91fd28161e4c20483db07a60f5438c81c902ee07d4093828b22820b1c96c86971d5252dc68789ae931b1bd45bf472789e21c9a4c5c91306b24e544c49025022a1a5c15a92d1018926261ac8a4d29be40924b6c0d905c615761f68dee8557486c5588bbd184a2ac450f8fb102620aac5f8855c8f3f10ec5aa466990f21b0a155c1c3055614ac86881f909b6169c37d849d08ae40848bb85470fda011c89b85ef28510aae6128a1f15623ec43bd87ff038614ac8b886fb229e) (q (ReplayFast.packedGroup 6 0x38c703837d058a0d7412d841f0416522c0e087a684b7096c8c64707995a0edc64a80e3028e04fc0a890171a621e9c05980770dea032c1a7841f040e0a64383899b0f4a1184a8b805c8e0f0edc0718c9500ee030c4c9802f0192031c14891a7053202cc656840100ba076453c870701ae33d264ac6f1192a1bdc656c5bb1602170a64ac6f101c615c437b8c111752038c2b886f718221bd4674853b202613d426c809b0a852ea65c5805c83cb14ec0f24b8b997a2e2c23e847f1b392e2e6c984851fb525b65e18b8b0a222ea2071c3b701c51576a028d2a850b1cb414291dd0aba5322457d37917591cb61ac928712da53222bdc57d230e30fc2bd8aea84af322c192865881c7038c58082572396030c40786f70de250c212bc6f504ad0e9e8e6868084af1bc412b80e316020a5c145872d074e32544578089101e1bdca184c9585961114a7086f7098922be1658c950052020c06180d108be136429f84eb115d32567038143101e0e8c06b8433197619ea1d3c72d05960a2c14b82570522038c580895928ca203c1d18c95202612c41d38cbe992b1894219864b0ca632ec1ac8e110d051cb612b872d01c60a2c14b8089074612dc80984b1069e14fc65f472d867e0aec145829705221bc412b80e30e5a519440783a30c5610cc64a8b930df64e6a64ac62b08661e1c3408cb106b24e6a396cb011c0e1cb40a18c311907473c6624c319a1a0fa45d7d399072d2e4e8098bae970302cc7c7499b856e1cb212bc6f704ad22d64e2866d1369095e37a82568df71b6483b44cb81662a2a12bc0e309962c0437880b305321bc465640b384ae02ca265c0e31602170c36d8bd0898b327420f43a38a3630c212bd2bd1335038e12b83b71726011416282bf05320a4437d84cb2396463437880c9018e032c08186f5083e17042cd84db01c6404c1d187a50d4a3cbc6ff8fdb1f7a3f346578fe2874718941d1927d1a121004641837d10ca0f62071c2570996472c08182910df62e4c14c84db0de2166c2e086f50196032415f8b81116a1e943528f2f1fb63ef47e68fe3098a038a5c0c2570996472c1db86f7058a46346af86f10b36170420f86f50206031c0648b9305220a64022828b0c4a0e8c3c386810802469c9ca85d102b61d745d2870798c6545c3368671190d132e12b82910df62e4c265805c89ab02242588a0889970b1437b86f1182216ec37a82990e0e1e946ff84d50a763f6c7de84cb08ce3f348e88a7d2a09135637a82990de21c1c3d286f7182216ec037804517023f6c7de84d508ce404c7e64b818a86034427c869d14111c1e16283b70dee1bc460885bb0dea01bc148828b057e0114a328a090e0e14ec5c09013199d2e063128b2f08b22e0489287c4970314bc81786808e0f1894258869d17021a0442382e107da449212bc6f504ad0e9e37b853a84af01745c983a7116a1c1c12b87d4916b404c8e889e30cf5095e12b86f10b811c1e37b83a71c2a095c2de89771b1d0e9e02e870705220a5c12b86f10b36170414c8b930c4a0e9c1db8c950faa404ca5482cb0ca622d449d818c916b1f543288cbd14fa22d2383c6f70e0d2f2e5f8805c8e0f0a5c12b86f10b822e4c31283a3074e0edc64a8bcb0a76107c7278707272a24ec0ad86c7022a47a44d143a786a20edc12b82990de217042cd8a8b1726095c378833f069e0d441db86f700ba0e9c2e0859b1f350e9ea8783a70e261e1a650cca10c82190c7be4ca19e1e18fc78d4c8d9f123dc42658de693f33a9c74c84cb1b710ee62e0859b1515099e809897484af1bd414b83b71726099c37b82cb0de216ec60889f9077251941318257141200b464484451fd20c8c6604c89908e0ad43c384b701bd27e61db86f1053251cc677426785320a5c3788ce713f2099c12b8c1128ca282402e834f191a1e9465049f999ce1bc419f82bb05220a5c1db8b93280e071c4fc83790dee10546088c8928ca25fc8d580d72a1e2eb402e91cd0faa33d6809868099130a646448cef8f4a3292674cd8f00b9339e37886f70b752ebe8e8868288e72e945d78ce708e634cc6c48cfb1aba349c6cd80e706063eea239c4731eed339e7a98d931d4a3f147628fd9060637747dd4ccf9f0a3ddc2338f6e82fb05f46ce4cb199624742666d4a70cf9210e8458842998f0c7c1704cc599823ffca53862b04f9330633e867f0112035a65fc4eb00b932f67de8fb5091635fa65dc65123a1200e30c880299730bec1ec4b938dea2e4a658d2a50c9a41ba657c4cb01c719140714baf9a9e3c8c2398f2897271bdc5c986f10b760a645d78ca4983b104c4cc417d82fa39621d1c3a3183932b65d78f8e994b0edc7c74ca19f7a36746c7847f1c2a3f6a0bec18502f9327e016801b02b532760648c9c8e0f3024a8787070a85327606c826a87730ee437b95190b76266264dd17b06b2205a64acb6106ae2e9a646c33f0576037c22c8659074e1f52645c6270cb23f2c2194c898dae42fa63ac45b0fa91cb61ab86d707320fc41c3c3570dae0e1a275c4eb0e59315e7228d9498a30dec2b4931f0d8e1b2c22f8c37857a4a9a5e4cbc9186e122c23e8d62986f35b423f8f70933730dc2d08587133530de4d6858f186d30ee407856294fb29f47f18f570d5e3f6a61ac5731ef930ce36686270c5230c642c837c983b381c93386d7269d2fc65f88f6e982b) (ReplayFast.packedGroup 6 0x12341708481098a2d02457c2c5093d13162468ccc89031b34364845504ae342496982bb0901123619f84c484af196c91782bb057e367c20f899f17fa12720e6c6f5039a0edc12b813f091a0fa43d7894f115e0aec9c3448d84ae04fc0e686f1052e0a4414583b713363014489801f018a12348178c6514f2325a246c3b7133604fc378837905220a2c61d848d192d30ee06c82b3270d1236170848c980b095c1db86f102aa2a8a53ccad521ee057a455c8ab083d123624686c5199919963158cc104fa1a9212bc1cd0cca0edc37881370b7e266c14c82571949199633281cd07d245ec0a1829705220a2c1db8c31057632ea332c3b7039a266c1bc80e30cca158c61d86c70d961524068943908c64baa4cfc4b10d01199607185ad0ac2050c1db81cd13360a443328a7907e2267c4a68b2a94f31b1460283971b3e0acc53c4c05a73242b44d5c73916551cb600f8c648ccb0edc0e6899b06f20a6424683f1133e05e44a6839d057e105c12b8ce6892738046d08f0921f23b2a246c48d033e0e6a17bc4fd0cfd095e00f950a839b1bd4a328379052e0a2c12b8493039a205496a41cd8522519414582570042124c4a781cd06f20edc17b829701c622bc37883eb262a18ac36c8d850cca139c2694665a62a105c3408b8f079e032c99e44938522519414582570042073417b8379052e0edc59588a5102a2534891841f0de2301436c8d850b990e9e31583a687ef304c5f0855f18d10e9e33d8681063e0e9a0e6d46504ae0fdc09f80e313560bdc1bc8291052e0edc378871d08aa16fc0e69315129e199439683eb09252e6e324884700e60b2a4a6d3050b9d0736071825713560edc378829728ca04fc1fb85bf0e3a0bdc4a681cd192d253622a86650e5a3024444c6c708aa203c219849900e6315a396c41f04a6097c4238c890cb1199622a92ec84af0bdca32837905160a6414b83b704ae056c08c811511121bc436c8665102e253481b83d90cf2174a332c88906f20a5c12b815b022a1bc436c829905160a44595872d07b224ec33c8c6502b604541bc83d9059a04dca548c630cca2e6a444c29704ae056c08a82f728ca0de414883b701c61bc42df8889129a2eb46629025022a0f6418e862509264d3a4a6c481285253dca58841e91131bc44448c648927203c0398493087a115c24c488984ae038c1db86f1052e056c08a82f728ca0734312934f1656331409b85bf101e01cc24988470509203e1658653093d124e039884709250a1653e8c6284af5194407856304ae050ca3280c501c6203c2d6828506f21b64368862b192d0a1612b80e30b5a1b642be814328ca0314407837905220a5c1428889017e10c402c889f0ba617340ee85d72236134c4a64285965604a414242578286519414583b7018a038c17b8291052e1bc412b8c4f197631945088e9f082e25464a88a66989f2cac627841f133e301439c4c4fa24653dc39c4257a8ca050c062825701c6115440782970e3a10cc14c81cd09762706631866b18a9095e0a1946505160edc06280e308aa203c14b871d08661bc45b082f706f20a446278c5319760fb465e81e30976095c15f84170312270265ed0250976319265dc41f1bde22bca7b8c9d02be0b8a629ccbb083e267c6028c529977448ca7b8c538e723192627c14328ca0edc06280e308aa203c14b871d08662d8417b81cd096e12ec59588af0a5e01cc20b8ce6915f22bc20f4c15a3d231925cfd1e118a52e6e36e87f50fb21d8431a889305e6296a4a6c2990dba1fd43fe87d90fa618d44a68c671a962fa24a8ca25182a20f45fb494d8c6a321217bd46501c60b1419f834f05ee0fdc4a6894f01be114c5cd849e8ccb19ac3328c4e929f0744662494da8ca0bdc1fb89ab05760b1414c8291076e2d8465d86f1026e3e3c20e8e4f134622948ce83a912a2253c335894c914b15340e98b9f114932ee17b8b9b935632ea27dc4e709390bde1a782c528ca0a6414883b701c60bdc06287990232045465e8b9b175a104c29784fb08ae14042ea8caf98c632bc673c9a3031335b477681891d152e6e3788cbd28ca0bdc062811502320edc14882990f320a2c14b83a305760d3c19f82c501c616fc09b8f8f16562e6c00790f50ba92e6e08a811908ae037c6678b9b0ba650a402c8723046a393c1d48950999f15042514cc587da2eb265ec2c501c6127ca3282f705160edc14b83a319771bc42df4cb198c632be62c865f18a93256332866b18f50bde162946506f20a5c071802d02b6203c17b86f1195a127a17bc0e3052e00b40ad9465101e0aec1a7833f058a0de42d68cad093a322c36c8c95245a0bdc06b8432992b0a5c016815b01c616b4a32880f06f232b464a84151bdd32b622a842d26b93256016815b05760d3c19f82c5093a322c36c922d113e2caa645c02d0e3a19646458b2f09f2315e2588540982f258c9694ba980b2325a5c5c2e119990b467978f3d1d560b447d14b37801e12dc2a0849894f333345a0498b80b2542a4b1c4bb16551e96147829d13151c1e4b18c16891b0e6415d841e890f3a147b183811e25120680d8c09083d0c2618783091e7d0c0659b818f060107060e08b8b091a12042438d7c8913363c722924f18ad120e29d8ba884b7369c6d28e4083832e2c0e0848308f6365a0e0cd8309123ee2071c6f10dee32b438383b7192a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x462c2408d850dca1be2240c5ef069911ce3598b04876f45f459542d1815e2d020f7c0dd128102be14880ae839b436413683b6815f07bc37684c503de16f414b80af039a0df40ad8119022a47a45d38299021609b4168918f018e472c47c42d19c3a16f40ad802d04da21cc02e41ef852e02bc0e6837d098a056c08c811523d200b45d3828b021609b42de82d1201a07bc8c79061018e036c9d1950f085e1fb48e5845d12ee393c23941efa01a0a5c0ad8115005a042c13681ef0faa34c447c42d1898a042c14b80af039a0df45d3815b023204548f4826d05a212320e6c3590a3653140e640af815e1bb405784c5052e0a2c085853b0f124034240851b0062117c1be81150faa463c06391cb127d1f564bb8b05201a0a643ea91cb1abe545c375886119611206016815b06fa4e54367848116551e2626285bc8d732cf43318b3883df1174918918501ba0a1a057c297015e0a6414584c5021609b42e28e1d0f1213ec35c851b00620df408a88a51bca3ba475e81ef13b9229670e85c504da21cc8c780c701b64c0c8e58c7490e70fe444f845f10e634c45f8489f83e2509c34793ac8d7309b4016862b02b64e5456f864f0d7212ec4d1487383820b1415f91151cae0ea4a8b8ac70cc62b223c4c05d021609b414c84c5052e02bc29d84fb0df6056c08a83790b8a0704168c2990516042c8e582c5057e032406392bf05a2463c17046fb9c3a17149ca8adf12ba1ae61be86c90d9e4e5479991cb058a0afc0648e57075238449d48a2889f71e640bd44c5852e0a6414582f5074618ac26286ed09f6472c16281030d861a3c37d86b88e530ea472b8ac08e170ea472b8ac724462b3235cc6c30d1e18ac327805d08521ace59e8b390cc62dba27dc4c50dda0a5c14583a310c618ac01682f5021613ec1ac86d10b861b64a13868f231610a46c0930307d913ee26286ed05160a5c1d1802d05ea042c136849b09f5193e9b8867a898b0a2c14b83a30c5600b417a810b098a0d64368864f2396031c6af815f07d9193e01682f50c9e12ec4f9815f0bde446c2808cbe8c9f00b413683ed01b210bc32786d30889193e01684fb82f61232168c0b30b86395c1d482d1159a2b2c3358ac6898b2cac24dc02d0901124e3698cb1031112362e188f8885f0364063835487db078c8c743eb82ee40641ea43b79c9e25721d3ced71de61abc777433f88c238345c943278976227a0e6c6cd133e146a085c6f70de2042c5d481cc83cf4acc38c82ca839b07340858bd0839b07340858b0113a2042c14c86dd0fea1f6431a8c808217073414b80e300ea0edc0f3917b05224bdc0699395005e00b431586f502160fa48d08d0d05ba0c9c1d384bb28fa52a41f582631032114c19f43eba3420b741f4887301be19ec282815e874f443c80a81c4864f06c40d293dd083d042e071810b0de2079c8bd81cd01a618ac016802f052e01d41938c9b0db21154508833f89421e740af432781c6042c1db81e722f60734069829100ea0c9c4cc82630a5e114c24f432786b20f4c1ea82dd2356443c0e24237992a1c2a085c3b703ce4e54093917b039a034c14c92f705222c0414b80e300ea0604201857d036216e40d282372a320fb41f58445005a00bc31e8455237e13ec16580af191203846af810b02be14240f18c6513821b7419387f50ff61ee41fd8b9f0d720c1c2498e6d09e24a84253878911861ca2193c6dd0fea1fec3dc83fb094e1acc614423781c607342dc81e722f6034c97b8297067e0d3c15d823684af211c32c42378c560d648bd80e3046e1054315802d005e0d641ea82570db2326c6c281e301b62e3a12bc62b08aa196433b8b2e846f0f4c666867d0d3214ba0f3c6f5039a0edc0f3905702760a2c14b8237122600c211bc1e7076e0a4407181cd00ea095c93d81cd03ce038c11b933300ea18ac4cf8681199a10a41cf849a84af18ac999833f239e333211bc1cd076e079c82b813b05160d5c14b81a5046e00c404380cf04ae0adc332946084af483c1ce4237839a0edc0f3905703620a2c14880e3266618ac11b9519205e0fbc666423781c600a40e68297046d079e0e680e300ea1bd450d842f03ce07340719465076e0df41488297141201d493d83a7085218ac33e8257292e529a12bc6c90c560c9c12b442f839a038ca328297141208de03a842e83cf0de414881cd052e5194504862b005a00bc0718075076e1bc421783a70976361425b81e70bce1b644078237059640bc327867c885f18ac19f834f0576473c246868108aa10bc645849c891b00b4017833f190508de0d881a52a3208dc07d41cd8dee0732240c4bb27bd10065fb8c871856410451242e7a20619fc59341cd8dea0edc0e6837d05ce4e547038c0901c60a44a3282970a360a2c817832721c61bc41ae86cf053233042008565026e262c7c744018dce16fa193cc090d9a1b2422a925f25a6342434d899f057e100406392cc85cf0edc0e68e0716c2038c1be86c90de20d741489465052e146c36686cf272a0a2c240938b0b7e1234262842908a6363417382a7114a107c129825f01be17bc19385cd057e22b2452c33f069e0b1406f818d114a268a262c5bf115e107c12f8b41074e12ec25880ab00ad123636686c908aa095c92f8d0925a613e415f84a089030edc0e68e0701c60df41489465052e146c36693950516) (ReplayFast.packedGroup 6 0x1894145851a811f0a6459c8577011e1bbc3604789983e309a360cb4703c63fe2359cb470b322c6a2bbc5770d66403434146b380160a5c1458b2b0f12440450445778016023c2db85b500ba16ac2be8b47160e488a047c08f168112a63139021095111ce03a929b0b721bb4239897f124e041c251408f8f1e002c2bb808f0dda1b022bbc78f0016042c03a929b0b721bac37686c508e625fc145882f1715023e005808f05160a5c4468576811f1e3c04786ed05322ce4582853b0f421ae435987dd0f7e2c6c7d38b228f4318ac36987a109d60afc32d47a18c56404c2158d8c8f1f1e3c3414789805a00a43c4478f80160a5c145891314121e3c59547919b3e19623c7c02d0f1312ec40a93de8d830a5c14584d50a3618ac74985768a371a04663867a886b10d421c8be685cf10dc21c8bcc82032f7c4b6408f8016053c1be86cf011e4c5c5a3408f8016053c1be835d0d9e277c59591f309360312005c10b011e002c28d8359272a0a5c432810107aa4e8c37982e68ca724d47c3893285cf0a5c9ca815b24860b9c303c6ef18c90b9e14b939502b6490c11383db05220a64377810b05ce186c284857b0fee25842ce878f0e110b9e9ca829705ce056a2bdcc631f0e3152173c2990afa4e5409382e724862702173d1e105cd146e00586ef00161bcc14c808f046f2ce45a383a11f0e2d120b6c2372a15018e3358b448017023c0858291052e15ec005860706b24e540808865274640941ea86ed05320a449ca80db052e018c06380d9021610bc352851b02da1504136940b138e18d65968cd08a37018c085863480c71b4c312893a80170a5c148808f0016018c1ac88668017146c2bd800b052e0a64148828b0216023c0318359272a0404830886527460f543769395193e036c231815b0216438c32992430d2a09b4a0586c119423c2a360cc410b1631a234accb11f1d194e06d90e3021611cc2179395193e118c3f6826d092e18d40b6865304da502c34a8f0b165a2fd45328a23208230a234aca1d14ba2fbc8208c228ca7248c4498ca68c6b09b4a058cb119a1146e2bd800b052e0a44085826d011e1b4c806851b0c6a0de443289148c6b0df41ae817b1e660afc24a8d088a371894880893b06fa0d7428d817b08aa3ccc15f8d088c1f269c7fc88c88c0f2574031c29102160a6427d80628af7023c08581370d29110e11f823d16e50c9e32f89c485cf478c60d406384da502c5918063157d023e005828b052e023c12b917b00160a2c14b808f04ae47cc06880cf0112021c37982e684af0bd48fd408f852e0a2c047857b011e0a2c14b91f50bd1078e59c8527168d023e005808f052e0a44145810b0b5a078c8bd8359272a0bd40a18257092e0b14361832713124b6419283d2864f035c347935c84af078c9ca828b22f62164005808f0522181c0f19395052e0a2c8bd82f510b20d64085800b0b5a023c1488e9f195a127436082cb20c230cc15a8433131212ec136940b17b2280c41e8a5683c74d4c085800b0b5a0a2c1bc8561088601cc24a82bf23ea21640f183271681078e86c88ef0bce24f40f182568887002c2b08379028616b4047828b111a110c42c46078d1607da221c00b052e0a44656849d0d820b2c6cf84810d763302047c2970516023c221857ba2f617a2221c2970516110c17a854710f9110e047856284af277c632408f8016042c04741e390b218ac12b935c839b26b4120896e815f042c37c408f8b5a1be2005c10b015e002c8e587a7231a031c034808f039a0a6408086ef00ba265c4ed8b39168e166c3078788839b02bc005918d2396040c047861b0196031c8c585f0811f023c3c8410186b24e54432918e811f002c8e5810302164afc3d38069018e03240618101231a02bc2f985530b521e840e68359272a463c1e9829105160a6442c81430ac2078c171921d0c561bcc05f84bb02be017436c84330bae110c323808f19c2117622e88b4811f15ec0478bf71b62181c3368b2d16ee08f450b460795de059c622408f8cde19c45f28ae9011e30f22bdc57b191a2fda2bdc57d0dba1fd43f987d90f8618d42bd41cd8016472c0638997015e18244d5400b815e1bbc0058359272a0a5c08581cd0c0e056c64f8115231e036c22d859b1795181e005917b0516073414b85e8839b07342e0447381b210bc22241cd815e1bcc02e800b015e07343038bc8839b07349ca814322f60a2c42c83590522042c214906f069a1b6432983ed085e0b2a005c00b00520344061845b0112020c02e847312ea136429f44c593be243a005c00b06fa1314989818d12b9002e02e800b193e13143ea8861a1d212223eac05d098a07023c8c0af0dde17023c4c66f23c62c6a262c4c50dde02ba359cb070c651a0e4ef8c96898b002c2e0445d8ce219bc4d9400b88ba002c22e814313c2158a246c6ef0903277c5a344738de602ba22ec0af00ba184c5e442d18da210a4326864b0d06473c16541cd8c2625d2057d465052202bc16881cd06b221a20e6c2d1015e12040e6837d0d92042c375848c839b042c1fc89df04da07348e580430f2234c4080815b05320afc016845d0dda387472b83a91599117606589df1f661314806845d08e5131670e8a7d1925123670e8c76839b042c0e644818b7a0b4605789df205202bc08582d106b24e544c4828b0286216406c80dd07da)) (q (ReplayFast.packedGroup 6 0x16d437686970dca472c29c46978b7a4032327d0e3064a46f22dac07106b2002c8ca8291262a0a2c8bd899302161be423990610b6a12c435d86bd09ae026c74b45b580e2002c1ac8291262a042c414917b272a46541f585c50df21a442da92bf0e0a472c29e81c11c9e25ea2dac07106b2002c8ca88291c3a1714085939522f639f41ea81c303f60d4c72b8b6880e3002c08580710b6912a69a690d48867116422a938b085a006c01486d3201a195c2de82b50522051c2a892e3057e4f5a218c49d073e1fb4222407180e22d02099d38b086219645a58655232a16fc15f82bb101d01c6038862b12c619ea038c10b001601c425481330682264c2198199054e115410184d28267002c08581330b6b264c1a0d471258104ce0058071095200bc216813316820a44327413380e200bc6f9800b0a0604cc1a082a70d461154806831912b20b2c14881470b690d0621684a90a061acc2818461085610b4254864d0d2d04ce0058071085612a41a089df026631921a0c29900160d041488071095210b421591950d9236321a0c29100e210b41a084550d810d060058071271600bc6f9842b0216140c02e85c51c3a0d040208731231a2a2c37d83790c8d12a604484291325066635d84d280e3002c0388199168210ce90583e10783264c31594c5133d066603881990dda002c0388089132612c42404199801602244c984b1095e0a9c05786d3095101c60cc86ed00e104ce2e685d30a0a25ca038c1990266002c0388297232a051c36786cd08664ae41e04071833204cc005807102161afc1be828b052e04fc38e86a10d8e0a44394c7290cb60a9c5c780dd17151ca66cf8323057e1a044f7849c8e3b1994960871c8d430a5c14584330da2264c13e86d3019e483c35046bf82161b3c36684332582264a038c1990266002c08592c1132600bc016801b0d7e4034375866500e11b9606480cb0d491afe9c585bc8ccb0a9c06b8675019e19920ccc00b03324654366829102660d6c057864f16811a5e1488d8c8b6b01040dc820a83330a44005819902660a2c2da86739226264a2dac4810c56193a2b3c627165d06660cc847b0acd05a6676816919d5126618c835488f711ec24c4567833214ec2348b0488f713e423d453fa3021fc41054539903e1a944a084448333002c9c585be8267002c099919503321bb40a382910112264c00d802d09fe19cc97191ab0a721a9415380d9097607a229cc6c9005a4b4c68484bb057e4efc0de4199801604cc0a384ff03320fb4994853d0fe201bc0e34199801604cc8ca82910112264c9c5801b09fe042c2dd8075033214fc24e91810f5214e42b382cb04a2302a29fc4ff0d4a0e7c24e419980ea0a44684849d056a460450a41338522002c04489932716006c27f867302160fe40998d850e0214fc2da86ed201a1a947ff80c901b20e7c1918271093225dc0cc87288b6b1b641f68b410f521a3c444853a8a7f1b942df43ed893211a402e413389fe04cc1f684990d7611ee2a08073093d0fb609984ff160a0666234853d02061222099c00b0112264c9c5801b09fe04cc8c085bf0dda15041bc8107041504ce005808913264e2c01684ff0ce6042c2de85bf0dda1274039804102661a9415380d9097609c49d24133801602244c986c9182d035636e87fd0e760662005c2970522035400594a8811f4e8c2f7400b81aa023c8bd800b01a600b41488359052e042c26a84af131203641f640d5811e45ec00580d306b204cc06a86ef0d7e002c09980d50b6a4ca2237c6590f520b2a06ac00b011e04cc06a86ef06b245ec069906f085610a421687a10db10d060e094170595035609986f30016023c099939500ba45ec069802d06b2042c1a0848900de11a4a0a853f07da13cc27b80d488d311ec7d484691f7211bc7d74341836a184c275413382661bb4005808f22f6034c1ac869706821afe2158cac86831a5c0058075093e04cc34b800b00ea023c8bd80d3005e0a441ac810b0f86418436c82cb1b0a0d0424e89890d7e231a3e1c00b011e4e5434b857d0266042c822812722f6034c016802f05220d6414b84730cb2360415a887913124e8c0af84a7980e31948b084a68d2f002c047813322f6034c1ac86970f86023c0059045272a21cc0da887d00ba304423d487d811e002c03781330d2e45ec069802d05220d6414b810b260614f41f686d901ba02fc4c4447b88f6545a439c08f00164114434c5bb10cf122402e47c38db241ba34bd17b01a64114148810b0b7611cc34b842908b2509c4c480c90a7a4f9a34bc6591b020afc476930312fd11ce3478697131104ce005808f052245ec069939502161f0c099847310ce10b48c2846101ba032c06d87c51311219e239853b197e06d429d805d16de3ea423dd4771f6a11c47d5446988f611a47e44133811e45ec00580d3005e0d643e190610522042c099839f0a7601d416587ed82120d523eac4bb086504ce047917b0016034c1ac87c3208a0a643ea80750db204ca3eac5bb18222a2a3e1c10b0016023c148939522f6034c1ac80af08e61b4c806853b20de06d465f47a18c8e19ec341447d88fa0172047c291011d1e3e2dc931c8d8310a42298b8e8d6711545c7443596722d1c58d86b30cde10e468842e785ce10d460c408f8016023c5a0829709aa482c504828b0c56146a2bbc29709aa) (ReplayFast.packedGroup 6 0x164459144878b4e1be2241c559180d1176384866b0b3910d62ce8a40880327245128a67170a08f42004133826e2b72057c00b058e017400583bf026602bc1de84351c2a184c244443589d63144241443386f6002a1bbc0dd057104ce00582c7026605f600583bf0d0504ce0998a9f00160ef41df805d06ee129c2e0859b12ba2d1c219817c86ef002c1df8133153e01741de83770926002c1df8133153e1232099c13300160efc5a380af086a002c8bd845d0c262a6222ec43500ba002c62884ea886b002c1df8133168e04cc00583bd077e042c1ac848705220b0c26284fb204a05dc02e84350b82166c22e84891a1e11644f8896889f7129c02e44c580160efc246c3bd0906017222ec5c110c110d621a89c512de24dc198845d1e9904ce005848d0266277c31285690d8e152461b413393be002c1df805d077a04cc253c00b077a0efc1ac84830927170424484f52026534c3268786891b002c1bb89df090e0174057848d0c2612242b184f50d8e534a246c625038213ac2b090130c8e19ea243c00b077a0efc2e0805d0906327c43044838b82070223dc0a3006111be5ec922518a910d64da8439131d07360e6892a86030c042ae8d12886719c43378b34815f002c1df80ae87d70fac5a343f78d722c6c59c8439168e257459c86330b4a3fd21f5c6dd0fea1f6459e8b391b7a2c420a3c62d028d0ee618983548743055c2f4437d9b0a00c2099c9db163604cc21a435da236134a168c62505a2146a1adc7951ff50b462598b2a842748a426c414781ae19940438cc0826704b44ae407182fe06f2029d06f04fa4c1a014c14700ad002e03886f300160d6c038400b80520d64005917b132601c416886ef02661b646c2906f02160a2c830939525c20a648ca815506ba0f541e981d105ba0cb41ea81ff03a20fac24e8073058a037c26e80531ec63d9c4168bea80a7014c5f58db100a220b47bf84871e8a084c773405380a63e0c6f48eed04263d221aec64f118d0d6e4ef83538dde325a168c0710dde00a41ac800b232a0a644148133077100a65a080710dde002c168837d026600a44c994610d964fdc5954029827e1b6414b8029017e2caa168c00b02661b34a30899300360d741ad807103872cac0bdc15f0976178c5c741478156031c0f4413380e2002c08586ef026645ec1ac882913260a448ca814713120ad40bd865908aa166c011417b81ba5074928414780e21bbc005813322f6264c0a3843118c90556258852909a5051e099917b00160d644c9919510520e8421882990af504ce00586730266123403841338c4e002c0a3837d02aa0a4414c919509f601c4377810b02f610ac22a82d10b361704099417b8c4e00a4005814706fa05548ca80710dde05ec15f82c50cb61964363835303862e6a1a9c05d0b8234c4234417b82f6127c433417b80e21bbc005814706fa05548ca85c105220a5c145810b02f6367c1a98ad516550d4e0148649102a2caa0bdc46f0939051e03886ef001605ec148814704ba082c10291ab037a01042bb848082f701c4377800b02f6264c88084c482f70d740bd80710dde042c1bc829906a6115498f859b0b8225740c68133858a4634099435386f201c4377800b0902342415f925f064600a41ae817b0d32108c9e741c3a6fe2caa099c3f91cae25747c78b4716722c8c3358c5b159501c6005807122f60d64414939513260a448ca8297027e4c541f5862b06a61a740e18cc10cf6242425b8d8502661bb436c41338852042c7df8d810cb216fc09b813326061fc415f82bb09120ffc7278e5712bd070e005807122f6264c1ac8291262a10c41a9869d05320a2c8ca93951052042c0e183f720c210cc95f91171d2e2cdc463443388621a7431583eb07aa268c0fd8e4f0d2a25dc0398b370cf510c60ec854d0976174a1fbc00b00e20d648ca88290386403409b8291262a45ec4c983530d3a042c1fb92bf08e6445c2a0828487ef002c0388359232a20a40e1900d026e042c148931522f6264c1a9869d05324e541f583d503f60fdc21584550c9614ec241805d058a1c2c53e8b890e0d0fde32c82bf11f1070e038800b06b20a4498a917b13260d4c34e862b272a46541f58127052e0a641458829021615f42df85bd086641840e192bf08e602ac88b94b1059604d424a83f7044e1f9a1fbc69d08e64afc2a08c6318b232c44d18f0b08620fdc633824716f10fde1fb855f048e2d52218cbcf15b6300c0b389f8838701c41ac800b22f6264c14893150c560d4c34e9195105216fc21985bd272a0fac14c8e7d07aa07ec4d181c3092a124c83741c39cfa179c1ac9195105216f4148931522f6264c34e843100e6125c0e184b70a0d10c6148810b086110ce2198fbe88e703748de435386a61bb429c800b00e245ec4c9835905224c549ca8127053220a408584730dca193c73e83d507a6070c0ff82cd08a613e490b8291021611ec2be8c6318b2295c62a8e3f0fba1f7c3df87690ab23f9c5ae447382160d4c005807122f6264c1ac8291262a18ac9ca8127052e0a2c41486990d361b4c8068c9b1b0a15f488182cd180e15643de876516d2318c7f38a5686a701c41ac829100164c548bd80af0a724e5408584730d260d4c38d93a3026a46540938829026e129a2dad16b180d0d4e0398353088914e6005807106b20a448ca88290216))) (q (q (ReplayFast.packedGroup 6 0x15c409b412d8016042c01f83bd15f22cc437087ff0f261024123895c815f002c1df810b007e00241de80af168e04b423286a912ba276c5988af91116221c087412d913e2d1c02e8b2b167219bc1f5857d23163872057c009015e07dc09641358886063c1238a0c825b04b4057803f29aa00fc00583bf00ba0ef41fb412d807e2caa057c009007e07c444f852b27c6473201fc291053205f401f8a9f00121bcc00583bd077e04dc01f800b077e042c09a8c6500160efc085803f00121bcc0578359077a06640968693163e0b7c33b823b04b605a414b82c7005a1b642df8053093d096e085803f026a049c2da423ba1a20022096c009033200fc379800b077a042c096932706f60a5c9c04199821600fc09a823b03321b843fa87d908de01720ccc10b06b20664004423b807e0024379800b025a0dec14b82c302d21b0c315853f09e619ea096c0090de60d648bd800b077a042c34e8433169a4b2a01fc0af0216096c01f8299025900fe1ac906301ba00fa096c25b06b200240858693163e19d411d810b06b22c7c16f80af22f6002c1df8297025906663498b1f0cee066211dc2d11d3e002400586f302160ef413683bf12a20024142800b0de6042c23280af077a1aa411d9097121631a450e8907137e043c5bd423b88660b4474f800900161bcc163810b06b20ef409983bf0b7e08ea168c10b00120a5c12d83590d262c7c33b94a8850b0024379810b06b2002c1de8133077e09b470e85c508660b1c68789c91c3a09b42e28d0f136e01743378b9084b70a6400583bf0d0602bc085800b077a0d64099917b00120efc379837b05160a5c161825b0d8614243738c650c1e1b843fe87d3050a425c62c428592461814633423b84da248c4648dcd1a1e08ea12dc29722f6269406280d7109908de22f8866845b4614879834c83b74a1c09294c8831f25bc22189e6815f02bc0be412581b20b8c93040af8012002c0f894270d1e0b74057835922f60b0c15e86c30cb214ac43c8455212a4e8c92180c4815f002c004868f284e0af493e40098532002c1df868300120494057800b077e042c595854723f61be2004c29100160efc0928b4700160efc0928009021605b436f87f50ff61f641fd8b2b14622d1458d8af916723fac904850920562c42092c10b0522049409a800b077e063c632413586b207644f68134831f002400583bf02da06167fc8c5482d30a5c145835922f6042c062855b03aa4afc8c780ab176d0496085800b077a00241df843302d231940b686df0ffe1e4c7fc812482d30a5c085800b077a0d64099917b077e269436c80be826705dc8c7823107a904b617a935c824b28644198b788013002c1df80090d05048e18d8a8e807f450458f40098522002454f800b06ea10cc00492b9052e0b1c05783bf077a04942df812d25c600fc34d86990246108c1059423093900fe004800b077a0dd421992b9052e04b438082bd007e02bc32c8455018a22f4595412d851600fc168412580160b1c057849f024a02bc00582c70946508c0048433257200fc22a80c5273a2caa092c00b058e042c05783bf09261be2070c66b18c500fe0048a9f0216002c1df80af086600248bd828b052e0384a75803f0afa15ec632403f88660a5c004810b00160efc057917b05160384a7583bd06b2210c16384a3284600fc34d8b1f024a0f540e8832d0bbe04dc9e24125976e0ffa01fc10b00160efc0578433001245ec145829701c20b1c25183bd10860af432c803f08aa115c66792bf0ab503863e3803782aa1be2004c291015e002c1df810b0012121c2198009076e02bc004810b00160efc8bd828b052e095c37c40098012002c1df83bd046d004631292591655002600583bd077e042c1ac803701c2004434d8b1f0c260044070857d0216002c1df83bd058e0d6414b917b0516002405783c5024a1274091c4550c8e048c0624125a31e4e8c46d857b08010046070857d00160efc1de8433058e45ec42180091d3e0af405786591d52115406289a50bd615ec5fb89c904b600440c28db081c3042c00583bf077a10cc163835922f6210c01b82bd015e128c2848537007e1a144239261059a03843fb8961086a0cc47f391830d6d03868bd810b00160efc1de8433058e210c0048037015e128c29b82bd007e211c74f863d08ca0f1430c8d0f28f6076c062845502d100fe8bd86250cb2195c22a80c527ca076c33e82dd065900de2df81328013002c1de8359052e0efc08582850b7e184c004848d045a0f4c1e294a880130a1400583bf077a18941ac8433052e45ec2df86090c2e17cc309857d0986210c15e82c3058e02bc31e84650216195c92c867d0d3a1b1c16680c51eb6049404580a72352038401f8c650dc21fd43b08009006e129c0c782f3139604b4525418f86022cb41dd818f0d62366201bcc630622394c6ad84f1006e1a3403287110fc100260048d151c5a38ac71292451c2500263fa876118c60c447298d5b044213c400482f3145a381201fc4a1007e15ec63083a7134100fe7cc8d771f4a3e7c01f944c874f0e9c0c78d5a894f0bcc32944a19a0e38ec71e8e3900725302142c00b077a0b1c05783bf050a04dc249c52909450a1600583bd06b210cc8bd884305860b1c057810b077e1be429484a108aa03144d282850c8e048c246c3d9078a134a244cb4712ba) (ReplayFast.packedGroup 6 0x19fa08cd4cb25c5042e0248a00818b367437e8dfe815f14ec7c240378d9619ea005d10d00b10026005803722f60d6400483a50dae0adc92a905702260a2c88e80c5029641bc2b340378016042c096800906ae1b5c15b9255073208c453083fd064a00dc14b88a7129100de1ab92550dae0e641188386801700dc1df814322f60d649ca829100121b5400588292096264c09f8284801700dc0a180090daa0efc14b828b06b20a449ca917b001602bc08c812503b6056c40a84af06fa173208cc2970522002c08c84d52951046609d810b006e00243768143015e1b541df9395052e0d6414c800b05ce499c5d3886504da0afc08c91e9195d04ee0048037077e050c09d9394828700dc1df800b04b60a44377817d168104ee01b86d506ae0a441df800b0286055c0a7911d055e04ea0adc29905160a5c40a862f0e3d034e2d691d2815f1bbc01bc53700120e9482b829106b245ec00580370de602bc4c993150d3a12c434886bb09ae07fc04d83c0815f00241d28537052200dc00586f3052e0a2c82b835922f602bc0ed9025024a205408a80c5095e110a057c0090a6e00dc00586f3052e0a2c8bd80af01a61a743488507077620542f79166815f00241d2800b0a6e0a441459057015e066414b815a806f14dc0048297074a415c1ac917b00160664085835325f2208463f8993192e035c34e84b1006e1be45c7850509f2170490b82010c350d4e0cc8353192d0df66af911b0bf90d4e29b800903320a4414b828b074a415c8bd800b015e056c06984d50c561a745c786e509f217f20adc15b10ca046460a433f85b62e8a195c815095e174c2e6935b03fe446c26b4301889225e2168d3b3178d08b66c284d8827752a4905837c817f170c5c0400b825a02fc09d917b06b24e54414899305224be409f822d00161b54142d06f1b0a1b5437686ef223a4c5415f862b0dd616f45c78ad90cf508b60cc813b06b20a4405f828b045a5394632422d825a02fc09d819905a231920f2d13121da081a09dc13b1681070e19283a682f7030c03b415192ea017209dc0bf025a0664085813b02f6002c1488357053237b4a798151027e0a2c18080d71326070c3768b468387070c5a386d51b0a014c394867a838714ec4bb85bd067e11a48e981e482f702fc096810b0de6002c6f694f302a204fc14583011326035c0e1413b953e02fe0cc80bf205205ec09d825b025a0d6414880bf204a0a5c9ca886522f614fc0ef80c50016066464b86d50f1e41bc37581b50a7632fa0bdc12d04b645ec29f8359052202fc81281df018a002c1dd9395208a1fbc142813b02f61bb421a951082f7042c12d812d0a7e45ec1ac8291204a077c062800b05164e5437c86d507420e7483785ad057e14ec2758bc0827702fc0cc8352817f096c29f812d00160eec14b828b272a45ec05f86f302f604ec1a086910bde057a0bdc0bf0dda042c14c822d03320a4420040bf825a002c12d829722f60a2c29f881506b205ec19586d524e202fc31581df0c160fd44a6432b82f608b414c81991892321c5fb8c2b1922326481d8c7282f708b4096825b052e45ec145853f05320a449ca819902161bbc20080d3027618ac0bd422d825a096c14b917b051614fc40a939502860e8c11686f307bd08b629f812d04b60a5c8bd828b102a0e8c25d85d3208a4e540a1815f215a0d649d18199052214e4085800b1d3e0cac6f783f7057e0aec116826d094e357c88d8493094200fc0c483cd165908b612d853f025a0a2c14b9395028645ec1d180d704ae08b41de44a194422fcc2508a628a7f096c096828b06b20a449ca81db052e0a6428385390dda1bbc6038c63185e2f6462a8c592076313229cd17b02860bd406b92710011141e0cc8c6489370afc1cb425b825a2cac12d853700160d5c08586d523a61e3c2d68ba724ce415c1ce839b02320eda12dc12d001614dc36a829916560d5c24d853905160a5c37793ef102a096c40b449b825a002c29b86d516560d5c29f849b052e141c377813b27de02fa24dc54723e6126c54b453f825a14e682b800a8a6f06645a3451b980230842248b9685cf002c1ab8ba70739058617381608a0f474c37785bc89f70abc1598b8a898b0ef401844a784da25bc49b8981125620fc4d6449384da124a250c9eb1079124e51d89e716a6063c41e448d8cfa19fc31584bc890f470c0239293014e134c065906488df22cc59344578dae0adc77d444386ba173221ac3f322f6274c43c8875096a114c1a6849d07ba49a2219c01f15450fde5d783d487d719dc36143df8682057c25d89f30d2217ba1e0c87507a90ef640a87d487770fd4a3e43b785660e9e89893cd0b9d0dd601884bb0e690d06660808701ae2134018432d8b1a30ba195c3cf14f10c060668a6128c205e49ed42e3a04e2e52168d17b0862264a142c3570516049452682b325b5096e924872e847714145c741998012007c0968ce082fb042c1a083c082d322a42c18595163904b61d28008815f45ec0ab886310b1002614c8008807f091c11e8a0c80130024379800b077e1a0c148800b077e042c01f8009077a02bc0968a31166225745a385a315f2091c55f888b110e0f7c37090cb0ffa0ca43e985ff0c0a138c284832b0d861e5c34785e103c6059c4118cc2825b002c1df812d007e2d1a096c0af00160efc1de812d0afa)) (q (ReplayFast.packedGroup 6 0x604929852900ba19bc04983568123168c04885290a710246048812d163200f2096c01113be04b436d8091007a15f42d1918b0ac615ac7ad84d30d9e0804256861b0be24e8c244412d812200f4318845d007a02443188380812300f42be801103d2168c048852900ba19bc284803d0b362d24171812d147d07a60a4856a812314e49a485a2807b168c008809104ce00f40d9c1b30c32494a0d9c3c123da2e648cf403d8022024405280090b46277c905803d018a095430c921704c1031605293bc807b099c0088091014a0bac2d185f313be130c0f5818104ba157c8cf8207022a035c92985090a521484298805d0cde024c30686e30a821fec0f487a3041a00f40d980c4807b3794774874b0dfa00f42474267802202442d180a516750986211833905aa4852048c0910a71072e13384d28123168c4ef8529205602420aac2a104f242ca048c5a30a5200244ef80110122169c2b1856b1eb6134c3678201095a186c2f893a323f21572048c5a30a5211942cd86db001216d41e485f313be004490580910c7a18940e58f852902055412a8261108e0ee47c882ab1e8d05567c7866b0b4614a44ef81550c3650b42ae84e1274617c20e5c59b13be024431285a324161b6c00485b5079200440e5825504c2211c1dc87870cfa12b421182dd09ad15768398a6e8397168c048859b13be482c00881550db600242da83c90c623d6c59580a10396138424984952662498416f855c839700240e544d78c4a211c06f8577056a125416540918db6168c00886311eb61b6400480a10542024413d409b89ae19ec340809b079917760ea83d88b8b09e415045b58b6a14e22e0c66f1ff116d69a585a2847708ec33d41cb8c4a072c6c882b10595024e1758be305860b1404940f18dbe1fd43b9836d01e1168e2cd9298835f156436581ae818b02941758181098607ac0628093037606dc8cf40939ada024c6f3459b8012166a2cfcb5702bd1676296905c8b371bdc37a859b1ff219ac46a8ff90cd629522cdc6f70dea00447fc866f0cd601749568c0f00223fe433586e10fea1ee4337805d255a2c5409391ff151251ac548459583aa04e410245718ae201da2bdc153264515de3c8867c8ae3040c82e45678d3a19f416f80308abf0514991455d9b224ef22acc4b3262106be25992591aea27dc0d74541896649642a08847171d150625981d30ba114fe90e81e88a6f044c97a44d5930a14ba000c1d922ca5334000449389aa156a121cbc504850e8e1ea836725e903f6259897c81c340ac80280fd243900460048ff9002203847fc866f0022017433589df021e0d4c55a8a2318523cec6234353a316169c1a942ef85b6124c14240118022277c08785370d1e18948ea81f10de6496416685390a561b0c1948a9b05de0e8a29cc8cf1ff114de7fc866113be043c29b8c590a5640aa29bc8b91ff10046008852780c63fe2008c9df021e149c34780108a4f149c7fc450785b62c7a26ac2df0bb9124e1e58367101911a6815921d0a5a4a421fbd17b07ee45ec1ac80e30a3e14b4297947d0c710fde9c2868686a712cc2a3834d23d208bc951428585b6092c34d8b1e821f002408783f708d23fe43359073050a124c5ee4285821e0fdc2348ff90cc20a141a99072892716245ea4469821e3fe433586f317e90fde540810f821e0fdc2348ff90cde19ac36d9073050a017446a95131f6e30b42c48c4a850b41cc2be89df284e0a14422889d1f6e17ac9944469a12e41cc2be89b9231631621fbc10f0de63fe4335907309aa15f4249410f88d2100c7fc8507021e0fda283cff90cd61bcc55a44699ff2141c23485370cde14e436d907300ba2dd47018b6928263edc4b845398cd61bcc5c1453788d23fe433586f70dea41cc6388589188d11a67fc866b08d229d4379810e88d33fe433584688a1f43840ac45079ff219ac4f486f514450e9e31286368747295c52989cd07463cec7db8a4e821f19bc33089df00ba141c28786a900122a8442d89d510ae2abc120810f0d1e251454a80750b5e102c2c48ca319e6454c86580ed074d143e0048a8d08761eb2283c00914ed13aea13906a89ab19ac26a8c291e9e288a26aca8908763bfc54844bd80122a32221c59f0885129e02e859f24fd12862c48c3e8927462c631446980121bd455a4443886e45e221ac009155110064628bce87ef19ac55a43df803e33821c0cff90e1100361c0800c879718ac4cf43c18a92158a1dfc0511aad0ef60a0872a8507002414143bba57224a204bc0c3012d09ee004827a874f0c4439343a583fa24921c5c40307150a961e582a4809b011c026415f9b6e057a10bc21721110c360658808801b0c3400643a3939a289c52c941312710e861118738873352bca8a84bc870f0b6c8a39261108e33321bec43700b90d5e57e858315fd0d4e5e9858917b50c6e1d88f8e85d30ec467042e781ba1e0214cc54722ee448c4a6429786360ba401592da850b4abc1428baa80af005c0a9805685230d7c1f491a10e320fda145c3e9271d0a162c68c38846708cc39c425b84a639a20edc2df0a6906665d0917c82fb14540adcbab0a1e2f82049c0932215055e5918b0508922cf20a7c4b324b22e3c0a5c4f909a5050e4238340827f031c97e411989d6127402e40298232015c0248028827703b4a4c412d86621faa092c00f291a) (q (ReplayFast.packedGroup 6 0x88c1d080f0825b018409683ab01f24f6ca5c82b3055e107c149820f0432097c0a081fb0402037c13e8d0d05fe135c14b4219a03635644019118841f0eac07c94b90ad1013e7b38f491ada3dec7c98de71d1638dc18284ed0442013a096c3ab01f252e415785b481f30eac9cc841f044a05e408f894d01e3343459540618dee0182075d10502f1039e0158017054103963cc817880c31bc41d585c30166018407283f107d21bd4545863d0dae0adc07780e701d61e9c2a0925506c6082c40e940c81d70eac77480f91e2a35a407880eb06864e6c07d8f3709ba395207cc211041e3a1c9cc8ebc81e30dfc14f937a81cf0eac78a83e907de100c1bf84131e8e0c0c15487550ede463478a8f47060635a4076833305d647346c893a881cb0eac096821880c31bc405985c30756100c1bf80610f4e379407383ef07e20fa4a178ee901ca03e431e86d7056e03bc78a826b05d60d0c7a3830301e109ae1d5840306fe0b8479b82750eaa1dbc17682c51e8d03e62e180b30431039e1d580b30b861e9c6f2812d15161aa41a88f47083e039c80580f900a23a1a030c6f10166170c1d5806104331bd454540f99e8e100c1bf8f65083e0c1464e901b29ee0cdc2308f8d0ed61dc47bb82210f0613a427683e51f02476c7c88f370cee1a9a030c3ab0dae0adc45180ef025a018479b8fc1205d018609683f107560adc78a8d6908060dfc834875520f21dbc38680f91dd2018471987ef225223e207cd0bb04d603e47a382ed1bc904b61d582b71e2a1b5c07788a30c7a100c1bf8f6529e204b4a10939906864e6c3ab8ebd04323cda2fccf33134516968af90a105fd064e05283e10656081c0c98d84853f4e642d24003a13e000c14f45f38446539a291c0130a4517c6879800f08be10ac2e645ef801e385426945e1a21a325a2efc6d7246a0adc30e94388bb3012493145c58782246c2b145bb93c618ea1dbc6cb04664f6c1db94028b6b49cc15040578daa099407782a11b22015a2d2c7ef0409168e50c8aa90262306a2bbc62b10a20cfa0f4c6d703d1159e25d823b0b3d084e109853a8abb050410545418fde082a299cd59263d14c63f788248a471b5415b839726ae4ee432b889902f114869728a7a8a3b00241d291c08a3335649d8450d83fa0bfa1d0d4f7074113162628c6489bf12b426944d7896e4c3a262d451168d093e5e283f104ce075c06b83ef0dea0024127448fa6ae4b6a244d399129911a6256852109a5093e1278ccc88bb1b54226c6cb0d9e50e2203c4072732002441283a5033e4bd2119d3990466099a203c2b724ae49541cb8bb90386525212ad1770a8e456c0a0832b006107968bb81530282035c26240e18a8e03848b340138daa1bb415b900d0c4a4f2ca1c8d3f06be0794999849528e62034217801283cb0adc31286570d3650e41af86cf2796140c00485bd27c2404c2b48d591b1a440c7e082fb2396079406388308027189415b86d700260e5c9ba825487ff0f0429281530ad50ee615b86d7002e44743679272874b0d8c089826087032acc32f8aac86c30d7c8a1435798ca11a464b433980924a4a197d01309b10bc602e926b0cda53ba171c6e5093104060808c6f0a1a2f0a168d16724b252b48f48d5f045e0f32155c2d119210a1e2d8900c84cf151c4a64261856e495212cc04b0541095636b82b7108e195a127d2750b8907a692a81132239009e16b802683c7027c02b41b381463d6a096c2b70dae107ca78910528fd03c680e833281df00ac1b082af223902862b191970ad5024e17a87408117169c00485630ad63d6c9a589a8807b005c0eb813925c500d6008808b014a0bac01e86a90b36277c0f586db00120d1c149921517c60b541fc80930a56148c299805d0cde1b7c3fa80a1079201dc6b68f491bce3d9c182803481430eec093921114e100d601a876c8127022c01e801113be0d1c90a83eb26c1022e01e808b0a5614e2045c03d0de600f42cd89df0022022c94480a11ff219bc33093e3012601741a98c59239a07c2050c4b109a5024e00e84e103b62c7a045c6db011604dc2cd86db0c62277c7fc803d0cc2028411c80110126189434792590d860ca49e440a181161b6c09b8ff90cde01742cd86db0c62277c7fc803d0cde1984004808b07921aa4261801103d616fc7c28ee90dc203cc3ff8793012618940f8868f284e4c9c3618f9124b212b4194844d09ca179c28c8f8d0f661ec42fc87c90e9e1a24106824f0622101a049cc59035e078a045c0930cde017403a89170115024e045800901e1022e01e859b13be0044045825104b2244c9f1871b0aa21a7425692170142024a045c08b119e277c01e812d03021aa47c782c7038203ba096c08b0db616ea045c08b22c503be2618d9d1fb603bc03387170f6a147428c8fe109be179c2598fd68117166c01e89df0dc21fd43b08011251201d47fc89130cc204b40db832f0416022c048862503e21a3c3459259059a46a4361849306520bc4517412da51201d409686250d1e509c92c86c3095a179c39e81b3074a136a0d9c205034a04e49b1856707f104b69448631025a12cc62c412d80120552049c71b07fe124c14340918bb2134a01ec03d0afa168c00880910366004404880a5007a168c26189df025a494c294805d0cde16642d2809312a904b62d189df00220244052803d0986) (ReplayFast.packedGroup 6 0x1bb4043812d0fca05bc0e894cb021504de98a9396825b09e4094d2d925120436886810a81ab035423584851a75042e13c8009054103e68b786cd295d026e25985591aea27dc365860d013503c69a686e51f5a1a92070cd0f032a03840c381911a2d03860ca818b1a01035677a84791a7102ee10585f3041102ce7f283d480c34d347fd405781be433c11394b880a714cc22f404389e213bc7bc401380a6004a01fc2250911004e02b8039002600fc8068c65009a010c1d29129251a4702021d00d016631948be8e33080e250a01fc01300ae00e403080bb016600fc632804d0be252d42b18f6f02c22c0c5f880430ae102ee00991d280c3474c0598c6500c217c47bb401380ae00e42e185bd0daa1bb405d80130a4604340f486cd1a1252549538459283902ee02b85c30daa16f401c80d5017603c4021814100ee447406480c706be0382078c7a700d102ee06a85c30daa015c05d81a10086356441340d58072015c2e1845d01f21b5407786ed0b7a0354086810b01e209540f2853b12ea2f02078c2cb068a0bf410980f0821b11742b440d580ae170c36a80d51ab2042c40690231129042e36a80ef04b102ee05d85c281f3278c230927101ba036c070c3fd091d03562e18057017711742b485bc80a71b6c2e192bd00a500fe05985c3007e356422f8f7680af015c37680ba80c345f471980610a3502ee2e180b319b9018629089bd08922a4a01fc0b30b8609b4774818f13fe00fc180838a80af015c15f82b701aa474c2de80bb0a760abc0308bc9174a17c40f28bc080c303548e985bd0daa14ec01c80e11ab22f245d2880d00c250a2070c26d0a76038411985f11e6625d44bd40e18a760382078c975174902fe29d89a31c622e940be8c6280c3151c08a934f00c2548c1db40bb856e035415982af0072474c05f82bf017502fe2de80d50daa086c0a981410062494ca879091032502ee15b80d523a616f436a82b30072146405f85610176543c88d87ef101a408c030839b07fa50a419f40bb8a32117c06a86d512ea136c02380bb02b102fe15b80d523a616f401c826d22ee02fa02bc057057e14ec072cbc900b903865e48ba480d3082c10482230fcd015e02b87a700d234c426d406980ae1e9c15b80d523a616f415786e709b601a410940bfa81632c47764057856e03548e985bd055e00e405f82590daa0adc15980570ad20d7c98a92cb059e1b2c1e78ccc81ab170c26540bf855e096436a803904da0abc1328d9109b6543c07285f8817701840708ba4815f13e4352406186c640f201cc3ab00c2019402680af0dee00e41d586f11546007c2f0403988ca0eac618863108060dfc2a985df052a443437a82a7272e035400f8f191ee23e5c79c90690ea61d5483c86ff0ede1c3401c82c51e92392c2b184971f1100e61658d6d00723abc2208de70986042a057c6f7015e007c1d586f1017d02be1d5806100ca013437b86f10b8602cc37a86f1075602bc6328c970c3e0b42032c2bf00c21bc41d580bb01f20a54032815d01e21bd4086406587560a5423282af0c62100c2a9910d03ce035400f8d6d1e723dc415d80391e9203b4032870f0e2a1bfc3b88441087e0bb426184210bf6379a07cc0bb00c21bc41d580f902ba1bdc0b782950866043615b86f118ca325ca28861f09f503e603086f70de2170c2e240af820202ba05dc0610de20eac05d80d501e3007c37b8aa281ab1bc42f040bb80c20eac14a910d22ee0a4459340618dee000e1d586f1000623d2029c01f1f1d000e030800300da0eac0299333056e145c0f480ba80a7018400186f1075602ec02983510582013406a8415072d0356093805f02ca08cc2b1857d18ca268c65880d480a71bd41d5806100061bc403980bb01f20504078804d11560fc43f7940307de037c618806d0806014c1758289101a17a426b8453092e0a2c15383bd09fa12d49c98c97003e3c647c98f491d163ae47c48309077d014e07c80f10756018400186f1017622ac0938053098a007c72386de81f303c41d58061000602ec45583f11862058c07c40f1857e000a05dc06d0dce0abc026856880071bc41d580030dae51cc077834305420ee447a40038de20eac47a83ab0176000c030804d0ad210541d58c31069e0d441a183290de20e5c9dc9399033e1fbc119811301b63ffc4508153040e02ac2b1857d0122473c284867d192e318c6588cfc81770aec00140678d8e15a2001c3ab00060b2a029c3e9049e2d02026c6c70899000e02683e900c21bc423283ab08060dfc1c88053026e16fc6b48e8700ce05740f5841700063ba2033cd691e8e03b4743810d031a02ec10f80671f1a1c54a5884f70a0a1dc442a833680a701341f4839107260e3415783f100c21bc41d580f1025a06240a9814105ea00c402981291b0a127488d834d192e007c6734189875603c4096804d00c20fa41c88393055e0fc41f786f1080635640b1826704b220349a79037041e0bec632801f1dda35b475f818921f2379a107c2ff024a1274273924c825b013407883e907221bc41d58f3307be272207cc267165503c620b804d87560b2c1d5841f00c21bc423282b301f203c409b85bf1eca3d1c6b48e8701da0c1410e810d02ba097c0fd8ebd04b6037c026807d09ba50ac6f2410d9d0e35a41bf818d1c6611dc086907081e30eac20f812d04b6))))) (q (q (q (ReplayFast.packedGroup 6 0x64204dc09b035d0ad634c94a4855b00bc19541db810e076a154c5990aad051e3128146853f04ac7ea42978b6245f2148c87506c10a2e29491fb0b4e136c2a3929120fa2efa143c61500c107ce72c8f571b3a37fc7d181f31e0d0a0613a932084f31c9460942758ef21efc936426b878e3382131c3b30025097e21b866f238d07ce0f98bb084b7199c02e425583fa109a127cb2112b6059c55e424d9e023bf42368d42847f08fc2d785ad139108fe126823f0b5e271a126c24d001616bc12789b70cc2019c4df424f849a002c2d78011136d09362d7824d0c7615f4004894523b2049c32e424d8b5e50d44db4249812e17d211fc23f221a1aa42d385ad0b5e26dc4ae81690df108fe2d789c2844b151c2e7917724ea45d2110d21d0a8e45dc0f491e882d3001c2cd409782d21bcc259809713ee0d720b4c6ed0d05025e37993ef096605a4a9589f705be1aec04b871a82d312cca3694dd298619fc0b481dd0d261c6c3f2824c843f2e1463982411449073e86c9301039d0866423824a841f18ec905860283ff172c7f741f584921d2430241e9808e04540ff815883cf481460d41e5805e006c150404f954a013a0eac1771a064c042e741bb99a631e45ce41a19e1a3d9a0cfc0c9063248620cac5790bcd029e00b836722de029a0c9c47100b906461bc88e6831f11e402e418d831a512c4da418d8cc20c9a0c5c47f00b90626245805c830f029490e417183b20b6c0b84185835e4c520bec2890b3d03960728b1682f706ec1364171aa4635ca0b7c35903aa32e49d0416983be0dd20b2c12b047e354a0a7cf95186a3a32086d101108d03ee15383231fd23332056c983138e14444d74065855a0a0458f404f87022a9a022c00914d900fe00c941a806700c428b929c800f343400381d528a20d7c9d586f10e5a00cc2ba818480671bc4003945118c9001e1af93ab0dea00fc1d588a30012468416e82df289e0fa4003841f015a019400f80fb22d219ec150825927b6013c00b8033008a521c2088f831f1238dc7b88f8f0382155421240fb803e0eac20f94cf001202bc36f87f50ee63e2407d836d150103ee7c184c71bcd01961f483ab000e107ca2780ad299e1bc403240ad807e0eac1af93ab11461bd48d082dd015a19ec027841109a502b605784d2800f0eac0a78cdf289e1bc4003835f275600fc1d591a105ba4e8c1d784d30219001e0a7803f07560d7c9d588a30dea468416e944f003e05949d1919b075e03ec28084d3015a0aec1628f1912ea35b47cb8f7b000e379a0b2c01f07563e4a0a7c3ab07be175c01f83ab11461bd4a2786f118ca0434027814e821b02b4032ccab144a299c0468bf6809f1b2c36285cd11ad00fe8d0944f007e013c20e892f0219013e01f835f275600241f48e0f007100fe686835f27561bdc34f83ab114600248d082dd289e0fa43788165083e176401f91ad057e003c0328263103212e49bc872d009d00fe37b91a105ba343480a85cb097200fc131881882cb0eac1af93ab1a1a0fa415d8c31072e241480a84b901f5058e12f80de82c308ec2e64149846a112a09dcd251fcd04de2b685731d5501a603480bf878e0a1a034c56b0d8e1bbc9a685490a96151c36786cb0b5a4a9ca6986550646516c9a694d30caa2fb4136868f1ff6136c3748069017d005600a817a825b390c65b41299e4615bc73840e593ca08fc40d8b7080cf04a44898059003e18940f894270d1e019c77d865504fe10a4072803520f503962a3915b02e200c2033c12900b21a3c37986db03e21b1c364806702a605040a480e525aa0d04a88827f0259039609480590d1e1bcc48986db003e019c01a814102a61b24363942703e217ac32c827f006212dc946932719122cac0f891d503a202ac07283d48253277c22b81290c4a509c34786db0de6404c32a86c7251904a6004862528c204a42cd868f284e07c43798137006a166c36d8625027619543639277141504ee21485eb178a076a09bc62528c20fe4004868f03e21b6c95683c91ece3e3c7cb895d16460c44096827f056a367c1a386c30cd23d24149820d09223dc43478f97255a1bcc232862528c21b9c0a090d906823a2c9c185e702ce35b4021886b027504b634781f10c4a07d48e786c2825315f431294610d1e07c41ff8019005609fc8f3894881bb007c7fc402984f20374014852b025100a6379812d0216012c024802922e6011406e8087026e242437a81610ad24ab410586c70d9e532c9a6907b260e088c43c849c82c31bd4376812d0216012c0248029026e242402280dd010e058410594cb044621e4251849d0b7e45cc2f594270afa21e411c855103761a44361832918b22a7426490cb16a10586096810b00960124014917318c900a6096810b0092012c022827905c2473c6cf80c901b21bcc37a820b04e200a40dd82ca805304b4085804b002e00a406e801b008a4e5c275849f0dda49d48e7827905c20c7c36185090de6012410582391b3e2d1c0079493239205a42a2412d8de6443409b40e5889e081a06ec6f304f204dc00480e505c2032406c80dd27c614f4886810b1b22005c29f94ca81cb1bb40b78279026e00246c8825922e6042c022801b0dda24240968087125e532c111816101ca1a3c9188cbe81cb042c02286c3058603920b0c009212a1fc42e4867b09ea1b2c2da8868825b) (ReplayFast.packedGroup 6 0x26c44b88f11092020403d807f0dda24648a587670f560d2a017c8e1013201e403e807b00fe1bb401781d922e605c45bf82071b760b5c16980b11262284c6e080b525fe37140578dbf2316119c2d6805c815f01e40ec8b7f00fa01fc03d8dbb05ae0b4c058800900f245cc0ec8b7f040e01f403f807b1b760b5c1698931016a449c97880ae816b15440a284b504f902c60ec820722e612ac2578551004205f486980afa2e62d5c8e0402f805e061c488402f8dda0264478802f040e24644588b7f00fa01ec442851109722ff46e2402f867e075c0ac809900f200bc06480cb1abe02bc365862b0b9a02c433c80b4815f00bc6af80cb0192075c05785cd097601e440640b585fe08a405d40b18b9a12ec37683bb028a167c8558d6b05f23ffa057c09903a616943768079010201ec03f86c70d9e172c6ec8df90cf62e3c16c881511b202bc2988145077502be31e80b1017202d405b808100f636d42b9856f1bd637dca6986510dd212542328dd31d06527467b402f8132074c3768079010201ec03f802f0d96171c2e58dd91bf21f1433d82d51bd604340578df502864e641388db51b9615cc3ac414380f602041e38de0805f01e404c86ed005e006c0e9815f028a050c0a3867d0cf60b5425c83ba828f01ec03f86251216051c17f81251bae376c15d86451b9d051e312890b010201ec16a8679077617346fe85011bd618fc6fd4143810201ec03f810d0286376433a8160828712e41e28fff05fd00be0eb81d3028e00bc01890ab05b235ac189810d199900be0eb814703a600bc0a1856682bf075c0e98159013201e4138820b238224bc114828f02be0d0425d8248845347041bd87a482b31bb404c80790a8e4c640be81d303ae0cfc11485cd097612e41a88271261605621a8c547263208a40be81d7019215a42a385cd09761bb40a9815f028e0b6466682f98da620420acc27101be082c0a98159028e0c4a114c17d03ae074c2a38d5f0d3e065428282711ad6082c0a9834082fb081c39c822904cd026637688e101320294478817d1232029417c851111610be603e808100fe3b0c75b82f9078a3aec76486ad1d8d05f66a0813f273d0266376817d11c2074c0eb833f0132027c0a3867b0d020b641e6859e86971334458430b828e52ba0bec17d06150cfe0ec888482fb1a7c04f817d11c10c2e44281d911c10b46a8a82cf85b6135212fc6f11239090e1a5834c83b7019c36d859b13be076c1a88011006a4f0c0f1928c83b70dd4087806703b6097c52141db83b60dd20f1c6cb0a96151c2a4833f0732078c01841db83b619bc22141db80ba019e2cd806703b60d7401a810f048628cc1bb8a34848700d44ef80110b36090c5798171169d090e4ef80110b360ddc57a817116b1076e1ae80670022166c0ed85890b224ab44b341db8b36019c37087f30efa0d744ef801103b62b14956896702ce0e0c1ed8b3104862d920edc01100ce277c2cd810f06f2076c51c80110b36277c0ed87f300ce4ab4561896500221b6c2cd93c313be4ab416781cf05b61df41ae8067021e0b440b38e7907060e141ed830b1122066c3af869f0f0a3a242ed83e286f3019c2cd8af886bb166c03389df0022043c51b8b5f02e22bda033c35d0b3600444ef835100ce076c571435d8b3600444ef835100ce076c36d835d255a0b3c0e7933f13450b461ec886f07ae0f641ed836520860b420edd3c303b50d761ae810f14a50d76008859b00ce0de44ef40679646019c1a88011021e2cc48ab85890ffa1ffc3e9879306ba217c42e92ad128e091c8ae946f0816142c2898807081a176c468435d80220d442cd86db255a0b3c4ae81cf267d019e0088351006a166c36d80670cc20d745844067806a2c24008803506a2019c2cd86db06bb4ab416781cf157220e44a9406786a200d4008866b161a019c5874351806a0d442008011006a043c52389df0b360d740b8800920e629fa1a8c35107020ddc58d438196460d464ef80110b36043c1a8837714a60de60b88c2e86ef52cc2c1916086a3277c008859b021e0d445274375806a277c008859b021e291c1ae817117b10d7601a8b1086a305c4603410f821e07ae06e8034821f043c0f582eb212e0d44486835d167a4c5437a8c5903b72f1421881d903b613841ec435d86a218c436d816d06ba1b7a1a8c35103d6019c1ae91570dbe019c45f435d80121fd43b98ff90cd60db455a4351a12e07ac634806723f231c21a7c54708624b548ad84e083d7002444e9073113a0bac0f58aa1152a275454691570fea1ee454d8a71240e061454041eb83d600421a6c0870112033c068946286770cec8554213814a084c929415982a605040f490ab02b10cfe017862d067d0ca60438328867f0b64194433780621384a1b433385860bfa195c2c709350ca633e8cff0d0107361b68aa082b300c49608158826b04d40e643279e863d7c2028ee4804f009c98a4323819242ba18cc45f08c200bc1bb43098a66116a180c66300b906660048ad30afa016462f819915610bb60048ab4831b0634004804f025e0bb4093917719610bb63c49445289106360c689bb136219ac64842e1a21a277a0fed4790ac906be0d781fd04d10b4611f85e8859f00241e44255803e1b7a126c3b30012034c00940d581aa0932124c505032906be11182548323092447b4117822e)) (q (ReplayFast.packedGroup 6 0xabc3538038826b45dc2b486e720421b1c36780ef093a4c241644091a416087404390350117034c37c408781164ab4043408b8012022a00cc00900320244956822101a6482c122859d03a22ca2048c0190012021c045c2210161021e9058075076216bc9558813029a1ccc2b1828f055e0a249af8bb9252252a426d84ad21be021c33e401981a6006459f403981220b241cb4019a416034c004835f026a006401c808b206a0294148d1710df1022e004920b06be04d400c803901a6146404582910df100662d792ad1f6e006209ac297262a04d42d78fb725560f04147929123850a5e81a8a84826b034c09a8c5c85230644868413581a600249058039231645dc04b85a7024e4c5409a8ab11926297c63e8b7c851f01cc29684a282f31fbc0bc854b0ad10a2e883836105b60a441ee82f6850b13d41844271852a4a1c5a0426f865e13d495a426b85c2038e29c80e2833b34a4304918a81c7038c004826b00ba2bac0058aa904de06742c68c3e833b47fc0938b39033a02c2137c9010016277c59c834f016109ae071805d001209ac00589d714d22c4c56b426b93be2ce44b586e10fea1ee460d82a917d2026c62a41e783ce26da071c0e300ba41cc2c6859b187d058650c92dd136d03d66a5946f01ea08540b040e381c6166c554425f85b60f4c58f8473064a1232126c5a100b907461af887507a60f5416e81d101bd091628f84de83fb0b0c65a41b38872017200cc733005600641e08bb305ae0cdc93081fc814309142d381b30141091614594688017002c114c01116f107c6316802b05be0d9410594ad1175002e00580110c7a07c40048aa920e61bcc2508c6683e31b6c0b6907f0869002e00889df0452091450c81f100163214338800900ba2aa461f8f3b18360d4c62a400ba84e12cc00541f186fe00444ef82450c4a244c0f88293167252bc1428c55097613820f8c01114322fa44ef824514b607c43b1903906da10d20f8c08d00760bcc19882cd03e23212124ccab058632a2122c01118f508a61148d8b024e0dac00885a322ee3152114c00900222aa207ac0f5048a1812112c0a5095e136210ec0090071008e0cc802284170d94a9241f7a5120a82012d1e5004907d62078c1c81fb0024536836f0ef61ffc36f86e100b215f407e898c82f7329c0bd8caa83e715b475641d7844e2d9a0e7c5cd016107064178795103209bc05983f507a903067fc8c80805300a40604187805239220b2c0290e050586014906682bf2bec59841599e6606f44e441479ee22e347bd4143810607ca09ed19124361bcc14a8451041e07dc2e1410d8662439c942813a81772de43cf8b5c81731bbc5504027804e156a05ac295278d02c605880b911c602ec63180b514ae0a4c14485e881ab197c67040b5801631943788b69016a3134058800915360cc41b692970eee1dcc1ed8b2b0eca1e2c7f3875b25ce0b3412089a307a6280c36793188177002c3768c64816b002c30340b1980e02d45d280b127d6315205cc0091536002c63280b5174a16e42d68c2f13461c9460340358016319401a86f116d100d60058c65016a2e9405c803518a902e601480091536002c632837f016a2e9446e93bb2a3e268c3778c07189a04bc2cb8247229a1cdc3c587cd032e4b9c20481f50c0a17fc10e830509c60f9a01ac03501a6301a005c0b901763154005907e8177035452b810f1ff219ac05d40d5816e007c14a8c550cd6076c05dc6f318c502de7fc829518a902d605b80b518ca09ac05a8c6501aa315433680ba81ab02d463286ed18c6199c90d8c58816b002454d80b520e502de0048a9b016e31944d180b50dc21fd43b980d523ee280a06ac0d511c6043439f8c54821b02dc2e08c6481ab02dc632800913462a6c9028c06816f268c61780b7180e00243928a9a816f1bc405b80bb8dda318a05bc009153602dc05d83b30b5230bc23288e3049a4b5c90d8c5908be199c5b540bb8b52313428a8b691346091c3548c2f08ca2b8c0b3883b1406073c3748e8500c2399205bc009153630bc4d180b50dde31348e98ae302ce20ec8c88a0318aa073c3368eaa816b0cb463286ef189a161c6174035816e1bb401a40b1816a00d6632803517b20ddc61740358db602c405d810f14ae31340528035003e416a05dc6f3016f02dc63291f918c502de05b80b5816a02e60048a9a816f318c5d284390dde0bc462640b58dda318c05a812f13460f1c2dc900d1cb6316205ac5530dde313405a836f0ef21efc24140b58afe30ba058c01118c902be242805c810f0c74043844f027902667c986431ef1020616d862504320b44528407f8382017203ec0d500b900be31d910d041e4b5c112848680530204014802f01321fd436f866b11fd00a601780990fea00a44859241010223fa014c919122201fc44591d503e201f437980291a4223c44208745227902668bf807c81034434488407f805e225c040807f01321bdc475915711a50266017807f013234f44854099805e225c04c859b00fe486c46691570dee239204cc02f003e01fc36f40818dea225a03fc009247e216a03dc6f7021d00be470807d005e247412f889700f601fc478407b80f644f40b28745105640e41b78fb1024e0a5c461407f8dde2472017c02f108101f6004885a805f247412f86ef005e238203cc12f182500be445802f262a) (q (ReplayFast.packedGroup 6 0x17400089951f1e0a54012801900ba00bc0878001010626541498289003e0dfc00482bd05860b1c06087db0346422c0a1883481830094087801f052a006402e802f0002020c4ca82c71b3a000c0048269061244843f1409180ba00044ca802f00061b6c2e1892304da3c1a041c29305120094087801f005e0064004809101060bd4022835f01c6034c0e480c1036a03d440540e3804a043c04885ab04aa1fd43b980090399034e07b804501060a54012810f04aa1fd43b9874301c6034a07bc0450106009414a810f04aa1fd43b9802f001200044e7837301c7049c05893b101ee2032022c025021e0a5412a87f50ee60db4000804481a7000c004800106e63ac453940c185260a24012808305ea043c9d890cd1019020e01280910b56043c1d8829504aa1fd43b9802f000600240008085010620dc4298373271207b2048c025021e0a5414480010e66441c440408187b600bc0018001143d01665ab80b0809f12ec058403f86be1b42017c02f13be02440588003003a0d3c012402f85c20614069802480070b8437a80910012038c1a1802f0dee00fc88383e91c1e000a01fc02501c600bc37b82eb0002100c135810f116e291437087fb0ffa0fec3e989b7009e23ec6338be9007e3212027c001004a038c01786f704d622dc52286e10fea1dcc04880090db6244c02c82db130a0204027818d06e100be37b8001018200bc5228161086900be012826b0db63edc01740c181820242071c09101c6030600f80070181038e00080e30dee04f42be80fd18a904f60009073086903f6048802524ea042c00481e527de13841e980e704d6276413b917d0a1e0f0c03a81f50595038e37b802501224c5409e93ef069d024648f8184810f09543fe87d30ff60fec00f800116622c2c43f80fd166900960488295001202440a080e3004a021c4ef40e3828a038a043c001010e2ce20a2c14520e6000487d414181c6002400085a322da30fa071c091052a000460d409185c2000460d800901c605040c28025028a00044ef81e704ba16540488c5481c7038c0008c6b18cd038e0a2812f029a051c0a0812701c62c540b48001030a05f411c82512812175c62a91650d9e281a0c2c001167105f6093808a82d30004633414d800226da0a3c01f028a04bc00082e9136d05060a3814122d5051e00480010b4505060a280010b0605040a3859900ba01d42be814500020024073837311ce1dec0a687ff13fa09540058aea829b00044c6414780021c240008009119505160048ab10002443421a414193f604c45fd413d8002315209ac00115d5048e3689515295e4e34a5782db1a15043e00c826a81fb14448ae803e81bb151c05840118a8e1524365832903c50006489800105120a4c00880dd0c62038c12b81da80c746cc1d3401180c60374008800113be076c379834d03d6021c588406381ba004400089df03b61bcc1a68087163610ec8e380dd03b61bcc0314087810e02c207ac05d1ab246cc0db85ef028d01ee90586e6807b12cc058402187962032000c0210002166c318801f018100860008169146201ec000c0210002149a011c73901610086379810f1462000600080dd03b50006008801d0046000431880b103b21ebc218894b04160fcc35a802104b10006008801d004600f431880e3016207640008431129617948c7836709c2024403690d5170e128a069c19d016100f601e80108137007c174403d804600f412e8595003a02c4048c1d90862082c048403d803a076c087931504aa1ffc3c9809b0162076401e8431041600c40a288df1479026e04d80b0814345f4058400183b2252c6b9800105ba108a04bc58100b90246a668030811721b4058408783b20b6c0b883d7130a0c342974067956a271c6238725185100fe6a594bf1e0613c418380f480330064a7c80b080330064058402f98ca019c62a401986a6006404b848080330d4c00c918b0b4e00bc90d803f22ee021c1ab8087005e28448c585a722ee3edc8f986f901160fdc343852d0a3e14bc9d7408b8032462c2d38087005e486c045806722ee049c07e408b9f6e462c2d38087012208fc606808a81230e8414c408ba316169c1a986f9005e024420c808b09b642ac17f84910245022e7db918b0b4e0d4c37c8091083245dc045800903d2099c44c86351685024600c8fb703aa093c7324087a316169c04880a524a6021c1484091a3160d4c2d38185168100be1a9918b0b4e0064017820f012202940c280a1192d0246017820f00321b64004917101220992050c06716650246017918b0b4e494c04386f8805f006436c8353001245dc7db91f30a3200bc14a8721101900be00c8353005e462c2d38c97007f019c640402f86a63edc8c585a7001245dc01f863b005e1b3414d94a90d3e09c2045c54722ee3edc26885d3001207a2043c0a5241614a428f9177044a2f140be814103a60cec01840398a02065200cc019003e021c0cc80390b5e0c6a01cc00900720284048920b043a022a048c087241614ac868809122ee04d481088c08123021c0fc90d1001200e428c819122e214ac905821d007e15840239137022602441a386c323721d74260849d03860caa048c0d3027a002412c4039810e02440fc90350a56482c004928921a245c409a814103d215840588233055a12ac39c8267111e00c4a5880d91776) (ReplayFast.packedGroup 6 0x2546b680a91ef606647b840a98dda0ed4377809d1f12062c7b84095876a02540548d6708fa358a054c3b5015e06247b640958dda1bbc1da809519b20276137853a812b0ed40c68091831e358a031c6cd0d92195c2818d088097051c97880b0808f00bc005808923310086341804701224b1407c82db22860d9c02580c700420d1c43b404ba7fa1a44962871b067a03245f1404781f21a0c054835f22de011c08a804b00c5011e341804717c60b0c341804717c60b6c0549279058a0d7c1a6809501a604141c382bb2805025634180a906be45bc07c811b0526018a023c68301520d7c16d927906c20d34023809510ea0a2c1c381430d96073a023c0f90d0602a4023811106be45bc16d8361069a018c08d80d7013a21d4256814b0cfd035e3cd84a501a5018e1af916f05b649e4474834d01ae0c2c66681ff00c5011e1af916f05b649e41a681150aee011c01880d703e2333436b812282231a0c054835f22de0d3409b82db01f204440f883cb08f504461af83610712048c36580d7012a21d41458143039d02a60548111257e03e434182db069a044c43b804903e20f2c2708031026e45ba089c0a901f21d42054c11101f21a0c05482db17c6043c5b3926104620b14161811701a5044607c868305b6066c9fe83d709fe044c068c2db07ae0d34064814105b64ff40cd84ff02223ffc01e887681930b6c1e9813b033502a616d834d01921b3434080d107ae04b4054813b812a013c270412d85b61b3433e951502272f8c7ff834502820442068c0c902420a9401140a980f602a2064c2db0a0e450c93080c916ce0c9443b8be30cfe01ee258807a819f04d405840c3807a134a055c03d284d02260db800a80b3007401a4041826a0f5201bc089028d007609a80370112030c06680cf01a200740e586f703c100de01b86f700b21a0c105812d00821b3c09483d507b200c418e8bbc808304ec096820b01f202c40a386090c2200f41038205299a0104055855b00624afc08985950fd2393c060413b8d961b340c1814680b304ec0e581430d0500de07c9315029201640a181cb028e141401b414992120f641eb86cd28a5016607c9315025a082c0b194cd0ab6138401883d900b2357c0a4416382c61be40eb90d30395075e0b181d7020a041c06380f9262a07641f5910883b30fac1eb41d781be1c8c11381d58c0202c20b1c25302c504b6096804f028d074e9e1813501ba051c105915b009e14d20b7c0a505ae4b14425892f07a208b42ad413d845a203207cc13501f21bdc00e813d03a6081c104825d02de016401191c083a703e437b801d013e05bc0e8c059016204b419b416f81f21bdca918682827b0d645d6829d02de0f6419b82d3025a051c058813d046a108c5ad843c81f31a0c09a82db01f20f5c044814301220b3c37c41cd8102144401241cb826a05320e1c6cf028d06de0018131000900ee86b803a83474afc2398542833f049c050419d807a053202ec46700b90666236805c832311d402e418d88d601720c2c51500b905f62c7805c82e3112402e41698b0e01720b0c59300b90566336805c8163173c058414d8ba202c20a3c5d3016105162ea80b0828712e4058414183ba02c209ec4b5016104ee2f180b0826f077c058413583b202c2096c54d016104a62a780b081fb036407e406584fe0192088d1010431043e20981d68203072c02e40fd819e067a07bc15d0259019615780648127017429d80930cda33c205ec0bd0d0a50f4166813a81eb002400140a781ea03dc0538ea081ef18fc09b40f583e63a842b78fce814f04a42b786411f99028e835823680f707c404480a3006201ec08a80a68123002437983db0d061bd4048800301061dd40b880b681db0d9c2ee40e39a5202c2000c001190d034e0008158818300044e440b78002087a04dc0010555024e00081008123000463240878002299a041c001170902060008c98808b00045fb403580022d1a017c001189100960008c72803f0004578400b800230aa002c0011449000e55b800180021bcc0024001805e000c00082e10016007c5728a490279007e170801e800b0b840128005003e043a002c005003f09543fa8773001200041b68aa8800b00bc0028e9f00060004005822913ae2ba45158ad106620234124400580020bac0228295006a00140418081003e29140438956810300d40178003052a002c0008aba803f020401285a7006a002412a87f50ee6007c8be812706e629c200fc01f016d020e14a8001006a02040128fb7164900160408025010600147db80b08107000c01782950016007c09a400581021bcc017800304da000414a8923068e1aa4232800b05d63bb476e82bd058e3b546a183030ff203b400240358102000c0128045005e0a5400582930512002400089df05b6020c0498091068e21dc6af89d906ce490c01a825e8127441c43840918106000c94c408393be020401782930512009400486f30b4e0d3404989d9106a044408a916e81030a540c2802504d6441c1af805d005e0a541498289000202042be8199132a129c41a857712050206040809b04d5020614a826b003e0d7c000808122863202022c02f004a002400c810f003e0a540418519012203040698bff101a182402292430161034e14a80250032043c00f80830122184c060c0250032043c00f82950106)))) (q (q (ReplayFast.packedGroup 6 0x86010951a803b008400e40958042068a000c0950001078601082ee83bf4d0c00041c18042070205dc0210175077601082e683b7008447e41d980424f020ebc02106b507560108286835f00840d74069800200840344065804201920e9c02125fd0186010806081e3008407840b3804202ca0e6c02105c5072e0108bb483930084a7341c5804220920e1c021085d06fe01084728267008409941b7804212620d3c0210f8d067e0108922833b00848004199804243b20cac0212141039601080e4831f0084a08418b80424b020c1d1d3000105f6010940a82f700840d3416d80421f9a0b1c2e50001056e01093748297008495f414980424d320a3c021256d050e7df800082830084848413b8042111a09bc02120a904b68068000825716e400041238b6e000208dc6d50001045e3698000822b16b4000411380422db2088c02116c503e60108b5c81eb00841fe40e980420fe206ec02106a9035e010826c81a700844b840c98dd60002060c021159d02fe0108b82817b00845bc40b980422dea05bc02116e902ae3748000813716c40004093804207ba001c00313e902361e380008113000c4904087804212a2013c493004d002e010800a8107008488f4081826a075203dc0010b72458a03cc0b1028e13f4a58401f9abe04d400f83a280e3003c0e74059830a4d62025c0010dda0024025805900422cc40e98c6c80b3012c609805900e24b7c90d8b3118da04d4088407198e2012c6098aa11e6a03a409380710a76056c6724071935e23cc5988c6d026a08140a48111056a154202cc00118262a846388c670366056407489af078e3dc2025caa1141e012c001813123de025c61c404b8042283c5ba8059004209b40254059800216c461c80bf078e31a40b8831719b1012e01080010096502c02c8071025601e461c8c7111e647dc3bc87730e761e2c0cb875b02ce2964573829504c501e6095805900f21de41b940798e8e1f4c14f80c9251d01c64e389af030a18143eb87930eb624e414a89b702b2334202cc059133a05a44d7405982fa093461c404b806a01644a2805b047a2a5455a8071155e01e412d8171009600040108a95155e05c455a825b128a05f413682690b5211847e640798042016402d8079009e09b203cc0010b5a2a544a28079017101c60008021152a016c02c894500e216b43778aa104da01e62c594b680e30004010805900e21bbc1364071806a2ad4038815924362aa2038c059128a016c11e8cd080b7008453b4059800216c4029c0dd0ac5012e0298f0080070084601804f1826012c5ae82410006306c00080590dda30a202cc169030a056430287cb0fa1000e000802116ba1bb4614800306620a54527404b8002012c98d86c500b218ec60d4059800216e40048a8d078e403461186ed1cb630a2025c04b15b6013c6098c03132220ec25e404f8dde0002025c0010dde008400086ed18062d74609824100964eec58d816918520614001805b06620f6c52783611849012e0108001076600240ae826d1c863862001c185000501161d980008077002407b401f803e04d40e183d4806f13cc0e740358dda0002018c1b305e100be03c8aa0804b3dcc7c5805d1ef900863788000803b543c1ad8070801707ec13640078b161614609400582d23dda000c00701ae0002001c1690545000600180590016037400280010c76443431186210cba49cc018846e800b021401b40038002034c3414001800e007402c8007000602dc0028001008a0bac046808880071bcc001401d81ae021a001c007006a008400e8087000200ec03d400180120164003800b0006000400c802f004a02dc0b48d210d061f3c0df804a80030024001800b0032013c2d580010de6020c0ac80808107067c910404f8d06030402c800b0032013c00384690612020c017800502fa08f46758ccb21aa012a03dc0070105013e02c804f00f6001c0498087010600ee0048005008a020400183310075024e03d8005010e011404680070de602dc044c00700160374139817b0ac501ee027807b0d06021c003800b00320004041809b0102056405e80f480f7002c00c86830156026a027c0d7000f1bdc0038034803f011c3914007801603e437a801d0112001c34180190c4a0b6ca8a94af235e01eca4f84da800f00240448003000e1bd40058683003a090c07c8625295e092c04080dd003e545416d804f24e6138442782950c8e0d240008be301261e6c11f849e81131a0c8868001022603e40058683056a0222089c01d000e1bd4004800b000602040228087003e073400280c1011a0f0c089887b02b20df426741138a7604fc11f8075093e25fc27a8bfc81f303e4341401f805e0094002883b003d03e637a8009221a05b40018f2d0001022606e803d032a012e01e80dd039d00c601881370095011e06c9052801703d40058059000a04c404483710ef21efc0238024800f1a0c0038034808f01641b5804681131bdc04480f90101022604180d701ea0dac02c811301ce239c0448087066207f465b411381ea1a0c02c8005010e0cc401d80d30089044601e819d028e1b2c11d40f980b2002c3798009004a000c01780050afe220a06bc0210069034e01e91690c3e1a0418f80c309b2473400e8338807700ec1b640c98392175c01140af8456088c0e240a9a02602742694095876a) (ReplayFast.packedGroup 6 0x54402ec32300b901c60018295006a0c6423080930595019e027803523961e9c08184db00b101760478444807b00f490d8002807b310401a804f000a15f40048a9515c230e4623803d025604544ce8281180500f60018035009e096c0c28cdb051a0c8c04a82b91bd100c6193805d01d1000e01e80310006019c61f4003809e00f401881710096000c002803500e201d40c28cdb29223dea03ac067190901c612d913480cf0c04670403d80620014004812b007a251454a8aa914d6059c745865f006a2ad201ec005025600c401e89b7006a03544e3403d800a04540338005022a4cfc3928ada8063000c0028009006204ac08a8c41184626fc3928aae806300f4001804f000a31ec02589bf0136308c0188035191d00f601e8003009e2bb4620804b048e00245578181000a059c41d85bd1cca2cf450e808701c500f60888003000a15f401e80b9017a034c095809b060203e40d994fc807b4cfc0604003801200f40028003022a019c99f8adb0e4a29aa033c0050afa0024601806585022a5201ec0670006019401e8509000a04ac06189c2807b0024002812b128a045466d849103c6034c4ce8991083624b44e1803d07c2364426c406780060014004804f006a0194095811500ce336c0e9849700e236a405d8247199101c64c18991136e10ec66b406780ce02b42888a81179e1c945eb4003809e00d400180598a76016466d4003809e000c038807724a6045c0388003009e01dc052832f000a026c01a8e930646018403a919f0aba27bc27c90ef0ac207841414077800a026c01a800900ee027403081e30af60a8203bc00501364a2482e8077020101c6027800300e214249298009006a00142de80910abe02a40f182a08123045c01a8005001206e40488093033a03f431481f68123002416582b103ed01c60018035009e3a4c0048cdb064602540488071012e0d141094097814a045c0028009242a42ac04b919f02de04e41b4813c812f06c410d4091806a336c02783232a1e000c7498005013a16f40f1809101be0ad40ef8b4081230024081810704b206f2047c10901b9000e0328035009e00240478091012e000c51180bf156a106c6234097809e00d40328cdb03ae025c05e8cc90482286204bc15919c1024666d81d7000a002404d8285012e028c0cf8090814705640be8eec812f001404d81d701ca02467768ee5031a3b8a047c005030a3214047809b01ae0394776819303123b9469b87a7065d023e0c28003000a15f400481b314463b0455a4075806a3a4c0048061233e03143a680a9028501c603080c480cb013c025804f000a04540958c130012019401789ae80cb002455080050afa47ba01cc6af1e9100de7b880911ed1008612380f8800b00d401c8cdb000a013c06486c70042032c28f8096804300dc7c78075030604b401a802121c642c40328f911d0e334c3208c4115da059c4df4021806e3e3c0108ee900ea03243648183009e079c096803500e204cc1e98fe9130e0ea466981691f2101c65988b3d1672257432f8247017d00de03a803701921b24027803919b602bc03884f7011e2572038c12d01921b1c0388005009e03243638075006a04b401b80af0072127c03980a2815f154c00385971871028e66d89bf039e025c01e82a7057e06ea03ac0050306008403a897f0072336c01a8005009e04fc06380d9006e154c0c18021025a002403a81c7015e028c2228e231096037201bc1e7025a00d407d8f8f006e03fa07dc0c90d92013c01c8cdb0042079c0968035006e304c0858c2301f63e4c27b808f1635042e2fb8eed01ff308c07dcc290cbe306a01bd1e7019100160c18037025a02e401b811102e2013c01c8cdb006e04440968e15000a012a01bc037029600e466d81bf02c503a67ae8f41080a3b8a01bc03919b604b470a8021006e0c9c72b8191267100de01c8cdb021200d4064804f0d8e00da073cc69030a323a032c0e900ca538201cc0c90d8e013c284812d07da003c01c81ce8167323c0c28112814f011c8c4407f95420614555407b873a0e5c1af819880d7052c04140218192013c36380210292434c0ec81cf0162088c2d9816d094601fa010c0c90d8e013c0968035004201ac03d8107012e147c86981cf001e127a04bc39f027e1e7438981ce80d701fc083803680430324010804f0d8e06b403a856500d6025c06486c703ce04b40538b39167a055c1808fcc814f404c87981ce80d700845914037aa1e446c01b85428043013c0c180c90d920084035812d07aa0f4c7f48fc101fe04d40e0406b81d2052c0df844f021e02cc28681c0804303243628183009e01ac05380e9029606fc22795290041029e03581e901921b240c181e7014e0f4c1ea91ab1eaa042a035c1e901921b140c1804f03ce04b401a8009039a03ec37282a70596079403a806b291a05541f684ff0a85029e0c1804f03ce04b401a800903d6070c0498105039642e486980e7014e079423140e78012039c0bf41eb8306079c00480e72a0600240f381e503d2013c09680351eaa0a8413b82cb00ea03fc22f80a7200a0fb20f4c04f029204b40ec8183006a067486980c9088a03fc40c86c70161079e06486c50c7505a63208aec812f025c0b48c12814f2cf459180a71e61016602c804a83c7045c977416183463ed458d81611661068e58d81b31671)) (q (ReplayFast.packedGroup 6 0x2c98691270036007400c86cd27a20cca00cc117003100761f6930d022e18940cd934f06d2226ca69401b8012449c08b84bf0c4a00669a7880c802b0034001804f001e004c06b814903b2005200bc00f022e013c06b818b000600341f681d128b100560008295022e013c0c58035058e0af4149828909460fb400a81a7005a10a44a4830b0d4500560af81608027013c92980d6801f013c06b818b000601ac0a481d9001a00d403081d3020e00640528819041200248938001022e0b0c149880d242a009c5fc934e801b013c00680050292434c050800b004500360278035000a07640ce800d001e03e44c88c29149e300c198858b19a9003e02780050006421c004800d006a07640ce800f002624e44ce89c70afe0cd2009c597002601942cb872502ce2ad473d8a26802729ac3928ae0801f001400480d300b61c94088400d806a013c00282391826002405b8aa114b231c43ad878b229a26ba002c08d0001000e0228001809e000c002800d00360034000803500060adca398315001e0e5c130925706c65254684806302b603d48e781b722060334214880c801f000c00082b7001e0034a398013002a06541ca838f0c4a4e644004013806a000c00480cd046205d40e1921b28be203422a8012802b000c08d80eb072d003e0268002801b0004002800f001a06ac0da81b900060adc13082050f6e495c0ed9494801b003400180050256045424a851d056e35c40e29402801f0014004800f0256045407b400f800a000400681ab00060adc7f982610f6e048403c400d8006002400a921b002500060018005001a04ac007805f0001003e00e800d000a04ac8798035014e003c27e8d5f200a00ca007c0050256000c01a8d5f200a336c9ea80470302037c86a94b1041a05cc11787b7002e00ac1608025001e00c4014402b80060dfc6b78d371ac2347c69784e501e60c4410b401d80060014006812b003a00040068005035600aa019c4d300b100ae001811b006a0a9c19582bf21c64294a018bb90bda077200ec003023600d4002800d02560dfc00e81ab06560afc0dc806f28062ee4669803f03ba11842a181bb19b631040a7805d00860c3c0798165042a0844744401d80060014006801b8256000200bc05100aa3a02007cf4908fa3d02006c0170056000c08d8035000a006c0068497092a0cac15f8cdb009a500c01f813703ba438c0dd8c41191e053c3558038801b006c00b8003023603bc007802b006a001408a800d0c62002416582b30076062c49793bd0542029417d801d224e4bcc28b872101da0e6c09280f5027e127200ec2051e6604d44ae401b802e000c0078005022a003431882bb058a013400e80030236002449793bd00ea09ea007c00303b2003c0e48223000a021c0a480d70316041400d400f81ae005c001818b029200ac08d800f08c600cc1b1839b010601cc083849c801f005c001811b03b200ac03d803501e2001408a800d0c620024893800f00060014043814903b2035c0c58147018e006e02b80b0801f006c00181490236001411181af028205b424e800f260e10b4215827b06be3d82019c00302360014019846300da12740a08223299500ae00b800500564e6400e8017000a04540048537040900ae0a4818f02f62fb40169118803b005c00281150075005e0068631002e0072006c005005600d401b803d009616f4006818519b652440ea853b2a1e05e488d805d041e05f202ecee51dd615cc732400d809600f401b803500ba02fc6478059048e05c42f78ee5231a003202ec035138d012e015804b221a270a025c02b006e0024025910d1561012e00281150e4a4434612403d806e00140048aa1009626bc08a8278806f00ac8868c42805700ac61f4021a4660082015c02b000a045400489b718361c94554402b800600244808012803b00142de80030012008c0428012802f000c00493d50025000e01a8003000a019c0958123003a543c543911b0646005c8d58071059604243898144803b000c00280670256007401e807102a1007600b800500ce048c0958071022e007432c865b0c4a080c0a8401d8006001403391ab02560174726802a802f000c00b83210275005e002800300ce06a40d28123025646ac0388205002e393400e81510057404c0a64017800600140338077022e026c09580710056005c016811d023e281432586d10c3a068c01b4077800a000c0338123025601c418c807702fe00ac15c832302a101de0028123025601c4a87815080eb0bf4165406780ce000a038c005000606ac033d3011a0605dc058405da02600b408f90eb028900f622f8461005a036c0bf400d82a2018403e40038006013c886800d007a02d45a0403d800a0454095803a801b000c90d8003053600f401a804f000a019c0c0805d058a0afc8da85bb00e20c8c66d807719a601d4271800c80e3019c02e806f000a000c14d91b5057e0b140c0828d007a013c669807119b601d42718077001b01fc0b881a11d023b64006818680ff013c01a80e680ef01d42eb805d057e00f4027803500120f6c0df90e30376053c059807f191e1abc873407580ba0afc01a804f00ea029c0dd80e680eb017415f8cd3006a013c04c80e680e300d4a87911b0a861c4c96b827d0252073a02ec07102a2000c14a8035009e0172033c003052a00d4027806700e2) (q (ReplayFast.packedGroup 4 0x2c6c1ed804f001b06040074007800e0004027801507b6049c0c08e4314e2060400c814921a60202003c04f0302006c009837f210e002c0008aa1000e01ac0788ab500b6338c0068e9102ce2a52003c0150022001c541401b800200540c08e43024e00660458a708027000c5354001803200240008ab0801f005402086cf003e033a006c6ad0d56004a000c009003229c4000804f0036003c5f1804905b60d340048003001a0084076880d061610a46a0811880432f8c16d834d000603440a581bf10ee0784871400d802a2f8c02482db03024ff466090b100d603b40ae800d01c1007600a8b1a8037006c004801500322a3400c804f1542165c513805b06621eec973401b85da006600a80190036000c56d401b8f8200640018ae08033006400d85850b2e013c61c401b80320054601804f000d006600a8019180600541b787790f7e1cec0b381970042013c609401984ea0dba00bc089002b00340294013848e05ac8ae40118b2e00ba000c2c30001003e1638000801b02ac000400b800202ac000808d022e013c06b818b029207640068035001e0eb4005856500d2152404f80a50a4a004415894188017013c06b800f02a6002c0a490d303160eb4004800d002e0062007c001001a0024007804f01ae062c001806b0292076400980150402) (ReplayFast.packedGroup 3 0x35000a013c00089c7000200240018007052a251400a8939066226bc4c8880512ba004449640078002034a001c00101a600044ae800d0006001c0058009014a013c09a820700d6003a006c00d000e0004004894512ba24e4008c1350219002e027800900022514003800d136e26bc00a8991130610ec79a8127133a40ec4df800b01162572006c001138d001e0008009000e00544a2815d002e04c402780d702fa32ca003c92d000300240018007000200443bf878d009e005409781811c8603e4017801d100e0f6c0064011802a0004003812f15b6300c0c08e432086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33739 : (runProg 6 (evenMask 217) (s33739,get4 s33739 0) p33739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h82 h84 h98 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s33739 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z689,(R Z5033 u45 45),Z689,Z689⟩,⟨(R Z1605 u127 127),(R Z5759 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7034 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4400 u29 29),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z5372 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R (R (R Z5859 u53 53) u63 63) u127 127),Z1832,Z1832⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7250 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4692 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R Z5529 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6733,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,(R Z7472 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z546,Z4857,Z546,Z546⟩,⟨Z1358,Z5650,Z1358,Z1358⟩,⟨Z2244,(R Z6860 u98 98),Z2244,Z2244⟩,⟨Z3579,(R Z7755 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4026,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z725 7),Z5054,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z5781,Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z7079,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z291,Z4494,Z291,Z291⟩,⟨(R u82 Z915 82),(R (R Z5402 u63 63) u127 127),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R Z1869 u116 116),(R u61 Z6003 61),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2874,Z7277,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z430 65),Z4741,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R (R Z5557 u29 29) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,(R Z6756 u98 98),Z2058,Z2058⟩,⟨Z3384,Z7613,Z3384,Z3384⟩⟩,⟨⟨Z574,(R Z4881 u45 45),Z574,Z574⟩,⟨Z1393,(R Z5678 u107 107),Z1393,Z1393⟩,⟨Z2260,(R Z6881 u116 116),Z2260,Z2260⟩,⟨Z3649,Z7791,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4119 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z774,(R Z5249 u107 107),Z774,Z774⟩,⟨Z1738,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1738,Z1738⟩,⟨Z2620,(R Z7146 u98 98),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4586 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1002 84),Z5431,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1923,(R u61 Z6215 61),Z1923,Z1923⟩,⟨(R u128 Z2924 128),Z7378,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z473,Z4796,Z473,Z473⟩,⟨(R u84 Z1215 84),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2080,Z6790,Z2080,Z2080⟩,⟨Z3443,(R (R Z7689 u28 28) u98 98),Z3443,Z3443⟩⟩,⟨⟨Z595,(R Z4899 u53 53),Z595,Z595⟩,⟨Z1436,(R (R (R Z5704 u53 53) u63 63) u127 127),Z1436,Z1436⟩,⟨(R Z2292 u107 107),Z6925,(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3715,(R (R Z7817 u98 98) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4318,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z799,(R (R (R Z5309 u53 53) u63 63) u127 127),Z799,Z799⟩,⟨(R Z1816 u107 107),(R Z5835 u45 45),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2668,Z7181,Z2668,Z2668⟩⟩,⟨⟨Z334,(R (R (R Z4647 u45 45) u63 63) u127 127),Z334,Z334⟩,⟨Z1070,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7444 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z491,Z4828,Z491,Z491⟩,⟨(R u121 Z1276 121),(R Z5623 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,(R Z6839 u28 28),Z2166,Z2166⟩,⟨Z3528,(R Z7735 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z646,Z4986,Z646,Z646⟩,⟨(R Z1574 u29 29),(R (R Z5737 u63 63) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2427 u45 45) u63 63),(R Z6995 u28 28),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3821,(R Z7849 u116 116),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3895,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z5038 u53 53),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5768,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u128 Z2486 128),(R Z7043 u28 28),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4418 u29 29) u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 (R u82 Z891 82) 84),Z5379,(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1836,(R Z5863 u53 53),Z1836,Z1836⟩,⟨(R Z2848 u53 53),(R Z7254 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4706 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R (R Z5533 u29 29) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z6740 u98 98),Z2030,Z2030⟩,⟨Z3337,(R Z7486 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z551,Z4862,Z551,Z551⟩,⟨Z1374,Z5660,Z1374,Z1374⟩,⟨Z2248,Z6865,Z2248,Z2248⟩,⟨Z3613,(R (R Z7761 u28 28) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4046 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z740 71),Z5209,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R (R Z5787 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z7104,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z295,(R (R Z4509 u63 63) u127 127),Z295,Z295⟩,⟨(R Z942 u20 20),(R (R Z5407 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1898,(R u61 Z6059 61),Z1898,Z1898⟩,⟨Z2878,Z7287,Z2878,Z2878⟩⟩,⟨⟨Z444,Z4748,Z444,Z444⟩,⟨Z1182,(R (R Z5564 u29 29) u45 45),Z1182,Z1182⟩,⟨Z2067,Z6761,Z2067,Z2067⟩,⟨Z3390,Z7623,Z3390,Z3390⟩⟩,⟨⟨Z579,(R Z4885 u53 53),Z579,Z579⟩,⟨Z1424,Z5691,Z1424,Z1424⟩,⟨Z2280,Z6896,Z2280,Z2280⟩,⟨Z3668,(R Z7798 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4251 u63 63) u127 127),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z778,(R Z5268 u107 107),Z778,Z778⟩,⟨Z1773,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1773,Z1773⟩,⟨Z2652,Z7154,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),(R Z4595 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1013 84),Z5438,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,(R u61 (R Z6311 u28 28) 61),Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z7391,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z479,Z4803,Z479,Z479⟩,⟨Z1222,Z5588,Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z6811,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3469,(R (R Z7695 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z599,(R (R Z4903 u63 63) u127 127),Z599,Z599⟩,⟨Z1443,Z5712,Z1443,Z1443⟩,⟨Z2336,(R Z6936 u28 28),Z2336,Z2336⟩,⟨Z3754,(R Z7825 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4334 u107 107),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z805,Z5321,Z805,Z805⟩,⟨Z1820,(R (R Z5846 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2674,Z7198,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z338 7),(R Z4658 u53 53),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1075,Z5496,Z1075,Z1075⟩,⟨(R u7 Z1992 7),(R u61 Z6635 61),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u128 Z3116 128),(R Z7449 u28 28),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z512,Z4832,Z512,Z512⟩,⟨Z1282,(R (R (R Z5631 u45 45) u63 63) u127 127),Z1282,Z1282⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z6844 u28 28),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3534,(R (R Z7741 u28 28) u98 98),Z3534,Z3534⟩⟩,⟨⟨Z651,(R (R Z4990 u63 63) u127 127),Z651,Z651⟩,⟨Z1580,(R (R Z5742 u63 63) u127 127),Z1580,Z1580⟩,⟨(R Z2449 u107 107),(R Z7009 u98 98),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3974,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z710 7),Z5042,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u128 Z1639 128),Z5772,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u128 Z2490 128),(R Z7051 u116 116),(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z269,Z4450,Z269,Z269⟩,⟨(R u84 (R u82 Z901 82) 84),(R Z5387 u107 107),(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1849,(R (R Z5868 u63 63) u127 127),Z1849,Z1849⟩,⟨Z2854,(R Z7263 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4719 u53 53) u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R (R (R Z5541 u29 29) u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z6745,Z2044,Z2044⟩,⟨Z3353,(R Z7591 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z559,(R (R Z4867 u63 63) u127 127),Z559,Z559⟩,⟨Z1384,Z5665,Z1384,Z1384⟩,⟨Z2252,(R Z6872 u116 116),Z2252,Z2252⟩,⟨Z3618,(R Z7765 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4082,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z748 71),(R (R (R Z5234 u29 29) u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z5796 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z7132 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4551 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z947 84),(R (R (R Z5414 u53 53) u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1903,(R u61 Z6103 61),Z1903,Z1903⟩,⟨Z2897,Z7303,Z2897,Z2897⟩⟩,⟨⟨Z459,(R Z4775 u107 107),Z459,Z459⟩,⟨Z1197,(R (R (R Z5571 u29 29) u63 63) u127 127),Z1197,Z1197⟩,⟨Z2071,Z6773,Z2071,Z2071⟩,⟨Z3425,(R Z7630 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z585,Z4889,Z585,Z585⟩,⟨(R u84 Z1428 84),Z5695,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2284,(R Z6909 u98 98),Z2284,Z2284⟩,⟨Z3692,(R Z7802 u98 98),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4278 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z785,(R Z5283 u107 107),Z785,Z785⟩,⟨Z1791,(R (R Z5824 u45 45) u53 53),Z1791,Z1791⟩,⟨Z2658,Z7163,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),(R Z4610 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1049 u29 29) u53 53),Z5458,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1954,(R (R u61 Z6343 61) u116 116),Z1954,Z1954⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7418,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z483,Z4811,Z483,Z483⟩,⟨(R u84 Z1226 84),Z5602,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2131 u107 107),Z6815,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3498,(R Z7716 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z628,Z4949,Z628,Z628⟩,⟨Z1490,(R Z5718 u107 107),Z1490,Z1490⟩,⟨(R (R Z2345 u110 110) u125 125),Z6964,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3761,(R Z7830 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z185,Z4348,Z185,Z185⟩,⟨Z809,(R (R (R Z5339 u29 29) u63 63) u127 127),Z809,Z809⟩,⟨Z1824,(R (R Z5851 u63 63) u127 127),Z1824,Z1824⟩,⟨Z2683,Z7220,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4671 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5508 u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R (R u61 Z6683 61) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 (R u126 Z3303 126) 128),(R Z7459 u116 116),(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨Z522,(R (R Z4837 u63 63) u127 127),Z522,Z522⟩,⟨(R (R (R (R Z1312 u18 18) u25 25) u28 28) u58 58),Z5635,(R (R (R (R Z1312 u18 18) u25 25) u28 28) u58 58),(R (R (R (R Z1312 u18 18) u25 25) u28 28) u58 58)⟩,⟨Z2198,(R Z6848 u98 98),Z2198,Z2198⟩,⟨Z3550,(R (R (R Z7746 u28 28) u98 98) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z657,(R Z5008 u53 53),Z657,Z657⟩,⟨Z1585,(R (R (R Z5749 u53 53) u63 63) u127 127),Z1585,Z1585⟩,⟨(R (R Z2453 u107 107) u127 127),Z7019,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z719 7),(R (R Z5046 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u128 Z1650 128),Z5777,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u128 Z2500 128),(R Z7072 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z287,Z4474,Z287,Z287⟩,⟨(R u84 (R u82 Z905 82) 84),(R Z5394 u45 45),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z5872 u63 63) u127 127),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2863,(R (R Z7270 u98 98) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4727 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R Z5548 u29 29),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,Z6751,Z2053,Z2053⟩,⟨Z3372,(R (R Z7595 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z570 u28 28),(R Z4873 u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1389,(R (R Z5671 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2256,Z6877,Z2256,Z2256⟩,⟨Z3635,(R Z7775 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4102,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z758,(R Z5239 u45 45),Z758,Z758⟩,⟨Z1726,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1726,Z1726⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),(R Z7137 u98 98),(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z4570,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z969,(R Z5420 u29 29),Z969,Z969⟩,⟨Z1911,(R u61 Z6143 61),Z1911,Z1911⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7341 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z467,(R (R Z4783 u63 63) u127 127),Z467,Z467⟩,⟨(R u84 Z1209 84),(R (R (R Z5576 u29 29) u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2075,(R Z6785 u98 98),Z2075,Z2075⟩,⟨Z3434,(R (R Z7650 u28 28) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z590,(R Z4894 u53 53),Z590,Z590⟩,⟨Z1432,Z5700,Z1432,Z1432⟩,⟨Z2288,(R Z6915 u116 116),Z2288,Z2288⟩,⟨Z3708,(R (R Z7810 u98 98) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4310 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z795,(R (R Z5297 u63 63) u127 127),Z795,Z795⟩,⟨Z1803,(R (R (R Z5831 u45 45) u63 63) u127 127),Z1803,Z1803⟩,⟨(R Z2662 u116 116),(R Z7168 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1056,Z5471,Z1056,Z1056⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R u61 (R Z6543 u28 28) 61),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7437,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z487,(R Z4823 u29 29),Z487,Z487⟩,⟨(R u121 Z1268 121),(R Z5609 u45 45),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6833,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3505,Z7729,Z3505,Z3505⟩⟩,⟨⟨Z635,(R Z4973 u29 29),Z635,Z635⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5731 u45 45) u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2406,Z6976,Z2406,Z2406⟩,⟨Z3776,Z7843,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z194,(R Z4382 u29 29),Z194,Z194⟩,⟨(R u82 (R u65 Z843 65) 82),Z5360,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1828,Z5855,Z1828,Z1828⟩,⟨Z2764,(R Z7228 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z362 71),Z4686,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,(R (R (R Z5520 u29 29) u63 63) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z6726,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u128 (R Z3315 u127 127) 128),(R Z7464 u98 98),(R u128 (R Z3315 u127 127) 128),(R u128 (R Z3315 u127 127) 128)⟩⟩,⟨⟨(R Z541 u107 107),Z4847,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u82 Z1322 82),(R (R Z5642 u63 63) u127 127),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z6856 u98 98),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3569,(R Z7751 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5020 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1601 u127 127),(R Z5754 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2463,Z7024,Z2463,Z2463⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z700 u110 110),(R (R (R Z5035 u45 45) u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1606,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1606,Z1606⟩,⟨(R Z2479 u64 64),Z7038,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4402 u29 29),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z853 65),(R Z5373 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z5860,Z1833,Z1833⟩,⟨(R Z2771 u125 125),(R Z7251 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4698,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R Z5530 u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6737,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z7482,Z3326,Z3326⟩⟩,⟨⟨Z547,(R (R Z4858 u63 63) u127 127),Z547,Z547⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5651 u63 63) u127 127),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2245,(R (R Z6861 u98 98) u116 116),Z2245,Z2245⟩,⟨Z3606,(R (R Z7757 u28 28) u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4030,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z733 71),(R (R Z5055 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R (R Z5782 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z7080 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z292,(R Z4498 u53 53),Z292,Z292⟩,⟨Z928,Z5403,Z928,Z928⟩,⟨(R (R Z1870 u98 98) u116 116),(R u61 Z6015 61),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R Z2875 u127 127),Z7278,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4745,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5558 u29 29) u63 63) u107 107) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2059,Z6757,Z2059,Z2059⟩,⟨Z3385,Z7614,Z3385,Z3385⟩⟩,⟨⟨Z575,(R (R (R Z4882 u45 45) u63 63) u127 127),Z575,Z575⟩,⟨Z1421,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1421,Z1421⟩,⟨Z2261,(R Z6883 u116 116),Z2261,Z2261⟩,⟨Z3656,(R Z7792 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4194,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z775,Z5251,Z775,Z775⟩,⟨Z1765,(R (R (R (R Z5813 u53 53) u63 63) u107 107) u127 127),Z1765,Z1765⟩,⟨Z2623,(R Z7147 u98 98),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4587 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z5435 u45 45),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1924,(R (R u61 Z6227 61) u116 116),Z1924,Z1924⟩,⟨(R (R Z2927 u116 116) u118 118),Z7383,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z476,Z4797,Z476,Z476⟩,⟨(R u84 Z1219 84),(R Z5584 u29 29),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2081,(R Z6791 u116 116),Z2081,Z2081⟩,⟨Z3452,(R Z7690 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z596,(R (R (R Z4900 u53 53) u63 63) u127 127),Z596,Z596⟩,⟨(R u84 Z1437 84),Z5705,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2293 u107 107),Z6926,(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3716,(R Z7821 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,Z4322,Z163,Z163⟩,⟨Z801,Z5310,Z801,Z801⟩,⟨(R Z1817 u107 107),(R (R (R Z5836 u45 45) u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2669,Z7189,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4648 u45 45) u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1072,(R (R (R Z5487 u45 45) u63 63) u127 127),Z1072,Z1072⟩,⟨(R u7 Z1986 7),(R u61 Z6599 61),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7445 u28 28) u98 98),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z492,(R Z4829 u107 107),Z492,Z492⟩,⟨(R u121 Z1277 121),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z6840 u28 28) u98 98),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3530,(R Z7736 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z647,(R Z4987 u53 53),Z647,Z647⟩,⟨(R (R Z1577 u29 29) u63 63),Z5738,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2429,(R Z6996 u28 28),Z2429,Z2429⟩,⟨Z3823,(R Z7851 u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3939 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z5039,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5769,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2487,Z7046,Z2487,Z2487⟩⟩,⟨⟨Z247,(R (R (R Z4419 u29 29) u63 63) u127 127),Z247,Z247⟩,⟨(R u84 (R u82 Z892 82) 84),Z5380,(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1837,(R (R (R Z5865 u53 53) u63 63) u127 127),Z1837,Z1837⟩,⟨(R Z2850 u63 63),(R (R Z7255 u28 28) u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z386,(R (R Z4707 u63 63) u127 127),Z386,Z386⟩,⟨(R u7 Z1143 7),(R Z5536 u29 29),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2032,Z6741,Z2032,Z2032⟩,⟨Z3339,(R Z7488 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z553,Z4863,Z553,Z553⟩,⟨Z1377,Z5661,Z1377,Z1377⟩,⟨Z2249,Z6866,Z2249,Z2249⟩,⟨Z3615,(R Z7762 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4047 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z742 71),Z5216,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R Z5788 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z7106,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z296,(R (R Z4510 u63 63) u127 127),Z296,Z296⟩,⟨Z943,Z5409,Z943,Z943⟩,⟨Z1899,(R u61 (R Z6063 u28 28) 61),Z1899,Z1899⟩,⟨Z2884,(R Z7288 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z452,Z4749,Z452,Z452⟩,⟨Z1184,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),Z1184,Z1184⟩,⟨Z2068,(R Z6762 u116 116),Z2068,Z2068⟩,⟨Z3413,Z7624,Z3413,Z3413⟩⟩,⟨⟨Z581,Z4886,Z581,Z581⟩,⟨(R u84 Z1425 84),(R (R Z5692 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2281,Z6897,Z2281,Z2281⟩,⟨Z3677,(R Z7799 u98 98),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4254,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z779,Z5274,Z779,Z779⟩,⟨Z1782,(R Z5820 u45 45),Z1782,Z1782⟩,⟨Z2655,Z7155,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),(R Z4598 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5440,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1937,(R u61 Z6323 61),Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R Z7395 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z480,(R Z4804 u107 107),Z480,Z480⟩,⟨Z1223,(R Z5589 u107 107),Z1223,Z1223⟩,⟨(R u121 Z2119 121),Z6812,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3470,Z7698,Z3470,Z3470⟩⟩,⟨⟨(R Z621 u45 45),Z4934,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1484,Z5714,Z1484,Z1484⟩,⟨Z2339,Z6940,Z2339,Z2339⟩,⟨Z3756,Z7827,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4339 u45 45),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z806,(R (R Z5326 u63 63) u127 127),Z806,Z806⟩,⟨Z1821,(R Z5848 u53 53),Z1821,Z1821⟩,⟨Z2677,Z7199,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z339 7),Z4663,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,(R (R Z5498 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R u61 Z6639 61),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7450 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z514,(R Z4834 u53 53),Z514,Z514⟩,⟨Z1288,Z5632,Z1288,Z1288⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z6845 u28 28),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3545,(R (R Z7742 u28 28) u98 98),Z3545,Z3545⟩⟩,⟨⟨Z652,Z4995,Z652,Z652⟩,⟨Z1581,Z5744,Z1581,Z1581⟩,⟨(R (R Z2450 u107 107) u127 127),Z7016,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3986,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z713 7),(R Z5043 u53 53),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R (R Z5773 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u128 Z2497 128),Z7052,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z270,Z4462,Z270,Z270⟩,⟨(R u84 (R u82 Z902 82) 84),(R Z5388 u107 107),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1851,(R Z5869 u53 53),Z1851,Z1851⟩,⟨Z2855,(R Z7265 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4720 u53 53) u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R (R Z5542 u29 29) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2045,(R Z6746 u116 116),Z2045,Z2045⟩,⟨Z3355,(R Z7592 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z561,(R Z4869 u107 107),Z561,Z561⟩,⟨Z1385,(R Z5668 u53 53),Z1385,Z1385⟩,⟨Z2253,Z6874,Z2253,Z2253⟩,⟨Z3619,(R (R Z7766 u28 28) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,(R Z4086 u107 107),Z35,Z35⟩,⟨(R u71 Z749 71),Z5236,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1706 u98 98),(R (R Z5798 u53 53) u107 107),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z7133 u28 28),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4554 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z948 84),Z5415,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1905,(R u61 Z6111 61),Z1905,Z1905⟩,⟨(R (R Z2899 u54 54) u64 64),Z7325,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z460,Z4778,Z460,Z460⟩,⟨(R Z1203 u20 20),(R (R Z5573 u29 29) u53 53),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2072,Z6775,Z2072,Z2072⟩,⟨Z3427,Z7631,Z3427,Z3427⟩⟩,⟨⟨Z586,Z4891,Z586,Z586⟩,⟨(R u84 Z1429 84),Z5696,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2285,Z6910,Z2285,Z2285⟩,⟨Z3694,(R (R Z7806 u98 98) u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4292,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z787,(R (R (R Z5284 u63 63) u107 107) u127 127),Z787,Z787⟩,⟨Z1792,(R Z5825 u45 45),Z1792,Z1792⟩,⟨Z2659,Z7164,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),(R Z4611 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1051,(R (R Z5463 u63 63) u127 127),Z1051,Z1051⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R u61 (R Z6411 u28 28) 61),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z3046 121),Z7420,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,(R Z4815 u29 29),Z484,Z484⟩,⟨(R u84 Z1227 84),Z5606,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2136,(R Z6816 u116 116),Z2136,Z2136⟩,⟨Z3500,Z7723,Z3500,Z3500⟩⟩,⟨⟨Z629,Z4950,Z629,Z629⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5720 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6965,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3762,Z7831,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4350,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z810,Z5346,Z810,Z810⟩,⟨Z1825,(R (R Z5852 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2757,Z7222,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4672 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R Z5510 u29 29),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R u61 Z6699 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7460,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z525,Z4839,Z525,Z525⟩,⟨(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),Z5636,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6853,Z2207,Z2207⟩,⟨Z3564,(R (R Z7747 u28 28) u98 98),Z3564,Z3564⟩⟩,⟨⟨Z663,Z5015,Z663,Z663⟩,⟨Z1590,Z5750,Z1590,Z1590⟩,⟨Z2454,(R Z7020 u116 116),Z2454,Z2454⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),(R Z5047 u53 53),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u128 Z1651 128),(R (R Z5778 u63 63) u127 127),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R Z2502 u110 110),Z7075,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z288,(R Z4478 u107 107),Z288,Z288⟩,⟨(R u84 (R u82 Z906 82) 84),(R (R (R Z5396 u45 45) u63 63) u127 127),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R Z1866 u98 98),(R u61 Z5963 61),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2864,Z7273,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4730 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5550 u29 29) u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,Z6752,Z2055,Z2055⟩,⟨Z3373,(R Z7596 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z571 u28 28),(R Z4874 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1390,(R Z5673 u107 107),Z1390,Z1390⟩,⟨Z2257,Z6878,Z2257,Z2257⟩,⟨Z3642,Z7777,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4110,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z764,Z5245,Z764,Z764⟩,⟨Z1729,(R Z5802 u107 107),Z1729,Z1729⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),Z7140,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4574 u53 53),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z5425 u29 29),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1914,(R u61 Z6175 61),Z1914,Z1914⟩,⟨(R u128 Z2912 128),Z7348,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z469,Z4787,Z469,Z469⟩,⟨Z1210,(R (R Z5577 u29 29) u53 53),Z1210,Z1210⟩,⟨Z2077,Z6786,Z2077,Z2077⟩,⟨Z3437,Z7668,Z3437,Z3437⟩⟩,⟨⟨Z591,Z4895,Z591,Z591⟩,⟨Z1433,(R (R Z5701 u63 63) u127 127),Z1433,Z1433⟩,⟨(R Z2289 u107 107),Z6920,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3710,(R Z7812 u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4311 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z796,(R (R Z5302 u63 63) u127 127),Z796,Z796⟩,⟨(R Z1813 u107 107),(R (R Z5832 u45 45) u53 53),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2663 u116 116),(R Z7170 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4630 u45 45),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1058,(R (R Z5472 u63 63) u127 127),Z1058,Z1058⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R u61 (R Z6551 u28 28) 61),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z3071,Z7439,Z3071,Z3071⟩⟩,⟨⟨Z488,(R Z4824 u29 29),Z488,Z488⟩,⟨(R u121 Z1270 121),Z5615,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2160 u41 41) u58 58),Z6834,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3517,(R Z7730 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z637,(R (R (R Z4978 u29 29) u63 63) u127 127),Z637,Z637⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨Z2408,Z6981,Z2408,Z2408⟩,⟨Z3780,(R Z7844 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4386 u29 29) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5361,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1829,(R (R Z5856 u63 63) u127 127),Z1829,Z1829⟩,⟨(R (R Z2766 u118 118) u125 125),Z7244,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4689 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u82 Z1108 82),(R Z5521 u29 29),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2016 71),Z6727,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z7465 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4848 u63 63) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u82 Z1328 82),(R (R Z5646 u63 63) u127 127),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R Z2214 u59 59),(R Z6857 u98 98),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3570,(R (R Z7752 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z679,(R Z5023 u107 107),Z679,Z679⟩,⟨(R Z1602 u127 127),(R Z5755 u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2472,(R Z7025 u116 116),Z2472,Z2472⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z701 u94 94) u110 110),Z5036,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1614,(R (R Z5764 u45 45) u53 53),Z1614,Z1614⟩,⟨(R (R Z2480 u46 46) u64 64),Z7040,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4407 u29 29) u53 53),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z854 65),Z5375,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R (R Z5861 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2825,(R Z7252 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4702,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5531 u29 29) u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z6738 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3333,Z7483,Z3333,Z3333⟩⟩,⟨⟨Z548,(R Z4859 u107 107),Z548,Z548⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5652 u63 63) u127 127),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2246,(R Z6862 u98 98),Z2246,Z2246⟩,⟨Z3610,(R Z7759 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4038,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z736 71),(R (R Z5056 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5785 u53 53) u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),Z7081,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z293,Z4502,Z293,Z293⟩,⟨(R Z938 u20 20),Z5405,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1893 u45 45),(R u61 Z6019 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2876 u127 127),Z7283,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z436,Z4746,Z436,Z436⟩,⟨(R u71 Z1175 71),(R (R Z5560 u29 29) u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2061,Z6759,Z2061,Z2061⟩,⟨Z3386,Z7615,Z3386,Z3386⟩⟩,⟨⟨Z576,Z4883,Z576,Z576⟩,⟨(R u84 Z1422 84),(R (R (R Z5686 u45 45) u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2262,(R Z6893 u98 98),Z2262,Z2262⟩,⟨Z3663,Z7795,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4246,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z776,(R (R Z5257 u63 63) u127 127),Z776,Z776⟩,⟨Z1767,(R Z5814 u107 107),Z1767,Z1767⟩,⟨Z2632,(R (R Z7150 u98 98) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4590 u45 45) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z5436,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1925,(R u61 Z6299 61),Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z7388,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z477,(R (R Z4798 u63 63) u127 127),Z477,Z477⟩,⟨(R u84 Z1220 84),(R (R (R Z5585 u29 29) u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2082,(R Z6808 u28 28),Z2082,Z2082⟩,⟨Z3454,(R Z7692 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z597,Z4901,Z597,Z597⟩,⟨(R u84 Z1438 84),(R (R Z5706 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2294,Z6927,Z2294,Z2294⟩,⟨Z3750,Z7823,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4326,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z802,(R (R Z5311 u63 63) u127 127),Z802,Z802⟩,⟨Z1818,(R (R (R Z5837 u45 45) u63 63) u127 127),Z1818,Z1818⟩,⟨Z2671,(R Z7192 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z336 7),Z4651,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1073,Z5488,Z1073,Z1073⟩,⟨(R u7 Z1987 7),(R (R u61 Z6611 61) u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u128 Z3103 128),(R Z7446 u28 28),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z493,(R Z4830 u45 45),Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5625 u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6841 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3531,(R Z7737 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z649,Z4988,Z649,Z649⟩,⟨(R Z1578 u63 63),Z5740,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2431,(R Z6997 u28 28),Z2431,Z2431⟩,⟨Z3824,(R Z7852 u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3955,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z705,Z5040,Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5770 u53 53),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u128 Z2488 128),Z7049,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨Z267,(R (R (R Z4420 u29 29) u63 63) u127 127),Z267,Z267⟩,⟨(R u84 (R u82 Z894 82) 84),(R (R Z5381 u63 63) u127 127),(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1838,Z5866,Z1838,Z1838⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7256 u28 28),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4708 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z5537 u29 29),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z6743,Z2041,Z2041⟩,⟨Z3351,(R Z7588 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z555,Z4865,Z555,Z555⟩,⟨Z1378,(R (R Z5662 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2250,(R Z6867 u116 116),Z2250,Z2250⟩,⟨Z3616,(R Z7763 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z745 71),(R (R Z5221 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R (R Z5793 u45 45) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z7127,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z297,(R (R Z4511 u63 63) u127 127),Z297,Z297⟩,⟨(R u84 Z944 84),Z5410,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1900,(R u61 Z6083 61),Z1900,Z1900⟩,⟨Z2885,Z7289,Z2885,Z2885⟩⟩,⟨⟨Z453,(R (R Z4750 u63 63) u127 127),Z453,Z453⟩,⟨Z1191,(R Z5566 u29 29),Z1191,Z1191⟩,⟨Z2069,Z6763,Z2069,Z2069⟩,⟨Z3422,Z7627,Z3422,Z3422⟩⟩,⟨⟨Z583,Z4887,Z583,Z583⟩,⟨Z1426,Z5693,Z1426,Z1426⟩,⟨Z2282,Z6904,Z2282,Z2282⟩,⟨Z3689,(R Z7800 u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,Z4266,Z88,Z88⟩,⟨Z780,Z5275,Z780,Z780⟩,⟨Z1787,(R (R (R Z5822 u45 45) u63 63) u127 127),Z1787,Z1787⟩,⟨Z2656,(R Z7156 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),(R Z4599 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1023,Z5441,Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),(R u61 Z6331 61),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z7413 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z481,Z4807,Z481,Z481⟩,⟨Z1224,(R (R Z5597 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z6813,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3471,(R (R Z7710 u98 98) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4936 u63 63) u127 127),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1485,Z5715,Z1485,Z1485⟩,⟨(R (R Z2342 u110 110) u125 125),Z6942,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3759,(R Z7828 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4342,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z807,(R Z5334 u29 29),Z807,Z807⟩,⟨Z1822,(R (R (R Z5849 u53 53) u63 63) u127 127),Z1822,Z1822⟩,⟨Z2678,(R Z7200 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z340 7),Z4666,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,(R (R Z5502 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R u61 Z6659 61),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R (R Z7451 u28 28) u116 116),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z515,Z4835,Z515,Z515⟩,⟨(R (R (R (R (R Z1310 u18 18) u25 25) u28 28) u30 30) u58 58),Z5633,(R (R (R (R (R Z1310 u18 18) u25 25) u28 28) u30 30) u58 58),(R (R (R (R (R Z1310 u18 18) u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2194,(R (R Z6846 u28 28) u116 116),Z2194,Z2194⟩,⟨Z3546,(R (R Z7743 u28 28) u98 98),Z3546,Z3546⟩⟩,⟨⟨Z653,Z4999,Z653,Z653⟩,⟨Z1582,Z5745,Z1582,Z1582⟩,⟨(R Z2451 u127 127),Z7017,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3990,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),Z5044,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u128 Z1641 128),Z5774,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2498,Z7064,Z2498,Z2498⟩⟩,⟨⟨Z285,(R (R Z4466 u63 63) u127 127),Z285,Z285⟩,⟨(R u84 (R u82 Z903 82) 84),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1853,(R (R (R Z5870 u53 53) u63 63) u127 127),Z1853,Z1853⟩,⟨Z2857,(R Z7266 u98 98),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z418 65),Z4722,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R Z5544 u29 29),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,Z6747,Z2047,Z2047⟩,⟨Z3357,(R Z7593 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z564,(R Z4870 u107 107),Z564,Z564⟩,⟨Z1386,Z5669,Z1386,Z1386⟩,⟨Z2254,Z6875,Z2254,Z2254⟩,⟨Z3620,(R Z7767 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4098,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z751 71),Z5237,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R Z5799 u107 107),Z1723,Z1723⟩,⟨(R (R (R (R Z2582 u18 18) u49 49) u54 54) u58 58),(R Z7134 u28 28),(R (R (R (R Z2582 u18 18) u49 49) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z4562,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z950 84),(R (R Z5416 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1908,(R u61 Z6127 61),Z1908,Z1908⟩,⟨(R (R Z2900 u54 54) u64 64),Z7329,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z461,Z4781,Z461,Z461⟩,⟨(R Z1205 u20 20),(R Z5574 u29 29),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2073,Z6780,Z2073,Z2073⟩,⟨Z3428,Z7636,Z3428,Z3428⟩⟩,⟨⟨Z587,Z4892,Z587,Z587⟩,⟨Z1430,(R (R Z5697 u63 63) u127 127),Z1430,Z1430⟩,⟨Z2286,Z6911,Z2286,Z2286⟩,⟨Z3696,(R Z7808 u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4306,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z788,(R (R Z5288 u45 45) u53 53),Z788,Z788⟩,⟨Z1794,(R (R (R Z5827 u45 45) u63 63) u127 127),Z1794,Z1794⟩,⟨(R Z2660 u116 116),(R Z7165 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4614 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1053,(R Z5464 u107 107),Z1053,Z1053⟩,⟨(R (R Z1973 u98 98) u118 118),(R u61 Z6519 61),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u121 Z3048 121),(R Z7421 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z485,(R Z4816 u29 29),Z485,Z485⟩,⟨Z1232,(R (R Z5607 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2151,Z6823,Z2151,Z2151⟩,⟨Z3501,Z7724,Z3501,Z3501⟩⟩,⟨⟨Z631,(R (R Z4951 u63 63) u127 127),Z631,Z631⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5722 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z6968,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3763,(R Z7832 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4362,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u1 Z823 1),Z5349,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,(R Z5853 u53 53),Z1826,Z1826⟩,⟨Z2758,Z7224,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z344 7),Z4674,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R Z5511 u29 29),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z6723 u98 98),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u128 (R u126 Z3305 126) 128),(R Z7461 u98 98),(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨Z531,(R Z4840 u107 107),Z531,Z531⟩,⟨(R u82 Z1316 82),(R (R Z5637 u63 63) u127 127),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z6854 u116 116),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3566,(R Z7749 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5018,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1591,(R (R Z5751 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2459,Z7022,Z2459,Z2459⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4014 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z722 7),(R (R Z5050 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u128 Z1652 128),(R Z5779 u53 53),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u121 Z2535 121),Z7077,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z289,Z4486,Z289,Z289⟩,⟨(R u82 Z907 82),(R Z5399 u53 53),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1867 u98 98) u116 116),(R u61 Z5971 61),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R Z2872 u127 127),Z7275,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4731 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R (R Z5552 u29 29) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2056,Z6753,Z2056,Z2056⟩,⟨Z3375,(R Z7605 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4875 u63 63) u107 107) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1391,(R (R Z5676 u53 53) u107 107),Z1391,Z1391⟩,⟨Z2258,(R Z6879 u116 116),Z2258,Z2258⟩,⟨Z3644,Z7779,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z770,(R (R Z5246 u63 63) u127 127),Z770,Z770⟩,⟨Z1734,(R Z5804 u107 107),Z1734,Z1734⟩,⟨Z2613,Z7144,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),Z4578,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z5429 u29 29),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1919,(R u61 (R Z6195 u28 28) 61),Z1919,Z1919⟩,⟨(R u128 Z2913 128),(R Z7358 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z470,Z4793,Z470,Z470⟩,⟨Z1212,(R (R (R Z5580 u29 29) u63 63) u127 127),Z1212,Z1212⟩,⟨Z2078,Z6787,Z2078,Z2078⟩,⟨Z3439,(R Z7683 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z593,Z4896,Z593,Z593⟩,⟨(R u84 Z1434 84),(R Z5702 u53 53),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2290 u107 107),(R Z6922 u28 28),(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3712,(R (R Z7813 u98 98) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4313 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z797,(R (R Z5306 u63 63) u127 127),Z797,Z797⟩,⟨Z1814,(R (R Z5833 u45 45) u53 53),Z1814,Z1814⟩,⟨(R Z2664 u116 116),Z7175,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4645 u45 45) u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1064,(R Z5475 u107 107),Z1064,Z1064⟩,⟨Z1977,(R u61 (R Z6555 u28 28) 61),Z1977,Z1977⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z7442 u116 116),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z489,(R (R (R Z4825 u29 29) u63 63) u127 127),Z489,Z489⟩,⟨(R u121 Z1271 121),(R (R Z5616 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6835,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3521,(R (R Z7733 u28 28) u98 98),Z3521,Z3521⟩⟩,⟨⟨Z641,Z4979,Z641,Z641⟩,⟨Z1558,Z5735,Z1558,Z1558⟩,⟨(R Z2423 u45 45),Z6987,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3782,Z7845,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4392 u29 29) u45 45),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z5362 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1830,(R Z5857 u53 53),Z1830,Z1830⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7248 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4690 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u82 Z1114 82),(R Z5522 u29 29),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2018 71),(R Z6729 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R (R Z7466 u98 98) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z544 u107 107),Z4853,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5648 u53 53),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2242,(R Z6858 u98 98),Z2242,Z2242⟩,⟨Z3572,(R Z7753 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z680,(R (R Z5025 u53 53) u107 107),Z680,Z680⟩,⟨(R Z1603 u127 127),(R (R Z5757 u53 53) u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7026,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z702 u94 94) u110 110),Z5037,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5767 u45 45) u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2485,Z7042,Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4417 u29 29) u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z856 65),Z5376,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,(R (R Z5862 u63 63) u127 127),Z1835,Z1835⟩,⟨Z2832,(R Z7253 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4705 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),(R Z5532 u29 29),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2024,Z6739,Z2024,Z2024⟩,⟨Z3335,(R Z7484 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z550,Z4861,Z550,Z550⟩,⟨Z1373,Z5658,Z1373,Z1373⟩,⟨Z2247,Z6864,Z2247,Z2247⟩,⟨Z3611,(R Z7760 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4042,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z739 71),(R (R Z5207 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z5786,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z7100,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z4506,Z294,Z294⟩,⟨(R Z940 u20 20),Z5406,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1897 u45 45) u53 53),(R u61 Z6043 61),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R Z2877 u127 127),(R Z7285 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z440,(R Z4747 u53 53),Z440,Z440⟩,⟨Z1177,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1177,Z1177⟩,⟨Z2062,Z6760,Z2062,Z2062⟩,⟨Z3388,(R Z7616 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z577,Z4884,Z577,Z577⟩,⟨Z1423,(R Z5689 u53 53),Z1423,Z1423⟩,⟨Z2279,Z6895,Z2279,Z2279⟩,⟨Z3665,(R Z7797 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4250 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z777,(R (R Z5267 u63 63) u127 127),Z777,Z777⟩,⟨Z1770,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1770,Z1770⟩,⟨Z2651,Z7153,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),(R Z4594 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5437,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1928,(R u61 Z6307 61),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z7390 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z478,(R Z4799 u29 29),Z478,Z478⟩,⟨(R u84 Z1221 84),(R (R (R Z5586 u29 29) u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2115 121),(R Z6810 u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3456,(R Z7693 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z598,(R (R Z4902 u63 63) u127 127),Z598,Z598⟩,⟨(R u84 Z1440 84),(R (R Z5707 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2334,Z6928,Z2334,Z2334⟩,⟨Z3753,Z7824,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4330,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z803,(R (R Z5312 u63 63) u127 127),Z803,Z803⟩,⟨Z1819,(R (R Z5842 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2672,Z7195,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z337 7),Z4654,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1074,(R (R Z5493 u63 63) u127 127),Z1074,Z1074⟩,⟨(R u7 Z1990 7),(R (R u61 Z6615 61) u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,(R Z7448 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z503,Z4831,Z503,Z503⟩,⟨(R u121 Z1280 121),(R (R Z5628 u45 45) u53 53),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6843 u28 28),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3533,(R (R Z7739 u28 28) u116 116),Z3533,Z3533⟩⟩,⟨⟨Z650,Z4989,Z650,Z650⟩,⟨(R (R Z1579 u29 29) u63 63),Z5741,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6999 u28 28) u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3971 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),(R (R Z5041 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z5771,Z1637,Z1637⟩,⟨Z2489,Z7050,Z2489,Z2489⟩⟩,⟨⟨Z268,Z4422,Z268,Z268⟩,⟨(R u82 Z895 82),(R Z5383 u107 107),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1844,(R (R Z5867 u63 63) u127 127),Z1844,Z1844⟩,⟨Z2852,Z7258,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z392 1),(R Z4716 u53 53),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5539 u29 29),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z6744,Z2042,Z2042⟩,⟨Z3352,(R Z7590 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z557,Z4866,Z557,Z557⟩,⟨Z1379,(R Z5663 u107 107),Z1379,Z1379⟩,⟨Z2251,Z6869,Z2251,Z2251⟩,⟨Z3617,(R (R Z7764 u28 28) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4062,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z746 71),(R (R Z5227 u29 29) u45 45),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5795 u45 45) u63 63) u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,(R Z7130 u28 28),Z2556,Z2556⟩⟩,⟨⟨Z298,(R (R Z4512 u63 63) u127 127),Z298,Z298⟩,⟨(R u84 Z945 84),(R (R Z5411 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1902,(R (R u61 Z6095 61) u116 116),Z1902,Z1902⟩,⟨Z2888,(R Z7297 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z456,Z4774,Z456,Z456⟩,⟨Z1196,(R Z5569 u29 29),Z1196,Z1196⟩,⟨Z2070,(R Z6769 u28 28),Z2070,Z2070⟩,⟨Z3424,(R Z7628 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z584,(R (R Z4888 u63 63) u127 127),Z584,Z584⟩,⟨Z1427,(R Z5694 u53 53),Z1427,Z1427⟩,⟨Z2283,(R Z6907 u28 28),Z2283,Z2283⟩,⟨Z3691,(R (R Z7801 u98 98) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4274,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z782,(R (R Z5276 u63 63) u127 127),Z782,Z782⟩,⟨Z1788,(R Z5823 u45 45),Z1788,Z1788⟩,⟨Z2657,Z7158,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),(R Z4602 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1044 u29 29),(R (R Z5442 u63 63) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1950 u46 46) u54 54),(R u61 Z6335 61),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z7416,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z482,Z4810,Z482,Z482⟩,⟨(R u84 Z1225 84),(R Z5600 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z6814,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3472,Z7713,Z3472,Z3472⟩⟩,⟨⟨Z626,Z4946,Z626,Z626⟩,⟨Z1487,(R (R Z5716 u63 63) u127 127),Z1487,Z1487⟩,⟨(R (R Z2344 u110 110) u125 125),Z6959,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3760,Z7829,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4346,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z808,(R Z5337 u29 29),Z808,Z808⟩,⟨Z1823,Z5850,Z1823,Z1823⟩,⟨Z2680,(R Z7217 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4670 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5506,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R u61 Z6679 61),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7456,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z520,Z4836,Z520,Z520⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5634 u53 53),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2196,(R Z6847 u28 28),Z2196,Z2196⟩,⟨Z3547,(R (R Z7744 u28 28) u98 98),Z3547,Z3547⟩⟩,⟨⟨Z654,(R (R Z5001 u63 63) u127 127),Z654,Z654⟩,⟨Z1584,(R (R Z5746 u63 63) u127 127),Z1584,Z1584⟩,⟨(R (R Z2452 u107 107) u127 127),Z7018,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3994 u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z716 7),Z5045,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u128 Z1642 128),Z5776,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u128 Z2499 128),Z7069,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z286,(R (R Z4467 u63 63) u127 127),Z286,Z286⟩,⟨(R u84 (R u82 Z904 82) 84),(R (R Z5393 u45 45) u53 53),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1862,(R (R (R Z5871 u53 53) u63 63) u127 127),Z1862,Z1862⟩,⟨Z2858,(R Z7267 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4726 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R Z5545 u29 29),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,Z6749,Z2052,Z2052⟩,⟨Z3359,(R Z7594 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z569 u28 28),(R Z4871 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1388,Z5670,Z1388,Z1388⟩,⟨Z2255,(R Z6876 u116 116),Z2255,Z2255⟩,⟨Z3633,(R (R Z7768 u28 28) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z754,(R Z5238 u107 107),Z754,Z754⟩,⟨Z1724,(R Z5800 u107 107),Z1724,Z1724⟩,⟨(R (R (R Z2584 u18 18) u49 49) u58 58),(R (R Z7135 u28 28) u116 116),(R (R (R Z2584 u18 18) u49 49) u58 58),(R (R (R Z2584 u18 18) u49 49) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z4566,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z952 84),(R (R Z5417 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1909,(R u61 (R Z6131 u28 28) 61),Z1909,Z1909⟩,⟨(R (R Z2902 u54 54) u64 64),Z7338,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z462,Z4782,Z462,Z462⟩,⟨(R Z1207 u20 20),(R Z5575 u29 29),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2074,(R Z6783 u28 28),Z2074,Z2074⟩,⟨Z3433,(R Z7648 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z588,(R (R Z4893 u63 63) u127 127),Z588,Z588⟩,⟨(R u84 Z1431 84),Z5699,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2287,Z6912,Z2287,Z2287⟩,⟨Z3707,(R Z7809 u98 98),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4309 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z790,(R (R (R Z5291 u45 45) u63 63) u127 127),Z790,Z790⟩,⟨Z1797,(R (R Z5828 u45 45) u53 53),Z1797,Z1797⟩,⟨(R Z2661 u116 116),Z7167,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1054,Z5467,Z1054,Z1054⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R u61 (R Z6539 u28 28) 61) u98 98),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3059 121),Z7435,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z486,(R Z4820 u29 29),Z486,Z486⟩,⟨(R u121 Z1265 121),(R Z5608 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z6831 u98 98),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3503,(R Z7728 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z632,Z4960,Z632,Z632⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2401,Z6975,Z2401,Z2401⟩,⟨Z3764,(R Z7838 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4366 u63 63) u127 127),Z189,Z189⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z5351 u63 63) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1827,Z5854,Z1827,Z1827⟩,⟨Z2761,(R Z7225 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z361 71),Z4682,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u82 Z1103 82),(R (R Z5512 u29 29) u107 107),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2012 71),Z6725,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 (R u126 Z3306 126) 128),(R Z7463 u98 98),(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨Z540,Z4842,Z540,Z540⟩,⟨Z1317,Z5641,Z1317,Z1317⟩,⟨(R (R Z2212 u41 41) u59 59),Z6855,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3568,(R Z7750 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5019,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1600,(R (R Z5752 u63 63) u127 127),Z1600,Z1600⟩,⟨Z2461,Z7023,Z2461,Z2461⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4022,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z723 7),(R (R (R Z5053 u53 53) u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1653 u94 94),Z5780,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2538 121),Z7078,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z290,Z4490,Z290,Z290⟩,⟨(R u82 Z908 82),Z5400,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R (R Z1868 u98 98) u116 116),(R u61 (R Z5991 u28 28) 61),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R Z2873 u127 127),(R Z7276 u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4739,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R (R Z5556 u29 29) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,(R Z6754 u28 28),Z2057,Z2057⟩,⟨Z3382,(R (R Z7610 u98 98) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z573,(R Z4880 u45 45),Z573,Z573⟩,⟨Z1392,(R Z5677 u107 107),Z1392,Z1392⟩,⟨Z2259,Z6880,Z2259,Z2259⟩,⟨Z3645,Z7790,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4118 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z771,Z5248,Z771,Z771⟩,⟨Z1736,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1736,Z1736⟩,⟨Z2619,(R Z7145 u98 98),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z316 7),Z4582,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R (R Z5430 u29 29) u63 63) u127 127),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1920,(R u61 Z6207 61),Z1920,Z1920⟩,⟨Z2914,(R (R Z7360 u28 28) u116 116),Z2914,Z2914⟩⟩,⟨⟨Z472,Z4794,Z472,Z472⟩,⟨(R u84 Z1213 84),(R (R Z5582 u29 29) u53 53),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2079,Z6789,Z2079,Z2079⟩,⟨Z3441,(R Z7687 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z594,(R (R Z4897 u63 63) u127 127),Z594,Z594⟩,⟨(R u84 Z1435 84),(R Z5703 u53 53),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2291 u107 107),(R Z6924 u98 98),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3713,(R (R Z7815 u98 98) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R Z4315 u29 29),Z141,Z141⟩,⟨Z798,(R Z5308 u53 53),Z798,Z798⟩,⟨(R Z1815 u107 107),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2667,(R Z7178 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4646 u45 45) u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1067,(R Z5479 u107 107),Z1067,Z1067⟩,⟨(R u7 Z1981 7),(R u61 (R Z6559 u28 28) 61),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z7443,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z490,Z4826,Z490,Z490⟩,⟨(R u121 Z1274 121),(R (R Z5617 u45 45) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6837 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3522,(R Z7734 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z644,Z4985,Z644,Z644⟩,⟨Z1559,Z5736,Z1559,Z1559⟩,⟨(R (R Z2425 u45 45) u63 63),(R (R Z6993 u28 28) u98 98),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3783,(R Z7846 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4397 u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z849 65),(R Z5365 u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R Z5858 u53 53),Z1831,Z1831⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7249 u28 28) u98 98),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4691 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5523 u29 29) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z6731,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,Z7469,Z3321,Z3321⟩⟩,⟨⟨(R Z545 u107 107),Z4856,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1341,(R (R (R Z5649 u53 53) u63 63) u127 127),Z1341,Z1341⟩,⟨Z2243,(R Z6859 u98 98),Z2243,Z2243⟩,⟨Z3575,(R Z7754 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z683,(R Z5027 u107 107),Z683,Z683⟩,⟨(R Z1604 u127 127),(R Z5758 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7032 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33739 ok33739)
