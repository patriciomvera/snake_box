import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s9519 : Store4 := (node (node (node (node (node (lf 548899) (lf 197919140249672) (lf 765702103586127908) (lf 548899)) (node (lf 6375612447) (lf 3227975) (lf 6375612447) (lf 6375612447)) (node (lf 851282596235411612) (lf 116561655005256) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 12396576851988690042896) (lf 666609715362562060) (lf 12396576851988690042896) (lf 12396576851988690042896))) (node (node (lf 1216014783430770704) (lf 1958123) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 15704883371) (lf 3424613) (lf 15704883371) (lf 15704883371)) (node (lf 14295867589) (lf 126455917625396) (lf 14295867589) (lf 14295867589)) (node (lf 14967038103) (lf 693631313797922828) (lf 14967038103) (lf 14967038103))) (node (node (lf 12147990677) (lf 1810621) (lf 12147990677) (lf 12147990677)) (node (lf 11879678096) (lf 3219847) (lf 11879678096) (lf 11879678096)) (node (lf 57729796874249) (lf 7453115184498247565320) (lf 57729796874249) (lf 57729796874249)) (node (lf 14832853197) (lf 720657309608706068) (lf 14832853197) (lf 14832853197))) (node (node (lf 120409073885339) (lf 3227943) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292311) (lf 8633886960198017777692) (lf 12819292311) (lf 12819292311)) (node (lf 44535388872717) (lf 6493992579054663139336) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731139018789) (lf 792716003158392854) (lf 57731139018789) (lf 57731139018789)))) (node (node (node (lf 1613961) (lf 131407411962027) (lf 7453340383171314171946) (lf 1613961)) (node (lf 1319056) (lf 3342673) (lf 1319056) (lf 1319056)) (node (lf 12819316918) (lf 1671244) (lf 12819316918) (lf 12819316918)) (node (lf 6107603027) (lf 666609717644263436) (lf 6107603027) (lf 6107603027))) (node (node (lf 1140957193) (lf 1949932) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 3309929) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027664488512367419458) (lf 112163608428616) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1745097) (lf 720652911562194956) (lf 1745097) (lf 1745097))) (node (node (lf 5838921751) (lf 1949886) (lf 5838921751) (lf 5838921751)) (node (lf 12550840499) (lf 98966515908636) (lf 12550840499) (lf 12550840499)) (node (lf 58829979623499) (lf 6051198663690790535176) (lf 58829979623499) (lf 58829979623499)) (node (lf 14832738461) (lf 765693305882492948) (lf 14832738461) (lf 14832738461))) (node (node (lf 14631256219) (lf 3375413) (lf 14631256219) (lf 14631256219)) (node (lf 1531963) (lf 126454307012636) (lf 1531963) (lf 1531963)) (node (lf 1062970472097464460) (lf 882780299124572168) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 129757741858980) (lf 6051252716781923729434) (lf 129757741858980) (lf 129757741858980)))) (node (node (node (lf 1351829) (lf 1941739) (lf 6979977286) (lf 1351829)) (node (lf 15369412773) (lf 3490133) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 128657088397396) (lf 46734412161093) (lf 46734412161093)) (node (lf 186922681647172) (lf 6272568601973985820684) (lf 186922681647172) (lf 186922681647172))) (node (node (lf 5436219409) (lf 1666396739890462770) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510409228) (lf 3457387) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 57729259987013) (lf 126459138850916) (lf 57729259987013) (lf 57729259987013)) (node (lf 1558297154224275482) (lf 675621314945531924) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 14362787991) (lf 3326217) (lf 14362787991) (lf 14362787991)) (node (lf 169328347742228) (lf 112160655638556) (lf 169328347742228) (lf 169328347742228)) (node (lf 128656686547147) (lf 6051225685288554807304) (lf 128656686547147) (lf 128656686547147)) (node (lf 14967038159) (lf 909808493958610964) (lf 14967038159) (lf 14967038159))) (node (node (lf 18143888187405) (lf 3522869) (lf 18143888187405) (lf 18143888187405)) (node (lf 846779546229620890) (lf 1409068) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 5436465227) (lf 909801896888844296) (lf 5436465227) (lf 5436465227)) (node (lf 1892455) (lf 738675006653104154) (lf 1892455) (lf 1892455)))) (node (node (node (lf 13422952585) (lf 1941709) (lf 13422952585) (lf 13422952585)) (node (lf 1884327) (lf 3440987) (lf 1884327) (lf 1884327)) (node (lf 11953940561512800755778) (lf 1917034) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 14832803989) (lf 675616915288408076) (lf 14832803989) (lf 14832803989))) (node (node (lf 11879456905) (lf 7986798647) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 3424627) (lf 3288719399) (lf 3288719399)) (node (lf 57729259986953) (lf 6051162634893771505672) (lf 57729259986953) (lf 57729259986953)) (node (lf 999920078253867162) (lf 693635711844433940) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 2214764553) (lf 3293455) (lf 2214764553) (lf 2214764553)) (node (lf 34638307581975) (lf 126454307012636) (lf 34638307581975) (lf 34638307581975)) (node (lf 1679437) (lf 720650711867850760) (lf 1679437) (lf 1679437)) (node (lf 7181492323) (lf 6493992586751244533782) (lf 7181492323) (lf 7181492323))) (node (node (lf 8117414157133615939732) (lf 3350935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107357) (lf 116560447045686) (lf 12685107357) (lf 12685107357)) (node (lf 7449731143) (lf 6051198665889813790732) (lf 7449731143) (lf 7449731143)) (node (lf 15973802150) (lf 882793493264105504) (lf 15973802150) (lf 15973802150))))) (node (node (node (node (lf 1155209) (lf 1630363545429098570) (lf 792723701350400036) (lf 1155209)) (node (lf 6375596055) (lf 3293511) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 1638472) (lf 1564735) (lf 1564735)) (node (lf 12396576851988690042896) (lf 7453151215494289850380) (lf 12396576851988690042896) (lf 12396576851988690042896))) (node (node (lf 1695889) (lf 1958119) (lf 1695889) (lf 1695889)) (node (lf 128655344107691) (lf 3457381) (lf 128655344107691) (lf 128655344107691)) (node (lf 15369609413) (lf 8412670160794827784246) (lf 15369609413) (lf 15369609413)) (node (lf 122060220809366) (lf 6051252709085342334988) (lf 122060220809366) (lf 122060220809366))) (node (node (lf 14295474325) (lf 15839494332) (lf 14295474325) (lf 14295474325)) (node (lf 3691421747) (lf 3416479) (lf 3691421747) (lf 3691421747)) (node (lf 13490495625) (lf 630578719991365640) (lf 13490495625) (lf 13490495625)) (node (lf 14832853149) (lf 720657311219318804) (lf 14832853149) (lf 14832853149))) (node (node (lf 12483526811) (lf 3309863) (lf 12483526811) (lf 12483526811)) (node (lf 855784546461073558) (lf 100066027552796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1062970472097464516) (lf 6494019600652427411464) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1603336999258325028) (lf 7453367393773962166294) (lf 1603336999258325028) (lf 1603336999258325028)))) (node (node (node (lf 1220749) (lf 1071986469458690250) (lf 107757508804676) (lf 1220749)) (node (lf 2886000675) (lf 3375445) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 125358016593996) (lf 4765294659) (lf 4765294659)) (node (lf 6107619411) (lf 8781316788803793485836) (lf 6107619411) (lf 6107619411))) (node (node (lf 2214731789) (lf 15973843120) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 3342697) (lf 26941055131661) (lf 26941055131661)) (node (lf 12027736546106405347394) (lf 126458065109076) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 14363033800) (lf 738667311682322444) (lf 14363033800) (lf 14363033800))) (node (node (lf 1491095) (lf 1818814) (lf 1491095) (lf 1491095)) (node (lf 12550856883) (lf 100066027552796) (lf 12550856883) (lf 12550856883)) (node (lf 120410416455883) (lf 666607518621007880) (lf 120410416455883) (lf 120410416455883)) (node (lf 995415378645057692) (lf 792714903646765076) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 18143888236565) (lf 3424565) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 8486529180390187106332) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8707854107422429315212) (lf 882780300735184904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 125909249589412) (lf 7231844337501482516506) (lf 125909249589412) (lf 125909249589412)))) (node (node (node (lf 1613973) (lf 15906726117) (lf 1613973) (lf 1613973)) (node (lf 125356406571173) (lf 3539285) (lf 125356406571173) (lf 125356406571173)) (node (lf 55530505183301) (lf 1753174) (lf 55530505183301) (lf 55530505183301)) (node (lf 186922681647124) (lf 6493929530858903093260) (lf 186922681647124) (lf 186922681647124))) (node (node (lf 10805715085) (lf 1859795) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 3285391) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 5460866824533992112136) (lf 40136939708425) (lf 40136939708425)) (node (lf 1558295504352788506) (lf 6051225691885624573972) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 2214780949) (lf 3178765) (lf 2214780949) (lf 2214780949)) (node (lf 12148170901) (lf 119857237147676) (lf 12148170901) (lf 12148170901)) (node (lf 1053962173398221003) (lf 6125039683181291503624) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 122610177982670) (lf 7231844335302459260950) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 121506572181645) (lf 3408183) (lf 121506572181645) (lf 121506572181645)) (node (lf 855786745484361882) (lf 116560312827956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5436465223) (lf 74773770665992) (lf 5436465223) (lf 5436465223)) (node (lf 61029942616135) (lf 738675008263716890) (lf 61029942616135) (lf 61029942616135)))) (node (node (node (lf 1155085) (lf 1941677) (lf 1155085) (lf 1155085)) (node (lf 15436529831) (lf 3473755) (lf 15436529831) (lf 15436529831)) (node (lf 13758963909) (lf 7822239236948668891180) (lf 13758963909) (lf 13758963909)) (node (lf 990909030104334484) (lf 6051225687487578062860) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 11879587985) (lf 7986667575) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 3252619) (lf 3154468903) (lf 3154468903)) (node (lf 57729796874309) (lf 6272523563778688778248) (lf 57729796874309) (lf 57729796874309)) (node (lf 990912328639266970) (lf 6051252713483388846100) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1269787) (lf 3162395) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 128653330300956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 44535388921925) (lf 720650712538939400) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504023779) (lf 6494019608349008805910) (lf 15504023779) (lf 15504023779))) (node (node (lf 8117414155484147122316) (lf 3547567) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 1490998) (lf 12685058221) (lf 12685058221)) (node (lf 14966972619) (lf 6124985642184786214924) (lf 14966972619) (lf 14966972619)) (node (lf 57731273498697) (lf 87966299504672) (lf 57731273498697) (lf 57731273498697))))) (node (node (node (node (lf 1220745) (lf 1630363545429098538) (lf 7453250308979743342630) (lf 1220745)) (node (lf 270365) (lf 3211601) (lf 270365) (lf 270365)) (node (lf 4228341815) (lf 125357748158536) (lf 4228341815) (lf 4228341815)) (node (lf 1513254010252492816) (lf 666609716033650700) (lf 1513254010252492816) (lf 1513254010252492816))) (node (node (lf 1687696) (lf 1958095) (lf 1687696) (lf 1687696)) (node (lf 128655344107691) (lf 3178857) (lf 128655344107691) (lf 128655344107691)) (node (lf 15369674949) (lf 125356540198966) (lf 15369674949) (lf 15369674949)) (node (lf 1761493) (lf 7231844329804901122060) (lf 1761493) (lf 1761493))) (node (node (lf 117110136348821) (lf 16040845503) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 3383707) (lf 3959857203) (lf 3959857203)) (node (lf 13490487432) (lf 5682263782215928414216) (lf 13490487432) (lf 13490487432)) (node (lf 14832804045) (lf 738671708118220820) (lf 14832804045) (lf 14832804045))) (node (node (lf 14631010459) (lf 3375405) (lf 14631010459) (lf 14631010459)) (node (lf 1499317) (lf 8412535038512355262492) (lf 1499317) (lf 1499317)) (node (lf 990904631520952460) (lf 882780298453483528) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 125909316706469) (lf 882787995705966614) (lf 125909316706469) (lf 125909316706469)))) (node (node (node (lf 1351821) (lf 1071986469458493610) (lf 107759119417412) (lf 1351821)) (node (lf 1351717) (lf 3424597) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 1736788) (lf 5033746499) (lf 5033746499)) (node (lf 14698586323) (lf 5903633720499123699724) (lf 14698586323) (lf 14698586323))) (node (node (lf 5435957257) (lf 1949872) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 3359083) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 128657088397396) (lf 1646665) (lf 1646665)) (node (lf 1794139) (lf 765688909446594572) (lf 1794139) (lf 1794139))) (node (node (lf 1753239) (lf 3318163) (lf 1753239) (lf 1753239)) (node (lf 169328347856932) (lf 102265050841116) (lf 169328347856932) (lf 169328347856932)) (node (lf 129207314784459) (lf 675614717875765256) (lf 129207314784459) (lf 129207314784459)) (node (lf 1826911) (lf 7453367392674450538516) (lf 1826911) (lf 1826911))) (node (node (lf 18143888236557) (lf 3473717) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 8634103132980131954716) (lf 105016045559963) (lf 105016045559963)) (node (lf 1062970472097415308) (lf 74772159971336) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1062975421309026468) (lf 720660607472500762) (lf 1062975421309026468) (lf 1062975421309026468)))) (node (node (node (lf 1613989) (lf 15906726093) (lf 1613989) (lf 1613989)) (node (lf 1324114368627269666) (lf 3424599) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 55531042054213) (lf 1785946) (lf 55531042054213) (lf 55531042054213)) (node (lf 186922681532436) (lf 7231799293808627335180) (lf 186922681532436) (lf 186922681532436))) (node (node (lf 11879456909) (lf 1859763) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488486540) (lf 3482023) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874311) (lf 5682227753418909384712) (lf 57729796874311) (lf 57729796874311)) (node (lf 122610245001371) (lf 7231817312605183361044) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1543675913) (lf 3260685) (lf 1543675913) (lf 1543675913)) (node (lf 12148056213) (lf 1277980) (lf 12148056213) (lf 12148056213)) (node (lf 128657491853515) (lf 6272613635771236352008) (lf 128657491853515) (lf 128657491853515)) (node (lf 6913040483) (lf 720658410730946582) (lf 6913040483) (lf 6913040483))) (node (node (lf 6936696433977169445004) (lf 3359035) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107381) (lf 1474612) (lf 12685107381) (lf 12685107381)) (node (lf 6376005711) (lf 5534689831825006821388) (lf 6376005711) (lf 6376005711)) (node (lf 57731273252903) (lf 738678306798600224) (lf 57731273252903) (lf 57731273252903)))) (node (node (node (lf 1207006483456327693) (lf 15906676941) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1400875) (lf 3318163) (lf 1400875) (lf 1400875)) (node (lf 15369576645) (lf 8412670155297269645356) (lf 15369576645) (lf 15369576645)) (node (lf 1761367) (lf 7231817308207136849932) (lf 1761367) (lf 1761367))) (node (node (lf 1812111379) (lf 1941725) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 3449251) (lf 1450033) (lf 1450033)) (node (lf 44535120437257) (lf 6493884492663606050824) (lf 44535120437257) (lf 44535120437257)) (node (lf 999919527894007962) (lf 7231844334202947633172) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 10404368998033204142098) (lf 3277083) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12282388631) (lf 94568469331996) (lf 12282388631) (lf 12282388631)) (node (lf 44535388921869) (lf 720650714149552136) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772459235) (lf 7453250300183650320406) (lf 15772459235) (lf 15772459235))) (node (node (lf 8117414157133615890572) (lf 3195205) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058205) (lf 1523770) (lf 12685058205) (lf 12685058205)) (node (lf 16040714443) (lf 6493920523659648335884) (lf 16040714443) (lf 16040714443)) (node (lf 1621353597059760200) (lf 87967910117408) (lf 1621353597059760200) (lf 1621353597059760200))))) (node (node (node (node (lf 1351817) (lf 1630361895557480490) (lf 792726999885283370) (lf 1351817)) (node (lf 1319068) (lf 3244369) (lf 1319068) (lf 1319068)) (node (lf 12819325111) (lf 116561923440716) (lf 12819325111) (lf 12819325111)) (node (lf 1728595) (lf 8191020978444014092300) (lf 1728595) (lf 1728595))) (node (node (lf 1187857) (lf 16040960177) (lf 1187857) (lf 1187857)) (node (lf 15704998059) (lf 3228009) (lf 15704998059) (lf 15704998059)) (node (lf 1026937276964864197) (lf 128655075131446) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1761481) (lf 720652910891106316) (lf 1761481) (lf 1761481))) (node (node (lf 14295670933) (lf 1949918) (lf 14295670933) (lf 14295670933)) (node (lf 3959873587) (lf 94568469331996) (lf 3959873587) (lf 3959873587)) (node (lf 1663051) (lf 5903624711100845686792) (lf 1663051) (lf 1663051)) (node (lf 14832803997) (lf 738671709728833556) (lf 14832803997) (lf 14832803997))) (node (node (lf 119859250954395) (lf 3457325) (lf 119859250954395) (lf 119859250954395)) (node (lf 1491124) (lf 8633895967397272535068) (lf 1491124) (lf 1491124)) (node (lf 1062962225558880396) (lf 7453367386077380771848) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 129757741859012) (lf 909809593470238742) (lf 129757741859012) (lf 129757741859012)))) (node (node (node (lf 1613965) (lf 1062978719843958954) (lf 107759119499332) (lf 1613965)) (node (lf 55528894341157) (lf 3473749) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 125358553464916) (lf 1613893) (lf 1613893)) (node (lf 14698602707) (lf 6051207673089068548108) (lf 14698602707) (lf 14698602707))) (node (node (lf 5436088337) (lf 1933488) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 3441003) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 8486529211176512684116) (lf 44535120453701) (lf 44535120453701)) (node (lf 1558297154224275530) (lf 792710507210866700) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 14362787991) (lf 3178761) (lf 14362787991) (lf 14362787991)) (node (lf 169328347856916) (lf 109961632350236) (lf 169328347856916) (lf 169328347856916)) (node (lf 119860593524939) (lf 5903651732698609958920) (lf 119860593524939) (lf 119860593524939)) (node (lf 14967070935) (lf 882786896194338836) (lf 14967070935) (lf 14967070935))) (node (node (lf 15944730714125) (lf 3506485) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221098) (lf 8634112140179386712092) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1695823) (lf 74773770584072) (lf 1695823) (lf 1695823)) (node (lf 129757741613220) (lf 720660608143589402) (lf 129757741613220) (lf 129757741613220)))) (node (node (node (lf 145140366835721) (lf 1941733) (lf 145140366835721) (lf 145140366835721)) (node (lf 1491111) (lf 3359067) (lf 1491111) (lf 1491111)) (node (lf 55531042086981) (lf 1867876) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832804037) (lf 7453160222693544607756) (lf 14832804037) (lf 14832804037))) (node (node (lf 10805715081) (lf 1728691) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488437388) (lf 3359091) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 5903588682303826657288) (lf 44535120453641) (lf 44535120453641)) (node (lf 999920078253867210) (lf 693635711173345300) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 2214780937) (lf 3244303) (lf 2214780937) (lf 2214780937)) (node (lf 846776247694688404) (lf 125354795368476) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 128657491869899) (lf 7231844327605877866504) (lf 128657491869899) (lf 128657491869899)) (node (lf 7181475939) (lf 6272631657866327261206) (lf 7181475939) (lf 7181475939))) (node (node (lf 8117288054694580748428) (lf 3391803) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107373) (lf 128654940913716) (lf 12685107373) (lf 12685107373)) (node (lf 5302214727) (lf 5903624713299868942348) (lf 5302214727) (lf 5302214727)) (node (lf 15503999142) (lf 882793492593016864) (lf 15503999142) (lf 15503999142)))) (node (node (node (lf 112711552868493) (lf 1957999) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 3514795) (lf 58827831877675) (lf 58827831877675)) (node (lf 125908377247941) (lf 8486457131592242069548) (lf 125908377247941) (lf 125908377247941)) (node (lf 12618104422856248672278) (lf 693631313126834188) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 46732801187861) (lf 1941693) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 3187075) (lf 11879686289) (lf 11879686289)) (node (lf 57729259970569) (lf 7231754255613330292744) (lf 57729259970569) (lf 57729259970569)) (node (lf 14832853205) (lf 720657308937617428) (lf 14832853205) (lf 14832853205))) (node (node (lf 10404369013426366930962) (lf 3162407) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12819292327) (lf 8633850931400998748188) (lf 12819292327) (lf 12819292327)) (node (lf 42336231399437) (lf 6272631650169745866760) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876069) (lf 765694405394120726) (lf 1876069) (lf 1876069))) (node (node (lf 2214846491) (lf 3162439) (lf 2214846491) (lf 2214846491)) (node (lf 12684992669) (lf 112163608428616) (lf 12684992669) (lf 12684992669)) (node (lf 16040845519) (lf 7231790286609372577804) (lf 16040845519) (lf 16040845519)) (node (lf 197919140266056) (lf 87967910199328) (lf 197919140266056) (lf 197919140266056))))))
set_option maxRecDepth 524288 in
private def p9519 : Prog := (q (q (ReplayFast.packedGroup 6 0x3e418c80c90119016e18c8153032601ec030805b0316033c189418b81ca0bea067c23b03ae012418a818b019e0c240e684150292091c210829a82a70c6407c80c90326054c046c30d062a023418440cf819e06c20c9c0f903250656068824a80f7071c022807a832707240c8c219048503c601b807c819f033c0cf408d8292045c1b881b3051e016c14e808d01e1061e00a80d68123001c0a2407980f20244073415580f2039a0a9c0f90192018420e4147843e0734123409181f20324020809082430894114410f842e076a076c1cf050902c60a9809d82f60272048c09101ad01ee07c803280f303e4058403380f200cc03d40b1819602c2068c1d302fe0922058c1070161033e14a8298819b086c15c4023847a08a200fc023003e055410c81c5019e055a011c01f037e03340a8817d0046033e15c840a819b007c0c681bf024208640cd800b02d9030e04782f081630284077403f842e08a200fc03f003e08640aa401f803e00fc2058156803f00fc00f840f02a500fe01f8219058502760be8246811b0274103407784b60a0a011c2190436054401180c1045900fe2098247043e00fc03b80b1065a0e8405382f90656051c0ec8203055e09ac066808d017902c62098077007e103418881c1048e087c05383a1028e092c12180ed0372061c06780c3021e02c419781d901a1043e18e831f03ae034611c8194819f051c18d83230163075c0478203053e099203bc2f3007f104c0e082c500ee02c417b803f05b502c605881c104860b1405383a1019e092c07681b9030e08cc0f3810f03220b8c17482310515033e0e0803f807e090c12580ed037208cc0f481e7011a043c06840b18382090c1d08247043e051c12580ed0372061c11981e7021e0644147829d0406076419040778826070416280a707421034067819305c20b7c17682ef05ce023c0ea80cd04da0a2403b81e3021e02c20c9c1c1048e087c16280a7028e0b2413781d704060abc135819305b909be123821f058a029c1d082eb05ca076411c80c304060abc125824308560a820c9c08f019a0b8a067c413028e0bd40c9803f014e0704125824301da06e40c3832704de033a0c9c1c1048e087c125824301da06e40c38192832b06541014193807e029c19281d704060abc1468192864b00fc1d08325019e09b414e820303b20cc2118c1d9018608e411840bd824607ba058c3f902da02f400d80b0858b03e4121426583ae0b14087816d045208bc00d821f017a080c13280b0819b030c066442b830e03b40dc4421853a087c1014413881a102c0a8440f82fa08a2205c0230182102a206c01f05870ab40a840a7820e092a00fc0a701ee08a40be8427003e0092053c0a70586091a0d9c189036610840c8440b82fa08aa0cac2a1055d029e05381c1057103460688194868f04e41a3416b838205aa1fcc219045d05d60178174850b070c14242b5842e0ad2105c2130415082610480a087ef05ec0a842ff826e04fa08ac117022a0bfa1f6c18d0371046609d81e102310dc60c48190826704cc207413f86e204f409f8410805701c4015801c874f079c119819a873f0d5c1ad812f06b10d1e09a834686e30e7c2054293813e104a138c0f900c90346149827101a10d0e1b8815f06850e7e0a0840c869f0fdc09b83f8868f04c41b441db83b607a21a2c34507da01bc1d3434580e201ac1cf4335866a0d1c199806d06890cd619a833700de0d3a19ac07100d60cd220bc21703cd102609f83fe880b03d412143e581fa105a1eec0f9082d0e861118246872b063c0d1416b829a05aa187c2230451040e0818248860f0c1c1cc815b07290c1e0ae815f07c90a4610b824284df0a4413740cf8186033a13bc3bb00da0de2102c1d7013e081206dc23b01b5036604f814908120f7406c840484e709dc13942918522064a180c07100d60e82089c30f060e044c1804285831e0a12162c1d703c502d60ae815b06fd007e00f80b482f305e40f9812a85830844121429f853e0aba15fc217045d0af60c6819a857708cc0f4827d802a079a132c27d04c9082e0ee820a850b01840dc425384a60a1215cc0f704850ade02280d6856b07740f4420783ae081a0d9c189036500861318020849f093c00b42b1838e090a156c225048d083e10a820e855707740f3420d8422088410642a9812a000409542a7838a090a151c10b025505d60ba818485430af415c4295857a0a5214fc2bd054109ee15d82a684e309ec1384291853e0a4214ec2b505610a2615a82a284630b14118427d858a0ab213cc2790555099e13c828884b70a741544253858209f2118c2b7046101de15a826680eb01dc12080748113094c15f825a806700cc0444429806e022212cc0390049093e12c824e807700ec0124427817e00920cec19d009910960078162858705f40ab424d849a0252159c1a100990a0601a80c084ef0b0c13b427f8076022213ac0c50199098615d826084af0b1413a402184ae0082131c2bb0501037e06f809684bb0acc12e425f857e097a12cc2bf04fd012e070804a849b098c010824d04b1108e111824881b7012406d42b9857208c2146c2bd051910861458297858a0a5a135c2bd04d5107e10a81c1029a058a20ec0a101e1106e0bd8156883308a40bf8024882f07241214415829206ca0fbc09703ed104e063810501d5) (q (ReplayFast.packedGroup 6 0x5c043800f009e06e4089806700af015c043802105ae07ec16c40378026030a00cc0fd000a000c00c8071002e00dc0e1815e80930bec024831280e3000c078801880d701ac00280070012020a035c06b018606ac03880d5023101c6086805100e204cc04180b1001a014e029832880d704940d54057866a01ac09b805681b30b6c16682d3058e0b4406c82ca8003000402b812f00d701ac1f7806b06020ee20b1c1c502c5010e1198043033d010607e8235008105ce0e4802482e3001c056416f842e004c0f740c18182080a0b6c0e30566092a090c121022d04f610b81b68277004c0c340ad81860c0a03bc077015900060c9818b000102de000833700aa0e32039c0fb043601cc05b40ef8212092205cc39f069e04f42044053827603bc02a80b880430084029834a82d7001406b415f80d201d2095c3ff026e0ff2010c12b00b20082055c15f00aa00041e580ab0791057e1cc83df01560f8209dc15f03c60f32029c053069904660238082818704ec06140ed81da0462032c0c900ca10720aec41b003d04fe09281ee8227044c0a8806302b9010602080d6827704fc1a3836502760db2040c1070101059608f81d082c30fdc00f415d82d605ec089c18d037e044a03dc07b00c6063a0adc0130289052610c83e4828f026407140d1815a0424068409582120252077c0ef0686056c0b08340822f086c213822e80f3052408b818906e20a3c145829d052e01e40a381ae8063048c01840ef81de0cfa0aac219054d01fe022807f046e067a099c1bf057903ee10d80fa8187030c1b981330821044611a81f681870bfc088836e80e3087408f81c5074d01be06182f480db01c40ec406b80d601bc03683c080d7000403583a880e3075c038806b0735050e03a805b00d102e618380b9072e05841f34081810203ca098c42502d104b611f830e82570f0c02983d48233073c056411584420732089c0630375044609a81e080bb01ac02e410d84260aaa082c1b50835036e10d81b2818f0414063404b839e092c0258394818f031c06d410b836208ba00dc01b03d20e42059c21507b901de0d080508063077403b821d025a0594059803081df0da40ae836681730c1c1f140af817203bc185401b803607a41eb80af07b503be08980b902220c1205cc115022502d60b681c102ae0552056c109049502a60a6820c812b0884124408383d607bc11a823f01ad020613880ee805b00b41d783ab01520eb203fc0fd056d01de0a6820e8063107c050402f83ea0252016c02d080e02b4201402d815e02ac2004017819205da000c3890702000419980170709000600081f1005e00b41be402f870a00bc00081f1070202e41c5838902e604d4012817d00ee0e0c143810d03a500be1c4803906fa0e141c0813502e600040f881d5050e098c03f813080030e041c4809906f6000401c837d01060e12000c381071202641bd81f501720e2c018837700020df40408385004a0e0c0b9813502fe04340178386800300940008384805b0e0405c838b071202041c28383005a05cc09a810d0256098c1438181001202d205cc389030a0e141c080b90216050c1bf410b870202e41c481ff06fa00e40128135005a00c41bb807f0216098c1c3828702f605c41c140b9871207fc0fe4083817205cc09a81f503aa0a1c1318261055102060be825880ff05cc09782a280ef05cc08c81d480030e041bd80b9005a05bc103838b02fa05fc1c1838702f201fc03b800080ff0204041837706ea00c40ce8333049e01fa096c1dd03d9042e1c0810b03e60e22085c381021605cc096802f8256098c1438174805b00b4017837700620cca0c2c1f30701005e0b98141002e0944133802d030900c61c48007070a0de41c08031026107f60ed837c823304bc098407783ea0e22018c10b02f201dc13f837d006207f40be838302e2094c08c41fd806e009200bc02d002d01de004837f02160e2c003807683ab00c40c24179826e04bc199813180120dfa03bc1f306fe0754098817900ee07f2103c38903ff00c409a817303fe0a1c0c241ff83e604d413d81fe840703ac11541e983d202b4054839283d30e3c05583d883c702d41e7415f83c60f440af838483c705840ad838282e3056c0b840cf819e024a042c08505a9078609b812f06d5076e01c801880530804014827904a104fe09c813e83b309dc1d941d787460fa403783ba80af0d1402b41bd837a075c19c80a90679075e05580ad06c107561bc81e106fd074e131812a837b0cec1af80af06c5063e0c781bc817b087405e41d1843a079a0e6c1cf048d030e06183168393074415641b1836208a20dcc211036f0884114409d813a05420d9c0ff0561040e10f810281bf088c21180df03f106c60bf803a833f071c0cd40298052005a0c9c19300de01ac1d24193873a01c41f5405780ae0e020c5c3b500da0ef202bc3bf00da0eda010c05707610006010812b000209320c1c23f045d05c60b8818282ef03d406b41298386090a08cc15b023101fe0bb810d0251017601e807f00b905ae0df83ec80a70154029835c82cf08841054165842a05aa0aac167047a05920a9c217061d03ee07d824281d70894012409f813e03aa07cc21703d1033e11a827c811b0a04117407b831e070c0db407983ae080a030c21902d9016e03c831702aa016c0d280ed0326) (ReplayFast.packedGroup 5 0x12c09380b100ca028c03b8067000a042400080d88037049c043808500a900161818033000a016200bc029048601740d3801b0192005c09d80050289006e03081b90042028c072805100ba006a014c021037200a401780e5034e015a017c05d002e00140ad4029860608f40198087045e076c04280448047039401e402181ca008c112811680130afc004803f044a109a004c05d042e07bc00480e5021e026c01982b501420afc01f80eb006a010403b816f010e077c0428021016e01141008029054a0d541a9835904be02ec045802e8083004c00b4033808e010407e805d047a084402d803302d6000c07e80d3085201f201ec1a9007900ce07e80330276017c108804101ca015a030c0e500d100ce07280d3042208f402080fd0066018402b4069844e03ba02bc2f106260bf417d8057063101860768068808f011c11780fd00ba005c094804100d209fc1408074808f03f407281290082004c0dc800500b6042402f8194808301740208047017e086c075822880bf069c056404180ba03f410d804101ca04a40a481b3002e0254184830d062a0c5c03c831880ab02bc02a405d802a02440b8405587a60d5c02a83bc803b047c00e81628047092408480230199016604380850171007600e8160808f03fc039403d834a0062018c03f044a013a013c0e70132009a016c21b024100ae1028103013d007600e815c804f029c08380cb004b0acc071401f8016003400b401d80d608640e08405003a024c0188025003e01c2012c1c1003a0864012800d02d100960e0801d00d60864202804701260a440188105014200b41228228803b02f410c81c1080a01ac03780250382086405280a900fe101400f810500d6016c07481ad02b2018408d80130012042c20c806d004e00ac02c801d078a00f41a4405987e20d4401ec141059d007601e805f04ba095400e83a300b20ce2015c3c707ea0fcc1d5805d011200aa012c07f04320704121814b01060092052c06b00fe05340504083806a060a03fc1c100e30864098406b838203dc0c8404382ca047c0214063846607940cd4057818e09cc149404f884e0afa024c11d0289010602080f8808f02cc02d4045808a011c09c813506b5011e1fd814106b10116095835c806f08d40a3402d8202033c0794019803200540b88019805a0064088812d01ad006e1788049003500b602381aa8033006400a817080330c0c0d5803701fa006403f804501b6071c1608017009e0294007807d04fe0bc401681bd028202aa01bc1ab006e001400480170266034201bc08703560c0c0358037002e030c0cb80fb00e20864117828100a2018c02b40718186))) (q (ReplayFast.packedGroup 3 0x54400281cf014e01ea002c1c9009e0afc0b98035039200ec0018005002a002410b822901f208d410481250002004c0a181cb052202040804009839204540a78166800b054c10b8005007e105c15d8037048a068a002c1530132038406e816c8007072415f8217037205cc01a81230169000607280010446025c0fc400181ca000407a80210006069c0dc80568007039400081b9048208fc011800900320c0c02581c902ae060c0ed80c30262049a000c0010006007c00240038006003c0a240058016000c010808d01ca01dc01180090066086400d400181ca026c0118033010e00840dc80090052064400b80190606) (q (ReplayFast.packedGroup 2 0x95c062802a800700c4002821701820afc01c8003000e01240d54007834a085c003813f024a071c10b800b03cd001e10b81a9001204f404e800f0486065c0cc81ef001a001c02680c300a5003e10b830f0002009c080400b8022018a004c13d042e00040aa8043003a0402002c00101cd000e00181c90012) (ReplayFast.packedGroup 1 0xdc83190002000c18b4001800a00b400082f505fa001c1784005800a041c05380cb01be02640124007811e09d41368269053a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9519 : (runProg 5 (evenMask 217) (s9519,get4 s9519 0) p9519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h20 h48 h64 h66 h76 h79 h84 h87 h96 h99 h104 h112 h116 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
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
  have u3 := (R (R (R (R Z4161 u20 20) u48 48) u84 84) u112 112)
  have u5 := (R (R (R (R Z4163 u20 20) u48 48) u84 84) u112 112)
  have u12 := (R (R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84) u112 112)
  have u32 := (R (R (R (R (R Z5120 u20 20) u48 48) u84 84) u96 96) u112 112)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u120 := (R (R (R (R (R Z5175 u20 20) u48 48) u56 56) u84 84) u112 112)
  have u124 := (R (R (R (R (R Z5176 u20 20) u48 48) u60 60) u84 84) u112 112)
  have u127 := (R (R (R (R (R Z5177 u20 20) u48 48) u63 63) u84 84) u112 112)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u108 := (R (R u124 (R (R (R Z3118 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3119 u116 116) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s9519 := ⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z2692 u20 20) u56 56) u60 60),(R Z7510 u116 116),(R u1 Z17 1)⟩,⟨(R u7 Z714 7),Z3645,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1547 u96 96),(R (R Z5128 u20 20) u84 84),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2052 u48 48),(R Z6894 u99 99),(R Z2052 u48 48),(R Z2052 u48 48)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u127 (R u120 Z2853 120) 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z3778,(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨(R u66 Z1756 66),(R (R Z5398 u48 48) u112 112),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u108 Z2222 108),(R Z6927 u104 104),(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨(R u66 Z483 66),(R u126 Z3209 126),(R u66 Z483 66),(R u66 Z483 66)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z3868,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z1837,Z6725,Z1837,Z1837⟩,⟨(R u126 Z2382 126),(R Z7077 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z635,Z3501,Z635,Z635⟩,⟨(R u92 Z1373 92),Z4948,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z1937,Z6795,Z1937,Z1937⟩,⟨Z2576,(R Z7243 u104 104),Z2576,Z2576⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z2758,Z7654,(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z3696,(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R (R Z5141 u20 20) u48 48) u84 84) u112 112),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u57 Z2089 57),(R Z6899 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,Z3799,Z1077,Z1077⟩,⟨(R Z1787 u3 3),(R (R Z5656 u48 48) u112 112),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6941 u104 104),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨(R u12 Z503 12),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u121 Z1268 121),(R (R Z4905 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1879,Z6734,Z1879,Z1879⟩,⟨(R u126 Z2394 126),(R Z7113 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z3563,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨Z1447,(R (R Z5037 u48 48) u112 112),Z1447,Z1447⟩,⟨(R Z1974 u104 104),(R Z6858 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7293,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u126 (R u120 Z2800 120) 126),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u66 Z910 66),Z3713,(R u66 Z910 66),(R u66 Z910 66)⟩,⟨Z1723,(R (R Z5153 u20 20) u84 84),Z1723,Z1723⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6905,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R u57 Z2948 57) u58 58) u61 61),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z3806,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1821,(R (R Z5838 u48 48) u112 112),Z1821,Z1821⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7051 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z3359,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4910 u20 20) u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6765,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u127 Z2444 127),(R Z7158 u104 104),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z663,Z3570,Z663,Z663⟩,⟨(R Z1498 u125 125),(R (R (R (R Z5066 u20 20) u48 48) u84 84) u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u7 Z1981 7),(R Z6869 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2613,(R Z7315 u104 104),Z2613,Z2613⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R u126 (R u120 Z2812 120) 126),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),Z3737,(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨(R Z1735 u2 2),(R (R (R (R Z5174 u20 20) u48 48) u84 84) u112 112),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u108 Z2175 108),(R Z6912 u104 104),(R u108 Z2175 108),(R u108 Z2175 108)⟩⟩,⟨⟨(R u71 Z366 71),(R u57 Z3033 57),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z3837,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1828,Z6717,Z1828,Z1828⟩,⟨(R Z2344 u125 125),(R Z7063 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u12 Z557 12),Z3388,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1358,(R (R Z4916 u20 20) u84 84),Z1358,Z1358⟩,⟨Z1924,(R Z6786 u99 99),Z1924,Z1924⟩,⟨(R u57 Z2518 57),Z7204,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z701,Z3613,Z701,Z701⟩,⟨(R u126 Z1536 126),(R (R Z5092 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u7 Z1996 7),Z6887,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z7463 u104 104),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z2740 u54 54) u61 61),(R Z7520 u116 116),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u7 Z723 7),Z3649,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,(R (R (R (R Z5131 u20 20) u48 48) u84 84) u112 112),Z1553,Z1553⟩,⟨(R Z2053 u56 56),Z6895,(R Z2053 u56 56),(R Z2053 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R u127 (R u120 Z2856 120) 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1073 u69 69) u87 87),Z3780,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u66 Z1757 66),Z5467,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R (R Z2241 u99 99) u123 123),Z6932,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩⟩,⟨⟨(R u66 Z484 66),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨(R u57 Z1239 57),Z3875,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z1859 108),(R Z6726 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2384 126),(R Z7080 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z3505,(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,⟨(R Z1393 u123 123),(R (R Z4959 u48 48) u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z1971 u104 104),Z6818,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7266,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z2766 u125 125),(R (R Z7798 u99 99) u104 104),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u1 Z823 1),Z3707,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R (R Z5142 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2095 57),Z6900,(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,Z3800,Z1079,Z1079⟩,⟨(R Z1788 u3 3),(R (R Z5769 u48 48) u112 112),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),(R Z6957 u116 116),(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R u121 Z1274 121),(R (R Z4906 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1899,(R Z6746 u116 116),Z1899,Z1899⟩,⟨(R Z2396 u112 112),(R Z7123 u104 104),(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨Z653,Z3566,Z653,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),Z5042,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z1975,(R Z6861 u116 116),Z1975,Z1975⟩,⟨(R (R Z2610 u116 116) u122 122),Z7299,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u126 Z2803 126),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R (R Z912 u81 81) u84 84),Z3715,(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨Z1724,(R (R (R (R Z5158 u20 20) u48 48) u84 84) u112 112),Z1724,Z1724⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6906,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z2961 121),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,Z3823,Z1108,Z1108⟩,⟨Z1822,Z6713,Z1822,Z1822⟩,⟨(R (R Z2320 u46 46) u61 61),Z7054,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u12 Z547 12),Z3372,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u92 Z1317 92),(R (R Z4913 u20 20) u84 84),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z1921 u69 69),Z6780,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2449 u79 79) u112 112),Z7194,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨Z696,Z3574,Z696,Z696⟩,⟨(R Z1499 u125 125),(R (R Z5078 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u7 Z1984 7),(R (R Z6876 u104 104) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2619,(R Z7318 u116 116),Z2619,Z2619⟩⟩⟩,⟨⟨⟨Z247,(R u126 (R u120 Z2813 120) 126),Z247,Z247⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z3738,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u66 Z1751 66),Z5212,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R Z2187 u122 122),Z6918,(R Z2187 u122 122),(R Z2187 u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R u57 Z3034 57),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),Z3854,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1830,Z6719,Z1830,Z1830⟩,⟨(R Z2346 u125 125),Z7068,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z599,Z3441,Z599,Z599⟩,⟨(R Z1364 u28 28),(R (R Z4917 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z1925,(R Z6788 u104 104),Z1925,Z1925⟩,⟨(R u121 Z2535 121),Z7227,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z703,Z3620,Z703,Z703⟩,⟨(R u126 Z1544 126),(R (R (R (R Z5095 u20 20) u48 48) u84 84) u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u71 Z2018 71),Z6888,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2669,(R (R Z7469 u99 99) u104 104),Z2669,Z2669⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z2741 u54 54) u61 61),Z7572,(R u66 (R u65 Z63 65) 66)⟩,⟨(R u32 (R u12 Z770 12) 32),Z3690,(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u32 Z1554 32),(R (R Z5132 u20 20) u84 84),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6896 u104 104),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R u127 (R u120 Z2859 120) 127),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨(R (R Z1074 u69 69) u81 81),Z3793,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u66 Z1758 66),(R (R Z5488 u48 48) u112 112),(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6938,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨Z485,(R u127 Z3257 127),Z485,Z485⟩,⟨(R u57 Z1242 57),Z3881,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6732,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u126 Z2391 126),(R Z7090 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z3527,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨(R u124 (R u92 Z1424 92) 124),Z4960,(R u124 (R u92 Z1424 92) 124),(R u124 (R u92 Z1424 92) 124)⟩,⟨(R Z1972 u104 104),(R Z6856 u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2596,(R Z7267 u104 104),Z2596,Z2596⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z2769 u125 125),(R (R Z7801 u99 99) u116 116),(R u66 (R u65 Z67 65) 66)⟩,⟨Z864,Z3710,Z864,Z864⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5150 u20 20) u48 48) u84 84) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2115 121),Z6902,(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,Z3801,Z1082,Z1082⟩,⟨Z1818,(R (R Z5770 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2295,(R Z6980 u116 116),Z2295,Z2295⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),Z3326,(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4907 u20 20) u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z1905,(R Z6762 u116 116),Z1905,Z1905⟩,⟨Z2401,Z7146,Z2401,Z2401⟩⟩,⟨⟨Z654,Z3568,Z654,Z654⟩,⟨Z1476,Z5043,Z1476,Z1476⟩,⟨(R Z1976 u104 104),(R (R Z6864 u99 99) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2611 u122 122),(R Z7300 u99 99),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u126 Z2806 126),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R Z940 u3 3) u20 20),Z3719,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1726,(R (R (R (R Z5165 u20 20) u48 48) u84 84) u112 112),Z1726,Z1726⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6909,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),(R u121 Z2962 121),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1126,Z3830,Z1126,Z1126⟩,⟨Z1824,Z6715,Z1824,Z1824⟩,⟨Z2336,Z7060,Z2336,Z2336⟩⟩,⟨⟨(R u12 Z548 12),Z3376,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u92 Z1328 92),(R (R (R (R Z4914 u20 20) u48 48) u84 84) u112 112),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6781,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u57 Z2509 57),(R Z7200 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z699,Z3589,Z699,Z699⟩,⟨(R u126 Z1533 126),(R (R (R (R Z5081 u20 20) u48 48) u84 84) u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u7 Z1986 7),Z6884,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2623,(R Z7409 u116 116),Z2623,Z2623⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R u126 Z2815 126),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1023,Z3756,Z1023,Z1023⟩,⟨(R u66 Z1754 66),Z5271,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨Z2189,Z6924,Z2189,Z2189⟩⟩,⟨⟨(R u1 Z392 1),(R u126 Z3207 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z3861,Z1182,Z1182⟩,⟨Z1831,Z6720,Z1831,Z1831⟩,⟨(R Z2347 u125 125),Z7074,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z621 u5 5),Z3446,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u92 Z1370 92),(R (R Z4930 u48 48) u112 112),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z1928,(R Z6791 u116 116),Z1928,Z1928⟩,⟨(R u121 Z2538 121),Z7232,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z704,Z3633,Z704,Z704⟩,⟨(R u126 Z1545 126),(R (R (R (R Z5108 u20 20) u48 48) u84 84) u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u71 Z2019 71),Z6890,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z7472 u99 99) u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z2744 u54 54) u61 61),(R Z7641 u116 116),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),Z3691,(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R u127 Z1592 127),(R (R Z5138 u20 20) u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2083,Z6898,Z2083,Z2083⟩⟩,⟨⟨Z334,(R u120 Z2908 120),Z334,Z334⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),Z3795,(R (R (R Z1075 u69 69) u81 81) u87 87),(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,⟨(R Z1759 u97 97),(R (R Z5490 u48 48) u112 112),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6939 u99 99),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨(R u66 Z486 66),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R u57 Z1248 57),(R (R Z4904 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1871,Z6733,Z1871,Z1871⟩,⟨(R u126 Z2393 126),(R Z7093 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z3531,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96),Z4962,(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96),(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96)⟩,⟨(R Z1973 u104 104),Z6857,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7278 u104 104),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z2770 u125 125),(R (R Z7810 u104 104) u116 116),(R u66 (R u65 Z68 65) 66)⟩,⟨Z882,Z3712,Z882,Z882⟩,⟨Z1712,(R (R Z5151 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u121 Z2121 121),Z6903,(R u121 Z2121 121),(R u121 Z2121 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,Z3805,Z1088,Z1088⟩,⟨Z1819,Z5774,Z1819,Z1819⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6990 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),Z3351,(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4909 u20 20) u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6764,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u127 Z2439 127),(R Z7147 u104 104),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z657,Z3569,Z657,Z657⟩,⟨(R Z1495 u125 125),Z5047,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z1977,(R (R Z6867 u99 99) u116 116),Z1977,Z1977⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7302 u104 104),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),(R u126 (R u120 Z2809 120) 126),(R (R (R Z164 u2 2) u3 3) u20 20),(R (R (R Z164 u2 2) u3 3) u20 20)⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),Z3733,(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z1729,(R (R (R (R Z5172 u20 20) u48 48) u84 84) u112 112),Z1729,Z1729⟩,⟨(R u108 Z2173 108),Z6911,(R u108 Z2173 108),(R u108 Z2173 108)⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z2963 121),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1128,Z3833,Z1128,Z1128⟩,⟨Z1825,Z6716,Z1825,Z1825⟩,⟨(R Z2342 u125 125),(R Z7061 u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u12 Z551 12),Z3385,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1339 u122 122),(R (R Z4915 u20 20) u84 84),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6785,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u57 Z2512 57),Z7203,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z700,Z3591,Z700,Z700⟩,⟨(R u126 Z1535 126),(R (R Z5084 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u7 Z1990 7),Z6886,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R Z7461 u99 99),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩⟩⟩,⟨⟨⟨Z289,Z2825,Z289,Z289⟩,⟨Z1032,Z3763,Z1032,Z1032⟩,⟨Z1755,Z5272,Z1755,Z1755⟩,⟨(R Z2212 u44 44),(R Z6925 u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z459,(R u126 Z3208 126),Z459,Z459⟩,⟨(R u120 Z1224 120),Z3866,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1834,Z6723,Z1834,Z1834⟩,⟨(R u126 Z2380 126),(R Z7075 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R Z624 u5 5),Z3498,(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u92 Z1372 92),Z4933,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z1931,Z6794,Z1931,Z1931⟩,⟨Z2560,(R Z7233 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z707 7),Z3642,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1546 126),(R (R Z5127 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u71 Z2023 71),Z6893,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2691 u20 20) u56 56) u60 60),(R (R Z7481 u104 104) u116 116),(R (R (R Z2691 u20 20) u56 56) u60 60),(R (R (R Z2691 u20 20) u56 56) u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9519 ok9519)
