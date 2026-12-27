import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s30013 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 2617548809) (lf 4295442476) (lf 2617548809) (lf 2617548809)) (node (lf 14966972615) (lf 101166210834470) (lf 14966972615) (lf 14966972615)) (node (lf 9372022478413690945710) (lf 7305676353091263610912) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1155085) (lf 100064618414134) (lf 1155085) (lf 1155085)) (node (lf 131953275027600) (lf 1035927976698921014) (lf 131953275027600) (lf 131953275027600)) (node (lf 14967005335) (lf 792723697592205320) (lf 14967005335) (lf 14967005335)) (node (lf 893021) (lf 1071957877793341482) (lf 893021) (lf 893021))) (node (node (lf 14161240211) (lf 954846689523925016) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 116553870278720) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 7453151215494289850380) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244321)) (node (node (lf 10805829787) (lf 15704342592) (lf 10805829787) (lf 10805829787)) (node (lf 56630151028807) (lf 1117015860944044104) (lf 56630151028807) (lf 56630151028807)) (node (lf 16108011748) (lf 936849887495585812) (lf 16108011748) (lf 16108011748)) (lf 3359067))) (node (node (node (lf 1204359) (lf 1026904286984699928) (lf 1204359) (lf 1204359)) (node (lf 128654337392778) (lf 131948912050220) (lf 128654337392778) (lf 128654337392778)) (node (lf 132505178595533) (lf 936825693675814920) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 8781541979780278698016) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 128652189450312) (lf 1187979) (lf 1187979)) (node (lf 1515685) (lf 8265096208204882935862) (lf 1515685) (lf 1515685)) (node (lf 16711950489) (lf 101166478606344) (lf 16711950489) (lf 16711950489)) (node (lf 3162371) (lf 882809992917844030) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 9150620972045170425880) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356162593) (lf 1035944469373550656) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 828755799320117260) (lf 15369789603) (lf 15369789603)) (lf 3522861)) (node (node (lf 87046201075363972919787536) (lf 123158993305676) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291179273090748661770) (lf 8486484170782192386124) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139946) (lf 7305631311597431685142) (lf 130857656139946) (lf 130857656139946)) (lf 3375461))) (node (node (node (lf 2483134469) (lf 1138760) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 1035940071326973996) (lf 3154468903) (lf 3154468903)) (node (lf 12470404363979179180050) (lf 1071938082556772360) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 991349) (lf 7305793448880598712356) (lf 991349) (lf 991349))) (node (node (lf 1140957193) (lf 1117019160485757030) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 119852807749690) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489244826) (lf 114361557975048) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260681) (lf 7305793463174249873470) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 17046683692) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 1080990361923141696) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 8191029990041315360788) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 11208532131) (lf 125358956118106) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 9150566961834990714964) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574827) (lf 7231916392896497319958) (lf 69826572574827) (lf 69826572574827)) (lf 3309935))) (node (node (node (lf 581639) (lf 16644137080) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1053967664244621356) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509764628) (lf 101165404733448) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114783927) (lf 999900283486847014) (lf 17114783927) (lf 17114783927))) (node (node (lf 936845490254913676) (lf 126454038577176) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9076653869361651925158) (lf 1117009263874179130) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357932668928030) (lf 999907975236206600) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227925) (lf 8191291228506517274698) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 14227767354) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681115941660810297348) (lf 1008922871206674504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 7305658332095684329492) (lf 16577781927) (lf 16577781927)) (lf 3195211)) (node (node (lf 3691307043) (lf 136354877866086) (lf 3691307043) (lf 3691307043)) (node (lf 5436465223) (lf 9371999951612480929882) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735787) (lf 828753601236353050) (lf 140203907735787) (lf 140203907735787)) (lf 3473785)))) (node (node (node (node (lf 155659) (lf 112159246352395) (lf 155659) (lf 155659)) (node (lf 162730942447624) (lf 119852807700524) (lf 162730942447624) (lf 162730942447624)) (node (lf 53331750412361) (lf 114361558327376) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792662171696) (lf 855785095008075808) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 79174300680324) (lf 136348770959418) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959873587) (lf 954863182198341686) (lf 3959873587) (lf 3959873587)) (node (lf 16577716375) (lf 936838887815544840) (lf 16577716375) (lf 16577716375)) (node (lf 14093884496544902529118) (lf 882806693846089776) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10182981044251920580612) (lf 1143997876692058136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823350956087) (lf 128649974579264) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025113761) (lf 6051207673089068548108) (lf 123710025113761) (lf 123710025113761)) (lf 3309863)) (node (node (lf 10671579287) (lf 13690830920) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 1117018059967332424) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 8191237155624174780436) (lf 1925227) (lf 1925227)) (lf 3178845))) (node (node (node (lf 1335435) (lf 1116976279532273688) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 116553870278700) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 693635708220506120) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007699) (lf 828755800930730020) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 1008922871206674439) (lf 1695889) (lf 1695889)) (node (lf 101167016476820) (lf 8855419040162426601526) (lf 101167016476820) (lf 101167016476820)) (node (lf 51133398278171) (lf 101166881308680) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260675) (lf 909834889216999492) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856606773254) (lf 475180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926222913568) (lf 1144030862041055296) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 855785093665898508) (lf 15772442819) (lf 15772442819)) (lf 3522871)) (node (node (lf 1008894837821472912) (lf 131955086458956) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 120410282221763) (lf 9150593979034708475980) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584194667) (lf 6493992586751244533782) (lf 7584194667) (lf 7584194667)) (lf 3506533))) (node (node (node (lf 4630814725) (lf 14228185172) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 1144026463994478636) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 747680004065902600) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 8191246171619522560036) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 1117024658043895920) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 136347495432250) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869909) (lf 891817184522125320) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 7674737351848366751806) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349911) (lf 112162400469046) (lf 101715631349911) (lf 101715631349911)) (node (lf 1613893) (lf 1117024657037197376) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7305631310497920057364) (lf 61029808136231) (lf 61029808136231)) (lf 3195205)) (node (node (lf 11476983971) (lf 139652607492186) (lf 11476983971) (lf 11476983971)) (node (lf 51132458639373) (lf 8855446078252865290324) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856897071) (lf 855785094336987158) (lf 62129856897071) (lf 62129856897071)) (lf 3457393))) (node (node (node (lf 1677860873) (lf 9328656428) (lf 1677860873) (lf 1677860873)) (node (lf 7583703087) (lf 1080990361923141676) (lf 7583703087) (lf 7583703087)) (node (lf 14295802005) (lf 747685501624123400) (lf 14295802005) (lf 14295802005)) (node (lf 2039929) (lf 8191237165519779430438) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 139648178307096) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1080983764853276730) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321423) (lf 999913472794427400) (lf 15101321423) (lf 15101321423)) (lf 3227927)) (node (node (lf 981871590588432522) (lf 15435874362) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 1080980466318344264) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 8781397857995132813332) (lf 127008828350631) (lf 127008828350631)) (lf 3342667)) (node (node (lf 6912663591) (lf 136355548954736) (lf 6912663591) (lf 6912663591)) (node (lf 6375989323) (lf 8855491123045232099428) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058063) (lf 936849887898239002) (lf 132507192058063) (lf 132507192058063)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 126452897726475) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 139646432919596) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843418129) (lf 738667307118723080) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194321) (lf 999900283084193824) (lf 16175194321) (lf 16175194321))) (node (node (lf 139275) (lf 123154631229504) (lf 139275) (lf 139275)) (node (lf 12282388643) (lf 1035927976698970166) (lf 12282388643) (lf 12282388643)) (node (lf 2040021) (lf 855775192826560520) (lf 2040021) (lf 2040021)) (node (lf 140204310388927) (lf 1071957878195994672) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10268876947) (lf 9150503878454858579992) (lf 10268876947) (lf 10268876947)) (node (lf 140200551833775) (lf 981896874993221696) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913040483) (lf 828744804203675660) (lf 6913040483) (lf 6913040483)) (lf 3162411)) (node (node (lf 14966579351) (lf 15301640264) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 1117021358502264904) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609002) (lf 8781541973183208931348) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3277151))) (node (node (node (lf 1597603) (lf 1105964) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 128649974579244) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1080978823360118928) (lf 792714901499052040) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 111830139851395718072385586) (lf 7010555471708161441828) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302663) (lf 1026943869403299936) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 9371972910223507357750) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 909823886718533640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 909835988728627270) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488019) (lf 14227767340) (lf 100615985488019) (lf 100615985488019)) (node (lf 5033746499) (lf 1144034160575987776) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426148) (lf 936849886958714892) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3506491)) (node (node (lf 123156108083344) (lf 123159530176596) (lf 123156108083344) (lf 123156108083344)) (node (lf 8043708269824413548682) (lf 9150611993433217990732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194661) (lf 828753600967917590) (lf 7584194661) (lf 7584194661)) (lf 3359083))) (node (node (node (lf 11074183301) (lf 15033524320) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 1117009263874179116) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 855766396733407240) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 828759099599880230) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436088337) (lf 10201022488) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 125351037042746) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820749) (lf 1071961172301299720) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 8191246189211708604484) (lf 3162383) (lf 3162383))) (node (node (lf 12416393365) (lf 125356540198966) (lf 12416393365) (lf 12416393365)) (node (lf 46734412161093) (lf 981896874993221704) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238163494748198) (lf 828752501322055700) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3227975)) (node (node (lf 15235113123) (lf 131956428636256) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 9150621005030519259220) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324271) (lf 999900282413105174) (lf 69826438324271) (lf 69826438324271)) (lf 3391859))) (node (node (node (lf 106507) (lf 125353386082348) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 1117024657037197356) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728663) (lf 882793492458504200) (lf 1728663) (lf 1728663)) (node (lf 25233924212) (lf 8781541983078813581350) (lf 25233924212) (lf 25233924212))) (node (node (lf 10134659219) (lf 8043600154838469885976) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475160) (lf 1080989262411497530) (lf 136351858475160) (lf 136351858475160)) (node (lf 17114587343) (lf 6051198665889813790732) (lf 17114587343) (lf 17114587343)) (lf 3490073)) (node (node (lf 4228128799) (lf 17046683706) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 1026940568519524424) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 7231916391796985692180) (lf 135805189808295) (lf 135805189808295)) (lf 3244369)) (node (node (lf 127005338427555) (lf 100059853537324) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449862223) (lf 9372063014101892137072) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485263) (lf 828752502127362080) (lf 140203773485263) (lf 140203773485263)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 918817895927611416) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 119852807749676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901283135817486237712) (lf 101164465094664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124760752) (lf 7674728328156437577760) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 385055) (lf 116553870278667) (lf 385055) (lf 385055)) (node (lf 12416606357) (lf 954863182198407222) (lf 12416606357) (lf 12416606357)) (node (lf 2039961) (lf 936839987327189000) (lf 2039961) (lf 2039961)) (node (lf 140204243271870) (lf 7453376415266868084784) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14295408773) (lf 9150566928849641881624) (lf 14295408773) (lf 14295408773)) (node (lf 139650796011678) (lf 1117004865827602496) (lf 139650796011678) (lf 139650796011678)) (node (lf 7181459523) (lf 7010501415318493364236) (lf 7181459523) (lf 7181459523)) (lf 3309867)) (node (node (lf 35736342700049) (lf 16643981384) (lf 35736342700049) (lf 35736342700049)) (node (lf 1477224663142137864) (lf 8265096220299510841420) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407411962027) (lf 7305604289999667413014) (lf 131407411962027) (lf 131407411962027)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 475147) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 954875276826345516) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 891794094777597960) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 882806693040783396) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 1117015862219309152) (lf 1695903) (lf 1695903)) (node (lf 11437260579116744491030) (lf 9372026953419035902006) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584816600607743361050) (lf 104465953177608) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 936859785516154954) (lf 3383707) (lf 3383707))) (node (node (lf 1253401) (lf 15435874348) (lf 1253401) (lf 1253401)) (node (lf 13624713411) (lf 1080987063388209216) (lf 13624713411) (lf 13624713411)) (node (lf 15369789637) (lf 828744804740546580) (lf 15369789637) (lf 15369789637)) (lf 3309887)) (node (node (lf 2886000675) (lf 131955623329876) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 9150639015030982262860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693613) (lf 8191102048734865047574) (lf 7315693613) (lf 7315693613)) (lf 3162479))) (node (node (node (lf 1105927) (lf 16107233392) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 1080983764853276716) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 936831191234035720) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040055) (lf 882806693175001126) (lf 2040055) (lf 2040055))) (node (node (lf 14026940557) (lf 116558433779736) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 139646433034298) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 999906875724562440) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 8191264204709729747014) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 139650191573046) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042086981) (lf 1053954470104891464) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 6272640663966070390804) (lf 16577847527) (lf 16577847527)) (lf 3408201)) (node (node (lf 15369281699) (lf 131956697071716) (lf 15369281699) (lf 15369281699)) (node (lf 112713499443340) (lf 9372062998708729348180) (lf 112713499443340) (lf 112713499443340)) (node (lf 110621361578709332567638062) (lf 8191237156723686408214) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3375481))) (node (node (node (lf 1155211) (lf 131950455947308) (lf 1155211) (lf 1155211)) (node (lf 62126769446929) (lf 954863182198292534) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023623) (lf 999887084514967560) (lf 2023623) (lf 2023623)) (node (lf 1007723) (lf 855785095679164458) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 83567179153432) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 1144042956669141050) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690051105) (lf 828743704692031500) (lf 53332690051105) (lf 53332690051105)) (lf 3277083)) (node (node (lf 6375596059) (lf 14630469696) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276495052932) (lf 1117012562409111624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712081639) (lf 8781442893991406600212) (lf 16712081639) (lf 16712081639)) (lf 3391829)) (node (node (lf 1035927981061849222) (lf 981884780365135916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 12349038600) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017742) (lf 828753601639006240) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 83571943604235) (lf 155653) (lf 155653)) (node (lf 3288653833) (lf 4832313388) (lf 3288653833) (lf 3288653833)) (node (lf 16040714439) (lf 101166881873968) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 828759099197227040) (lf 1974385) (lf 1974385))) (node (node (lf 9887652990688889487364) (lf 1008906381149601846) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131953275027600) (lf 1116992771199549494) (lf 131953275027600) (lf 131953275027600)) (node (lf 14161600663) (lf 101166075904008) (lf 14161600663) (lf 14161600663)) (node (lf 1711434936395595868) (lf 7453376411968333201450) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 7748434236364146507923) (lf 981868287690801176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 123151745351744) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401323032608) (lf 7674512144379207122956) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3277089)) (node (node (lf 10805829783) (lf 16107044928) (lf 10805829783) (lf 10805829783)) (node (lf 12027628456416746422278) (lf 1035953265466703944) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16644882660) (lf 1071957876316946452) (lf 16644882660) (lf 16644882660)) (lf 3391835))) (node (node (node (lf 1335431) (lf 1035911486239457304) (lf 1335431) (lf 1335431)) (node (lf 1053937981793255562) (lf 136347495432236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353743) (lf 999876089398525960) (lf 132506252353743) (lf 132506252353743)) (node (lf 974931) (lf 828753601907441700) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 139647305891912) (lf 1187975) (lf 1187975)) (node (lf 1515669) (lf 8486457137089800208438) (lf 1515669) (lf 1515669)) (node (lf 136354475966616) (lf 855777391849848840) (lf 136354475966616) (lf 136354475966616)) (node (lf 3195139) (lf 891817192172601406) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 9150638986443679940632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1441187619047604256) (lf 1053958868151468096) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772475619) (lf 7010528436916257636364) (lf 15772475619) (lf 15772475619)) (lf 3359031)) (node (node (lf 123705863954585) (lf 125358016593996) (lf 123705863954585) (lf 123705863954585)) (node (lf 99740291233317385855918090) (lf 8634058123372137234508) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857655943338) (lf 8191075027137100775446) (lf 130857655943338) (lf 130857655943338)) (lf 3391845))) (node (node (node (lf 4630618117) (lf 13691314252) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 1053954470104891436) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 693636807732150280) (lf 1745107) (lf 1745107)) (node (lf 958565) (lf 7674728330355460833316) (lf 958565) (lf 958565))) (node (node (lf 2214731789) (lf 1117019160754192486) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 125351036977210) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060489179290) (lf 122058139484168) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326217) (lf 7674728344649111994430) (lf 3326217) (lf 3326217))) (node (node (lf 1261025489527685128) (lf 12214288438) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 15235342531) (lf 1144040757645852736) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365639) (lf 7305604288900155785236) (lf 61029808365639) (lf 61029808365639)) (lf 3473729)) (node (node (lf 11476967587) (lf 128657491050586) (lf 11476967587) (lf 11476967587)) (node (lf 59928551710789) (lf 8412724220483030745172) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856929871) (lf 7305703369191469744150) (lf 62129856929871) (lf 62129856929871)) (lf 3342703))) (node (node (node (lf 1237127) (lf 17046683659) (lf 1237127) (lf 1237127)) (node (lf 3288719405) (lf 1080989262411497516) (lf 3288719405) (lf 3288719405)) (node (lf 14295916741) (lf 882790193923571720) (lf 14295916741) (lf 14295916741)) (node (lf 2023655) (lf 1071957877524906022) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 128653061865496) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1144030862041055290) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913288357382577569822) (lf 1071965570347876360) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3277077)) (node (node (lf 86871821664394) (lf 14630469690) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681115943860034904068) (lf 1026937269984591944) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15503777959) (lf 7453232284685629177876) (lf 15503777959) (lf 15503777959)) (lf 3244363)) (node (node (lf 6912532515) (lf 139653412798566) (lf 6912532515) (lf 6912532515)) (node (lf 6376005711) (lf 9150666044325327929434) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090831) (lf 828759098794573850) (lf 132507192090831) (lf 132507192090831)) (lf 3506553)))) (node (node (node (node (lf 286731) (lf 116557292929035) (lf 286731) (lf 286731)) (node (lf 162730942431240) (lf 125351036928044) (lf 162730942431240) (lf 162730942431240)) (node (lf 53331750395977) (lf 666609712007053320) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 882806692772347936) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 918813498284261508) (lf 9060286528) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499315) (lf 981884780365217846) (lf 1499315) (lf 1499315)) (node (lf 16577519767) (lf 999889283538255880) (lf 16577519767) (lf 16577519767)) (node (lf 14093884496544902529086) (lf 891813893100847152) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981044251920580612) (lf 981868287690866712) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216705591) (lf 136347495497792) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101206689) (lf 6124994649384040972300) (lf 15101206689) (lf 15101206689)) (lf 3375401)) (node (node (lf 12819095707) (lf 14227767368) (lf 12819095707) (lf 12819095707)) (node (lf 15503777987) (lf 1080990361923141704) (lf 15503777987) (lf 15503777987)) (node (lf 59930565173291) (lf 7453376399873705295892) (lf 59930565173291) (lf 59930565173291)) (lf 3162463))) (node (node (node (lf 1597579) (lf 1116976279800709144) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 123151745351724) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 720657306387382280) (lf 132506252353681) (lf 132506252353681)) (node (lf 811091) (lf 7010528450110397169700) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 1008922871206674443) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 855780690384781320) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 936856486981271620) (lf 3318163) (lf 3318163))) (node (node (lf 10268893331) (lf 524332) (lf 10268893331) (lf 10268893331)) (node (lf 1597507) (lf 1035947767908483136) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 882806691430170636) (lf 15772442787) (lf 15772442787)) (lf 3359035)) (node (node (lf 123156108132504) (lf 136353133035596) (lf 123156108132504) (lf 123156108132504)) (node (lf 129206375243971) (lf 8486529206778466173004) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742821) (lf 828752501456273430) (lf 7315742821) (lf 7315742821)) (lf 3539301))) (node (node (node (lf 10000375941) (lf 14228217940) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 1008922871206674476) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 765694402843820040) (lf 1794259) (lf 1794259)) (node (lf 8121147495) (lf 8781541981979301953572) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 1144050654123114616) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 112155286896698) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241869901) (lf 909831583300042760) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 8191246185913173721150) (lf 3260685) (lf 3260685))) (node (node (lf 10805780631) (lf 116560447045686) (lf 10805780631) (lf 10805780631)) (node (lf 55530236715075) (lf 1144046255204073536) (lf 55530236715075) (lf 55530236715075)) (node (lf 65427854647335) (lf 6125057704176870785044) (lf 65427854647335) (lf 65427854647335)) (lf 3227973)) (node (node (lf 12013854883) (lf 125359358771296) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947140) (lf 9150593983432754987092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574767) (lf 882806692101259286) (lf 69826572574767) (lf 69826572574767)) (lf 3482023))) (node (node (node (lf 4899086345) (lf 9328721964) (lf 4899086345) (lf 4899086345)) (node (lf 62126769446959) (lf 1080992560946429996) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112082825364) (lf 792721498568917000) (lf 117112082825364) (lf 117112082825364)) (node (lf 206716307161204) (lf 7453376409769309945894) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812127763) (lf 819738698957897752) (lf 1812127763) (lf 1812127763)) (node (lf 12416639129) (lf 1117012562409111610) (lf 12416639129) (lf 12416639129)) (node (lf 17114603743) (lf 5534689831825006821388) (lf 17114603743) (lf 17114603743)) (lf 3277079)) (node (node (lf 1302559) (lf 15704342586) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1117009263874179144) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941383) (lf 6494019607249497178132) (lf 135805726941383) (lf 135805726941383)) (lf 3490125)) (node (node (lf 30239724199971) (lf 139654083887216) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449731147) (lf 9150639028225121796196) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735759) (lf 999900282681540634) (lf 140203907735759) (lf 140203907735759)) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 10201653272) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 4832362540) (lf 58827831861283) (lf 58827831861283)) (node (lf 62128917192777) (lf 747674506507681800) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194289) (lf 1071957877122252832) (lf 16175194289) (lf 16175194289))) (node (node (lf 253969) (lf 136348770959424) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 1080963973643763766) (lf 12282388627) (lf 12282388627)) (node (lf 1745049) (lf 882796790993436680) (lf 1745049) (lf 1745049)) (node (lf 140204310257855) (lf 7305793455477668479024) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14295408787) (lf 8412670144302153367576) (lf 14295408787) (lf 14295408787)) (node (lf 140200551833759) (lf 1035940071326974016) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181475939) (lf 7231799293808627335180) (lf 7181475939) (lf 7181475939)) (lf 3195179)) (node (node (lf 14966841503) (lf 15435874376) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453641) (lf 1144042956669141064) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261412394) (lf 7674755343157132083220) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 360459) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292748) (lf 131948912115756) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1080987069898670224) (lf 101165002031112) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023651) (lf 7305703376888051138596) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 1035951068658057312) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 8855473083357955145782) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 936845484885409800) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 936857586492899398) (lf 3482023) (lf 3482023))) (node (node (lf 12282159251) (lf 14630469676) (lf 12282159251) (lf 12282159251)) (node (lf 5570617411) (lf 1026943867054456896) (lf 5570617411) (lf 5570617411)) (node (lf 13134604253569890156580) (lf 999900281742016524) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3522875)) (node (node (lf 1335331) (lf 125358553464916) (lf 1335331) (lf 1335331)) (node (lf 8634004080183119200394) (lf 9371972922318135263308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194637) (lf 7231871356900223533078) (lf 7584194637) (lf 7584194637)) (lf 3391851))) (node (node (node (lf 13221666949) (lf 15301927012) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 1144030862041055276) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 882787994900283400) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 7305703377987562766374) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 10201071640) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 126450682888250) (lf 105015642841255) (lf 105015642841255)) (node (lf 12839366271999406669900) (lf 891820483057057800) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3211535) (lf 8781541999571487998020) (lf 3211535) (lf 3211535))) (node (node (lf 12416458905) (lf 128655075131446) (lf 12416458905) (lf 12416458905)) (node (lf 55530505183301) (lf 1008918473160097864) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911075) (lf 7305649324896429572116) (lf 16040911075) (lf 16040911075)) (lf 3260743)) (node (node (lf 8338730055520019054755) (lf 136354475212896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 8855491114249139077204) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 1071957876451164182) (lf 69826438291535) (lf 69826438291535)) (lf 3424627))) (node (node (node (lf 221195) (lf 125353654517804) (lf 221195) (lf 221195)) (node (lf 4362477585) (lf 1144046255204073516) (lf 4362477585) (lf 4362477585)) (node (lf 1827015) (lf 891800691847462920) (lf 1827015) (lf 1827015)) (node (lf 2040055) (lf 828759099868315690) (lf 2040055) (lf 2040055))) (node (node (lf 10403094675) (lf 8264961083723387158552) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 1144039658134208570) (lf 34638576115755) (lf 34638576115755)) (node (lf 17114587295) (lf 6124985642184786214924) (lf 17114587295) (lf 17114587295)) (lf 3162395)) (node (node (lf 6375612447) (lf 589888) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276964839618) (lf 1035947767908483144) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870067985174806694) (lf 7305703368091958116372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293521)) (node (node (lf 127005875298467) (lf 100060390408236) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 81371712356360) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485231) (lf 7305649331493499338784) (lf 140203773485231) (lf 140203773485231)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 954846692946640920) (lf 1204357) (lf 1204357)) (node (lf 95668988559498) (lf 123151745286188) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553901350691461298487312) (lf 882782497342062600) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974965) (lf 8191237162221244547104) (lf 974965) (lf 974965))) (node (node (lf 647199) (lf 123154362794056) (lf 647199) (lf 647199)) (node (lf 1466533) (lf 1026920777310076982) (lf 1466533) (lf 1466533)) (node (lf 16711950549) (lf 999890383049900040) (lf 16711950549) (lf 16711950549)) (node (lf 140204243140798) (lf 7674737344151785357360) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 954846693886673028) (lf 8486511163792654336024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139650795946142) (lf 1144026463994478656) (lf 139650795946142) (lf 139650795946142)) (node (lf 15504023779) (lf 828753600296828940) (lf 15504023779) (lf 15504023779)) (lf 3326251)) (node (node (lf 53330676293657) (lf 17046683720) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 8634031101774372962380) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 6125039690877872898070) (lf 131407411765419) (lf 131407411765419)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 524295) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 981896874993221676) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 909808493555515400) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 891813892295540772) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 1144037459715145824) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 9372062982216054931510) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 107764488110088) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 999910180299456586) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768341) (lf 15704342572) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 1053967664244621376) (lf 14161584323) (lf 14161584323)) (node (lf 15369789605) (lf 7010438369321756573716) (lf 15369789605) (lf 15369789605)) (lf 3350935)) (node (node (lf 3422871587) (lf 136353669906516) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 9371999943915899535436) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 6494019608349008805910) (lf 7315497005) (lf 7315497005)) (lf 3244399))) (node (node (node (lf 73735) (lf 16107044875) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 1117012562409111596) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262509879364) (lf 999881586956746760) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130743) (lf 891813892429758502) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879587985) (lf 119856968712216) (lf 11879587985) (lf 11879587985)) (node (lf 135802505322663) (lf 1026932871938015290) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701855) (lf 1071964470836232200) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326223) (lf 8781560015069509140550) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707987) (lf 524346) (lf 50031738707987) (lf 50031738707987)) (node (lf 55530505150469) (lf 1080976068271767624) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040911047) (lf 6494001592850987663380) (lf 16040911047) (lf 16040911047)) (lf 3457353)) (node (node (lf 15369281669) (lf 136354743648356) (lf 15369281669) (lf 15369281669)) (node (lf 114362968211596) (lf 8634112174264247173210) (lf 114362968211596) (lf 114362968211596)) (node (lf 110621361578709332299202606) (lf 8191246163922941165590) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3408249))) (node (node (node (lf 1269899) (lf 131950724382764) (lf 1269899) (lf 1269899)) (node (lf 11879694480) (lf 981884780365168694) (lf 11879694480) (lf 11879694480)) (node (lf 1630359) (lf 1071944679626637320) (lf 1630359) (lf 1630359)) (node (lf 1007707) (lf 882806693443436586) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 1035911484024504344) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 1117024657037197370) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 7010429357724455305228) (lf 53332689952801) (lf 53332689952801)) (lf 3293467)) (node (node (lf 4228112407) (lf 15033172032) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 1144034160575987784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081637) (lf 882806691967041556) (lf 16712081637) (lf 16712081637)) (lf 3424597)) (node (node (lf 1035927981531652230) (lf 1026920777309929516) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198023) (lf 666609718516678668) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762366017710) (lf 7231871362397781671968) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 100064618266635) (lf 286725) (lf 286725)) (node (lf 3288637449) (lf 112155286781996) (lf 3288637449) (lf 3288637449)) (node (lf 16040845519) (lf 855780694075883568) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 7231916398394055458848) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887797105876965343236) (lf 9328721978) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16107577488) (lf 100060390490166) (lf 16107577488) (lf 16107577488)) (node (lf 16577716423) (lf 882795691481792520) (lf 16577716423) (lf 16577716423)) (node (lf 2089087) (lf 8781541985277836836906) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 1008889885857677336) (lf 1220629) (lf 1220629)) (node (lf 35738356244527) (lf 125351037042752) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321425) (lf 8191020978444014092300) (lf 15101321425) (lf 15101321425)) (lf 3227943)) (node (node (lf 12819112095) (lf 16643981376) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 1053967664244621384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16644964582) (lf 7305793440084505690132) (lf 16644964582) (lf 16644964582)) (lf 3440987))) (node (node (node (lf 1597575) (lf 1053925884748972056) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 139646432968748) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353741) (lf 1071933684510195720) (lf 132506252353741) (lf 132506252353741)) (node (lf 974899) (lf 7305658340891777351716) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 1026932874555457612) (lf 1302673) (lf 1302673)) (node (lf 12416491669) (lf 9371900852629469298742) (lf 12416491669) (lf 12416491669)) (node (lf 1794139) (lf 891806189405683720) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 936853188446388286) (lf 3227907) (lf 3227907))) (node (node (lf 10256524826167014998022) (lf 9372062965723380514840) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028272) (lf 1080980466318344256) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 7010555458514021908492) (lf 15504007363) (lf 15504007363)) (lf 3408183)) (node (node (lf 123705863905425) (lf 126457528238156) (lf 123705863905425) (lf 123705863905425)) (node (lf 99740291233317385788735498) (lf 8855419052257054507084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207784521898) (lf 6125057705276382412822) (lf 129207784521898) (lf 129207784521898)) (lf 3424613))) (node (node (node (lf 2483200005) (lf 13690830859) (lf 2483200005) (lf 2483200005)) (node (lf 7449468971) (lf 1080976068271767596) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 720658405899026440) (lf 14698586323) (lf 14698586323)) (node (lf 958549) (lf 7453376408669798318116) (lf 958549) (lf 958549))) (node (node (lf 3288473613) (lf 1080992562758418538) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 126450682822714) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410617757850) (lf 130854232637448) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178765) (lf 8191237178713918963774) (lf 3178765) (lf 3178765))) (node (node (lf 88520954929301) (lf 12214337590) (lf 88520954929301) (lf 88520954929301)) (node (lf 14161633475) (lf 1080992560946430016) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 6493974571253223391252) (lf 56631493189671) (lf 56631493189671)) (lf 3522881)) (node (node (lf 12013838499) (lf 131956025983066) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 8486511196778003169364) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929839) (lf 7674638250666331865110) (lf 62129856929839) (lf 62129856929839)) (lf 3375473))) (node (node (node (lf 1368199) (lf 3892674567) (lf 1368199) (lf 1368199)) (node (lf 35737416622125) (lf 1117018059967332396) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916693) (lf 891797393312530440) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 7305793449980110340134) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1026940568519524410) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321435) (lf 936859778536783880) (lf 15101321435) (lf 15101321435)) (lf 3162391)) (node (node (lf 119857371897994) (lf 15033172026) (lf 119857371897994) (lf 119857371897994)) (node (lf 117111747289283) (lf 1035944469373550664) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 7674593213570546450452) (lf 131407143526599) (lf 131407143526599)) (lf 3260747)) (node (node (lf 3691372583) (lf 131957099724906) (lf 3691372583) (lf 3691372583)) (node (lf 7449747535) (lf 9372063002007264231514) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090799) (lf 882806692369694746) (lf 132507192090799) (lf 132507192090799)) (lf 3539321)))) (node (node (node (node (lf 548875) (lf 119855827861515) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 128649974464556) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 675616911396012040) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792661942320) (lf 891813892027105312) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 112159850864778) (lf 4832362507) (lf 112159850864778) (lf 112159850864778)) (node (lf 1466531) (lf 1008906378532094006) (lf 1466531) (lf 1466531)) (node (lf 1108007568218308758) (lf 792724797103849480) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 14093884496544902398014) (lf 936849889374634032) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1243039678052057092) (lf 1008889885857742872) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 96111964126363120197550110) (lf 139646433034304) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709957996704) (lf 6272568601973985820684) (lf 123709957996704) (lf 123709957996704)) (lf 3424553)) (node (node (lf 14966579355) (lf 14630469704) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 1117019159478976584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 7674737328758622568468) (lf 61030076604459) (lf 61030076604459)) (lf 3211615))) (node (node (node (lf 1335443) (lf 1143997877296545816) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 125351037042732) (lf 59926672416805) (lf 59926672416805)) (node (lf 1080987069898670284) (lf 738671705165299720) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 811059) (lf 8781415881189735350308) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 1035944471588290644) (lf 1433739) (lf 1433739)) (node (lf 34638307680295) (lf 9371927874227233570870) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905995) (lf 882802288551657480) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326211) (lf 999906881764573252) (lf 3326211) (lf 3326211))) (node (node (lf 100615985504407) (lf 589868) (lf 100615985504407) (lf 100615985504407)) (node (lf 4765294659) (lf 1080983764853276736) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 891813890684928012) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 123156108132496) (lf 139651667968076) (lf 123156108132496) (lf 123156108132496)) (node (lf 129207314784459) (lf 8634103159368411021388) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742797) (lf 7674584207470803320854) (lf 7315742797) (lf 7315742797)) (lf 3424615))) (node (node (node (lf 11074117765) (lf 14630871130) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 1053958868151468076) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 792716001010696200) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 828755801064947750) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 10200907800) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 116553870278714) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 936853181466918920) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 8781541996272953114686) (lf 3293453) (lf 3293453))) (node (node (lf 12416393367) (lf 119858981978166) (lf 12416393367) (lf 12416393367)) (node (lf 46734412128323) (lf 1144050653250650176) (lf 46734412128323) (lf 46734412128323)) (node (lf 13208400242012121219142) (lf 6272631656766815633428) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3162439)) (node (node (lf 15235080355) (lf 126458870415456) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 9371954912317672259668) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324327) (lf 891813891356016662) (lf 69826438324327) (lf 69826438324327)) (lf 3539313))) (node (node (node (lf 4899151881) (lf 112159514787884) (lf 4899151881) (lf 4899151881)) (node (lf 4362477613) (lf 1117021358502264876) (lf 4362477613) (lf 4362477613)) (node (lf 1827027) (lf 101165807435784) (lf 1827027) (lf 1827027)) (node (lf 206716307161204) (lf 7674737338654227218470) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5570224147) (lf 819738699360550936) (lf 5570224147) (lf 5570224147)) (node (lf 16711622839) (lf 1144034160575987770) (lf 16711622839) (lf 16711622839)) (node (lf 15101321375) (lf 5682263784414951669772) (lf 15101321375) (lf 15101321375)) (lf 3293463)) (node (node (lf 2214846491) (lf 16107044922) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 1144030862041055304) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 828755799856988180) (lf 135805726941351) (lf 135805726941351)) (lf 3178833)) (node (node (lf 88859811120685952352403462) (lf 139654620758136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 9150666049822886068324) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735727) (lf 6125057710773940551712) (lf 140203907735727) (lf 140203907735727)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738704125280280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 112155286831148) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750363153) (lf 765688905285599240) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191877809) (lf 7305766425083811184672) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 385041) (lf 139646432968715) (lf 385041) (lf 385041)) (node (lf 1515699) (lf 1116992771199598646) (lf 1515699) (lf 1515699)) (node (lf 2040033) (lf 891803990382395400) (lf 2040033) (lf 2040033)) (node (lf 140203773386943) (lf 7674728336952530599984) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268876933) (lf 8486457120597125791768) (lf 10268876933) (lf 10268876933)) (node (lf 105015575691422) (lf 1053954470104891456) (lf 105015575691422) (lf 105015575691422)) (node (lf 6778806339) (lf 828747003226963980) (lf 6778806339) (lf 6778806339)) (lf 3244331)) (node (node (lf 1318945) (lf 15704342600) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 1117024657037197384) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288167125515646877738) (lf 5903651740395191353366) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3342687))) (node (node (node (lf 1089541) (lf 12214255623) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786243596) (lf 136347495497772) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1080987069898653840) (lf 855765297221763080) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023635) (lf 7674638258362913259556) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 1053965467167572064) (lf 1695879) (lf 1695879)) (node (lf 65425170161703) (lf 9371981917422762115126) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961290) (lf 999895880608120840) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 999907981276201030) (lf 3514795) (lf 3514795))) (node (node (lf 12282224791) (lf 15033172012) (lf 12282224791) (lf 12282224791)) (node (lf 6644359235) (lf 1035951066443415616) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076771388835266596) (lf 7453376395475658784780) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162431)) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478226456714) (lf 9371981929517390020684) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584194605) (lf 7305658333195195957270) (lf 7584194605) (lf 7584194605)) (lf 3441003))) (node (node (node (lf 13221798021) (lf 15301640203) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 1035947767908483116) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 891795194289242120) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 7674638259462424887334) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715085) (lf 10201137176) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841239) (lf 128649974579258) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 909834881834975240) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8191291225207982391364) (lf 3244303) (lf 3244303))) (node (node (lf 828750302635278484) (lf 131953610063926) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 55531042054213) (lf 1026932871938015304) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007367) (lf 7674584206371291693076) (lf 15504007367) (lf 15504007367)) (lf 3293511)) (node (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (node (lf 114362968260804) (lf 9150639019429028773972) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438291503) (lf 7305793441184017317910) (lf 69826438291503) (lf 69826438291503)) (lf 3506547))) (node (node (node (lf 352267) (lf 128651921014828) (lf 352267) (lf 352267)) (node (lf 7583834161) (lf 1144050653250650156) (lf 7583834161) (lf 7583834161)) (node (lf 2023647) (lf 909815090625380360) (lf 2023647) (lf 2023647)) (node (lf 2039993) (lf 7010555475006696325162) (lf 2039993) (lf 2039993))) (node (node (lf 12013707411) (lf 8412535036313332006936) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1144040757645852730) (lf 34638576050203) (lf 34638576050203)) (node (lf 9371954918371161129118) (lf 6272559594774731063308) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195163)) (node (node (lf 2080595991) (lf 13690830912) (lf 2080595991) (lf 2080595991)) (node (lf 954875284410613892) (lf 1053962166686400584) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175128805) (lf 7453277320681902964756) (lf 16175128805) (lf 16175128805)) (lf 3342673)) (node (node (lf 819750800901554310) (lf 918834384642424876) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448519) (lf 81372115009544) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452495) (lf 7674584212968361459744) (lf 140203773452495) (lf 140203773452495)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 981868290710913048) (lf 1335429) (lf 1335429)) (node (lf 1053937981793255562) (lf 125351036977196) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 101553901350691461298454544) (lf 891789696731021320) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958515) (lf 7453376406470775062560) (lf 958515) (lf 958515))) (node (node (lf 647215) (lf 123154631229512) (lf 647215) (lf 647215)) (node (lf 1466517) (lf 1116992771199664182) (lf 1466517) (lf 1466517)) (node (lf 15101239449) (lf 1071947978161569800) (lf 15101239449) (lf 15101239449)) (node (lf 140203706269886) (lf 8191246178216592326704) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1237015) (lf 8855446045267516456984) (lf 1237015) (lf 1237015)) (node (lf 1144019320927797406) (lf 981901273039798336) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772459235) (lf 7305658327697637818380) (lf 15772459235) (lf 15772459235)) (lf 3391789)) (node (node (lf 10625612834976808763408) (lf 116561923440716) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 58829979623499) (lf 8855392030659290234956) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 6493974572352735019030) (lf 129207851638955) (lf 129207851638955)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 524299) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 1008918473160097836) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 936830091722391560) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 936849888569327652) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 1117018061242564708) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 4832362554) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 108863999754248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 999913478834339920) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 16107044908) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 1080989262411497536) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 7231799298206673846292) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 6644097059) (lf 139652204838996) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921925) (lf 9150666036628746534988) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 828755799991205910) (lf 1957999) (lf 1957999)) (lf 3260783))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 1144034160575987756) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509879316) (lf 1071939182068416520) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783975) (lf 909828290939273254) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 123155503644696) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 1053954470104891450) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913153249393756454942) (lf 909835981346619400) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178773) (lf 8191291226307494019142) (lf 3178773) (lf 3178773))) (node (node (lf 10404224882845061103626) (lf 589882) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 97926090784102505085681668) (lf 1117004865827602504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 828753600833699860) (lf 16040911015) (lf 16040911015)) (lf 3490121)) (node (node (lf 125355399856260) (lf 139653278580836) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 8855491117547673960538) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 7305631313796454940698) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3424633))) (node (node (node (lf 1400971) (lf 136348770959404) (lf 1400971) (lf 1400971)) (node (lf 16107577518) (lf 1008906378532044854) (lf 16107577518) (lf 16107577518)) (node (lf 2023575) (lf 747687700647411720) (lf 2023575) (lf 2023575)) (node (lf 1007675) (lf 891813892698193962) (lf 1007675) (lf 1007675))) (node (node (lf 14161207443) (lf 1116976278525132824) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 1144050653250650170) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555735073) (lf 7231790286609372577804) (lf 53332555735073) (lf 53332555735073)) (lf 3178785)) (node (node (lf 6375596055) (lf 15301640256) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839556) (lf 1026943867054456904) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136355549855972) (lf 891813891221798932) (lf 136355549855972) (lf 136355549855972)) (lf 3490133)) (node (node (lf 8486322024707295297670) (lf 1080963973643681836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 666609718919331852) (lf 14966972619) (lf 14966972619)) (node (lf 8855513644349823500462) (lf 7305658338692754096160) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 9060286475) (lf 548869) (lf 548869)) (node (lf 162730942447652) (lf 116553870164012) (lf 162730942447652) (lf 162730942447652)) (node (lf 1712209) (lf 114361558278224) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171728) (lf 7305703374689027883040) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 81000834017446539126980612) (lf 125351036928011) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 918834384642506806) (lf 1466419) (lf 1466419)) (node (lf 14966907031) (lf 891802890870751240) (lf 14966907031) (lf 14966907031)) (node (lf 69826438225983) (lf 855785096081817648) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1243006692703223812) (lf 1116976278525181976) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 69823350956091) (lf 126450682888256) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321377) (lf 8781316788803793485836) (lf 15101321377) (lf 15101321377)) (lf 3260711)) (node (node (lf 14966595743) (lf 17046683712) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106405347334) (lf 1080989262411497544) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16644964580) (lf 7674728321559367811092) (lf 16644964580) (lf 16644964580)) (lf 3490139))) (node (node (node (lf 1204363) (lf 1080947482513244184) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 112155286896684) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 675621309442588680) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007715) (lf 7674593222366639472676) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 1053954472319729740) (lf 1433745) (lf 1433745)) (node (lf 1351829) (lf 8412697182392592056374) (lf 1351829) (lf 1351829)) (node (lf 52233044189211) (lf 1071950177184858120) (lf 52233044189211) (lf 52233044189211)) (node (lf 3252619) (lf 891820490707484740) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856673923078) (lf 12214255660) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 175926223028256) (lf 1117009263874179136) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 7305703363693911605260) (lf 15504007331) (lf 15504007331)) (lf 3424567)) (node (node (lf 88521290481808) (lf 128656551526476) (lf 88521290481808) (lf 88521290481808)) (node (lf 113813212455107) (lf 9150566957436944203852) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071985919098699946) (lf 6272631657866327261206) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3457381))) (node (node (node (lf 4630683653) (lf 13691347020) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 1117004865827602476) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 738672804676943880) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 7674737337554715590692) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 1117021359777448042) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 131948912050234) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321755) (lf 882809985133166600) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 7453376422963449479230) (lf 3195149) (lf 3195149))) (node (node (lf 10268893333) (lf 12214403126) (lf 10268893333) (lf 10268893333)) (node (lf 15235375299) (lf 1117021358502264896) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780423) (lf 828750302298767380) (lf 65428391780423) (lf 65428391780423)) (lf 3547567)) (node (node (lf 15235063971) (lf 136354072559706) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 8634085149367948017748) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 8191147084731138834454) (lf 69826572574823) (lf 69826572574823)) (lf 3408241))) (node (node (node (lf 1630343) (lf 3892674571) (lf 1630343) (lf 1630343)) (node (lf 4362477615) (lf 1144039658134208556) (lf 4362477615) (lf 4362477615)) (node (lf 117112149942421) (lf 738678302235164680) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023607) (lf 7674728331454972461094) (lf 2023607) (lf 2023607))) (node (node (lf 1812111379) (lf 136349643374616) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1053962166686400570) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862875) (lf 1071967769371164680) (lf 140202833862875) (lf 140202833862875)) (lf 3211543)) (node (node (lf 119857170497674) (lf 15301640250) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840311491) (lf 1053958868151468104) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 8191102047635353419796) (lf 131407143526567) (lf 131407143526567)) (lf 3293515)) (node (node (lf 6912598055) (lf 136355146301546) (lf 6912598055) (lf 6912598055)) (node (lf 5302214727) (lf 9150666047623862812768) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735783) (lf 891813891624452122) (lf 140203907735783) (lf 140203907735783)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 123154362793995) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 136347495383084) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 720652908340805640) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792527724592) (lf 936849888300892192) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 112159649513604) (lf 9328721984) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466515) (lf 1026920777310011446) (lf 1466515) (lf 1466515)) (node (lf 1843413) (lf 101166210138120) (lf 1843413) (lf 1843413)) (node (lf 140204310388959) (lf 999900284157935664) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1243039678253408260) (lf 1143997876692123672) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 96114251522628260181950494) (lf 954875276826345536) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859683) (lf 6493929530858903093260) (lf 1859683) (lf 1859683)) (lf 3457321)) (node (node (lf 12819095703) (lf 15033172040) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 1144040757645852744) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261609034) (lf 8191246162823429537812) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3244383))) (node (node (node (lf 1597587) (lf 360455) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 126450682888236) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1008921229322190992) (lf 747678904554258440) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 679987) (lf 828759099465662500) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 1035947770123173978) (lf 1695883) (lf 1695883)) (node (lf 34638307680279) (lf 8412724203990356328502) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909905947) (lf 891809487940616200) (lf 52232909905947) (lf 52232909905947)) (node (lf 3350935) (lf 1071964475802632260) (lf 3350935) (lf 3350935))) (node (node (lf 12282175639) (lf 13690830892) (lf 12282175639) (lf 12282175639)) (node (lf 5033730115) (lf 1117012562409111616) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426180) (lf 909828289194442764) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473723)) (node (node (lf 1008894837821472912) (lf 119860995244116) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129207314768067) (lf 8855464088253328293964) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742765) (lf 6494001593950499291158) (lf 7315742765) (lf 7315742765)) (lf 3457383))) (node (node (node (lf 13221601413) (lf 15033491552) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 1080980466318344236) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 101165136265224) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 8781415882289246978086) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 100065759117336) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 119852807815226) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 999903577189629960) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 7453376426261984362564) (lf 3326221) (lf 3326221))) (node (node (lf 10805780629) (lf 123157516910646) (lf 10805780629) (lf 10805780629)) (node (lf 55530505150531) (lf 954875276826345544) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012121219110) (lf 6493992585651732906004) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211591)) (node (node (lf 12013887651) (lf 128657893703776) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 9150611997831264501844) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076833839) (lf 936849887629803542) (lf 61030076833839) (lf 61030076833839)) (lf 3359091))) (node (node (node (lf 79791760533807327459983364) (lf 116557292929068) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7583703085) (lf 1144042956669141036) (lf 7583703085) (lf 7583703085)) (node (lf 1728711) (lf 855771894291628040) (lf 1728711) (lf 1728711)) (node (lf 206716307161204) (lf 8191246172719034187814) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5570256915) (lf 7822239225953552613400) (lf 5570256915) (lf 5570256915)) (node (lf 16711622809) (lf 1053967664244621370) (lf 16711622809) (lf 16711622809)) (node (lf 17114587355) (lf 5903624713299868942348) (lf 17114587355) (lf 17114587355)) (lf 3326231)) (node (node (lf 2214846487) (lf 16643981370) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 1008926169741606984) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 828759098391920660) (lf 131407143297191) (lf 131407143297191)) (lf 3211601)) (node (node (lf 100617059360931) (lf 100059450884140) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731143) (lf 9372063010803357253738) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 6493992592248802672672) (lf 140203773485287) (lf 140203773485287)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 83571943997464) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 116553870213164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 792710503452475400) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16174948529) (lf 7305793446681575456800) (lf 16174948529) (lf 16174948529))) (node (node (lf 647185) (lf 116553870278663) (lf 647185) (lf 647185)) (node (lf 12416606373) (lf 1144014369366474806) (lf 12416606373) (lf 12416606373)) (node (lf 1843353) (lf 909818389160312840) (lf 1843353) (lf 1843353)) (node (lf 140204243271902) (lf 8191237171017337569328) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14295441557) (lf 8634031073187070640152) (lf 14295441557) (lf 14295441557)) (node (lf 139650796011694) (lf 1080976068271767616) (lf 139650796011694) (lf 139650796011694)) (node (lf 7181492323) (lf 828752500785184780) (lf 7181492323) (lf 7181492323)) (lf 3260715)) (node (node (lf 53330676293663) (lf 16107044936) (lf 53330676293663) (lf 53330676293663)) (node (lf 1477224663142154308) (lf 1144050653250650184) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131407411962059) (lf 828747003898052630) (lf 131407411962059) (lf 131407411962059)) (lf 3375457))) (node (node (node (lf 872488965) (lf 475143) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 139646433034284) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 882786895388639240) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 855785095276511268) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 1117015861950873696) (lf 1433759) (lf 1433759)) (node (lf 65424633159703) (lf 8855491097756464660534) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 1071953475719790600) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 1071965575314260038) (lf 3547567) (lf 3547567))) (node (node (lf 6715326495144419672198) (lf 15301640236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13356277955) (lf 1053965465221333056) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382180388) (lf 6493929535256949604372) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3277119)) (node (node (lf 2885984291) (lf 128657088397396) (lf 2885984291) (lf 2885984291)) (node (lf 8634058123378647646346) (lf 8855491109851092566092) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315693645) (lf 7674593214670058078230) (lf 7315693645) (lf 7315693645)) (lf 3457387))) (node (node (node (lf 882795696851353733) (lf 15435874315) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12819226795) (lf 1053962166686400556) (lf 12819226795) (lf 12819226795)) (node (lf 51132995625029) (lf 909809593067159560) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 855785095410728998) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 112160387203096) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 136347495497786) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034767) (lf 936856480001851400) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 7674755370644922777670) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (node (lf 46734143692805) (lf 1035940071326974024) (lf 46734143692805) (lf 46734143692805)) (node (lf 15504007335) (lf 8191093040436098662420) (lf 15504007335) (lf 15504007335)) (lf 3342663)) (node (node (lf 6778363941) (lf 128658162139236) (lf 6778363941) (lf 6778363941)) (node (lf 114362968260748) (lf 9150666041026793046100) (lf 114362968260748) (lf 114362968260748)) (node (lf 110620845065368920025317422) (lf 7674728322658879438870) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3252619))) (node (node (node (lf 614411) (lf 128652189450284) (lf 614411) (lf 614411)) (node (lf 7583703057) (lf 100060390441014) (lf 7583703057) (lf 7583703057)) (node (lf 1826967) (lf 936836688792256520) (lf 1826967) (lf 1826967)) (node (lf 1040507) (lf 7305703380186586021930) (lf 1040507) (lf 1040507))) (node (node (lf 14161191059) (lf 9371765728147973521432) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1117021358502264890) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297)) (lf 3244315)) (node (node (lf 4228112411) (lf 14227767360) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878448541828) (lf 1080983764853276744) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16711999717) (lf 7674638249566820237332) (lf 16711999717) (lf 16711999717)) (lf 3342675)) (node (node (lf 1035923583015338118) (lf 954863182198259756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 12348989448) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452463) (lf 6494001599448057430048) (lf 140203773452463) (lf 140203773452463)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 1008889888475185176) (lf 1597573) (lf 1597573)) (node (lf 128654538793098) (lf 128649974513708) (lf 128654538793098) (lf 128654538793098)) (node (lf 123709085573325) (lf 909804095508938760) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007735) (lf 8191246169420499304480) (lf 1007735) (lf 1007735))) (node (node (lf 81605370723245044590002182) (lf 126452897726536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12013838485) (lf 1144014369366540342) (lf 12013838485) (lf 12013838485)) (node (lf 16711852185) (lf 792726996127137800) (lf 16711852185) (lf 16711852185)) (node (lf 1148553160883421374) (lf 8781541988576371720240) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 30238247673875) (lf 8486529178191163850776) (lf 30238247673875) (lf 30238247673875)) (node (lf 1144019320927797406) (lf 1008922871206674496) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789635) (lf 7453232280287582666764) (lf 15369789635) (lf 15369789635)) (lf 3457325)) (node (node (lf 10625756950164884619280) (lf 119860458373196) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 99739700883462732043010058) (lf 9150539935839179931724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139978) (lf 828750302432985110) (lf 130857656139978) (lf 130857656139978)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 1105992) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 1026932871938015276) (lf 7449485359) (lf 7449485359)) (node (lf 6107586627) (lf 999880487445102600) (lf 6107586627) (lf 6107586627)) (node (lf 135255098540210) (lf 999900283352629284) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187857) (lf 1144039658134208523) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 116553870213178) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244874) (lf 111063023042568) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227913) (lf 1071971072872398928) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 16643981356) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 1144039658134208576) (lf 13624729795) (lf 13624729795)) (node (lf 125909249589412) (lf 7305586274501646270484) (lf 125909249589412) (lf 125909249589412)) (lf 3408193)) (node (node (lf 3422904355) (lf 123159932829786) (lf 3422904355) (lf 3422904355)) (node (lf 51132727140427) (lf 8855419056655101018196) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129856929895) (lf 828759098526138390) (lf 62129856929895) (lf 62129856929895)) (lf 3285391))) (node (node (node (lf 319495) (lf 16643981323) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 1080987063388209196) (lf 16040583343) (lf 16040583343)) (node (lf 12544308434414017740820) (lf 720660604922314760) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089207) (lf 936849888703545382) (lf 2089207) (lf 2089207))) (node (node (lf 14027202705) (lf 125354526933016) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 1008922871206674490) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658228184424664121374) (lf 936857579513495560) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195157) (lf 8781650087062056714310) (lf 3195157) (lf 3195157))) (node (node (lf 10404368998033136959498) (lf 13690830906) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 97926681079912863791333380) (lf 981901273039798344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 7231871355800711905300) (lf 16577781959) (lf 16577781959)) (lf 3162443)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 9150639022727563657306) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090855) (lf 828752501724708890) (lf 132507192090855) (lf 132507192090855)) (lf 3449251))) (node (node (node (lf 1663115) (lf 139646432804875) (lf 1663115) (lf 1663115)) (node (lf 131953275027600) (lf 1026920777309962294) (lf 131953275027600) (lf 131953275027600)) (node (lf 14967005383) (lf 765702099425329160) (lf 14967005383) (lf 14967005383)) (node (lf 1007725) (lf 936849888971980842) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 1143997876692008984) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 112155286896704) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457348688) (lf 7305577262904345001996) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211553)) (node (node (lf 6375858207) (lf 15435874368) (lf 6375858207) (lf 6375858207)) (node (lf 56629748359235) (lf 1053965465221333064) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355549855972) (lf 909828289731313684) (lf 136355549855972) (lf 136355549855972)) (lf 3539285)) (node (node (lf 3288653861) (lf 1144014369366392876) (lf 3288653861) (lf 3288653861)) (node (lf 16040714443) (lf 101166210785318) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762097385646) (lf 7674593220167616217120) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p30013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86e03e821a843b01f410e421f80fa087a77fc07d1dfd088603e8220871b019c1c6413780c604da045c0790115023603c808c82c701ec0b1416780f6059a815c0630306052409b50298cea0bc2813c52900651b460c181a6811301e4044409f813e0f8c27d86d10fce1bf43b681a104e2106a812c04d204701e406a8088a043142c219501f8a1606aa80ec50703553f1e22584c48df33f1c37c47398f261ce23b4c73b0ed11bce3f386f2a03701c4062822b0082020a80cc0e50276048a80bc07b031a404a780c1c103b91c4e3898218896701f478044ab896612ac781409f81a60f8c04f46d78dae027a80ac0df07ea02f2809c0df07ee02f27d0cfa1010d256e4a1830912b51b8e3df86e2a0230e4c807c60508314036190819ca01701d47c750098e9a1aea803c05b00ee3e747fa4fe986623fa2802c74f0ec31fa43b0500380fa093405e43b580fe0ed23a8c0db03511b5604f86d10daa1f9c3eb86bb0ea201bc0038382a0030b6418f43b980fe0ee27ffc065049e02f27fec395082d3fee0bb807301d60acc7c74ff19fe20ee27fcc037010d3fd61ef805b06623fd27fbc05b1feb0e4c1c24ff38eda10627f8c02501791b6e36d809e9fdf0a941714fed88d2051c2514feb80b604fc0924fe98b1a0e9278ac4fb1e293f9e35f87709fcb1b4404f47d18fde1f443184fe385d60b8a7f0c4fb08393f7e30182829fbb0c1c53d47378f7e1cda7edc61704fd3f6637486f69f07005404f8f830d451c663c98718844701f4111474b8fae1d2a7ebc6131e311d5e39d87569fab184c1414fa19f42027a369c6d3013d3c5604f841d1e2a1b427c4c1c11f113f4e35f86c8842b0bd410a4f7180ca3dc27e8c07504293f3e7dd82071f9b1c3c3f04fbb8c823eea7a5c26d06511c367a5870c9f970c1c1924fc98ffa1cb63f7872c9f8f1efc38b4fc58eea1cec36746cd8e321e4c3664fc381ae09ea7d3c07901ae3e9a7e0c7dd0e811abe35787749f7f093c0fa466d8cda3ef634187db0fde1fb2387c7cb0e1d19be3208439099219ba35ac6b50ef93dc61278f709f77192433647838fde1e0a7b1c27506491cae39587fb1ec51f763ef87dc8db31b6404f47798fde1de27dcc3250d731ae43954fb7884a18627dac28906160bea7aec0d51f151fe63fd87f91eb91b7e36f87e90d793ece1fc80bc9ee702940558f729f63018c0c782c9026d1c4e04f8f830e251c463f387109f5f06e42a481ec8e0b1f5c38246bf8fae1afa7c7c05d013e3e3c0944fad8ff61caa7d5c0dd0a1606ba363c7e90d8d3c0e31886831e061f3a7d4c6831e061fe27d3c04d01113e963f487129f4705b404f80851f431b443f386c49f3f17045344f9d8eae1abe04f86af0db53e6e36a809e9f330cb404f83850daa3e5e3eb87509f2b0cc41c44f9380fe0fcc05e4f919f1e027a7c6cf8d013d1ba63eb86e89f1f1ba43eb86d49f1b1b5c79881229f1701e47b946e58fce1b92383c05d0e0d3e2612d8065058e07d27c3c7bf0df13e160ba81228deb1fa437a42238386088a3a6c7e70e993e0e3f486d29f031bf40cf416580f605927bfc0a504f51c1e07586a7813e1b5435386e902491bae37587bf0e0d3df637287e70d753dee0ce81071ef31bfc7bac7e90dbd3c9603e8f748e1301fc79246ab8d561c227bbc7fd0f671fbc3d94f7584ae087a0b4c07b01f205a27b9c04b01113dc60e081f49edf019412d81c103ed1f2630486b38d661f227b6c6490d163dae778866a9ed3101c1ea4ef380f605a218cc6491de50c5e18c80b7062d3d9e05c831a8e53179c34c46b78d6e1ca27b2c1cb039a18fa337c45d0efa19bc35ac6b50fc53d8e39e83269ec304bc1724f5f8c9619aa7aec6491e993d1e7a3872a8d631f74358874106493d6e13083249eb3071c01946b98d721cf27abc27514c53d5602681dc8d1b19443464f53864e0af47a8c73d0e471fec3914f4f8ef21fbc3cc4f4d8cee1a327a5c6b10e811dee3ef877a9e93195434c47879972328417a8c608de31ad437847318f0e1e7c39847818ff61e027a3c7fb0fb13d1606d827a8fa718c43c287df0fa53d0e12b821a9e83095410e479b875a0f5221ac7dd0fbe1e6a216c42d015210d279fc01b005e0dd279ec1c304353cee243847f02053c4e19f8f129e7301fc1fd833f07711cd63f387349e6f02a405c81a89e6b019c331838c9e671d4c798c7bf0dd53cbe1c68f2d8aaa157c31f4f2b815e02d40194f298c8614dc793c6830f4a1f7c3f841c7838a071c31f4f2587fa0ee2791c67502a6128a790c40501793c7e0a784a28f171f9c3c54145828a03c408d41b1814602c40d641ab836202940d54f1d8a120fdc2194f1b816e06b278cc0db05053c5e20b874d1e2b1f9c3b64f1380fe0fec1d84f1187ea3c3e033833707193c361fa84329e171a0c19287ed0fde1cfa784c1db03b200ca783c4cb0cf60e742d68f05896a1a0c3c08f038ff61faa780c259043d3bfe0e4821a9dfb19ec2d6839d0b253bee320866d0a623be63ed87a38fde1e8a38fc2310d061c7c3e587f29def19ec265839d09713bd632086490cee15cc2de8ef38cda1a2c778c7d91ddf1fec3fc46718c8219c2776c6410c9a19ba775c447089200ca774c5b504e2183a773c67d05120c0c17c43cb8b66133c1e54ee584e216d41184ee383d2081a335c6410cd52ea620684131751) (ReplayFast.packedGroup 6 0x3e4409351258316095c18a5123891e0dd2142c0d7011509f614280a704f93bc61858eed1de23d32890c5110a61447e22584c0a23b0d2422d511b84b23cf288cc33f07190df63d287b486e70dcc00f837ca22f1e24359860ea22b03640455113809e0f44888c33906e9443e3be87eaa1b716ac86d510d8ef21e8c297862b08b5442e222846a85fb0c1c17e50ff8c9214741d684bf21fe167a884c445220f0dac2355105825e440e333848ca203199c17150ff8b7a135434450fd8f121ec42ca50fb85160aa287cc36b0a7d43de0798162a1eb199c09782e2a1e714742cf50f1875a12fa3ccc79909fd43be3bd845ca1db095c18d50eb8a42147c01950e9888a12fa2c9c07700ea16a42c950e78316058a25cc4c9097143967e08326a1c7065428650e186920f5286fc18b215d4376341861f0cd5436e03b807521ad43663ee87b48f0b1e143ee866aa1af144c2ca44b9887212e286ac65f0d3d434e03b83eb0f3d434603c80d50179433e027808a861f0bd418750cd876a0ee419c83da8fcf01743f38f330251432e37286c4a193148c2cf50c7818a0f140218f6ca18b00f41c883852187402403750c184a2425a85fc0211de542f60c480f902c542ee07f8162a17305ec1598122a16f14f41bb50b58896139425f50b38302058a858c0c700860f1c04350af82c6059408084bea15b036c82c50ab81be0a0a813c03701093b8629590269daf3b841f183ed1dad3b8677083e11db115ae2b2856b0c7d42a60c290a4a14f04e4852c0db034d428e05b81a68c2b185414150a181b6069c05b827a86830d0c1a0863ea13f01d412187130db6004c3ab83828e2701d412182f50e2542767fd8374a1370fd41c645eb8bd61a5a84cc43909693dfe05b8f7ea12f037c7ed509587c61e7a849c0d71f154246031818f0179423e32f84eb0d35423601b8395078e01bc7e9cfd3010941660c19058a117064409b4f519ea20c922f8c5f10d2d422600b80889f031b947c0504b831e094482550878bc2168a842c2531fa9420e1dd8084a10309447a2507f817610ba83ec617086541ee0c98314a0f30bd40bb815ca0ef09440c990129e43064c79050758a461692839c32d070541c62f180bca0df094413d506d833e021436386fea0d73fec1bc504f880a413a16ec2dd20d30b5431f4f2184be3c82833c51d0b4941967ba8108a09f1a548275053a0a6041a831c6030b0141861e38084a0bf0a5c31f505d824a3cc4354505b87ea10ba82cc149034d415e0268faea0ab071c0ee50538dca1b72828c79f1f013fce3cf8ff2a09f097c2ff4fd9824a3f640af504d8f261762825c2c90629410e82183149e07120c3fd42f785ee3c0a37cc15d0df20862824c4031e1d411e34a831aa08b0c5c18a865f2087097c34b5041865a0e1281fc65f0d2d40f60788136a07700fc04150398eda105a81bc69504be0c7281ac53d06f140ce3c084b4a063020c817c6c90dc2041a80cc33706ed405606c83d30115404629e9007866e0de27fec745064d3fee19e833b0c7d3fe60bc879e9fef06140d34feb8cbe3fa627586969fcb1fac3ce84fe9fc30374217476b8ed61faa7dac13f1f093ebe06c80889f4719d42c24fa18cce0b8216fc2df0c6e0b9a186c7170e6e0c3204fc0d3013d3e560bc87069edb01c47d04f2f81863e8a3fdc0671e5d1fde06990108feb0f9c803421580ea08523f9c0cd1ff91fc61f18fe08fdf01dc7f447ed848e3fea3f4c0611f5d1f9e1f48f94863319dc18c47df82de40623ebc06720291f560b78fea8f970f847fb47c380e23fe23e0c67d1f691ee633b8f6c8d1b19dc346406f80b601ba2c9c6790b25165633c85948b2319e42c8458f8cf2163a25bc67b096d12d633d84b48a67190c29945358c8614d20aec07302b9021e0388086842f01d410b415f80e6057a0b0c07302c10e160308384810701c404143a180ee0e821c1c06107050e260308388870f01841c341ed80be07b2094c05d0251049602e8124824f0174093412380ba048a1cfc077073d0e8e03b83a2810b01c404243cb881e0f2a22fc64508bd1186322846088bb191422e421980ea08621d2c07707491a2633b868885f319f417c44b98cf612e217fc67d05fd0bf633e82fc85f719f417d445b8c8a116a345c6770d1514de32185368a5f190c29745318c8614c23d6c7df0f591c9e3ef87268f4b1f7c3d247b78fde1f5238ec7ef0e391a963eb86a48dc31f5c370479f8fce3f92350c7e70d411d7e3f387b88e8f1f9c3af47458e8e1d12399c7470e651c863a387208f3b1e7c3ce477d8f3e1df23b5c79f0ed51d763cf875c8f631f2c3db47af8f961eba3adc7cb0eb51e9e3e587a68d5b1fec356473b8ff61ec2220c73b08811efe39d87c28f2b1cec3ca47758e761dd23c9c7930f811e463df87908e071efc38146a38fd21a8a3a4c7e90e911a0e3fb86828fd71fd434147d58fda1a0a3e7c7eb0d051e263f986828eef1fc434146318faa18c2356c7cf0c61134e3c484d288831ddc22040158d5a0052354c6a900291a9635280148d471a8c00a46a18d420052816c2f502ee090c1864f8581d601747c24fbf80ca3efa7a0c07d1e813d0e03e8f429e7b01f479e4f1d81ba3c721d8c07f0761023e03c808e83eb01940fa43b380fe0eca1dbc07f076d07f603281fc83f301940fc41f780ca07da0fdc06503f5)) (q (ReplayFast.packedGroup 6 0x371e0328c991c4e081472a4db99b7202cc10190971b8d0b9e03182e7027212443398675113e34e640a8d391866018c6a3c13b189d34e6031881518d9227e01080170235205640a813f028234e240acd47027a367a3ccc1ed0dd604a23cbc06318b631e409d8c3e8ce702c405181ae85cf1e643398675113e01940318025002e1264248881f105a205c40d864f099a13fc3cb8eef1e9a1a2418085c705ce209c40a857b10420de40f483551cb11e6624c88230af215dc2488798a3eb0c2434691f3864a226e3a288009117226c40b819b1115227e33a889ea3e30c047a446158166028c30a489f8922227a8f7c06700c6373465e813f1c1947b664191eb83fe32a28f0c065191e478472851e784060804717489f8caa02cc0588025002e47a48f385790af60de444f91a9062a3d2244fc06700ca3acc72f8cc11d560e4444081e9113d479e05a80a30866330403291e71cbd47a6032806305160b923ccc817104e207c41087991035479e05980a304060a0c74651e580ce32f41008e3aa3c7019c65e82031d1547861028e22a37b005c01181dc8f3313348de8798a35302d405191a8a3bf1b043a983930706001c0374f5382ea05dc7a951dd8e961d8a795cf2b0719476e201838ca3b3148c2d351d78ac645e2800c25b2001473e34a8600a2ff0f44871c339076141a6073815e9fd3198434c4767847e03147cd46fb9eca07d2366c3a10bae1e4c3b3400585ea089c002815d0006003c36640058df63e1c38c86cb042a00140414b4589620582366c2390d992d060ba80eb02512ade02e817d0db12ace22683470c7d29a625e8f1293bf09040f6487b82f604a243cc17501d604ec7ec47b183361cbe872867085ab25b432589df1fd60b542f789e485ab1cbc84783010c9a189430f864122fe27f484786250c82187c180872f22fe3fac32582d50bea29a216ad08f0c4a190430f83010e5e45fc43d8647211e13ac7f5825f05aa162418985fd0f621894320861f06021cbc8bf85bd10f229648e78a4490f32acc213887901792ace28683d710f243423d8c3b91e721494226906909190b56397908f1fd6097c18084eb0c4a187c320911f02ae062c17d872d0e7e1ec48bf831505aa14340ca832714411ec67f5864b0f622d042f78b448f63423c275911f03160c0432390e31fd11cbe847830109d6192c32686250c421a0424791d3094a447c0ab82fb0e5e1cb43d8873f156e2acc871c2d521c60c9a16ac6470986112c275911f1fd642d41ff908f0316097c16a848d237e019c19f85ef017a109c1d942d59fd60ffc847825f0c8e0b5484884270c7e47561ff8597068e0eca8e9c9c5099226e28e8c44b2337189431084c1097e055c1cd82fb2336163a398c5230c4a188c86485a10736083425a873105f1473e30f8621073a16b48e6c7890f62163a55bcfeb0b7a2d042f78b45158e16441078a2095673fac2de8ab3155217bc85a8ab70736163a8e5c06503ee00a405e51c98bce471e32e8696a38b110c8e1c6670c7d4706289852ea37f112c25f9119091946f62d884cd06aa44328ddc62b08b214d288dc51d20ce446c2cf476b875a0f621e5c4cf0ed60f2a8dcc5bf0a2e163a8dbc5b903ae09b411a51b586120c9a047c04f011d41d603f807d20e946ce7578cc507223ada8d8cc8f1cb20e4472d51af9c9a39742c68e628e53197439451ad86021a62690c22b1a4146ae0eb8536a35318442194d159a2a08a46ef46318c6222963be845a90ef16ec452487380fe01f42db85ad10e6419c43b4e318bb61e4c36c43198c820c2c18c4d25845208946924d199a32089c71851a780fe01e421283d6a34b190433651a38a2614c2261c07f00f6139c26148a580fe01f42d785b91149468621c845ca33f01fc03d8445098946762a9863ea3371ec439747c98f921e227d4c7890f4e14ba453cfa90d15182e3c486b30c15229645390671149466603f807d210d23168cc88c50b6a21da8ccc5a90b5e21ea8cbc64d232b0af433586b78d6e1f928c9c43307ad3f1e03f807b1f8d46463598788a1df43bc3bb518fa21e116a8c6c5e10c31462e320866b0fb646263d187b70c4e14c28c3c14d026d46167ce8382a30709540e481f6a303093c8bc517f8b5e083c3e78fad05f145f60e781d10c7d45ee03a82390db145e60e081f6a2ef0fac19891758a920e228b9c549070d45c688f83b8a2df01dc1f4879ea2db03140678c0ea2d7162410e51698c9e1a2a8b3c0db22cb061405e51638c2e09f28b0c0db22bf061c05e515d849a3cf28adce0d1d163a8c8acc1852261455e2d89120a2ab132478547f98ff21f628a9cef90cd5454602a906aa29f0f041de8cfca27744ec1784fbd8c823ef4776514d84e23c2a8a5c60922931acc3f0513b8cb244ea861d0c307051b7e08386df00dd451e20186968583037406a8d0285730ae431282c0a28b08ec11f8d688acb11cc1a186970aca0e328a1c037078202128a0c393070d44fe258839e8d9b089c366471b8f7e1c6a89ec227218d1b3604186cd1fa144ee0c283151fd2029c0d7513984b60c5289bc79d0fd544d606683df0d4d17662c685d8a26703940758ceca263094418a512f830a0c52353c05d0d4d44b602a80329fd30c5418b825f1fd144ae29291298cca18fa0dbc239036e089410b511987f644626a0cd4108e634fa893c16f1f23) (ReplayFast.packedGroup 6 0x1dc1f380c30c2e46a46188c41228a3e748bb4f9189ee0a8c6328f91054e320a82fc5130b5614c2823c671105140de05980a304f53e4605a80a318ca3e442198617206d40d60329034a06f01941519035a3d6323a3aec67107321d743f14f918a66360e1518cc09aff161c2c28d798a3614fa6bac4bd1de535c60398f2e9ad314442974c6598ca0a8c29980b50146019c6b48d8d0866019c6c686171ae601941018d609ad314cc1c886cd1aab361c6b48d71237a35526b8c065040235926b4c0651aca14f46b44d6d991635a61008d548d9b02d4051842f086646a436680651abe358e30b8875840635c2366c3bb0c2e180c1e683d30d9a21d26acc1530ce521d60328d5b19e601946b48d630166008c10d85a31ab2089c2c688748d9b1b341018d788d9b1b341018d748d9b152412483ef0166008c19886cd0b12163410e82031ad5319629980b50166028c0338065004631946c08d7d1aba10cc21783910c060eec6bd83cd235235fc6c183e7066209242a486cd0b12163410e8d6c98cb31940a7867298cb04840318c65027247bc1c884a308d2367e6e5813f1c15319663288129a833acc66ac3911d5531962998065092631941c88cd51cbe3aac66dcc8b040238f266ac391016a028c03284330c2e31f46458e591937080c7444c8b804a005c81a4c7da3ce4782632c0b50146019c7598c638866230603380651cb6185c8f1485d816243da299c53300ce13f465e885d23d122be73e82271d1521760338cbd00ca396c1008e3b106314f48de48258a7a0772408c071006e021436486c50dd21e7c0f281228aa3028c844453390620e5427e812100ce018c29981390aa219cc4088dd5103304fc70b45518a6604e441884fd0162028c03188190352154240cc141027e35022a8c06700c6368409e8d488a6720c41ca84fd00ce019401280170046217429984930aa20de4732820103ba39022a8c551072a019c0328ed11cca11d423682011c8214ec82f455180ce019403181530aa236d46fe8d61007203943ea86e71eea018c03380651b6a039408345518a7a02cc05180670402080c13d8e328a670e5427e840b0826048441488190ce21f6c3f087d90f461ebc77785331042128c22191068a67209c2998823104a16f42f3882d0c921a22299c64b0a2215441008532904b019c03286630ae6143c291852f0b562092456c3ad0b3d21760a8881290b30acc1239126906313f40338ce110b2102420a8831027205440a98c3918e6019c0318c5502de03940328c95016602c43538249048e338c8238cc890b3019c03b807319ba3194429c4bd101920c603384fd0162028c41881a918e520c627e806700c631540b781210946019464a8409082a20c41518c3901ca04ec40b82490476338c3098cae9063104c42c44fd882613f442c481182a21c1e23484a28a97054c0d744fd871e0e4c204840b082a104c09080b50162008427e8cbb19b2152c40884f50e0e1a140318c5300ca324c02c807302ea1fb4663869519b609242a48e3090231114405c2a308d5152e1c780630726314c2518f230272054463891f902de039409286e70ec2152c252887918c612f466a87d386620e7a2a5c06318a605bc0328c93016a02c401084f50a961c1e7798c628a9701cc3f68707198e092434a8cda89fb0e4c204840b082a048403280631062128c09c885d09fa323c6618c4f10120b9c277880d18c215160ba870689fb20c40908415081610241c9885d0cbe128c09c8025002e0de429e85750a7201940318f2302a2214c23684ef0c7e0a1c406854b09fa30bc6138c290a8a05bc3f68707186a092434a8c408a9701940318c69188a317c2a281750fda1c1c63782490d2a31ea27ec287004a005c1bc853d0aea0e4c204841500ca018c27e87d31892311c2a28045036a202c62180e70a96092411d8c5d0c263132406c0b1217d202e0588063004205b47798c428a97016436986db0d461d5c1bf854a8fa70194072816f024a1bbc3ab854b0fa631f4022816f01ca414c09247d381ca0a1c2a281e70d4d152e45688c1071219c419887d90f024264457454580ee01cc408880b101a12e42a2854b0c8a19ec21c87d290a71a5c309885290bb0484251813900ce01940318c8b1986326c62d8f2318f2367c667885d0cce0ba431e848c9b3f02cc058831a99170484012801706f214e405980b108da11d431f831b094604e414a806500c601646478c4f101232e4173817b05663e42445c0b301620c7242ec0590566091c402912690630e3c205883090a7019464d8c8b03fe32d2418c12110ba210c338836b0fb6214c3d191ab106122061598f8c901301c403b880918320f4465f48178d4e124c40142e7849208ec66286131951048617386750242124405980a300ce01940128017102e32f472d91e906f215ec14191e2902f02cc0518065004a005c1c9838f191e32ec1bc857b0a7a0a0c8f64807a3d232f2090c1210932205a090d0c50162028c09c81af0cea0b9c033806500c60164403888b110238346fc8c6d1b3e38441f082b3019a048470490371c2609247ce9172a3f700f4037835f0e921af28d5c5b9235547e603391f907260e546c251f980ce30e41c78c369a73018c69c51f786aa32ea8f4c393072a3a9a862c65b05da47a272ac32d2189389e0338065192a389671282051ca5))) (q (q (ReplayFast.packedGroup 6 0x2fd6038807718160f4461d48118c06019461781ff1b0630c22a5c09f07260ac433a831f07760fb4012801706f2152c66d81bd00c6309c0be80b500b2204461580d108361db43c5916f0f3e137461d8071094a45fc6054811891e35622a5c2b1013e0e4c18f80b1014613dc27d854b1855027e158831f0162028c033881117ea363404f84f709f6152c6a4409f80ce30e45fc867500c634fc0be83e3019a01946b08059004a005c04f8bf70db61dd46aa83770776106c66dc6030b0d027e0338c3900ca35840128017185235246ab8067187201946b084d50776027c67f83d1097e11146a9409f80ce018c69f8c39027e2fe40be83e3019a016403880370db63db43ba809f083635cc3018d82985302c40518153034d2fe603280671ac208ec1248d731b22184c6c14bf7816a019c038807719fe45fc6c54bf597e60ac244fc20f1dcd1ad635a867090bb019c03186390c661232408c2b1063e21745f980670a16018c0128017187234fc6a4813f10220dd424e88129023019c61c80631a7e05f40328d6109aa02c402c83bb079a0f4c6c58cff07d220448578d42902304fc064881090bb0ac45f98c2885630ac442e8bf51866227c05a80a30866322c30b903519052fd65fa82b110ba322c44f80b5014610cc30b8c7c913f125c44f4bf590ba01946ae8c8b0402354242ec2b108d201946ae8c33016a028c101848f20fa35ba158c067056211a46198d7d07263602158c0650562336c66042b1863e2fd426a83931866376463680d109f614346ec8c6d00c6313c0be8025002e0dd41dd880917f22fdc0328c8f07da016444f885d027212646308859116e03ac15881250f721bbc3ca84e097eb019c5fa8eb29bb3053c6ec4bf580ce2fd465e4ead8c7a18dc246481181d6204274bc2a31ac1386e05980b10629359e13082031c4d31961068ee68ff31fe47dd4c3f862a332240cc0b30046086c40c8c11044a305240cc227045631fa18fcc3f063e206463285050546330a632c819063e359c6328ce919860e3c0a88dd919b1360e05980a30505319618f8c3f1032359c63280b3014601942838d83071e386c0a8849d191e31b474b823b04f632a274bc38f1976009400b8375077620240328c8f1916320c0688063189e05bc1f080b3014601643cf876d0836180c0ff82831951386e1518dd91975360e18f88191b05386667283c51841384626491a09b1f123c44f4d898b3608726b3c81900ce359c65e4819987e0c7c033806510320d241ca83911b1235047368201054a391a6c4c0670a0a0a8c75a4819987e0c7c0338065103214146c78151093a36245fa8cdb99b6397a5fac06700ca0e4c5fa4d8f987e0c7c40c850500ce359c6ec8d89a3d23aaa699ce170726386240cc8191a660e4c6c48d8f1bb311a444f4d8f82a2053c7084d899daa142c70d4d3380ce3b4475a8bf388d234ca40cc0670042005c40c8ed11b123ad240cc8190726363c2478bf29bab3b148608e9697e72fcc7568d3382a2227a5f9c0c900ca018c02c8025002e0dd41dd83cd07a6227c0a8885d1bd639846e88ebb1a6603ac0ba8bf29b1f008400b8ed51d7a36262348151023520660108017027220646b6c4690235206603380631ada0e4c7688dd50a0e20626b6cd6d1daa375c283813f1c3135b6282850b1bb204fc70d4d6785460c7a64dc617193530fe632884e97eb396c64591e4863f359c18f8067187231945fa831f00ce30fc6c6849300ce30e48fc80651aa635826b3c31f00ce30e461f8d8d072a47e40328d611ace12746a9cc8b1aa5359e0338c3900c634fc6c785071a9204fc6be86751052123c40d84eb09ca20b440e8fbb09921f6c3bc84609aaf0ddc6aac53d1aa708046a94c3f80ce0c7c6c78505063e30a60338c3900ca358405a80a30866185c45ac2031ae50c7e18f8391116a1b341c883931aa92fd6036881e916b0c7c1c8839311692fce1f38810916b019424788b51ace362464582011aad22d624780650a0a35946b68d86863f0c7c24a8120863f319461f8c29092e22dc407813917ea01946178063184e2fcc61980b3016201640de88b5187a0f842498f23185605bc0688859224e0ac461a82ab18821a5418f48b5827242fc45a4c2980ca30bc0318c2708da11d47ea84eb09ca141c2828c2b187a05bc06883e1037a2034614807301d61fb47c78c350556222a7eacbf500ca30bc0318c2717e630cc02c880f116e422461e91f907c2451486282b118823f542a091e118620194617858303fe14f461651e18c2616127eac80f1faa22ca862c0b101460344862514580c6309c05880a302de43160d78c2a9fab06f45fa8065185e018c6138bf300b20ac48628c41050e46720dec065185e02cc0518249047631047ea8c30837706f40dd86aca18b3e6c7cb838900220cd41998f8f056e3e42158c54904923e6c7cb838900220cd41998f8f056e0ac47c8c66b0d5a1f6245ac15318550a5614a863e91630d2428785390a4622c445a85ab0a5d319627b853318ca04847c88c3d186642240a98c2b027230f427b90bf80c6309c0b780b5014610cc0328c2f00ce30e402c8617235230c46209145019e0fbc2a490990712003400886a6a1331d4c7cb8f311f3600240925089816a028c217843300ca30bc0318c2700ce30e402c84a3088635642358c2b079a0f4c0b78c3b1816) (ReplayFast.packedGroup 6 0x492613c09f00c6201462780e5087a354c60c803f184e0eec1e68cbf07ce0cc46b086e71abe05d461f8c609ac3019464780b300b2008c3b08d3f074245ac6504d5f900a027c0318c4f1ab703940924d57807e01c4072816f19b6030c36486c50dd21a943cf81eb024535063648c7d8dd20492613c0b50146009400b9123085d201621e839300ce019400b8023100a350472f8201104a38f2402c43d072202cc0518065100a39641018fdb1d112016437883118f91bfe0be8124887b02c40518067087a1bfc613880523d23acc28581ac98c7142c0d84805813e018c0338c271b9a039421e813d00ca396c01c88050dba08040858e3a900b309c21e809f00c6019c6e6813d01ca1bfc6318eb3019a355c2838eb502fa0f8c4028301032a1b9409182ab22b6019c03282031cb5355e0d886fe900b018c0338dcd00ca396c02c82df1d46091c15988051f19318e05a80a30a16318a6aac0a3002e022a085cc8b08aa042a6a9c0172029354611580829a9705f4091432984e20ca26a4c2031cc9204e2858d588dff019c37f8813206e381a409c6ff087a019c03282031bf914ce27b85328dff1bfc21e809f0282204a6a1c3070ff1204e24b88128dff1bfc613c43d054240dc61346ff8dfe10f404f8141020a019c0318eb302aa14cc40f484f8a66213a37fc0b100ce018c01086ff02de05b40b18d9891831ba407287df03c21a9237fc551016a028c37f842f077610f404f81410072019c0328063118236d468e8c2f81ca40bc66d48c1816a028c37f8433087a2304101820100ce0a8481b8e32984f359c0338d428dff028c00b8c27011210f404f80c900721bfc3638067016a028c6178085077610c446090370542359c6a1ce271a4f08047194c2f80ce02cc0328d1d0406425c6934c2789ee10f404f81410192067a21ec067013e02cc0518017197a30a46398c2f184e337c21e80c3019e30746579115084a0a0221ec4f700ce018c62a813b0879309e27b806700c6315409d8c26985f019c0318c55013e32f46148c7302de039409d81250dd21c043738c2f19be03440cf853389f614ca617c06718e602d4051842f185e00fc0238c1d07a6334a617c3bb0d8e019c66d8c2e9a7f01d40dc86a29a7b00fc66dc0c30109326e01f8108987f02c40108162985702c405181a6984f034421ec06700c631540b780e500ca325405980b100b2067c38086e90fbe42e41558c3e863f1c040cf42998c7211aa04fc09f053210f4613831f0cea35641518c2b217e04e4620c4a31877110c235431f816a10f40518c2708660a6404f831f00ce01940318059197a323c6278cbb07da05f419691a90c2e46cc654854907121d5c61b8c3a984f0a6404f8067184e32f465d838f1981309e04f8299184d30f60338c7118ee0e3c6394875871e3262438cc21071e306a40cccad071e32ca21ec299013e0c7c21e887510e2309c285881918d621be30b8d829033309c2858c2b09aa0a942a8881910dd309e1518c26986f01c411d80c50db521d621e8299013e019c65e8cbb18da0e3c2858cc0887b10f427b8299013e0c7c033817310ea32f465d83ed071e0cb46608bf9186e30ee2a88c18986f1b3c05a80a300b201c406180430db60b9c841843097f3019c65e83ed016a02cc3ab8795071213842a085490d0a2fe46624c2f8aa2307243ac09f053221d418f4c2d80c6314c1c78c58984f47e461e4bf98c2217fa43ac2a109aa065428680170cea21d488a88b5884a35fa43ac1950a1a02cc43a9097054630c243ac81910de21c61518c3690df2174247853f10de0d54438443d8532019464782a3185d0a660338065053210f474b8e5a887b0a64033843d10ea35f415391e490eb02cc03382a3212e22d221ec43d072a0a640338eb305463632408c66309191b361158086887b019c04f82991d4e0a8c6c242b18fc219c214cc06d07260e4418f809f016a028c033806510220a646a08e590562326c21942b187da125c21e4299813e0e44032829902a2357c81b88748533027c1c8839305620a6436684251b1e361a366c2a30d9a361a14cc31f013e0e441c9881107da02d4051843d0866361c1c8831f09aa0a647d1443d82fa13dc24a848f1052206c33887db0ef2117c21e843917e70494464c4dd0f2a1bba14cc06700c6198c24684650cea0a6435a88289023018c6e582a31a790a660a8881b05322174331845f086e18fa158c09f07220e4c15882a307260e4404f80b50146019c0328d411cb2326c21842b1816a028c0328d871abe358c218409f804a005c04f837509260c7c26a806700c6009400b809f06ea118c246866720520ac204fc2b117e6027a2a5c06302e605f462241bd80ca32640688c68813f0ac40de809f069219d42a58c3d073210943ad87e10ce22324408848f191630b22a5c2b1037a152c04f4bf799e62fd61018cf68a9719d481b854b084a161c29e8bf500ca080c1028d4a97eb01946ad82011a9d152e5fa8d76813f06f418f809f069201942a586cd1aca40dc1018d7697eb01941018d648a970fb40318c3d184e2fd41e683d302fa30ec60580b5014610cc0328c2f00b246a430b8c41186245dc7cb8766837b0c7c04f83ed05620e4c2a5836b037a13dc27d8f23185506f65fa853d185a06f40318c2702fa0eec05980a300b2204435780d304f630c2357c6af0835)) (q (ReplayFast.packedGroup 6 0x4843498097013604241f081530272039402c8493093206d40b780d10a66049440788b70dd221643538701047606840f5c6b10ce106d6012801706ea0eec1f080e5016a02cc02c8c7500ee0cc4645903718ce31ac02281b501a608ec00a86a70eae1da40be817b22ee0e241d08c7918de31ec2a08589239d042e13a81a08213054c09c80e500ca01640128017021601c401f881919ca326463b83e7066205bc061828107760dd422a810911061b7437286a103d61f7a40cc10b02a604e445983bb10de2062281d1370a052066040828118d645b440c817502f6317c637802121cd206601f86a381ca22ec165c6c701090a0601f8c2e8217054c09c80e500ca042c6a98c1f181e304c03b83e710de305c11d8bf88217054c63b810b206e32ca085c16f19ca0f9c03b8065193204e40728059019e08ec7c682ab0566386c666409b812e009400b809b09260dd204dd037012e0f441dd809b0d2604840a98139087a027c1408c7718d6303c1f080d3021605f40ba8c7910a6317a085c03f00ca31a411d80e500b222ec7b68f750456042c6334281812e0f441dd809b0d2604e404f80e502de0a0461080d10a6621d40cf428182de04e404f80e51031026e1e688b2812f1a4c09081530272027c072843d016a028c81b86a3100a212404d82cb02de025c21783bb079e0a0460d88199a8234f2140c0b5014610bc1e783bb02de0394196804705020fbc45d86c719b646a46124281816a028c21783cf02de039403280591032304c60b823b019e0a047c64819816a028c21783bb02de019402c80c31aae220c646823f2352327204bc13902a6201416580e509ee141424e8871065a011c421816f07760f3c40c809707da41b4611481980ca016440c8c8d1aae305a40cc16f01ca0194067906d18262064611487182de01946498cad19b208ec06783ed0d4d0b2e04d80e500ca005c6348c6b04760b2c2828c7902fa0fb4353916d079e4452165c0b5016602c4051842f23520f3c63d83ef10e2203470d84bd06360b2c34b409b81ca220419688c10136025c1f783ed10ea318c638900d18f6309c63c4c71996e309c65a4c6399a2333c613c505235122060728c71195a331c0b780cf064221d40ce4849887a1a4c3518805206e04840a98139013e039403280591092309c1f383311182324c6388cad198e08ec0b780cf11012306072806500b223046348c6b18de08ec0bd82b31f1a15448b648c181ca019402c816f118232ac64682b3048e3e340618c3f8aa2305a460c04701ca01944608c91047a2fe2460c0cf02de016411d88c11f35309e032805918ea325c6588ccb02de033c11d8321056621d40d08f8d09ee0fbc8d48ce6909321240904bf982de033c353484985d6386a421c84906a2210a438c06518d231ac62f916d047605d4441481982fa033c11d86a6900b01c403a80b30046154410d8c148d471a4c21e86a300e221c2351c43d0d2620140908153187a05bc09c809f01ca22ec40c805919ae0cb402386a3036a0a8464448bb8dce049240cc43d0d2640dc40c812102a630f4067816f0272027c29988b19162067a438c55110e122c60b780e510e9220e07286a690eb31f4380480580ca21d464946938d26201421e83910242054c03288831bf620c46f6886f040a37da441d0370d2604844418153040622c2459c0b50146009400b842f093a0dd2458c201106237ba441c693087a0e440908153104b080c7024693813e04e4349481782de03947c086ff21723752404c07100ee347a402c43d013e04840a981390d2613f234ad03704063a52349c03901ca414c07287d489fb0e441c9806700ca34cc6ff8831040237d218fc77908b50b9e1008e34856f098403282031b8e322c73342818556386a0f2d0650dcd06c60ff8cb28243048404f81051a7204e46154121887a027c00b8023100a2fe4660838f197604840228825190504860d884fd100a027c0318c4f01ca2fe4660843d07c20e3c65d812102fa0adc654831f0dce07940328c8f0166028c02c86931916320c0da86a3066232fc1e88c19018e1a9c17382808d2702c4051848f035906c64028bf9198210f41c78cbb03ca02c40518025002e0dd40d8849d034d13f6402843d17f233041c78cbb00e2202460c83bb1aa90ade0318c4f00ca323c01280170476034c353881710120eec1ba412183ca201421e8bf919820e3c65d8065191e019c0318cc30a0e13f409088b7056e220c16f83010ff222ec34a8693198a0b942a4863b0ae622ca15bc121116e330c0318c4f00ca323c03382b3056e32e43fc866b11761f6c34a86930f4633142a488b3116215ca18fc1e5100a10f45fc8cc1071e32ec04f8063189e03940328c8f00ce42e465c86ff1986141c27e8121116e1fe445d86950d2633142a488b30ae618ec45882e50f4e220c3f082b70cd507964028bf9198210f41f0809f00c6313c082805902aa31b4401816f01a214cc18f86e90fbe414403281e5191d0c7e0318c4f02de0c7a5fcc063100a313c0328c8f087a027c0828c2719760cb461f86ef1e621d5c631815518da200c0b78d5f09ee14145fc8cc29abf018c627816f087a019464780b50146019c02c843323520b9c30b91b319520fbc06786d698c710f465d832d00ca323c033850b235246cc1f79174987f318c402809f00c6313c0728c6d02de) (ReplayFast.packedGroup 6 0x46e2407c3090d191f7e02e87de8f8703043e140978aae025a406c2571e7920162dd88729007095477f47ff838207d23d6c71d04651e5e0eb85b922411d7612781fa8dab1b54000800d21851d6e1278fc28d430b0c0fc4695838207e2339c79f0c5b00341c1460da1b219aa2fdc63d05c917e67be806e8aa30364046454b87fe09642cd85fc8a6706e44ef450189de447a22cc4c908b113f627e85010b6616c45d6450189fa2fa42db8bb689fb16a42d685ab175d13d652685b517a51166268899e887b24bc49b8359126110d629e83998386077218fc44509810b9e0c690f6856f18fc7fd82818a4e00ca135c64904d506ee19783bd073d06d62ad91da836307247a041218a7a01540ee41099c4a080c69340b587fa12f427a40b38a520eac2cf409f8bf202ec2fd409b8b8e1a2c3ff87270f5a0aec316854e812f18cc31c8f6500c7093c0fb4059809e0222012c5b70a5d008e0128097024210f404f80b50146018c6ac802306920e440238c2d085e46a462e83ef0aa2018c0328c4910de313411d8c45019e0eec0da8059181a0f6479781bb1886152c40684bd18b5008e09080251ab2018c04b843d013e02d405980a300ca0164011809b189231140da8c53109e31642178d5307760f346068c57007e0f9c1988cdb0d8a1d1c1cf83a1094a16244068c431e5e090410e8c4a8137018c03283930212026c6db883103610426084806300ca21bc4188281040208146d7428180ca018c6d282031b51042603180651b6621bc1018dc0804b025c090843d013e042414085050a1601940318025056e05cc6dc42b780c602c40108da302f2058c6ca40258a16018c03280251b3621bc1018d9c804b0e440318025056e154468942b780c601946a98d0b10de080c68740258282032401c84f700c6019483683bb206e0a840128203040a3692012c39100c6009400b91231b810a0603180970aa220146068063012e042421e81210a16141462d854b07da311404f803f018606ee0318065189201644378c4d04761b4c3638d510542311a0dac0b300c6008c03a821b1895042604b810900c610f404d81b51062311a0dac063012e04240da9037189906d6031806503fe31220d8c2011b59042604b843d00c60e4c08490371b89042604b8063087a0e4c03282031b6d026e0318c2d07220e4c6eb4097887a026c1c883930212025c03286951ccd025e0908813012e027c0848121020a06d404f809b027a10f41c8810900ca13dc28281b102de03240dd8e690406205a0ddc4f7013e026c09e843d0722025c07283ed0dfe123c377849510361e5441484dd063e19c20d8c0651bf621bc412409b8212025c04f80e5024210f40828017036204ec33a809b0502142c282886f10ba31ac0dd9115084a161c150853e8377142c0dd42818212027c04b81b1027630ac61e41e5871e33a20ddcc0f22da1a820dac675188106c608480970242027c0d8809b8136041461d41b1812e04840d88675105106c604b8109013e039421e848f103619c43ed877903620e3c1f086b109ee20742728cd902fa2fca0d8c097021219c43f0875b0fb2027c247881b0c82200c072843d00ca01641cc832d008e11641aa8821036a20b432481bb193214140d841bb8cee3bbc0dd86a91e621bfc85c8f4c836b025c247881b06aa208408484eb03632174299853e8213025c090809f0692042433a81b1027620a43ae81210cea025c04f81b1027605bc0728039036a128c22a81e5024906d627b81b10192027c09d816f116106c6090867502120d2404b843d013e019c0328025002e0a040d881b510520adc1bc8c8b0a3615d43318573104e19c42de87e10eb61acc1cc860d040608146f642b7824219d404b809f087a04240d881b506920adc1cc875b0fc2411a15bc09f0072123c04f843d0242025c08481b1036a19d417341b18502048433a8109012e027c4098831036200e409e82b7091e0b9e2808435208d0ade1a480b3004a005c1bc85751e320adc1738dc68363048441888130502042404b80b300ce019464c8c890ce6141c331885d0ae63f5c0d842818502048433a81090692025c21e809f004a005c0da88291046192c33587db0fc21f8c3bc875b0f3a0e6401c8501091e448c27e881b079a42d440e86b1899210e422d450181ca207c251850108aa079437f41b58cea039408280b50146019409e8c6918ee354c4378c0f18d645b435084a3085e0dac0da46a180ca31a411d807100b213dc282879702fa0fb461b8f8f0f2a0aac15984e118de1a1444545338542048218fc7db099210e418f426b9ed61a22084c097013e009400b8109027614cc40f9123013e042409d853301a205bc1dd826b0d2700fc836426b8776025c04f81090276200c29980d102de10f41f0839301ca049435386ef0dd21dd4380841b0342180c1358d83187d0a560ff8c68850330a409041bd8cea161a084c097185610f40908097004a0e4c00b810906ee14f4633843d07260194634903703fe31aa084c39300ca31a4084836b206e31ac0dad1bd03fe319a084c407004a005c1bc809b0a7230ac286846d08ea0a5204dc6750945025e21e809f02421a4c04b809b0212101c0a98065036a06f4634853300ca054c634816f027222c20dac097004a005c0da849d06ea027c21e81210d26026c08484070aa20f5a0dac43d013e)))) (q (q (q (ReplayFast.packedGroup 6 0x40560279014858b0b1431f50b788fa11c431f506d814e02a43005047a0da411a857c293006542361fb842ea11309740fb508395920c2c54a506d840a07fc6474a7d8cce113c149863e8d131a2c3448c25060e29f426c8a7a9ec3199c7b050658c7a0b82830c30705f123fe18188fea08f39448f38ca88dab018436a5037957e0c2c5444a8386120c1c5415035826a440a819c0f501ee18fa817c18506353ff60dc87129fe70c1c44043a787ae43341d387089fe317047edc3090f712ae6324864d1571163e289858e9faf320c71182031c5d3f5618483249efb0d647be4fc389d647227c8c65106123e427cfcec504693e462e082711acd3e0644d868a98a70c246298c249efb0d545ae4f7986aa46aa213c35906aa2d4220fc427083e02f26b7c679099635ba7bbc6630c7e0a06292828086cb0d942354f75888611ac02a83771edb00c40ee42b78cc60ada65bc5130b5632da7b5c2b10a613be62d58ef89ed304e41784f5b8e3a1cfa7a7c5b90b5629b27a0c7470d890ac63d382b09df319ac77c91a29e5f0d641aa8b5a9e4740cc3d047918dae1e4426e4dff8f561e8c3a287c7064a37fc3044eff80fe3fc277bc7a522ad3bc67a786b094c329842d485af0b56298a774c5130b213b8e2e68f9e9dab19e479391c09d8b1c843d54ebb84e23ba471ace3506493a5e138914d0f6e0c043e38bb71e913a3e28b86530b7e39a60f4854e98df0ffc5e94bad98de2eb2625c643189538d635987429c6702e42174e2784da3b8a712c5bd09aa31e270dc44d1e11182e138860a9c0b197434c460b8c163c2c6ffc5bd23e137ee13a8a129beb113461f4dd987363da26ebd1490c1d182e138860a9917066c64586829bab0ff41da4dcb84de18226e3c44d0c7d37161cd90e09b8309c43e4477b8ef61ac26dcc39d1dee12dc31584d50b1e16f463c4db784e218226dac26d23e936ce3db87fd0d1136be0e18d769b5b13548e44b9b973616ec2d68a4c97372e6c2d78a389b4b007401883749b47188c63e4d9b8a3644a26cccb4f099e2d825f0c67917c113d627a85a90b5e293a35ac26f0461026e328809a88bf1ad422f4d9584da0c926c8c07900fe028405791929b1f1924326864b156936361fe83ff18f1362e28b85bf0b21361e03b91349b0b1f9486e4c3b98760f626bbc24d043935d67bc819e9adf1f3c3c08ef697770ce41d94a6f94de16b42d78a4894df29bc2dd8bba94d729ac2d685af0b5229125eecd6f17ba16bc52c4d6f8b5216d452b4a479ade16b42d78a469adf29b42dd8bb89acf47cc3454d65a2963eea667c5c70c0d2f8633b867b17c12fa633d8cce976f16f43044a6b97d22edc2dd8a6a99d30ce41db4be98b6616d45214a6197d216d42d88a6097d32fa42dc8a6a97cb3b5476e839119d1275e4eb85b912752aae5558b2f06122f926b1c6650a4e18fa6b0c9d3098e271a6afc7dd1ebd355631c86351aa9356620584fe9aaf25e4263897a9aab07cc2b94bb58c92192c5da4d538cc618fa6a8c5ab0b5e24da658c5ab196135064d584cf13a530be1848eed185e1f6427c8eef0d1934fe4e584cf134534e64bd84cf12e934ce4ea84cf1359349e222805500a211aa692c26d1e15347e2e68c711eee45a24d8c9af098e26c268cc5af14a1344e2d591532381342e3d3879699cf16e43db48a5914a1ea2672c35906aa2d62634cc690769336e26484cd137d32d61f98cb499af01541bc4ccf887231f265fc359221932de0eb8efa996b10941da4cb18b5e2872655c6590c7d32760ff8cf2993713344a74c978a22192c77d4c9186023d6a281c19b0a05323633282e499171d147a54c7d8c8a463a63dc4250a1931e632a869698ef31a41d94c7582ae1302637c5ab18dd31a605d80a918d131c628b85cd0b1d2eb65d685b90b6e290a5d6ca610b762eb2637c5af0b5a28fa634c27b18b9318e1ba853e934326844ce84cf1361268626884cd1341317e0ab911e98bb0fcc1ff861898b70fcc1d949df8b5a277a62cd10f08c1315e19f83fb0765314e7fe8800989719e428985ab18933c9c2984c4784be1862622c6790a2616ac8e64c438c221a5a44ac3210d0e225261fc65f0c7d195e32b8572987b198c2b94c3b87720fcc1ed4c378606220a617c309110530b60c5831a985716c46064c29889a00ca613c5ab21ad309632883090d15308e1a383b8984319e428b864b1f211836325860d102505a60c48168982703742194c0f8c921832606c7b717e71f6c3384bd395660ee25a2c5110b623ea24efc51710e123067468e0309f63a3a45dc44f0c7d22de32a85ea9167113c09991029117034c7f94883a1ca3bb2440c5c722d121d60c080bc90e7017489348718cf243f241fc6770f6e1f6c7dd4023804620fa42cc64310b121be32a869a90bb06040d648598cf216ac28990fc800b08f4002456588f21592429c6511de1213e02a90b68e2705dc3894849819e3542349c0c30d25210e06691de9063349468c476780e21d9a3f3c17d0fcd0c3e121830e8fef0f943fb47f5819a1fd2416c0e719351b3602086cc9053017c69f482782f22d12412c3ef22e5208e0639060904309448b3481f818e423210ac24304291fc606887f08fdf0f9c3f747e9848a1fa2350c1cb0d41207602a843483770f7c0dd40b5831a02d240dc18d1ae920661298fd6902f063c80048138b52) (ReplayFast.packedGroup 6 0x211e8ec884d0996131c42351d9a33e214642584d1099a211e42391a710a147361b591cca29b009c00c811a9c1349e44444d4f8452089c6a74c458c8631126e4c07f00fa4762640c5b52299305e1079232982b382409f8dc8915f22bc6964c11982a32046088225182d32061138229190120c603c807d106149e6107887c993f11a41bc4c7f815a02ac18a4c15982a31fc1158c9ea4ef02b4055831aa40317049005275a232426c1eb527386d60a6487c527192ca13344b0526f805e1144936c4c5189a12fa935c9bb099a274a934c4cd1365499e4b184c912c149964b184c712c9498e2678964a0cf01f403f9066a4c313bc81f4f81860e3e0474d47c98c821f22804c0e50dfd11068049214802b110400a525f87a6433a92ec17b1ab5496e2888fa8a4b303348fc52578b563b522f5c4f10bd5495633282e8914f194433b830b114d494e29185a09cd3194c73452518a4617bc2d0524f8cfa3c2a762c20f20be3b14772524d83ae417a925c34509760ee2173c4c505ce12fa8d6c3250b7a46b2924c63f0ae60b4e7b2825b05a607d2158c1d70562417a923c40d0c1d2c7658e8032a3c310148f047598cbe13cc34d46b78616193490486b71f750e5e1cb87590d6148260f49208a48b016c02e806118a9490e02d80cb04721b5a920c03f0186020c2dd8d3ca3bb0cbc1d091dd06bd48fe02691149e47132421c851306b200941ce8f22a47b0c2c14482f89c57148c715523b8c26152a91cc0f301ee1302832c42507a92d0e2ef90c8958b18d48324a9196862b141858a90a46f05c406886daa46b194c0f49204a4673b9c1818fb89137226c8da52318b1a2282917c03b00dd48b60fd81f7059e3d92915c037010548a60758124a44f45f410d522587fa12f4871522387fa438a910c55d03ed0cf619e8376a43f45f47a1521d8aae18fa0dec53d037947ce19883e70709468601b806ea31716d42d88a2c97770fcc5dd4d3785120bea626c18d02c530c669b8c4d18613f464e688e1033625fa6b2c99b131e13644c641c9839209540fa4881910209d48f94ccf930e27540cd88e898bb025c8c0853e98430fc42ee42bf80ba017c15f483f875a1312409c25d03f51e361ef84188b270bac14591a121f91646321918b0c42187c624454d8c9219dc8d244ad8cbe1a5c27783bf87fa0ec2186c4dd02be1bd43c642f38b7a1ee213bcc5d0bc6167a0dfc5c10c92190428b8fbb0f7209ac6b292010fb61f840bf827504d209dc3d987af0d66164c40985910a9a153c66783e900c20cc40f486db037e1da4610883f095a0efc1cf41bf85e606fc1868fd0a43701548a450fd85d643f290cc0d3201d485e2b18f0ea42b0f9c1988382843f039c0b6815e83a3087c10d81d10b3d484e0be81289a6f050409f8d36a42314742d04c9199221862907c5e10b411d663bc8758a41b1aac0f643cb8b660f2a905c59b0765482614482ba9ed716e47b55207991e152465e520585120c0c15d5203853214fa900c26f0b6a35928ffd17d043947f62b79088909300fc424484387c2210a187c177061d44a609d91fc9dd31354894458f8b56163a66dc5ab1dd126c666d89b0a38316ac8e046cd818a1b3281dc0c320752bb633b8aec95f319dc57c44ab8cf612aa84fc177213d3e3602e8f8c9ea705b47a94f9580e63e5284cc05d213147f60b78d5aa3f30e5401e806ea18704fc42183931e621f540088003218547c6039854499cf190c6734c598c8a31628c4c643231147be2658776a3db014c79f811aa3d7195434b825f10dd479e3df85dc9baf375c33551e584ea3c2a8f1c05306e944be34b869b04be44ba8f0c25322c1477e273850ca39f16844018572a39b01e403f83d8a38701ec03f84c4a37b04cc17250c587d212c43e94b1da15e4312588c6350c6e040a587cb0f1622134458e4005818a00125f4c4c917d146e658385cd161131360a0813b189915b62b6863e91d70c1c4754d9983260c6a5a9cd99099a13445a94abb95762d328d9ce57040232e28d4c52118c52c4e0f48b129b8f199c6e351a3a0da18628d0c1c11ec1464e145912aa2e717948b98618a21b083c1184e7589ca447a587c4c909962c3a6a3c81518da351c61942b788860ada57cc67d0cf22be2576c67b0cfa2bb256ec5bb0b5e2b72715c5df0b412c562dd85af162922ee33188ba9a4708348864d219ce634847144831906239d4691822b1c55452603f914893df0c2418389eea31f0c1c17d517fa15e45d28bbc0a1015a09ea8bac44b2385455e05d9156a2e7093412985a0a2db093410d516b83d22caa719c0a51c6534a67438d29045638da8b3d0cd20dd456e8369084a2af02a413d48238086208a8a9c18901f204da779c18b1de5452619c8032a28b0ce462e83b0a26f0f046b84c63803a00c4631513583d22f12894c3e91dad449e1a283b0a2473a5470dd0c51c3544362de85a0a1fb04bc7b0910121ef096c0fb50e584be1802870c40107192fbe5f78a7495772bf41818aba981b19046064e9b860e0c9a74ac28b238532ce6598e9507223a6a86ecc5d0769420e33290af0c7d2a0e5419082a1b342fc31f4a77860e29da86bc03900dd411e11090c121e53f5e8238fd6845f09b41174b27964e0c1c57050cd814e029418d4bef97de083c57e50c58cce22ea860c5a50bca086a85fc28d051e00ca857c291215d)) (q (ReplayFast.packedGroup 6 0x17e41f18d05032211cc67f45f998161fb467781211a0606f40358cf3103201cc000800919da06240c58ceb19f604fc2fc90b89f471dd420b4819832233fc40c8d070ab601ac679820319ee33e43098fa29033048468181bd032233fc0358cf300be05ac24282491f361afc03780030d4e11ec67547ed8242340c0de806b19e605ac0c18181030a302c6758ced226633ec039824705663e34101848519ee206468341bd819a302a0c8c06b19e61fb4675818f19f6091c0b5818919da01cc0908d03030633bc06881911a0a017c60583931e2a180c1f08f9b1f2e06f42a492b51a0d06f61c28201065a33c467c81bd19f94ad60908d030fda33ac0c18cef01a20624676807302d601ac679805f031e33ec12381911a0a302c1c98f150c0602e405b85410bfe21bc2c252b3871e41ca3f6c1211a061fb467783e101a24a8e8618c0a8fdb048468183e100d633cc0c08185181633b467d80cd0fd94a661f6929919fd04860908c0aa5330fc41f48d071a024a2e19f81b4a3fb02dc84b412180d633cc05b8203024142b66c48d009cab032c60542d7a05633ea141c56303ed01ae0358c0b050633ac05b84851a0e33e495182cd0ffd0a0e05b90ad0556302c0358485027e01b46838cef254606040c381c122f244cc68291fd0a8233fc90983ed02631bbc3ab83868243425c67b406b82d602dc605806b22f207dc8c181fb19e24a8c67a82ab040a4a2c6838075048a33dc6758cf9058e425c0908d0319de4a64066818122663e32035cc0b00b605ac05280b70a8215742b185611a0e33fc1f7806b19d6063c0c48191030633ec6768d0519de092c34380730192395436986d919fa3e943c985db0c0604c40fa81c9036633d410a826f050504c605880ab03e64a2c16b8131225a33c2035c55d1a0e158c67f83ef181601ac856cc0b014a02dc0fa81c119e2081413d8cf680d733fc683854102d60aac09386ef0eae0e1c1c4806b001a00447c6824b048a42b467d52a399e2081495a8cf6890b4a8c2428ceea54702dc09f8ceb19f24a8c67982cd03f607d42b084711ec94a8e951813f19d611ec67f80c902d6016c0c78cfb0496062467680731f363e5c0368824a45f11ec67f4485a54602dc0c18181030a33ac6768cfb245e33cc3f680cb019a121467b522f827e33bc02e8069030a33ec12581871a0a1a1c1f8818119da01cc0b580b70dae1b6c39b87bf245e176c2a081fb23060aac1878cf4a45f02e405280b70c063c6467b86052042340a141c28319ed048660580c919f605ac05b805b02420aac3ff81c903f633c467a85630aba081467f8d0719ee0fbc94786bf245e0e4c242d0971a05048660580c919f602dc0908cf1040a33dc95a8d0704964acc67f856303ee460c67a848500ea34141f88872a56b029484252b382d6092c1f7909910e601d4958c00d19ea0e242a091828243302c06480b70382475c8bc8cff0a82157468383ef1caa048467e52af855607d2925c5a1249542b68568cf4a55b08f41258cf71a0e037c1fc8ffea5570f7c19783a0a55300740fb52a785ea05823ccc17b00ba0acc0058f9b1f1e1c1400781ec801700240058798968308dc127825119e633ec0dc82b303da1bac5a0488b8c0a222a952cd0725470fbc1f892a199fe4a7e2398d048e730c8436c873905560b348168ceb19da04fc7c680e302c54a760b7817119d60b6467d529b81be340c1f083e319fe121c682529987c20f8c67f84851a094a5e09c813f026e33aa78ac3e31e294a5667c8f8919e14a4e0b8823d0f3d4a460b18ceca51f01d41218f9aa51b080c679528b84024a2667c82cd19e544b67fd912ca50f33e41668ceaa44712940b4517b840a302a3ddcc9d19e6070406987bb1f2e1e4c1f78061244615048c1917919ea096c8bd8cfb02f633ac0fc9285859a33e2911c393233b0fbc1c3471b848a085c38d85d6a1cf04b417150ad839240ae1638cf8a0030aac67a912519d932761018c0a97770f345dd481781f2439a3afc3e1102e1eec3af8f970eda0e1490c832b065a0eec64e8cfc902f08fc30280d307c2175c2ed85890d0a40041c28f970ee2107427b80b519da05dc0ba8cfb102e33aa800c16b06561c2425e8ced02ee05d467d900119d5327691184bd19da213c0bb817519e233ec6758c9d05b2343c67c4da9840a33c2687cd0f19de40ac0a480f919da05dc89d8cfa9a1f05b4676814d22a52cfe8568cee95eb152419683ef07112b9e283848c958715648ce4ab58cf22b9a524c5b90b6e2922548ca9115ea0c0c55a4a8195622cfc1818af294ff29fc547830b158529fe184830714fd27be54883091501242623c846f0c7d23fe47f89f114020c2c51248ff93de27fc1818a10890b11fc2428f6491ef23ac47f890891d723ac47b4abb95062aea684cd09045208946874d099a12089c6d45283891618fa573c67b0cfa2b9a6cfcd9f1975364e9418d93078a340a941c3c7077a3402631c13f024d0dee01881cd18c60dea940c0e51f191e361de878d0b1a1dbc3b083a08f1b0ef43c645d9848a1762476c6a7213200441c148eb91d623b293fc64f1f012b8e127827a94ef0c2453b4aa5954a2b8c1818b28a4fb0d644c44a81860e2a0293dc01d00620de2927c307249d35be2d68d6ea4f321ac2d788a09aa7110c6a951d98c823c2a7a3c2eb21f521367768f471dcd) (ReplayFast.packedGroup 6 0x1cc16b80e305563e3c034c19119fe004c67580e30042009c03580bf037a02f468183f707e634143f38d0080c700b40b080691caa018c67b406982c215b40168069080915b60c88cff0042009c03583ef07da0f846838d051a060974809913318150586016816104b640ac0fa416182c206f472a8d0319ee093c84b41618a8233ec2ab855d02c2064467f8d0709170fbc202c01319d601cc0ba80e305ae3e3a0b0c19119fe341c1f7801319d605d4039805d05ae038c017802d0556101467b8e5503ea072436986db017633d437a875705ea058425285a10772340419883888323004c6758191091633cc1598cfb18160aac035856d06291a1603583148adb09445fa448b8ac6122a2b5c01319d60084013806b0ad5122e017848b071915ae83b80df19f63ffc1598cf289170644155801319d60b5c071802d01760f7420083fb07ea07f46828d011a0633cc0be8077037a0acc67d8cf90d4e04e489d8c0b027e33ba0c8c01319d60b5c071819107ba10041fd83f51a0a3404681817d00ee06f47c741919816122c67b802f071a080c0c8448b8ad6340c010802700d6122c06f8f99254915ae94f81bd005e0e342a0844f002633ac16b80e302fa0f8c7c78073001633b467980ff0ae1122e0098ceb01c600bc245824f04a209346798cfb19ea0e342a0887b09571bac299448b802633ac16b80e3005e0084013806b017a02fc06d8c0b19de04fc0b78f8d00e633b407f81010ff51016127802d255d0c3e7c78069855607e2009c01300d2341c1298cf704ba03f664e8cf280d30c3c00980f919da01cc07e80fb05ae101467b824f091601a42558f2d19fd12ae679805f07de1b4c0de8149a2c6340a034c48b0026101467b824f19e6017c07c8ced04a233ec1268cf505ea0c3c03982d71e721b4c2558cff0a9233e460580c900d233bc0a488fa8957004c05d802f0719122e07c8ced0026101467b825119f6093467a82f5049e33cc0dc830f01760b5c071802f1f4a1bd410c81610b12163425283b91a01101664e8cf3005a03ec07e8cf9059a07e419ac56124390c3e00980bb01f233b4010802702da05dc6778cfb1042096c5fb8c0a8027004c67d856d19e6327467c904b19ed08567ef85d6802715b4679805f01f233b403982d701c600b40bb8013066615ac7c3821507ba100c20283ff0db633fc6828d010ed212c4413833105ea0cd41d24215802603f407d8ac3004e008403580bd0ad63e1c009833301f233b40bb856d19e603f407d80e3005e00b4356848b042a34043b2821d0e1233d425292a6842b00bc009848b066603e4676807305ae05dc2b68cf300be03ec07e8027004201ac05e86ad0db21c642b587371f0e038c0168bfb0e2e08743008cf50d0a1a3c0dc82f5061e085431f871302c20ad4156850f0b5e12aa38bc05f0b12122431f85990e2d122e009833301f233b403982d702ee15b4679805f005e03ec07e8027004201ac05e86ad0db61da42b58f8701c600b468287ef1a0212c441382f519ea08742cc85890c7e0e94198848b19fd1fbe67687650f7b13041dc476580be16242cd87179ffa33d2356c6ad1a0a0fb41f48cff1a024adc94146ad890e33fc1f08d030d5a0f9c68046ad8d5a10a48ea84890c7d15ae009833301f233b40bb856d19e6017c03980fd01f60b5c01786d70ad6341438b83e1090e33fa38bc02f01f603f400980f919da05dc03982d70ada33cc02f83330dae009c010806b0ad63414681901310311ab62fe85ff0b2e1a3c31f456b87da33fc2b591da86670084013806b017e06f405e83f91a05004e07c8ced02ee15b467982d701c60084013802d00d6341c00980bf037a02f468183f507ee0fcc67f8d051a02152434384b106661ef43b28c210fde0cd62c4821d19e90cce0de8d0307ee34141f98d0109623e1c0af40139a0e03e467681770ada33cc02f807305ae2fec5fe87171e721b647cd86ab1f2e04ac23d8cff0a9220941c48013066a0ccc0f682b5055a33e43568c0b0fb201b4335867512411c5e3318d0701f233b40bb83010ada33cc02f807301fa03ec16b80e3005e006c016863f0a46146c10e8cf503720bd438b8215043216346808f390dae3e1c0b081dd094a33c438481d71a0a1a7c3438af29e7303ec07c83f107de341479d8cfe8e2f01cc16b80e30e2e3e947c386d302c20fbc1f584a519fe3ce4680456da50a15b22b8c5690ae218fa2b6c02d03e90b5e95c8237005a07d495c856d1a0e092c16b52218726302a2b6d2b9046e00b491045678ace15b295cccf3048e33ec1208cf5005a3d0a348c6910b3218fa95bc3ff0b2e45c2687c17f1a1e0b2467d52b5839607344844f1582e63c526aac2911aaa358a3ebc3e507de0fac6818cff1a0201fc3eb513399ee09742ae87cba2f236a2003c17b027e001c2b786bb0dca318a2b7c1bd00de0e4c67f80971211001e0bd805d037a000400380030076048c67886ef0dd246043ab85410f9633fc2b78d0707ca092c7cd4b3f99f605ec6758171167d42661f7854907093ece0de84071a02364c1ef84169f33094c7d94819993a33da3f6c14b1f5517e61c78f98890b42641c141918ac633ca090c6ab0a6501ae60585f90242340c0de819119fe01ac67980b9072a33f478784730a82156c23d8d051a0e33ac94c848504921e648f88cfb031633b22fcc1211a06))) (q (q (ReplayFast.packedGroup 6 0x846788cf91a0e45e47c487ff059a08fc2a08cfb19d605ec7cd8f970711052601a8d0300ca01ac1fa80bd0056158c84d403580ce302c035803519fe0f840a485410aba15842ab8d07047e18141028cf119f21eec7c487ff059a176c2eb8cfb058633ac2c486870c7e05ec68287f51a020ff425d8efe8293019c3e58c0a80cf33dc0c8806719e6093c01a40678956340c67b819100ce01ac200814907ca0f7c6838d0104a601fc05e414999ee05248428d06829333dc0a4824d19ea09042558d03037a302c02d840300ea3e6c38285330556100467c819100ce002c03582151a0201fc05e825119f60acc8c38cea842b33dc0a4824d19ea09042558d03037a302c02d840300ea3e6c38285330db21c6436d87bf037208542c682510bba08641858cfa880733e42b58cf68803093467a8241181633e42558d03037a33dc0c8814900b602ec1ee840107f6100c6828d011a0e0854687817d19d508562c680750db61efc10a424d849a33da255d16319ed122e1e684308323458c8ab8cff0292302c0358d03037a0e4c1f0848b1a023fd47cb8771032233d403e8fff19e612ac3018419229e20741008cf0832308342458d0119fe302c681839322ae01ac2b68cf3012e06447ff85a72462341a2b6c149181609043fa8cf90ad741bc59f44ab80d6360c801448ba2ae01ac03f8fff19e6302c67c8201054233c2199c2d719dd05260a48333049b093413d4333837a4214683833319e6152467f8541223234046058cf5080a33f48ab8f0e880b163420383eb007a0e546c9832f23ba1e34296906286671504035824f22ae472a141cf6503ed02461f0838f208100d695a8282800f33e401a8cf7048601d418e80c905560b340038ceb1a0621cc06f824f00d60f743eb8fff0122341a01ac24300ea0c7494e80c90556019402d800b00d6081467c8cf10e7207041ee8333006a01bc2028cfd00aa122a01ac3dd00ca002c01a803d19fa122e8a492171a020f9c67f433386420cca202c391066b4a649504333801601ac35d8735205a4a4218ec13f250d0b6e16d875c861f11dc68242db81b633bc06f8d0305af33e4003c2ab059a0b1c1618ceb000e33ea162c2c7062907f628e853e83f3053409b80b588e211f41624021981602d4010419184ba15748e5412981ba18441fc902082430cdc0da40b584a6425a034c17322dd018e605806300d2185467b4063812201ac0318253202502460058029003200ac03f8d0107ce33fc2ad8f2a80d3019494640639816008667b8203226633ca009c7ff1b51002e017819119fe018c67680ff0202002c1ee83ef07da0f9c1f08d071a0a340468184bd0772165c31f868f0a0a02d2005c00b1a0a0244034806319da064467f801319d600840fc8cf7202e340c09092a319dd0486048800b1a0a00840fc8cf7004e455c8b04091812233cc0c88cff002633ac16b812105b6341c2a4879903fa33ea090c0bb012233cc0058d05032233fc0098ceb01c6024c0de8e551a0633dc2b58253049a04a46838cf50dda152409042db812233cc0098ceb05ae038c12f825919f633d40bd82b3201507f6128881883f303f4048c09100c633b408080ff06690246048824f19ee39540098ceb04b633ec0bd825519ea01d416b80e3005a0c3a048c06319da0404017801b0042009c01681f503ee155c84140698042009c03580bf037a02f41fb8d02801700b40058cf30122096c957800b19e6024412d801319d605f40c88cff00c633b408080ff05ae038c01692130dde1d5c0348f8f00ea01dc0068cf51a020e242a081b103fa167416d863e80d300b40344091801633cc016809103f2395467b824f00d301a42a081f683f333ec0fc819119fe038c0098ceb0122484c37787570dd2002c679817d00c633b407f805d05ae00b47c7928f001a33d41c482550a8244040fe41f9832233fc071801319d6024490986ef0eae1ba40058cf302fa017416b81f91f1e4a3c95841f980c633b40808e5519ee093c916854100d102460058cf30556004c0c884d500c633b4080802d102207e2005c01319d6002c159809119f5002e64e8cf7032233fc1998d070a9212ac0098ceb02fa0b5c071806900163e3a048c09119de327467b819119fe0ccc6838549095613540318ced002633ac16b80e300d60aac67c9125063a33d463c8075080a0324605440582fa3da43534091993a33dc0c88cff0666341c2a484ab002633ac0be82d700d61014048800b0f320aac2454405993a33dc0c88cff0666341c2a484ab002633ac03584050ada01a2255c01319d6038c126825119ea33ec15984ab2425101664e8cf7002633ac0be82d701c601ac85386a68667327467b801319d605f416b80e300d6094c19984051f1e15b6155856c880b00b403a8077215a33d20b0c2591b11018e0318cf310320584683801319d601cc0c88cff05ae0084013806b04a60ccc20280bd01b6037c6058cef1a0604fc1f08544880b0584683801319d605d4039819119fe017416b83dd07fe0fe436d8d011a061d5c1989221070505860318cf3103205840c88cff00c633cc2a4801319d609345a08cf482c3064467f806319e615240098ceb00d6058420280690adb0acc245c31519f510160098ceb00c633cc20282b319f6058434244058322122c67f4161832233fc1f7806319e615240098ceb02ea) (ReplayFast.packedGroup 6 0x1fd66d191a48fdf194c90447e78b721f5e79387968f9716e48d2420983d20822162c5b30589074e0f981d28f771914877478da29619aa3b2c4d1197d1d7e44d880e8e73111469390548e6f139c63c46b58b6a1ad239ac37306f2013c1eb4717982a32e2389ce131ba604fc66247059f4204da37dc5ab0b72287a2a7c5170b9a153a37ac5ef21911bae321864516c51b562858fe08d5b014c64f456d8ada342468646a185c60b9412d82828d1f37e46d8813f191d1a1614591228ce70c0434f46158cfa0a243e845f980d618e441f45e59e5e2da41a98b9c8bbb133c6ac45db87c2430a2cec445075a0b9c23540678a3a01ac0fe876b0386013403345978aba204a2b7c5f50d2d15b60408d091b4e08ac6dd456b8102089c6904561803a00b408d44e184b641ea255c0a72145114e029906a88a3013c83544058cba1a6a201d0430d3510060c79138870b0c0c1858b0c867b0fa489f4335814202ac0d64123841e048a199c7770c4e14ba07bc0f718510c76025808a861f114c2288f08816700c410d822104b202ca16dc3ad210d0a5616d829518d608046fb4295840a0a5216dcdef18ce080c6f642d7805a006c0ee42cf9f3e14c2162c40f0c0d0b0e2f0869885831794838402586b2009215bc36d08d50a5e3138efa84ab0a2c17581150551093614582eb21e908660eb8f6a842b0a2c1758f6083f338d430441f187b60f5c19c83b883db065439741cb80fe0ff48af41bd9b9e360409e8cc0832318d431e82e282a742242d040fda1e60cf42cf406580ca03f2091c5a91b15028e2de9210813f083c91e409d86123652035c3ad0b49019e04480a701b21e6c10e40638c7618cc170403587c605fc3cf401384be4592007c8eb11ee0c2418588f88017034484a4009813e17fc1ff85a4800f0f4486740038006001c679823b049233dc683861304f9001e0058cef0006027400380a1181601ac0048cfb047a4ab467b8d0305ae048a005c00701b633dc001823d19f608ec679917b2529000e001833507c20fbc1f68d031a0e018c6824003800633cc0078009800e029c03582c519f1000e007801319d6001c05f8c0b00b6080c1008cf719e233e406f80db1a0633bc09f816f00121e7c35d800b00061a9a004c01319d6001c06d8cef02de302c09f807500e64004004400b800e02fc05480a30142302c00591f900de33f41c9853d00aa33fc80386751e1e0cdc24982f1215e0ada007c01319d6001c05f80a91816016c67d817b00ce33dc06f80db1a0633bc09f803519e60acc100800f19e100d60338cf7006a33ec091cc0b1ee233c401d8007002633ac06d8cef027e037c681817b017e016c7df81c9039633d494786bf0add019e01a8c0b040a080c0338cf1038233ca033c007014e302c10181f519e500d667d803519e6019c0398ced001601ac0b140678556004c675817b000e02fc0538c0b00b63e6c7cb86e902a6019c0918cf719fa081467891d722f233fc2a0809082a7004c67580071816002c03582c119de3ed494841239816001c05180a10016019c67b8cf905860b3c6d480fd838244b2033c0071816036c19940358556004c6758cfb02f6001c05f80a91816016c01a8201040633c467b80df1a06003e004879f1f363e3435d87050006003c8fc806f03da33f41c985411e1e33fa004c00701be340c0098ceb017e302c03a800919ea048c40e8f3119fa1b048fc4035802633ac0038c0b027e33bc06d8bf48027001c05f8c0b00b6002c035801301be036c6818cef006a1d340a98067252e0c7467c8cf3059211ec67d8cff02e2091c1c9867280cf019c07e8cf282a7001c94d8012829313ec2704067a50a004c0038c0b01fa33cc16d866300cd03f691780350e9a001c00980db19de037c68180bf18160e4c1f08825242a0e1c6838d010a8248ec67a82410daa05cc1874067806a1d34003801301be340c0538c0b05b6150437d848319fe4a6c8a04035800e004c605803519e60b6c33184711eca3efc94480358eda302c1008cf119f2001c00980db19de037c68180bf0152028c0508c0b001601ac23d847108fa11dc33a81f919fe071c682853b07260f8401a84fb082e1fc467e83bb0c063ecc2bf83470a460eca009cc0b19ee4a34005806b00264a1409b4013825e33dc00380a70026302a010c53d0b01001e03380fd00ce3954605805b0016019401080ad046e097412a825b1a0e33d467d8075000e340c1f28605029233fc1c9820519e207043dd81530a8215842ed85d70d0e163467c8d051a0200d43af85f919f9054e033802104ba001c1308cf90cea18642c24149800e340c010825519ea097468380bb00ce395460592170ac633f488c84051a01001e033800719fe158c84d834302921a546e386a119f105266d48c0a800f00840038149015a019c0328c0b001608146788cf903821a541678034800f302c0a48067000e1a546d440079816008412a8cf504b633ec0038cef19f219d4285815318810526010825d1a0e095467a807504b633ec11b80bb015a019403385610aae07c40c88d01037a33f41968148837b122c7158bba8323341c67a8075066205262a083ef1caa302c02d800b00d608146788cf9006a33f41c883851f2e07e47cd817b19d500d614b912c804301940338e551816016c03580351a063e4c6808077029233fc1f38331040a)) (q (ReplayFast.packedGroup 6 0xd161a29192890f0f94302841c82630fbc098443ba15602ec6dc44018b6615c21a6c42b0c31090633b867d15f9085e0dc8241042d0ad64018f2505c10ab61ff920a84a701cc7fc424387be03440349038837b029405c843282ef256c682897082bb13444c540fb937613444d5404587ca222a00bcd4f000500166c08c071812005c85e8de901ce011414590fb19d634c401f8005020e1b7437086f30d921c0407d8301101a39fc0ae8e8d04a2420413d8e0f017e05b47bd819f248234f42678f0a82bb00fc0628227037903ee0738ea520f239fc4018fa0800b04e40028e0f02823302002d0bd1bd2060c25581a719823cf406d8e7f1d1a00146f64045802e360402280fb055233ac698815d031e11dc822415da17a37a401f80e700e63024752817702ba1bdc7c386e10d9604341298e7f000a0bd41218e8d106e250c7b88e5f198206e415682b501821be435480850a3210ec1a684d10c61094e85e8de900e645744018f3d04b23a3472f82371d7e031402f84870dad057685e8de91d4a05dc83c815d1cfe341479e82590d3a122434c4045802e094c09c804500be20ec41b88351cbe0c0c2008ea484a704dc845818f03061d642868ea51c1e256c66740459b02005c85e8de901ce01141548ceb1a6200fc1298107037a1b7437086f30a6602dc0b5818f1e7a057475282f51cfd14ce2998e8d044e39fc0e18f3d1e8609647528ebf02ee1d9c243c3f107de3af42438eb28a67457473f907922623a92022cd81002e42f46f480e705360a3471e8045020e1b743798cc1040a3a348b68e7f20f23a940c7913084a7030466041bd81ce40c200bc0171d1a06f436f90251c7a08146604017837a01e436f8fa71c7a0aa487d90230c6e18ec00b804f0a7e4564752825311fe075c53f42538d32478434d41bd8dbe34c41298e3d055243ec14681bd1d1a45b473f8229124e24a4495830322b23a920decd811a62094c15486370c7a373c0de8dd284a73604698803f0dbe373c07287df1d1a457406d8ae31cfe397c0de8bfb1d4a0acc85c86e70dda20a4355832b0a6615048ab827b04a60e3475f87e91d652fee0c2825117f60c54145866105c91f7e6c08d31007e01c46e780c50fbe070c4018f3d1e86096472f80b7046e3a9475f817b056637bc6f481bd01ca414c7c24def9b02373c0728165037a3e341f583f11bdd1f7e69887df1cfd37be75e84bd1d711f7e11380c51b0200fc6e780e501061b2437081bd020d1b7e6c08dcf01ca301c6048e0f027605bc36f8d31007e030c0838f7b0dba1b8437286c90e021f7c04180852482067c15584cf1bee37bc7528f0b101a089c73f4df79c7a0aa480d8229051a3a348b68e7e8dbf33046758e3d0dbe035c1028e8c8dbf33ac154863b0c7a383c66080c902aa36046e7813b0112023415b804f1d5614fc6c08cc10072237c36f88d986aa2362675c04d19d602226f7c17101ca041c7bd86dd06421b9474690b91ee2397a675c0d51c1e360466081410072035c74680bf19d6373c85e8de901ce05b47bd83211bdb3a9410184011cbd33ae06a811d02aa383c0b78d8101ca33040a0803901ae3a3405f8f7b04da2332058d0bb19d602c41d490be8dbf33046c08dcf037a039436f4dd381ca031401f81070dba1b8437286c90106089c73f8803243e397c85c8ea49b7701d411c8f9a9b73037c2194db78fa6401490a42cf8b7209b40eb82ce9b530f5c02c83d497d73d3c53285af17d5369e30992109b27101c8ef4d8b87fe438a6c4c5b30f9d36161d690c89b071c9c91a4d6386063d4491a472b86061cac68348838cbe0cdc676838c8c1f2a3c2db8a868ae3103c307416994ee2b62080c167020200bc3338ceb02ca05a405c818d206a062c2b8838c90f3190492b44d786060a247768883232e1f6c3f2813b02e60394894872d0e8a1ba47738d37064a1c0403a823910f2033c5fc84d7033d311e18d8251188d356613a89e89a4f18ec31c8133020517ee1068e2a8323064412d85fa9a1f0154808495b92b63416682898706162512686c5551e1d342606180869a0f0c0c69b4d05860e0c0c4ac4cfd89de140432f869b19f233f2681cb23060e49c2680c63b0d412c8e4bb84cd12f5245e48985ab122d2c8659085cd164515c62b882e899f3112c27792610a0233e425f83ff217a15948814cff8336259267ec18b0805208641089ce99f725cc0cd898e99f3112c27785010cbe1a6c61f8cf7831642ea67aca81237d33ce73a84e521661432540c477217a447a53fca7f150133c62f0926099df18dc31e91fe99db13c48a34ceb81fe059a471c16d11c532fe2da8db68ecb16dc3b2454f8c9e153a64fc19b1031318e0b78c628bb30fac2ec43a9875249ba64ec5af221930a603a924298430f9490c400582ee00123e9c3e70fa530561de92aa98170f84959440185b210023f6c1830fd92ff606091a097f7094481745eb8cbe17aa5fbc28b1c3518c6322863097eb132c6dc4b4180c2427a2a2c3ed0a892cfe3208d8485230a446b1492187ea1b52464c8c91ab523ee06a90ce91f30fec47bc46f0ff523ae0288f5891c7030c0cf489b82ea48a243dc227245521ce027833907a20dda245c3f3091520fe12c859b044517ee31a85fa904f05fc3438e30900f201c759482584b607ea410c8e30336260240cce9b10233f047dd47ff899a) (q (ReplayFast.packedGroup 6 0x364c303434f8046130c27386611a0a1a6c180825f0626107c8ef81950e5e25ca16ac9910dd60b545b48b4f16d605740ac42d59322327416a8b53069e2d6c5ca85e51b8e1fd21a7c9990dd62d4c0ac42d5993a0d3c5ad8b9505aa371c26891a4869f2644375834f0b62009427386eb193a2d746dc84d110521ddc5c687a519d647045c8434f82b20b4e2688988810313348d24025931600941a782d30dd626442bc8993136232743f3892c804b00941a782d3132226342bc8973099210e449689930a2210943cb82cf0f5202043be911d07b50d3e4c582d3069e26c437589910822109e2dc892c882326644b98c9d0eee1fac3ee879d1ebe1044203898f132636b427f4411993a1a0c3a289930bce3244394434f85a6009437583b113220f0c1a7898c8797007c38443c38b7216ac51843b18bc23faa1bec523239d0d3e2648439193a26644968ce718fa1f6c1a48f5f20ca264c1cd91c909aa301a169c98b05a60094375834f13190d1e1a3905e869f0d3c4cb8c9d099216c421c8be9125a25cc1a4860b1bb2195a1a7c4c9193a2e1c5828a2d23163a5a17bc04f20450b4e4c5898d13220b4c2d885b914650b4e1a78998842332746064159993a30aa012c21102b200945658b5515fe0b4c5ac82f7144e0d6e3cb81d704da0d1e37687aa85ef15e45ab42d38caa17841618c7904f30b4c12b81d10762487a012c0251315056e6c18776804b08440ac86eb132200940ad863516e9056e1ac85b709a212da012c3590b6e134432a85e104f20b0c63c830103260b4c1068257062a0d1c01287a10f523eb43be82f90c5e116a012c0250a1e056c2cf42d3a10e33bc90742118422262213cc7290bce1974291835b168508460ac86eb04222dc45af8b79084e16dc268827924ae2dd213cc427193a17847f587ff16dd084613c86eb09960b4c2db82f704222d9c1ce851310e2083c51442f785a616dc265827902b21bac64e82f716d61a0c399837d16ca47245a187291c5613541cd8301041a301c31782f886fb32746af877686b73c4c1d8924885ef0844169c4cb04f205643758c9d16c62e24582843905a62e142d6839d1ade3c1c26a91c91706192c28b82f713bd0b4e5c48439099617841698b8323922d0c39484d507360c0425a87310f090b4e265864b05a6178421c84cb1ebe1f6c39687790f061ac41e184b509aa1a5c3198661241e319454d42d3993a19b213ccad1159e2b34108c3590b6e2fa20adc28b076218fa0acc98905a61bac4c8815916be109c2f98b7482b3264416984fd0422104437585f106fa2da4580837d112e22641ce84cb193a36243c48c4510b21e0439d86b30b7a170c1098bf518f205640ad84d5096a10fc7f58b61079610041ad82790d4a36ea2f8c4cb13220b4c27e8b6719ca12de21c8c9d18f9104656a8ad1159a2b3c1bec359073a3c8c712837c84230b4c27e821116a22d745a7834f993a1324606421185a613f43758c9d0be22d7c566889916ce2da444b8b6316d60e743068b650cba2c041ce84cb1b123b5442c8c450f023eb41a7835b042608442de85c308221a446b784b70c5e135433982fa8d2305640ad8f828823104413c91168c1b18345b4463586b217ce26892568be30b4c4c884fd09a21bac64e87890eee1e9c3ee8359238200945c886210cd50b4e16983b10b4f1bd42c0457d8eca2fca1d8c635224e1b7c2f84347959e169c56942d38dd632742be839b1e26161c6c683b1068e0b4c2f98b5116b62d3c5aa8439099216c45138aff0caf37047128c0685a7195431f85ef0cae0b4c7a445f39b8e36341d883470be61a445af8b691452132c3758c9d0b4216f46e08b008d23371c3758c9d09a21a445b88b73084e496a348cdc70d220d643eb85a717151f5e1ac84d11b8e28ba2f9cd8d076200c42cd8f431e91169e6b487a90efa1ac22bec5f30b4e15f45bb8b5116b62d3c5138b5709922d542da86eb0fad2dde2d38c9d16ee371c2d386eb09961a445be8a2916ca1f5e64e87d696fb132c6e38359193a443c3584a2f993a20a479481d7145d1a466e386eb145a2e1c58284cb193a182c2078b7d0f6e1f1c65f85bd1fd515f62f9857d0b4f148c2f785a68be71a446e786551e9245f42f9821a96ef2dc45af8b7716e6109c26888289b9f1bd42be469184ae086c0e881cf0d21371e2d985b7170d36e65b58f7d1711360631f8d4f80463b82682c4e70d2d33be29483be814708340514ceb8bde471a59fc745167d327633e895c981309c419287430d6632fa603c67b1e092fee06f8ffe968b0e4473344578cfa14443208f5f234a1f6c3d1861508ae35a258ec32d06b92bf66f88e3f09f638f2571cc6d198613ec660409b83d2026a539c6870575256e1368c3092871d146ca45bf8b7e32fa254c3e107050056254801491db192c2d485bf0f19222e33d91ee8127024c037487582e6067a38bc2b30e2d20ee09c84a2906f16b46064835915a18e487848298c862d123f4c59f0b4a096491347df84ae33ba3acc3130eb11be61e087c286fb47041be858e8def01ec43a46ed8e423272098c1311d3e091473b4131847208fc74241278262049a242c8ed001a121236fc4bb07fa449a121c4fb04851aae539826d16951aa63218645179d15c61ef83c1082e3f1404345459dd611aa299cdc716391466039854489571994244c28b1fc5) (ReplayFast.packedGroup 6 0x3bb43ed87b321b6144c2d587a3004a14041a59265002b3bb43ec87230fb61cb432686410512341c42682130c2a0afc07780148a03197c2f691530a012c060128b6c95ff16bc2d689f48faf43e48e687d6941b2b7450647d78fae49ca577c8cd113e2342567cacf128927964c1819b13a115963548564890f18f44f240d381a6121a43dc0c110f50a5e30f829682930f8c0a4437b83820dea569c3fd2495176e06485da837f16a40df4ad18316059247cc42507b51aa632f8cec888f19043544365888e0d9233fc33f11f10cce3218332808b08fc02244578c72115a14bc67f052d15ae130856a8f33033c949400b82e6002a0a4c17302910dee00e837a848f091c3cc4515851643f21a5c34b0a2a14ba4e5c8210b56237e4be88df0336272a567c94f0336233a54cc6630c762a6420849c393863032566ca7f0b7223fa565c17706492a6e1a491c08a4b14946fa4a99871615ca548cfc7089617ca519c9c9098e2752518c94b09922532517c7e50e8a1f843598271235a32fa4f2c28d0f020adc20844e789ce44bc8ef49c38cfa19e44b549a79386132c4d347658ce21f6c3d187dd0c823034199876490e324dc4be887112cd25b64aa89e5127a260c44f896c939b26d426689cc8f571eac4da49b9936e13444d34899913226e24f7c9b9099a2742279c4f3207d26ce4f78a909347268c4d94a2d937a13444d64a2992ee13444ba4a279936252a4d1c4d11345209e1f888268df71bec6588b3a93af35444eb49df9292133c4a749a9929613444a4444988920b524cac995144e16b451849958b5e16ec5ac43c3878628b42d78b84931f26a426589c4928f270426589a291d7113c16a489989a226a244bc62908b5222e26689d490e3083c42648598626439a429d033023517b627791be86230c442f68fe883db0da40f648298b6a16cc52047ff962e16ec51047d78a3e1f5a13fc0a504fd07b628d837103d91fee348850c8feb147453e4153a306054a2f1c5e321c51f9e16a851f083d1f5e29087808f63146c20f47ab89a226923d4c031003e07723b2c67d0ec91e96221848c83a307442d142e7888a0b9a3c6c4450c7d07b60f684c28f0304643c0445187aa11441eb4785911626ba3c0c113006517de1368fca8beb17dc2fa80bc8ecb19e4577475f90064942398d269139519be22685f28ba303cc08d44d78e6226321c2c11f13310c3662f87c0823f00940b4811f128e0e142478fbb0ff225743ec831f1ac9047e4a3802502d2266c4ae897313160a243268eed10a63f6c40c919709ae1f6c1f881730276327c08f872d0cde0c348c744d785123bb44298fdb1032465c3ed87e507e21cb43a2923d231e3f2c11c8764833319344298fdb1032135c0b983f10ba206643378790863f0c2c7778fad0d1a135418f8d368e571d7c39584d5063f055c18f4765819e3e521c2c025133505a60b48a8502d20e1455e416982d20c0c53b8a9e8deb45f411044278c863ea2108c3410ff5009610884910049084610888d509260092108c2110dea26644b9898f098e26343d883010cbe13bc34d421193320844213899084f30b0c13c869680d7143c106806a8e6f1e8439d8cda8e63132c4c44729822e3d1a37bc7e50e8a3d8a37ac48f00491bb608182b70065057e277815e8dd709bc3c646df814e3c6a352c55323891a7e32e85ef0d3d1a4605480b9034d1a168c185a48ce734446d582291b7919b62588db68c8f191c33683c1077a34aa336cea9078e34ba32bce19077a0f1c60f46479a623ae41e28eaa8adf36fc6d58205189d13c632f84f10add18d60c7848c8c1b035c04645458b7a39a2011c0230a89182e01186f68a67008c2994607804623aa187c023061d072e01181ca81ef008c07b428180460a022f9c0231eed17c601190d88583008c16045e580463e4a27ec0232259134e011921a8027008c00944c38046420a25bc02321d512d601191e088af008c5fb443f804645fa20fc0230d09104601190be880b008c8574401804645821a7c02321a10b6e0118f2085ab008c78440bd804602f2019c023006507b60118eea82b314a46fa402582b207b401242d38bc20eb416d88ad03a218cc162c257058507b627791c902bf197c67a41599316265c0ac815f03da00943758c9d058a2c142d886830f121c843d38a130b62075c35a8c4b0a620834584850f00d50b160ac815f004a1bac64e918b125a37042de926082b3265c0ac80250caa139c34d83010e6e16f44b98c09125907b64cb81ed02bb0b4c0ae8b4e83db009427789910b6205643758c9d092a1edc3e382c5169e2c040f68b60858b1bac0ac8991092a32742d88c790b7a1edc3e382d515fe0b1458142d5804a25740ac89910dd621bc1808c9d1902289c2d88c9d0f9e3eb4437830106b231f421b862f18ea0bea0f6c275080105664cc899702b226444c5815f0b6208420afc4cd131d056601289910b620b544ae86eb069e2c040ac815f09ce191c3258d050d362d942de83010bde112c8cd8b6682bf008c26184e709ee0eec252866b0fb61cb40af8a990cc2341434d830104be0c4c20f81ed23bd057e1448d070606465c7a980eb02be1bcc269434f804a257416a89910b620d3c27386470c96341434d85bd0602264c2f791d113290d3e27385b10cd61f84359834f128e115c4c9865d238e101420185bd030a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f441a4a65899227224dbd075167626da4ecc46913b110362068eba8adb15b409e8c108a532c0c53885b114c9074688c81d1006214a24c5c98b24fa26424ecc69d105d24f64ec8b45127910f61b8843c96c316c42dc893c96bf089c73c4b5598da2d5470540e181c202f25adc44d1955163e5ea858f15c1298e3c48c5918fa1e9c8dd40b38166298a2ffc0a7015217fa294c52916a12d5e33b8db2955b19dc33d8aac954b2f5c2e08bd890ef2d5c5ad8bce8a8b15144dd4449889225da436caa5206e0c1c1848a78900b21dc402886c909b16dc497459f8b4a21342cf4b5b86a20d545d84b5786a60d545cf440f9752103a489c6430c8a244a5aac3911c192cee20880b316752d4e3218c4883a30e348ed911901760742266c4cd18d92d46860859e875f00bc1d74b4f8aba1682575c67b0cfa2baa5a2c5b50b6224da59dc63b14c61042572c67b0cfa2b92582c67b0cfa2ba21d7c3af24d92bce0be8dea8c6b18dc31e81930c69298e1d585a4948b19f45794a3f948a16d42d985b1147d29165228a630b762eba522c5b70b722912581c5b50b722fb24ecc5b50b72276257fd075136d2bbe29e858286830a7c1a046638722391a140c663050215ca485c90b121e13644864acf88ea18fa565c46923d92a460eb8a34939f1554484478580aa1e12475cc3f1bea23aa1c7c9cf071e0e441ca8ec8939f3b0c66383931d8126de291866f917619bc0194983a232476c879496d872a0e4c74949698a46354a4a9c02f06f1103e5ca8b5d081e2e021bec5df06f923b6290853e871f33241c78ccc91d307242cb921090e321c4647489f9c5648442c148719cb60e4c72f4869801216820f2ccd903ca3382426c259043520de0298852905f014c1bc44cd899a383a403c53d0f0918567458e89072232a2304c6090c291e167b683788d3b00bc00f811a8cbb321c644838f1909185664c8c93071e3252304c609072a0e4c7324609968a39b22f6ccad071e32ba0d0c0c90341139e40384e719aa33022c7c20f14a1151626489c68a03102c5de44e7a3d20e3c65d44cd872a382a261c4b7080a4712243d06507721c243488c7a879715144ce4365925e132c49943338a0225d215ec7a30f6647046e2858e810344ac14084c2802b02044a98015092e0d9419982bd0102005408f8a2686cb02041e54333810219e460685af124d0af604089df010219e457f8c0c842726dc26689ce823f473408b83648103047c040864d0cd61f943a28486823f02044c040ef8cd61f6c3ee87a30665020608f80150272124c24b8213126224d4326866b0fb21c8c3ed8679010203bc49442138c9a19ac3ed872d0cf2139a077c72d0606341c61b816d0e5a19341448d0704260af407784391fb1162e28b85cd1cd115162d687848a03132c4bc44e78b5e227c9388fbc857f24c4266893484271934320884d0b1618520ccc5ad1409047e326811f057e066433587e10f5e1514109867912ee260c495920104de261c6eb865d080e139c8d28449899225e215fc11f057e15d4326866b0fc21ebc280897e857f0afc4be4199893a005208fc6790c9a17b408f8b23234a16bc495411f802a045c224811f033111266ab91091a71047e2d7811f10d20d961b587d706ca112423545ed8c9a17b459186790c1117b63268015022e19e42f686098df646922f6cd5722160d24689897c8a8b260c747897e833319e48d24015802a254c326866b0fca1d1400a8199090f121c181896a890f0c94136893a8333260400ac1990ce21f943a28015090e3d2c6ca8acf0602423c0bb4487802a249a1e5c927056225420ccc945002b00541e588d311ca3fc42d4864d0cd61f943a287e10d6609d447488cd11da18246ca819911c10f2e00a864d0cd61f943a287e10d660f2c2d484870a8a17b413a86090b7a3fac56545ed8cd2128a2a2c48f0cd20bc413e864d0cd61f6c39681ab04ea380c0cd8935113e33fa243c3cb002a09f433482f1125625cc137806d19510f2e00a864d0cd61f6c396896c8413146c6a94199860216f47024015802a0f2c243864d0cd61f6c3968aef0c9a19ac3ed872d0fc21c3c0cc826d113e25742ba806d041225a20ccc64d0cd613dc3f087af106620bc24789310a8a25040cc89288a8b15d449c85170a8a3faa243c3cb0c9a19ac3ed872d090e2bbc0cd864d0cd61f943a28c371e9624a21e5c0150c9a19ac3f087af079614042ba897e8a03145c0f48e690a9e16f47f58986879719a4251844307961f5c1b582a708d5121e49a889f12c910f61b48410879734e433c883712e9005600a88708697080c74340158c9a19e42d582bf1dda344c77c87db0fca0d243d987451f7a00541e5843d11f21094832839b0b1e16f430c82611efe035c8378acb214a02241a5869c887b075c21e43cb8a0249c200ac48f08aa19e42d582bf0c9a3be47de8d130692211c28092650796442c1d481130232121c54880148a033bb43f287450fb21c8c3268303240a07fc19243cba4c6075c50242bf8c9a19ac3ed87a3057e417a1a5d1df07950afe0eb892a844b083c2e68cda842716bc2d48a20823f16bc024c5ad1429005622186790c9a16ac6898fbd069211ac109864d1df2344c02486790b563ef477687db0f66436c28987e50e8a1e8c08f8acb0696005493282e70736309c1128928842719346898ef90092) (ReplayFast.packedGroup 6 0x10dc2258457156a26c4462833502aa04143dd884a82cb146c10a81f30516149424986611e8e0954375855d0a7e3fac6c8909c82bf073425b80ad03ed056612b815902be05947e1828b0aae4714251416584ae33e412b815902be0634104880324a209e40b2815904ae063413c8209031509e612b815f02b20a2c2ab91c484131984145851b0412214c41b81db0a7d06360c6815f02b2128c2ae8fea831b095c0ac815f03e6110c13c8aea82bf057c12b81590cc20ac47e191c90bce063431c851b20aa014402a829909450ac62c3825702be056428d828b054242dc646427984ae198414582090886415408c82b682cb2ad422389b114c21e243d3896313b624fc92689e682bf05940ac815f1f86128a0c6ce9508fe30f20afc25702b205940af84a30317198467e8feb211e17bc1808a610e6d059612b815905164714293852502ca1e048bb82a31fad059612b848f02b20a2c8e28527088625a40af85250cc243ec67e84f1031611ac55a8bd30d3600941a483010592161c0b286ed00f2211c1eb8407031a2fac45e88b91056224c3218502831b1d944e5872f0df505960d5816511ce2d940368a2118cd05965d681650eca1cbc69c416591be2084158887882bf095c14581590412146c3308b8b02b2095c14582090946095c14581591b3610ac180851b0a7e198422582090aea14947f585ef0966074c0af836f06262314582886082bf095c14581591b36112c7f585ef0cc243ec0c682090b7a146c29f83490aea09f421b815f130a24fc191895b11cd057e53586611609056612b866102b2057c13c81d5038245e47b79089015a02dc188908f21aa13bc0b2852905161f9c20f81331fde349a13cc25702be05642c2831103ee158487d82c7211e128a0afc15904ae198414591c5088607342b3891882b309e4153815904f216142518feb0546184c7eb41598b06095c0ac815f156a09e408c8113051647142c287d7096e201458c415984ae161413c8661051605648cc852b15ee160a3acc5b916a514ae14591c50a561e02189c033062614ca215c661158a063417442798b062e74251825719f209e42c28feb0bc2095c5ce8ba9156a469c428891084f3160c12b8cfd0b0a17ac1888759173a09e42518feb09d610942f08c7b069e07c213ccb9d0946095c67e858504f22e743ac90fb0cc23fac84784eb0b7a0c041648ae7085614340ca8ae51d2a14fc21b8349127a0c8e07d898513ce2c3c39f832304da24fa587c7790f66116c5cf8bc10b1e3bf2573c4eb034e2dda49ed08f060213ac330842b0a1a06543978ae5127a2fca572c6390aca2b9a49ece950a7e10dc1a48b0f0ef2116c4bb4529927a14a44d88ae497530a2c3f3841f06271984693813302ca0c4c1744b9d84ae110c14591c508d614e42c142b7856e3dd2517c5050c311cde2238a2f0a8a1cda5c5c8370a7d2bde28e883703f91cde4f48af70e6d0ac61588364968f2ad458cc847181a2182575c2570516159c12b90fb058e3fa234dc66105d211dc34d45678ace4222538c9db127e28844b7834713cd246687b8698922321844028c0c8eff24641ce891089e71dfc3a284f3168e16bc5114a399a322f52510c93f03ae276a3afc109192a07fc657473794da288c538867923c912b66ac8b491ab212b2118c2311eb63652375c111022a00ca34fc5b50dd5197e39b905e89e7365449f428596322d1c1ce8b2e809b013414242c385862e742dd8a4e858716d42d98a3884af197c12b82c315d6178444f438b8c9a0a248ca42578b0e0e2c12b8984895b09bc5114257871628842c2851b0cbe17bc3af921121e6095c2b9438b8b0a197c00a85230bde1d7c2b98587242243cc12bc4ad0716095c279831487170e2c2f78dc90a46197c34f847f187e17c40ed82c4895b0e2c2f784ac8997271c26589aa92c7258c6064af795ee32044c24b5383ae2d4a5c4c2f11fad2e1e19c8c76887b419c21e81fc970b18342a8861897073cf48d4821a95d700544c28a21927e09b44b78957182e279a4b6ca211aae469242ccb9b0b7616bc3588ba28ff716d46e045ed996625b42f64777889630fa384c66110b114a6223852915d615144f489db13c23bdc3bb448187721c243fd42c58c7610441b7853e8587120416282c2970321dc6dc469793762fa44e342c38bc21a5c1614b7d88ee100a57bc67d0cf22bda5bbcc430a1912062598f250d31063622784811f621a6a0c5c1650316063434d4aff95322bfa34bd07b0d2d2dd66188d4518d604f46ce44599876012c7d7808907aa02a461143cb8c82469433589b908b21f741e54b73802e35323f5c08901ae0d32311c6410fd646943be86230c962d825b8d27700c52d8e5248b628167353c059803296df066c49a4ae58b222b946064a2f945e19c2445c88b13792d864d8845d13692d1622484c923a62d14532ca6513792c163388641145f2c1422484c9145e474a582c7dd0eee19ec33e8b05158228bc5044af196c22bc25b4cd070bf23b9a578ca0b0b6a2bc24b1c67b0cfa258a13cc5e10cbe33c413c44c9926213244994a21944216d42dc8b3c944328842d88a1c8b3b0d242ce484d8d0221322fcc20d02ae17e2426c66b0fb64694673884c96cb26140cd89d2869b41b41a64b63976616ec5334b5d97222d741ce8b78968b19dc2da82710f6e3f2c9334b0389aa)) (q (ReplayFast.packedGroup 6 0x1f943a285f706d10c462db854d062203ba0f0c66903c10ebe12b89868717083483040ef8c8203bc310861f1f510dc654d910a86d324c4268892e862314b41884365888a0eba19ac63915a50c8e12588268627034478a40b180f602c2188c35906a62c02186cc83072238ea15bc6410a9a0adc3db41d389a20d440e942fb82661a8217cc0c70ae10bce2da85b314290b0e2dd8ba48513419c0fe87f50511012658a8049143d0aee28e85a50bc6484215bc67b14b9074e32081d30fb619ac30f8da283a71de40e942b181763d9a084c1090ebe321a14cc6391a010a261b8836909850886236850c8363199479281b1044212cc37a81cf1aaa120c92a41ef83de21a20d2c5e12421068e0d181a50581074e44b87b682b307cc0e98c8d158a04b487641018cd204042ba8d7f053219a409781010aea19c43f287450fb61de415d81590692146c14586411b3610dc144917516890a264e1845b09e905661a48299020215d4334812f0a36199415d828b0c82366c21b86710fb61f943bc874522ea2d140ac845b06de26dc0f989cf216e49541808ef50511056633887e50e8a1f6c3bc864115da2d14606845b05850406334812f0532040417d853f06923d1c08282bb05160ac40ac8fbb0fb61f943bc8745049a45d474a8497060226c421b87b908c22d8459085cd1b2a2932158c2990202056410a824d23060c04179921082b30a640808669025e0bec29f8f470692041415d8e95086e117c4de41018cd20adc0808d7f03fa14fc28f82bb025e128c47c8425090e1fac00d8cf282030a6415d82b703fa19a429f82b102b23eec3ed87790c92147c0978af9094631dc85a83cb062620144ca8b9b06a20be408081051c2228ec2d78ba2820314fc0808d2700ae12da17cc08d20da2e1215bc29905760be41888649056e3eec3ed877906460d9c334812f05160c32191c669025e2be41a48f3f170e0c8c225926c86470f2c189c85917361ac451d85ad14ad0566334812f02b229ac2a6431185320aec17c82b70cd204bc14586671ff60ac4186c4a306de10943f5853907ae45d424042b18cd204bc57c8a2d05610be6188851d0cd216141a482bb05320a2c7dd87db0fca1de43a2830d05f245cc8ba8e95086e0c4c22d9267089217dc264431385323a547dd87e50e8a0aec33484a308da14340ca8f450c3216f43dc8977060e3d2c503430d8b0a147418643118a3a0a6415d828b0cd204bc188917515da299460643118cd20a64340851d06920aec09786710fb61de474a843708b626f2186cda516a209e48ba914485f7148428f82eb1e8e095408886eb02be2dc217cc3cd0c2243ca15dc2bb1af20aec9018119022607f43eb86690a7e12dc402919f168e161215dc299051614e48e242b78cd21612158ca6f18190a6633481e1002a07f41a487d7025e0a641588fbb0fca1d1415b87db0ef2005428e86b102ee1ee42de88ad151627e42fb8a7a856f2a244fb85f714f10ac633481e10fae00540fe8349053204bc00a851d05623eec3f287450fb61de439686b102ee1ee42de85a1115a083491e8a091b2a2b02158cfbb0fca1d143ed872d002a21b43dc85bd0b42083491e8abf013a281a14cc669025e2564334812f0c9a19ac3f2874502ee25046ca89868513294c6ca8b2883d7419c00a41e183d60782116ca3f175a16dc2dc8a0513ea48f435b820d1c5629020f0c12f03c208b47dd81770fb61f643f287f90e5a1d1426a8289053226a45148d9506ca0c344944299825e05dc7dd87d9062e124c1788e3703ae0d94494831f124d0a264a3896713460c7c4a841e1845a153456686490cee21347dd87e50e8a28fc00a829905623eec3ec87230fb61cb43dc87f907e2180c32485890d6e0a2491e82bb041a0784715871b0b762eaa158c60f1b2a27ea14ccadb0b76282a116c22d1a66123c516422d92e219f45b191a5042f19344ac4199941a2b740cc41eb842e04bc0f5801502ee1ee43fc85bd09aa48440fe91a91706062c79f80b7089608b210bc12f03d628b414c813912e2256433e80150b121934144866b234a1f6c3ec87e50e5a1c8c3a282b707160be417d82bb11361b9c7d282171b2a0ac215bc8ff06060ac62dd8b1a85330054474831705e205dc10441eb8926005421e81fd159607aa13cd16d1b4d08b60b184c0841346cc71b420182fa23220f5c2f10551073630b8fd6837f498c4af418d84fa3f5a0c5d21121e6086c05d90e282cb393c7168201194d05663d58a2d113206fc4dc412f84ae05640b2812f042a47242ab846d1d2904be0ac8257049a0c040b285eb025e0854175849306220a2c38486610a2a164c8c191cb0d4200b40e68f470896058c9078bd3092e062c0c6842908a1063612b815905d6059424982150bd6093418085150b260c441458709239604bc33086a11e8e00b40b19183039a483c22584970316041421b8bad088e26c455a818d13b61eec3c48bd11a1629420c6c9b1156a188a0c5c44b1362041421b80bf025e04e48d488ed08520d2490b81f11eba424c236818b0d2e28e4279845a831726c455a86230316063457e8208831b07ac1338ddf1c7638fc28c8daa8317062c0c688c10413286c2d78b36831b08b41028ae31435062e0f5820504ce15bc6618cbd0a3231820b2c58704ae0a2c2c28159042a200c928812f092e0bac2498d9b02ca) (ReplayFast.packedGroup 6 0x84a140c2810e6215d44e682d38246289c59182bf24e209b46b14281934226c41698213024607849358579139a2c8c15f835b24e1048e4d089b10502273459182bf24e21e6c176865b063227bc2c083470f8e1f143e687b31dde1d140918ff31b2a084c4458301064e147422b886e86332c8c15f92710f360a044e689a1136215ec39881d706b60c64109843711150d1e4d089b10b7e32fc243821285032c8c15f89a1136209b493883a90f3615e4176827d0aee1cc40eb8e2f068e335c109852305011e6e935812f11161e2640885f68ed727944724231860e08c23b2c3cd085a126c1b9475f819241423aec53d06e515b647e89251f02241a25ec55d04ba45e21dfc4bd077d0cf619783c5067a3d04042437988c60de2001c56d00062dca3a8cebf198a0e4c75b47378b9e0e82397d073070e3abc2a48e588e3716d46e54709860e280a37dccb714251bb618b8e568dd70a84080469b84fa3942177c2ef20511a5e4088fd489a3134459e826f14391a161368a588cff16b463846618cd63eec330467b972e2c2c1838ad68cc3192c5c7443f81ca352a09bc43f026d03fe31f81c701fe134a314c57b025d189e5c68b970b9a2e42311c06100ee0f9c7cd461f986a04fc69d460f82723f42270c59709c107be32a847703de21ba2f7c2ed21f5179e51f8e2b175905860b0818a879319248d242358c8616ec3d1871d0f6e46ac1e482348bc7083435a42bd884a0af430c4091878e3c5c04845b3814e029418a41ef831e2df2062c0c51b75054e8c181ef02a516c681982d5053e2d6a2d3c3df077a1fca2ccc185030e21ba2c9c59304ea09bc50b4593949e09b4592427fa262094413f423184da08c2270cf4909c231e22bfcab318b515c63ae85970c3115be7bf861322623d222b3c751016e3c6200dc01b12a514de79b8c128a6b029485d452b814e41fa294c82510263d22292cd2d18320e4469545219a5a30641c98d308a33016c0308cbc8a2b35f461983911af50c361868e388a0734a469082f51a29140672d83ed1cc1040e0818d8089e7382446342fb89e6199c1458443238a04647b282fa89eb13cc02881d905f6107a279c28b055207640ed82fb0a6513461368f56898f27b44b7830713090a6631982988987173476d44b3a1ee42247a441e583ca2f9217dc6390a3e199c20282fb006507960f28393072a3b42149c66705250bce17987fe86f731741bd81f6864f14741934161896616640b090468977015401944878b7a120e28e88ac890316d42e391911b9511860e0815288bf148c4018b4e88af2b1425d86848797222409788cb112649dc18383cb10f910f60128b0c886f0b4c1d685a6863326c44d08681139a193c89087a11a063bbc8b48f4d0b7a173426a88350425005e32183550631000e0018017045635aa207d0b705c90ede23882dc85270a4c8de43af95660eda193c3ad0fd10c6653186270c52229429a43119c82390c1c9865c856f103c5f3850117290a3608d90fa85030eb43cd876b0b3e00747d742579ede0b92031d2770aae018a116c0b70172180210bc21715e6365a10bc17502f237420f0c66904ae078410b822d0502193433587e50e8a0c644f5428183c219a412b8958845b19a41d741e1850207847dd87e50e8a1f6c3248677002a0a34291866904ae085c296831112da08b47ea926515e209b415b428183c23eec3f287450fb6005414685230cd2095c10b86430a5a0a041168af10a9a123c5a242819f761f943a28217128a0a047b1895483c3005414685230cd2095c0f088ad0b7a05dc3dc431982ee3d8a188c21706320c42146c2170a5a19a42bf42818cd2095c0bb4217886e180c00a81e1087a38ac10681c905020a3410680150a4615043348257064e085c519866b0fb61cb422b8ee7142216e40eb918888af2ab467389fe864f00542c48fbb0fb61f643f28eef0e8a115c7ea822d0612203c612823f064e0fc40b985d7019e1efc136886510ce1b6a22bc6770632339c493428d9aae19a412b828d1662289410b867b0f950a366ab8fbb0a9a1f6c2dc872d124e48f450042819c562d0c29185df20ea10948b9821b003a00b4146867f050110f629686690b0510de00a81e1075a14b4334842b9686160a1b4cb69115a1ccc2de83688853148c1164359984a2c0c40742bd8b7a0af218cc319129d0d4e4e284c713a10c66263894c86233eec3ed867719ce15342d889fc845b3eec3ed872d0632348c91e41e18cd214b412b80ef03aa0c440f0822d0b2234cc4ef81771a723eec61787e5128628f2116c52d04590c46334812f03c216dc07781d5062234cc2c843118cd204bc0f080ef03aa16dc7dd87e50e8a16442678d3902ee365449a41e186220782116c669025e29247dd87db0e5a08b2188c48f062219a40978a2d06b10c462db80ef03aa3eec3ed87a30a6e0d4c4c540ef862204040778669025e27747dd87e512ce1d142fb8936879745dc4184369900230921b2c67714890c46080897d01df03bc0f0c95f0cd204bc4d68fbb0fca1d144ba85f7125d03be0f083cb01de0c44267872911ba19a40978d331f761f943a28d39037e20642fb8b6e81df16dc4e185b70cd204bc1b485b703c203bc1a48311233e0d94295910a8797123c188436995da30321acc5b70a9a03bc1ac89bc862319a4097831109a228b451489611f76))) (q (q (ReplayFast.packedGroup 6 0x31472f83e301be1dc43b68f9701fe18b400540019cc2000402e8e5d0132346c07fc0d71ca208fc11c8e631c9a20fc7eb40999cc2000402e8e5d018a397c1f180990d921b3c35f877501fe394406d81bb191d02667308001191e017472e82651ca2036c04c4265867e08fc11c8e631c9a0ab41dd82630f85026602e8e5d0132031472f83e301be02fc0dd86bb0d861e2c3ba841707760c520ddc0df04c901760628e5f07c6037c02e87710ede1afc3b081bb1ca2035c06d8d1b191e09962438bfc8377031472f823d047e395c7318265037612942588ad11bc1017606f80c51cbe02fc20b83c1077a346c72c80d71ca208fc1344001818a397c73083e301be017468d80d701aa323c728800101a603fc7318e5d0242169c72c4001991e37e40628e5f01be02fc243800081ff037c0628e5f017e105c1dd80fe8003016c3b8876d0d7e002c000806e81ff3c4c06f80c51cbe02fc20e80d30c06398c2ad91d50eee17fa02ec0c51cbe39841f180df017e01c423d8db100ba05f407f43159e260be625284dc84d304847314265824239620e3cc8f006e39440628e5f01be029c17c822708ae3f5a07fc79f0f221db4252841707760f047898e5c81bf037c06280a901fe156c19340ff81be031472f80bf015202840e38e6104ca396478783371a1a15044e7855f08f611bc6d8817d01fe394406d8df90d1e13ec4588d5d00a62a6207fc05d1cc2398c0628e5f017e029405380a10c0a03fc68d804f01aa10146fc83151cae435444a832281ff031472f8e630c0a08fc1308e6100ba0f9405f80a900e22adc19187931cae175c2c487df235e45c407f8fd684cb03140718e5e838f11cc06f40e3872a323a06fc0c510e1036619c82ad07660ddc72685890a7a06dc71140c5817e037c06c80dd1ca2346c6fc8c8f00e200dc02d81c71cc609a4062820500de388c1d4861101c6396c8d883590a7a207436385871c9a1d9411c8e5d07ce1b4a071c1c71cc6037c7288c8f01b2346c134861101ba37e41d482051c4602a405380a108e604842ad81b51cc2396423d8479223217f42c2858106560d0c6d88e5d0b120f141f485b1074235743b186e91ab5031613481c71cc6323c06e8df901b2346c06f8e51080e02fc05480a70d761af435f87470d8e038c1d482651aba0e6473080c502423964308855b036a44642fe832b1cba16241e283e907410316647805b2362140402980c51c9a10d480d8e228733323c01b850508e646c40298611085a0eec36680871c46089c29e83991c9912ee0908e5a86d320fc72640e381ba37e41d480e3097639741b48340897703746fc81c71cc60ea494580e286d303746fc83a9017e323c13486c10e061aec02d8069033a037c1338e5084cb1b0438186bd0d8e1aec02d8bff1802212481d8d3d2482067c0ce887b1c46133c1328e4d107e3f940348e5c81c7396c35d86e504d2071c7318c8f00b6036468d80df1ca20da41f385011cba11dc6d8889b024a3784071881a86d31aec3a686bf018a39341c19073242a0cac72c8e5d079a0ab2134c1c71cc6323c06c8d1b00e203746fc80df1ca21a3c0a08d5d01e211ec23b847108fa396c2808e6102e609a464780dd1bf21a3c09c81411aba11ec07891b1068f014c6b6426980b6037c05f80a11fae18443038997065609a48c241c7991e036468d803701ba02fc1a381c71cc212ec8d8836900de14c623b868e86d312ec72d83ef038e398406f8e51047e323c02d80d91a3601c406e8df9017e1aec1b4879f02da378225dc1c7068311cc73041c7868e037c728823f0b7a323c02d80d91a3601c406e8df9017e0fc40b987670da61e7c7cb86bf0d8e1bf423f91b10976071c6ae903b04da06720e3c0dd1bf205cc06c8d1b00e2323c1f880df1ca208fc1a3805b0ece1afc2de8f9708fe46c425d8fd70142014423d8db108de11e45fc81c701c60d0401944bb81ba121e23d868e88ff323c5fe868f08f61cbc72d44579e7a39321b4c6bb01be394411f8c8f00b6036468d807101ba37e405f83690f321e7c72b816f086f205c6d8436981be036468d80dd1bf23f5c35e86c7015202841f783eb1cb6397419f8a69077634f488c8f351aba11fc2aa90330c0d0d1e1a38e5b07de037c728823f191e016c06c8d1b00e203746fc80bf086e1b4c3638368886f03746fc83a982da05bc6f090bd1b610da67eb83598a7a01543d483770d5a0eec69e8d5c868f037c728823f01b2346c03880dd1bf202a405083371e6a11cc23d846f1cc236c434783f117f23f5c07181c709750c9e6478e5f10e20e547878e58863337e4647868f028240f46ae42bf8caa31e483d8698856b0eb418583190b7a20d42d184d5041a1a347e4923c85030c0c7dc8b688427196c14582ed056a39ca0d7c6530612171c6b341238b3206ba035c2bf02460a0439881e124d60da44f789a113620d1c035888b144e2c8c1938359042617342bc89cc86d30d1c2de806b111626844d885c70b8227346c28212868f2c8c035888b0246289c61282bf064f20043a2806b1116048c04e8a2686331944185868b0ffa1cb491e85f90f810b4e16a8100850301ac4458123144e26844d88b23050249ac00a851d06d249c2035c12f00d61cc4140c2d30aee2732035c9b1134204bc15f81d7050227bc1378123144e1a0459192711bfe3b14919853100d6) (ReplayFast.packedGroup 6 0x12d4730400b991e0654347847b0282357400580b7010f0004153827b1fad002e0a08d5d0272065434785310016021c078870508e203c400084c10116046c028906f1fad022e7308469091e12448d8812f1ac9021e0ca81411aba1a3c0c480f102c5002e145800b1a36065429881411aba1a3c09c831908f6140472d829f1c46028472c91b1065a0e0c3a786c72036208c72891fd1cbd00362348836801718ec31b81950282357434781390002012c145847b01160a7c42990f908d212448d8838480030294000800b010e003468d8c8f01ae39440488e61001637e40628e5f01be02fc05480991c9902a602d817309f60f8c03a823918520c4c381810a8133000405380fc810f04e41458318801b0244730800b1bf2031472f84fb07c6037c05f800d082e1dbc3638085006e323a006c0c51cbe0f1c72c80d5018a397c05483bb0782438c72e400b800202a405280a7069e036c68d8e510132002c36480a5014e02a41a78d1b191e00dc06a80c51cbe02fc85886f9010e396472e83bb21c5002e07f8d5d014a029c054834f1a36323c0488e6101be3e5c35f8bfd027a36c423d8e5b001a485400540ff80020a7c06d8fd681ab0244000863d098214d4000400b8016397204cc22b044e388c72681c5043502460628e5f0122396404c8c8f24b21aec3a68c0b08e6396a04cc477027240743474091818a397c04883e507c212ec73140918002031472f809108e611dc72d8db101aa323c4218f31013103f60e7821a81ab04e40008c8f027a3574050c0f5068d026644d8cf71bc1024672b80a10152029c04c8df90802394411e80911a36323c02d80710002037c05f847308ee396c6d8817b090a1b6c09e87571fae357490a81c501ea134c72e4099991e031402e8e5e8123031472f80d5191e37e402ec47301fa396a000c0991a36024472d8001191e03fc02e8df901be02fc0a48bfd027240720a4c0371fa5017605080a90002029c0488e5b013203fc6fc84011a36031472f83bb07820f1c02e8e5c81ff323c06280fd1cbd03666f092251cb90266048800101be02fc06b80d5191e14c404c8e59009e03647eb806f00723574234880681b3031472f80010122396c06a8531013239641f080df017e1aec361877501fe106420e83bb01b103f623b85db1b6103663a68711009e03546fc80d71ca2037c05f80d91cc603f472e813710e503f611f874d00c20e6c8f990d301fa15040cb91b9087a04de29e8fd681b3037c05480d9242a397207fc74d0002024406a8531013239646fc80d71ca2323c0628e5f1cb60f8403080df0c06181473180ff1cae413c2a08ac31fea118c8898e5c81ff0c8444687988133323c72d80df017e00f403786bb018a397c3a68c0a812311cc000c0a90002003472d808f88f211bc1084021867e23da006c0a5014e02a40628e5f1cc213ec6fc834f1a36036c0068e5d00420eec1e3805d9cb20ce44278fd68043003472e80a5014e02a40628e5f09f637e41a78d1b00e2323c02d80db1ca20f8c06f80210456089c7118e4d107e088c7318589047e181402287f709b641343b94021814a029c05480c51cbe13ec6fc834f1a36323c06d83e301be02fc3e186c90d9e3e5c3ba8fd70832180c60583871cb21504010400d818a397c27d8df901b6394405280a701520d3c68d8c8f07c6037c198800d0df21b247cb9214801b031472f83c101be02fc053822b044e388c72682230b120e843a3876d04de1062000ce610002396c0068d1b00ba37e406d800b038e3972005cc8f01b6394400580c51cbe0f8c06f80bf011e105c3b78fd70d8e1f0c1138368811f036c7288c8f00e201840628e5f07c6037c05f80a9014a02841dd83c7011e475472c8e4d0672438c11c83b30b12024438a8fa50e321afc3698ab717fa3f5c0bc8db1027201546f080f9026d024619c81b7109e388a02ec05d191d023e1dd83c7055a0ce472c405d82e6031472f83e301be02fc054805d0ee21e3c20b83bb07820f1c72e8e5905f2438a02ec19501be031472f80a501423e5c35f8bfd02721a3c0a083191aba03c43338471181612a472c832b00a611a4303828c801701840628e5f07c6037c05f8e6300ba394406d8df90016397419883c1082e090c3b8876f011e1d8439b400b9cc6017472880db1bf2018406f80c51cbe002c04887f10ee21db4047878b0baa0522048c05d1ca2036c6fc8173018a397c1f180df017e02a42e485cb0122396404787710f1e105c26f83bb094a438a047c0df1f2e4672005cc8f1bf205cc03880c51cbe0f8c06f80bf00163e6c35d876d1f2e2ff420b81410776357423f805308d2444202ec07100c2031472f83e301be02fc11f80d30eda1e7c01a825302fa395c21b8de0801b000472d80611cc2037c0628e5f01ae03547288df9001a397403b805d1cc608fc302831280bb397419880d51bf2035c7288c8f00c2031472f8e6107c6037c05f85bd00ba396404783bb082e090c3b7823d0ec2395c86290df1bc1017601e85a7077a1dc43b78243040a1d2c3b0823906be197c60a400d81aa37e40b980d71ca201840628e5f07c6037c05f805d082e107406983bb0c06398c07f8e4d047236ec0068f97013103fe156854b0ab22aca006c0d71ca2018405f80a9001a0cb43698e591f4a013c06c409981be031472f83e30705017606a8df900c2)) (q (ReplayFast.packedGroup 6 0x3cc41f0807f0042357400085db1136497437f8df91bc2395c73081cb077e0b6c12883bb1cc6403c728405d880e21c2022c4731cc201141fd91190002024478984a500ba397c245842f0aea123c1b9405d80423574005800107c611ec6d88201082a102c02e809881230fec1dd83cd07a2397c68d80c707c601740558db080bb01c40108d5d00160004072817d0d4e356c11b86e70c161b1c69e8df8808b323c23980211aba00e40058de1008a0eec1e683d11cbe02ac68d80c71b6201740424045a23e3c4a01ecc8f019200f4360870307e600042178043801613dc282819f02e6398201ec0c90042357401c83f30016000403791b108620ce442781cc806f00846ae83bb079e34f468d402f819e4032013d2591fce169a010c03d0142008472c805308d20cdc013900723c603d40489274804300040178c8f0142346c01b80c100e2016c01e80431cbe142c28283f51bf239840b980211cba0fa419783c5067a378403d80b10ed21b3c02286da816303cc72e839f094a059a022cd09046e098c05e91fd1ca1008601780431cbe00f41fa800b092a125c09780210516003c3764043807a323c02183e3068100f6000802f191e13dc0058e5b007a397c43883e1019a010c72c846901620eec20b87710d7e0112058c0431cb2033401784f70016000486791e31a360ce45fe8e5d0d860f047d1403d805e00f472c849708d2014c01785051cc2002c56585d102360f346f092391cba12c446d403d805e142c6fc8505191e03242808e5b00160e4401e806f0d761d348394043805e13dc0058042810f03040058bfd010e1b04730870310e902ae23d88708153398c11f8e50814b2ff40608fd2814300047c5408781a2002c01b8bfd0d7a1b043638703010a450c47183bb01b1010e92c86c30eea010a02ed0cb1135010e3f980010776010a022cbfd1f16346a017c05d008a396401780a101c646c40438e5f0af2426c24c869c8143002c46a849900b9022e00083bb078a38cc29585e51cb901760228e59005e002c2518f1f028e37e46478db1019200f40458603014201bc02e86bb0dca318c15581e113310286045802f1e3e37e425181471b62323c06480451cb2002c00080e32362397c1fa84730c22185c82d808f1cc2398c72883f1047e47c46f081150161017601e80c90016000403786bb0d7a1b0c3a686e50e921dd43ea801106be0eec02e8e5f20b6423472d850120e5017602e87f11cc1022e0228e59005e128c647803d1e3e37e406481471b6201ac082800b010e01bc35d86bd0dca1d2463187d5002203b42c3852d23f60d841dd845d085a1df472f87e31dda0ada043c0451cb2000407191b11e1a397a022c0451cb6323c04580a1029e051c6fc8db10bb6397c295808681432b2c045c08b008a396c0178c8f0142397c05583d31a360f3472e83e7066202941c48541015102ae0298499023502a62c285830c2e04da052cc8f018200dc1dd82cb0e9d02860228e5b00160e4c0508df900ba176c7308db109f6051c48640a18016011472d88431e62014c017800b000221746f0889b028a36c204cd0cf1a35022e0788db101e63784005889b0dce1b1c0178f3f0776006c0228e5b01163c7c6fc8c8f0192176c72f83d3204e346a045c6590a7240ca022c053005e401c19b8375077601146f08027005a03d40788db10116024628d88ba81170cdc0059119071a438482489831cba02ec1ee8e61113612c43738761074608748d74027804e014c803833706ea00041698f8b24ea15dc2ba84ad0d35009e0298337200e00a403e8027229a419c7958e4d0aee085400a84f2808b00bc029900701e601ec25b833708222422017c02f1cbe022c1dd80448117124c0178e5f08d23964071845500162434647803d24b21aec35e86e50e922c741ae83631cb60044296802508e6243c23d8e6109b604946d8404588d239640008043878e0c7468d402f8016000401784690086416c216842f211a398487491b1092617ac4854043805e00041f9842e805f0eec22a8469022e06ac72c8c8f1bf200bc8d883f5053a023a017c0c9007a002c03786bb0d7a1b943a48b1d06ba396c008847b0faa36c2005c00b1bf204e4017901f1cbd00be0058df9027200040d3800b1bf2060c6d8802f191e04f47ae8d5c805f00bc72c80451b62024405580b9191e04f46ae805308d2010c19b882f1e6a0e34237851b0be1010e0178e59008a323c6d8813d1aba11a40058df9012206046f080eb030a395c0c38e61008602ac045816b0172346c0638071080e300472d88710132397419c882f0a72447c8b88589168239342cd8e6321aa30f41258687171e3e3c5bd8b6d0a8e150c15784a7095e18c204cc3c10cd902460058df9027200040d34045801637e409c80010da1010e0008139005e3964647800b1bf23f5c29e89d91aba04f43688db0805f038c0178139001642846fc402f991e346c72880430e96323c7288d1b005e010e1e386c90ec61dc43e186cd1842089c7118e631c9a070c41f8259043a39742c492aa805f394464783c7008601c47cb8fd701223574028802f0132396c23d805b1b6202840228e63036a0d0c14f8908814305f41a040999aba04e458e8455023500be6ae805b005e03c40798db11bc205d40228e63036a302c72d4091827a36c4605847b1cb5022e1f283e31cc6) (ReplayFast.packedGroup 6 0x2f343288d67246616f4106820f24222f1a009c5b90b6a2f0c5e480130af62f2a009c5b5179216ec5cc85af178e16e45e1800b154219341368aa115be0c0c91983250502083439e81a524223bbc5e685bd0d11002e56f800b115222ac035867d00262f242da8271004e2f2c32091a5167e15348ec87fb222e192c194830507ca479c91b402780262f2413885b50cfa01ac176827d180632043db8301060e1f1c5e68bb71fd1004e33e801300d615ec2bc8bc3178a0086288875880272f2c09787891799002e03586790b5e004c0058adf0af615e45e1835b1789002e56f88a900d62f24010800b17950086138820f0b5e19e432087c90f9e1a0c38f91a5167e445c2e185c51f5a1cec39086210c4a0ca42ca823305fe010489b401397960f240978bcc80172f24138820f0b1209f4109400784da0c246b34001991e00440138df9000e397403b80211aba002c00080131cb200dc73083e9006a0e5472f847b07ea142c6d8843301ca05f403f86170d4e032c7284035806e39840098e59004235746478011004e37e40058001006a3cc4360925921ae397c06583f50a1641f47284013804235746478011000e397400580010242398c0098e5f08e611ec7308db101ca05f46c38237047e09ec7284013802200041fa803d20b6004c218403d80220eec01e847b1b6100f6000801124be346c0038e5d0242398c1f58c8f004e37e40218e610a1200f2021cc8f018200846ae8039001605f435140119cb6001c72e80211aba002c0088e5f191e21c401c80cd00b900460138df90a16009c6fc8011030600040a581a8806f009c6fc81870002141c0d640119b62396c0038e5d004235740058c8f007200440219214802300dc0108d5d191e00e40088db101ca001c72e8e5b06620f9c03080271bf201dc00588710a1604a4731803d1cc205f437f905d0dce1bbc0d987610eae0e841c48589235e173c35380cb1aee394201ec0271bf2002c00080451e3a0f4c03f8d1b018247c40374037804235746478db1000e397472d83e7001639648d88086802300846ae8db101ca001c72e8e5b07ce009c6fc800b00020eec01b8e5f007a39648d88011008a3982043c04720e6010e3a987571e621b0c0498d5a807b36c401b8e5f0776396c01e80431a350116284908c8087323c06080211aba03940038e5d07ce009c6fc807700160004285842d211a39840be807f0d4d00f602180378776001c72e80271bf20f041de8d1b11f63962013c03d008a346c0138e59009e00040444027807a00dc72f84fb000e39740058026810b0f14349407f8c2e1844054403d806e05cc0108d5d001601fc6d891290dd21c0401e8237012a021a01ec03700fe36c40108d5d01ca001c72e83e902e601dc005803d0d4d01fe0458de1244611ec72d808b1bc202140038e5d0662323c064805b006e0fa40b9807700161d7c31186d30db613dc7cb87610f2a0e243e983a509c60eec2e6807f085902160c4807b000208dc05e83f91cc608fc042408b991e03240108d5d00b6001c72e803707d205cc03b800b0962087c7c386f30dae1bf411b8087833a099c042d0971ca1010e80a8e5e806f3984239803710e200dc7308473236239841fb8505000210bc21983bb000e39742398e5b06620f9c0108d5d07a6346c69e86c50e8e0e8400386170c223f5c40e91ae806f00dc730403d8192323a013c027191d00de2398e5b000e39740108d5d08ee48540458db0800f001c01b8340800f021468d80431bf200846ae8045000e3964023800b007a0eec64791b1014900de0218df902e6021468d80211aba01141f980c30016000423d80351b621b9c45886c709ee00dc2174085810e0f3c042408b9e6644a2021c0431a3602141f983cf0da9021672f80071cb2002c04286bb24b2323a042c0071cb21d343728c0b1cb611cc01a8e608087323c06080211aba001c72c80470016011428580432362022c0524043808a00846ae80071cb2011c490847307763984021808480231bfc377875720e5001e00380111a35021e000808c80ff1844731406f90ba378202ec44100dd004e64781cd00b613dc00580550a7a004c30b8423084a184472883772032398c11f83391cb644541f788090daa14146fc8e6102e61d7a009c53d00260dcc24d858680270eec1e98d1b018200846ae8039010a1b2c3818012808b397c0108d5d007e002c647881f1cb2011405283c100223972022ce5f0016323c40f8e59018e21c402284731cba39848a180438d921ba401ac0211aba002c23d90091b61004e28580431bf1001e0008006802300846ae800b00220114239847b1cc236c40be8d5b1e621b045fe8c8e8023004472f83f3079a00f436a8df88023323c063805d1cb60f840108d5d007e0ce4005884300de1b8c7c386bb0d7a1b0c3a686c70eea0e0c00880911b6211dc73080351bf2004c6f08179105a41a40428455094a0eec6748da506e6362c0c5403589f6021a009c3391cb60174063800b0042357401f806f0d861dd41f086bb0e9a0e0c00880911b62062423b8e6108e20184038807f0002052c8a9809907fe02f40098237006a395a04cce5b07c2002c0108d5d007e031c03786bb00c201c473180991cae092c01a4099801600846ae803f018e01bc36187750d7e42a416e8e510a72034c3b3802509b6243a048c00b1086)))) (q (q (q (ReplayFast.packedGroup 6 0x7a41248e8b1f36053437481511b8610fc6b940699d3e39dc2c68068806f021402d807f0c2e01340208cb50aea004430180371c3a387c7108077015a08fc10282030db237cc6fe87931ede460c70a8e010d0e176201bc085008232d402285750af6004402180371db208141018e491cde3dbc7658321050900de042807f008232d4021857b008a15d4044813909ee02b401b80918122080c7354091a3063a0c6148703034208141908e451ede3b1a01bc05b027213dc03b8205040602447258e711ede00dc1424091847e1d7a042c07f0c2e010465a8407008a022409c848f0aea15ec008804309ee31cc6708ce319ba2d74034858d194a460c084853d010a334a034cbb917be2f541a88396809b02c463980cf195d0116008807f009a01a402286110c2e02ac04880b18196032470340ab81560fa41f88eda81573b641f58ede8123010c0808069008a02c430b804d00b6022409c8575002201fc27b80ab0122387c7378e9d1ede3b2c0b883210f321bf40d040ab8086040403480450162013403f80110112184430b8041015602b470f817102de3ad47658ddb05920052058c07100ee48fc69a40ab840602ac1248e9e815b01fc0b9817902fe05f46ee8e151b4203e477940ab8272080c7458151029a00546b98dc305564a02048c4f700fe010c00880890272040429e804d00d201143088617012215d405591830d2a04c491f82eb015902ae02d8e6b1bfa394c7388173047e434c37e81a1247e09b48638d1c8123016c7678ed11d26385c76980cf02e608fc86986fd03420c847608ea71f123522034c043008231a2026c043008231a403f8c73002233840b98043020214f466985750082180c27b8cdd012201dc03486170c2636bc026918119be338c6528c1d0cae32540638245015501a6008809119ba040429e8cd319c201fc639860309ee32bc06780b119be18641de84bd083632543b6805f047601a2058c0430202337403f8c730022338429e8cd3011204e427b808582e648fc60e8085054e30e2044c01100fe143403f857b0162199c1788e0d197a02dc6e6813f0aea010c0208cb50c2e3ac474580890406040434a8000816300442bd80b71d5a15d40218041091a0ebc226844f008a18447f580b102020b4c00a82a124ee440205bc57b08fa15d4008804300fe01042868b77196a184405881010a760a6c85b40b193c2279c4f6808b098502b66968eb10a32383475a8e7d1d163a9c1f481732279022e4f389c7073a26aa044c77f12450116008807f0a1900de71083211d9900460218041008a15d42758495002201fc282848f006e02dc8ad808913c2132c11084750dea022c74082a102c9022e0208043092a291c24784eb09aa2fbc2c7864f0c8a2d5a01bc5050c3213ac020857509d2180412e90e500fe125404581011fae0a5424b8477054600da045c4eb09d2010402285750a0a186424a853b0a7a439420f801515762664239838e808b010427591770aea022c5174011802202b40148041092a13ac2ba81f7008a040414d82a124ee3e840f540459186232c2e688c68023010c02280b1017200442ba8571049e0bec1bd4011808a010c044857b017202c42ba89e10082375423980110a923acc758860d1a5a0f044d540b9808a15ec058848f09da04bc2ba8043016e125c178828b0cce11dc62382e8816f093c1bd40b18c2e0112044c1010082005429d841e808b16f451740438c5201fc63d8575084a010405880430112011400f83fd011a0ee2058c07f084a31ec020808d074d02be1078230809301242a689868157017c35740a5814a278203fc57b092e01fa050d09b1e220282052c627172e2c2c93f8ad681430d0c29f409998b62eec28f853e80ff428403f408b815a02bc300407f80fe142c30c407f8aea04bc020834d045a069a020c07f084a022c30c804101320bdc1eb859b0a7a15d41b3836f06d6419c0d1857b0b7a46340ca851d20ce104408090b713c202843338837014a02a6001893e814b2494327856c814323a45c44099808201fc28e853f204a23e2045c04100fe147421291731e890106045851d00fe01047d380d70a7e0dbc044404180fe23e403f83670a3a10948338040811701fc63d84250a3a45cc8338277011613b4070408b80fe1474045853f084a31ec8b983d10b4a088423a9226811701fc212851d20ce14f483283ab00830104045409584da25ca049c1011331024667083e919b90236272850c811714341108ace80ff01fc2ba851d08c2419c20f81d90762074429e8279001f0c5c24b90290002021c0b4800f1366139c03686110025021e1a58cb880ff12541d88101010e0c5c55d88e9092e01fa043c51d0a7e0a2c8ba91c5057646a40b0407f85e20822037c3070c921ee433588190ff21f940ca84d50e8a15d463d806f0bee290c2e68a4080df16b42dd893a80bb283c53a8307144501161eb8da90087035c8d14041851e0b54162403d83d2000201bc8e7006e131c30f4037828204ec2638c50806b04bc5f84027a132152490687548027481c662400b94962c7c01a800b15422b7c181806b0cfa009c5e186430026349201ac01300162a8456f83030cfa01ac5e586411a49009e0058aa115be0c0c33e806b04da009c2bd8bc9190248cc192861b041a083c3a08bc70e4e494489a9204804f002c5508adf0606) (ReplayFast.packedGroup 6 0xdc0ea80bf052e00142db8941126a192426791a4817f24dc00283650b760eec69f86410f6e1f6c0028fbb13b902f6188865d072a198a05cc0810b0502c65b288e6815f42dc880409b8616026a050c53d22a1022633b8480804b161c2c185df113d0016020812f0932001200bc99704de37ea002c0af2052005c057812f016215dc01280a1000a23440d580890ed6104c46988cf06063aec01e4089818e000463682030112380a00bc0af025e02c400b8577004a01b462780c7000215040508005017233042098409082a091c65c85b302461dac63640b9816204bc27880af018e005c0028655037a14dc21d84330806351c7eb80a708da0a7c56182be816302c405e40278492009a058c0af025e14a400280b105360632058c00504fa02bc09785291fae04bc32a853b0c7e23ac2368c7f10dd02be002812f05da02bc05c857704fa030487d40af825e0bb414580050caa160401280af016213c404784e70a6e10ec5aa80b70c290286002812f014202fc06282ed16722414012806d04fa286c1378ca8818b04bc064852901420312064c12f0cea028405f88dd018e2a3400280170002009403680c91fae313c2b3827f0e2d0326050812f11ba02fc012806d018e2a3400080171666224432a8c4f056632e4248800b06aa32ec687805522a216cc54c86350be9031e270812e817f02fc2bb812e817f02fc050812f0a5203165468b3503d219d400040bf8112031409740a1800a09f405f812f01420316176828b0aee02e415480c19fae04bc32a84b31eca11942b040b9825e0bb42bb828b0caa076429d84b3081d02860d5812f018214a40f780bf000a19d47eb81d5014202e40238dbf027e380a060c12f0aee02fe09788dd004a01b400280bf04fa011a05fc005017102f60028580817309d41368a5e816f1dac137803c811309f4002c12f0cea001201ec8cd16de24aa00bc1ef025d001609786550af600142bc8491016d00160028407025e02242738017025e15ec2bc856508e61aa423d838d08de125424884991d2a31e434e8cfd00d606ac2f08ab51a8e245c4688913120224540ad88ee802f0014203812f0af615e40448655007a220c2b2847308de125424c8e9518f247ac141856f0bc23f5c0ea81ab08aa01ac26688df1396005a01ec455025e15ec2bc8655007a02de058856f016e14a47eb40b7825e15ec3c240b18516114c8a885ee807b04bc002840709ce0222002c12f09320014097861118f2185c2bd85790caa02b4294803d1fae02bc3c240ad851611b423b86a0807b04bc002861118f23d240c98fab0af211cc30b80890a5211dc056803d0e26367c922806d18da32a46278cbd0632004c0b7823f019e0fbc57a88571f3900f6097861118f215e423986170af6022405780b111b200f448f40b18c2a00041018cba815b04bc002861118f2141426a857b011202b447a88f3015e01ac47784ef09fe0d5477888f0815f124409740ad825e184463c84770af214a47a481931f561414239857b011202b46cf835509222a8c0368012815b2a3c557819b16a900160978089000a02b423984e6815b00140978089116e02b4145808f09cd02b6097857918f2184c2948e8d0002080c6604005825e15ec32a800508d20a7422940ab84da01b40cd820b0e1a3d2a050c8f30af615dc48e891b0ca607a44828275040e1c2c391920512c902662d780ae81231ec427a40078ca2001a017c171005d023619d8378807f146c0af4039807200fa045c63d02b102262bd8024810b0bb4177407f84fa3a1a03bc72d071501be30d8d6680d319ac3ed87e10e3a1acc77280a3197d0186101800080b7142c29b40499b2a1eb439f40478cea32a2022c2ed0cb60a2c22991510551010e5f88307169100fe01f80471835010624a812e806f0eec077401184ea493a007c57b025e003c0088037238615d4021807f0082023485a80990a76107c34a400f802200dc8e18575008601fc020808d216a185c62b8bbb013214ec20f800e806f112c008c043008200dc00889a70c522f840248c0d14de01bc0cc40118af604bc01b848f0aea010c008899d136a26bc02d89bc8023010c01b80110aea01143be87e3009b3eec7af89e2808b04040ea8045009a0d444cd898d1326016e1ce8c0f0cfd013619686790c82018442289ad176a267c4c489a50b9a10e41c08f5f06ae0e4428b8e110f7209ac3ed87e10fc60c040bf87d10e1e1ebc378828701d2162c2a7894903be079c0f18667092e0ba47c1820b11ae04740678142808b0114358899e808b16b435881d3131900de24785750af6010c02089e1006e279c4d589991376271c04583510cfe1dec3da40378af618a44f64011802201fc01b80450c2e1432022c0450aea186421180a10536023a022c01100fe184428640378022010c020803707ba0ed405586111dae3ba41ef8edc806f15ec2ba804513c2022409c848f0022010c03f8041006e184c308804d00b601dc5ae80690bda02140f284e70c1202b40a68151040608ec0f48c55250230e2042c575097a46a484440698a7a3694844810880b701fc01b86130086010486e8089027215d400884f71d32337470e8ed9015a024201bc01100fe14342bd8575008a27840448139091e0044021807f0082101c65a8617009a021402d80371d323a7474f807716ba02b403491831ca6)) (q (ReplayFast.packedGroup 6 0x432015c4e7203e00146a388cd11a609b430a9167212e093c16f401d801a0a9c00e8009003e139c002802f16aa1fb436f902f05be12ac015402f8012007c28a800d09ce415c01c8525003a04e40ca8155217a04b40178d3d0d921b8408380e70067379c6f2839118c100be06184e7000a0eec019852b0dc2425c79e831b0d921c0430a8083005e2d7a00ec1390012007c273800d09ee142c2828b55003a055428a90bd017e415c292803900771a4c01980c31ae900ce087810706a2039c6f2403189ce425c79e8615044e39ea00ec2a70019006e2c1800f0b090036004801f09ce003400d801d006200cc21285868067007400d800d00120a2c87d80ef11ce0f2c0368cbb170204640898465017100c60d5803b16a900760068009003e139c87d865b003a15e430b80ad1166124424a828d0096031a00ec01b001a002400f830d09ce09f402d861516aa134405b849b040a47dc2c9401b801a002400f84e721f607f429f851b0a3e0a643f68a8116aa116400d857b092a10b200dc10100e635fa006c00921f6051c24c800d1afe14fc2ba8298801b002400f828b09ce09547d790fb028e1ca418680050b06161c30b84ab191a185493b81f30aae03241ec820501de21dc65d40098012003400d800d003a01540ee8785093e02341488582803b0024006853d0037051c7a3400d80360034004801d0a3602d200ec51b0cca0a2c6cd801d0a7a0aa200ec467106d006e00686650012007c14580050036007487d805301e2114c233863f00c6020200ec01f0012003400d82ed059a161c00e855300621a448ab8619084200cc1b94031801200341768587051619947fd801d0aa6148c2878639069200140188bbb0c3242f413087bd09aa275c53886710fb61e8c297896712fa350c4ee4031801a0bb42c3828b0cca3fec01883730e6a10942514031803e0024006801b059a0bb42c380310c2e032c019c48f00760a52018c28b003e0024006801b003a154c29185270a1e18e417685870692001430c8133091e2be46bb917701020db42f380ef13b63504213401d85160034332801f00120b347fd82ed0b0e18fc2b98611003a118c39a401d85da161c00f8009059a003433285730bbe17a41458ffb22ea0ee200dc0550cca0a2c05086a51aaa0772006c01b0b02006c2c2853d0a72196c00685ee8037002400d801d0af6003c7f6401b803600762c184910089006e004828b0a7a15ec29c800f05520b4401f863e80130a2c004801d05da00c400d85830b0a040429c800f11ce471441d401b803a0a8c332801f05160014019916722ae45dc7bf827d24aa2fec2ba861306fa200c2ab801b0c7d00ee02780b080373fec231801b06e611440b1833522e100ce01980310cca00741768009003e001401d82c7219a3fdc02e88e716ea12b41be81b10151017600290cd1fee49dc08080ef0b0e0164027829480b331ec16d8fb6809f00f401b88de807700cc018828b0cca00741768009000a4954401855d0aae117c31f803b0c322eec00180ef084a00fe23184a28007239c001805d14da01b46688ccb0b1a328a01dc031100600cc00e82ed0012161c08080a911cd00ce145800500f2013c02c90cd24aa07cc2ab853280630a8400ec0090516001400e8665191a0b8c0f992770066019401880a080673fec15480530f02214c019851b003500c60f682d6803b0a2c8808009051600742c1858515de003c38382a8803b0a64145865b05ca43dc7b7801d055211a442940098cce0022015c14f0a163d1c36f917880131224175828b05ca096c0029277003e43341588c2d205e366410b8155022e014c22981111ff600fc16a80330c7e022c8b3880300b206cc01584a10af600240a984330ea21484066893b1dc62502015c04905d6040400f85190272278449f8d21115e03343398c111a2a0dfc68b803b01d6417200fc0db0686007c145802b006214ca06dc00501b60ac4145808e81b7199c145847b08de0ba406d838d01760a0a06dc28b08f624242b4925481b319bc28d81dc81af001418b40d584de09d450c40d38026446487940d1800a2722066cd210ad608a471740cb81ba4162062c0ef170101d64f489e70b8227b2039c00f016101c61138ca0809301245f980d10e5a032c38e883d00e201cc8db886680e70014396883d00e601d417e80cd018a21fa065c83d00e601d406540d18e3a20f4024807100ea04040ea8005019a08bc43340cd8e5a1c7441e807300e201d417e822f10fd032e443800505fa22fa064c66520660d1401940c580e601d413681d7117e221c17e86b91f95012641e800510c620cc136807100ea031442d85b500920c1c41c40c5907a20cc42f80710af615e442a88570a220b3a060c65b093212542488045018a0a2c74a8a7d015e0edc060819105ca4aa414640c5853211ec06240c783562d54292830d0c2a08ac01e40c5835623843078b551325030614580af076e095a05fc16d02e637aa01bc1e1006e02fc00285b90516075c64b89e30cca1644519878d0a1e086201bcfbb0fb61e8c2dc86490cee469405f852d006e03044ba8d57196e46ac2ce898081833eec3f287450fb61e8c32480bf0bee32dc8d59265037e16744b540bf80d616e40eb8590806f030401b81d5017e0a5c00280c512f627541368fbb046a1f6a062c03703aa16dc26785908183) (ReplayFast.packedGroup 6 0x3a841c88cb8802f009c0188021002e15e44c940178006001418b8169002e01fa018c085004d00860188027006e00842bd8997007209c4019827d011200ee33a8c028073009c010857b132e00dc0028a370e122202010c03113223274010892c806f00dc4c88a13006232740104037800a2c34013857b132e000c542809b157900ce0028003161a2a7c51b826d1ac62b62018c027092a00ae248806a8053000c00a40278006009c00a802b005100be38d80a30d6900ae0138003020207540158a13150a193401789970d3e3bb42de87db24221c742f1402f804e000c0158a85000a2c342ba8b070d6e2af2015c0270202075400280030056265c2ba86610fca1d14496802f14ee0072017cd95125900ae0178fbb00561bda017c10103aa00140018a37153e1934034402b820207540018649061201a44f9402980060e12013ca35000a000c5cb8b0b153a09b4003809d0b7a1cfc3968ad7070a48cc04f820d24222e42012c92703d224e200fc00502ed00764f189591c4e3f347af401b89b2259200cc00303c1004e0248ab6801b012436d40098d5609bc13a8a248007003400180091322006400982ed000a2c345858b090c921bea006c01305da00242c380031322006417588d5000a00345c98b9115aa327c1838b7f10321fe40ca84d5091e31ec5b3857d16b10036001801f003a09b4501801305da0024001899100320014006800300260bac46a801f00363a6c00e8261001226442d58c9d1f760f243ed8025091e33ea012c0031322004c176858700d60af40ae401f800600244c8851300260bb40028b97043228da00ec00300363f2c4ae401b80260bb400180091322006400287410fba3eec00640098012006400982ed000600142ba8997003604045858b970cf62e4413a85a90b8207e200dc0090a360064001800503aa107c442888f114621ac04c88a080130064001801305d6235417680050b06006c67d80a50202000c00982ed00360bac46a858300323274145800503aa14ec00491c5083e1904035888f10d649e4645889c8033004c150800300260bb464e828b000a0064291896922ea00744cb8587002e04045858a350cf62dac5bc85b50c8a455200ec0190516199c4e7837c8033004c17582ed0b06006c14484a28027007400c80030516007c012801300a2070406c8f6e80270064012825b05b2000c00f801d0cce004c1458005056240bc6cc8027022a023c88280f703e6024c2c1402791aa023c24687a50c7220dc2518d7f0a7e367c63d80c4804b000c00f801d0cce0064009828b2202093409a813302c6200c013802504fa455c849809717f6184c8ba91c50b4207c45e9883701de191c4d540258032200c0018025157a1e1c01482051c5238dc17a8dde804f01443f38f00804b000c00c8803004a09b44964025800600a44ae401f800a01ec03e9277110a223c435917704da00a200ec00310820a2c154809105ae0a2c00c880305520704333801300ca1f9c2c187a91eaa00942ab801f22ea30ea00cc01300060a2c0028667042a0a4c17088d524ee006415487e7101a459c86689910b0e00947fb801f001a016400e40198516199c1708005054e459c7eb40138cb60a2c002801322ce0b8404b80ae8027000c01580191322196c1458005005e0ac4866803103ae009c00b826d0af203045868abd0f2e1e8439d8225161207440098f6f1006096c8e590fb0ad63dcc68b401385ca004c0004027800600ac4c8803103ae0014017865b05160aac7178ca9004e0b946df8f6f04b63c0425e85410ac60c6c81780511d223a2c0b58815024d009e0158003132200c40eb8e2f0f520b5c002802f219a0ac400c865b05160b640c79091000243b412f8e731d2206e40198f031d220aac7458d55004e13f41968e8880670e3406085491d1500c6001892c8027063c10182c1002500be32d800305160b8c1708803125a42f44ae80950053378c73982f51d0d0066002807b005201f400c807924ee2214435917703ba140a015c0030af6005c13e8495093223540d58cfb1c05007e00189910786075400f85911331007e001815d09ae1ce43328582803b00dc5158a371426327c501400d952200265858b97172228d404c8ad680070034151800d0542000c31986650061000e004802b001a0bb4017855100ae00140778241003a141400f828b000600c431c850f08d603ec4598861096e36044ed89d71702109a018c00d05da002429f8582800700ac00682ed05d600bc2a880ef0012007c14580051afe184430b837d036215fc01886390ae60b34163800280630024015800d05da00bc2a8805701de0074282801f051622cc43085f2805f0074015800d05da002445a402b801a0bb4175801d0012007c14580051afe003c2c1866506fa00ac1ed83d5005e18648b390a10eb60ba423b850c805f2b0c2258c6e805702f40778a7104c218642ae81ff0c11007600682ed05d6002425184431015003600682a7003a002400f84e70a320034002851520ae149401c901f16aa00ac85e8033005e00f46678031014e02ec11b852b08660eec62085790af635c406085d30c220e0475b40318a4a139c79e9097006222bc30a839100e100be01984e70a3213dc28280bf0076050465d8cbd19860fb401782371e7a425c65082390c2900be02480e701861e7c6b886dd06a2))) (q (q (ReplayFast.packedGroup 6 0x24007804f008a010401b80030046001c00c404780a200cc02381d7006d01462968587009e01441d6842a808f010401080370132008a020c03b00820072022c03b00a201042de848300bd00ee022803b0071011602c8047008a01ac1b580670066111488380630d0215d401082e700ae0e6c68f8307004500ee02c806b008a011c031836b00ce00cc2e080630d02000c01d802318a6006202cc00900c6011403580470042000c01180190e560ad418f805900661e8408b837080d316bc01b403b800a007402c8003007600dc011867704da00648fa809d09f21cfc3db86450926004a032c5b5006d018e002801c801300244ed405f801201d202ec00911cd016e00489aa808700240214059801202c201ac0090069015e00489e080ab00246ac405380122a92028c0090a89013e00480fa809b002455d404b80122a0a024c009164d011e0048d60808b00246a0403f80122b2201ec009169100ee00489d2807300244f44037801224fa019c00913cd00c60048a94805f0024511402b80122d32014c00917b1009e0048afa804b0024570402380122612010c00912dd007600489ec803300244ab4013801226ea006c00917ad002e25f80148013000c009810103b200a40f58669002e002c474853d001215d400781d1001a184430b921100320bc40d580010c2a2d547e8820301a5006608f852b043500360ed81d90046005c15284e68013004c00580290cd2005c2c28009001a00644f88005144a10a45004019800a00c433587e10d661f6c38e810103aa00ba006c017002600a400586690b0a00240f5810103b60764474802504fa04043348275003900260f5810103b6076447480250a8209f433480050b122ae433587d90fca3bbc391874500320074004826704da09cc4fe8309101e30948da83f10bae05cc006401d8a7a18542f682f1023e12742164019800a2d2c5498429158d002e00e86690b0a004c0148027001600cc00e827d003200e408081d903b607ac00280170a7a009401586150a160c5c5aa8321004100ae009802903d604040ed81d9004e009429e8039005500ce009801d001600e408081d903b607ac0148669002e10b4474853d0b0a139c012c55b15fd007600c80390052004c002857511d2013400087e50e8a00cc00e809d0049007600c80130aea0072019c00512b2004c0148575007223a4000800f00d6002c2a680250b762522005c019002604040ec81db005207ac0028b3b006e19ac3ed87d90ef21e0c777803f0aea003c01e8033001600ec00a84d9101e252a01fc01303d619a4014803f02010066009810103d600a40028669006225dc33587db0ef21e0c00c803d007f076c59d81d901b2161201ec01303d600a408081db167607643348575001e2bbc03380151c22041488d80b3073612e425181570256113c5888102803300140188017002625dc33587e10d661f6c38e8039005200fc2ba800f145223a44c38019000200f4589403f82020754014801705e6074c50a802f162d00f67dd87db0ef20d4422d862b0c5e3eec3f1879d0fb21c8c3f087af12fe25ec0f48e6914e6177200cca87003227c201dc101061e43fa01cc6eb002500de06c8d8e803b0014009810103aa00744a04033800a004c08081d5003a294a009c1e1002500c6324864d152d004e0028013151e2ac47dd87e50e8a27ec53f8d94804f165c013402b89ce005a00cc5bb0a99005600a89c7005626bc00c8003002e03444bc894d061200c46ca893280631cfc3d18030803300644e040319ef224ca015c49f0936005c00c89c1126625e44df88db03ae02aa00cc019002a00ac01984cb131e00c419940338056000c00b8019002a0014019803714b62aac597840d174d00ce13e800501a219dc52c8aa9165a1a1401983091a4a0c5c602403792f200c606a80d10056000c00b8577007a3d8c44087430d6620a49238ba08057006413e8015006200ac5968449165e035401b402b802a00c40158d61091e1512015c019006200e406a802a80730d4c24d91d2805700c400180d10aee00ac24d8a310992499c7c88007035e48cc0518bda8063006413e801501a200c450c8b2d165e035401b89770c8a02242bb8b2a806f005c24f890300da011a018c01904fa000c00a800501a219dc01b8039095a00c45e08c03023e0bc201cc27d01a200fc01c803b09222efa01dc26d01a219dc01d8c80807f000c01e80d0806f03440018037007b0c247ee4037800a034433b80150032000c3228031006e00e652c88810aee295201bc0d10cee006400186451a4a36546408bdd0e7e2aa439680070b7a4844106923d15d100c652d8be31556320200cc0150af6271a00ac00303c200540098aa6802b00543018030802b006400a802880670b0c52c4015800600540688649000600cc5538a8b0202075403489f88067035406886490cd61f943a28fd512f100c600180150aea253408081d501a200c44bc826d126500c67dd87e50e8a3f3c7ea916a802b034459686850d2e2aa2009c2ab03c225f432682ab03c219ac3f287450026001453f832480270aac0f08013000a09b4533401380620c2415580150c9a19ac3dc87f90fb21f943918745064a08fc1f883090b1246d40b980cf001a3d8c2eb400d8f7e1e4c006801300be0ae2018c6690a82160a013c1c924a5008675180170eba) (ReplayFast.packedGroup 4 0x29c003800b19720034000824f00121a542bc856308663a8c0288ea4801b001c0ef8087041209f40028007197202ec2bd85790c2e1ea4752838d00a23a8a005c4950009002665c8e37040a3a1a003c003003d001600a80090016001c007800d007a191402a8005006a19dc0138f0a801f004c0038009003225dc002802904ea009400780111f9616f430e84470e7e01dc9084019800e00243228023000a0072009c0050066006c01580130c8a00242e08007007e229c00c401d803a0044010401b8012004c01986790c8a001c01d91e48027002c019802900a6003e4bb800700120094024827500de0042005c01300c600240078677000e191434187330f6e1c940058019800600c2007c645006e19dc00387b70e7e17dc010400b8556012c01f802f0fde027c91e80570bf600ca004c0090b7600da004c05b001600242dc8036801700e40078005000600b42ba800b00ae008c00e8037003209b46da8d630035002e28e800a8073019401c402d80d200ca013c043004d002e022800a802b00142488003009a0c5c24980408017011c2cf8015001600b462640178722005a028c393002d013e1ca8016802b131400a4047875a0052022c44b002900ee001804c800f001c01d849d000a000c02683170083005c02e902900da32e2003c03b008e)) (q (ReplayFast.packedGroup 2 0x1c74381ff1c6d004600281f50aee49ea007c00b01ae001c65c8009002e013c7518ea5212e158c0308e868017035c0038cb9001207ec000800f1d42013c005400f800e035c0078ea3002a00240fd800c801f00240fd800101ae001c65c80510017002c752400d9a1e0822005d097010d002606b80050176) (q (ReplayFast.packedGroup 1 0x2c06b80071972002400a800f1d4200440008ea500a200347514001800a00240058015000e035c0078ea1002200042bc90ab002615dc00a87848027) (ReplayFast.packedGroup 0 0x280850006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30013 : (runProg 6 (evenMask 217) (s30013,get4 s30013 0) p30013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h20 h28 h52 h64 h68 h84 h90 h94 h100 h107 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s30013 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z973 20),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2021 71),(R Z6411 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2877,Z7427,Z2877,Z2877⟩⟩,⟨⟨Z247,(R Z4322 u100 100),Z247,Z247⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5426 u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u107 Z2228 107),(R Z6795 u68 68),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3191 62),(R Z7651 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4828 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R (R Z5588 u96 96) u100 100),Z1553,Z1553⟩,⟨(R (R Z2479 u44 44) u64 64),Z6895,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3471⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4987 u14 14) u78 78) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1771,(R Z5691 u100 100),Z1771,Z1771⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z7132 u28 28),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5244 u86 86) u96 96),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2059,(R Z6726 u68 68),Z2059,Z2059⟩,⟨(R u57 Z2939 57),Z7473,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4500 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5466,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 Z2287 108),(R (R Z6819 u28 28) u68 68),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3317,(R Z7733 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z499,Z4896,Z499,Z499⟩,⟨Z1614,(R Z5612 u96 96),Z1614,Z1614⟩,⟨(R u121 Z2542 121),(R Z6972 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3534⟩,⟨⟨Z783,(R (R Z5005 u14 14) u78 78),Z783,Z783⟩,⟨Z1894,Z5727,Z1894,Z1894⟩,⟨(R (R Z2767 u118 118) u125 125),Z7195,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4076 u14 14) u78 78) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R Z5263 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2105 u43 43),(R Z6747 u68 68),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7539,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4702,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),(R (R Z5513 u93 93) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6843 u28 28) u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3355,Z7769,Z3355,Z3355⟩⟩,⟨⟨Z557,(R (R (R Z4936 u14 14) u78 78) u86 86),Z557,Z557⟩,⟨(R u65 Z1700 65),(R Z5644 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7050,Z2613,Z2613⟩,Z3616⟩,⟨⟨(R u65 Z840 65),(R (R Z5030 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z5766,Z1928,Z1928⟩,⟨Z2827,Z7240,Z2827,Z2827⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4116 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R Z5299 u86 86),Z1182,Z1182⟩,⟨(R Z2162 u44 44),(R (R Z6769 u28 28) u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z3057 121),(R Z7594 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4746 u14 14) u78 78),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1389,(R Z5549 u93 93),Z1389,Z1389⟩,⟨(R Z2426 u43 43),(R Z6866 u68 68),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3415,Z7834,Z3415,Z3415⟩⟩,⟨⟨Z625,(R (R (R Z4969 u14 14) u78 78) u93 93),Z625,Z625⟩,⟨Z1736,(R Z5665 u100 100),Z1736,Z1736⟩,⟨(R u116 Z2648 116),Z7100,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3663⟩,⟨⟨(R u20 Z919 20),(R (R Z5049 u14 14) u78 78),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1984 7),Z5834,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2853,(R Z7322 u28 28),Z2853,Z2853⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3931,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R Z5227 u86 86) u93 93),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z2035,(R Z6551 u28 28),Z2035,Z2035⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7444 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4416 u93 93),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R Z5433 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2234 107),(R Z6801 u68 68),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3232 u64 64),(R Z7689 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4837 u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1560,(R (R Z5594 u96 96) u100 100),Z1560,Z1560⟩,⟨Z2489,Z6903,Z2489,Z2489⟩,Z3505⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1791 u43 43),(R Z5696 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2719,Z7149,Z2719,Z2719⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4042,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z5248 u86 86) u100 100),Z1082,Z1082⟩,⟨Z2072,(R Z6732 u68 68),Z2072,Z2072⟩,⟨(R u57 Z2943 57),(R Z7502 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4561,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5485,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2302,(R (R Z6829 u28 28) u68 68),Z2302,Z2302⟩,⟨Z3323,(R Z7742 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R (R Z4923 u14 14) u78 78) u86 86) u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5616 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6992 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3579⟩,⟨⟨(R Z806 u78 78),(R (R Z5009 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1902,Z5736,Z1902,Z1902⟩,⟨(R u62 Z2774 62),Z7204,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4082 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),(R Z5267 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z6751 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),Z7549,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4722,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R (R Z5519 u93 93) u96 96),Z1373,Z1373⟩,⟨(R u62 Z2354 62),(R Z6849 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,Z7777,Z3375,Z3375⟩⟩,⟨⟨Z578,(R (R Z4955 u14 14) u78 78),Z578,Z578⟩,⟨Z1712,(R Z5650 u96 96),Z1712,Z1712⟩,⟨Z2632,Z7075,Z2632,Z2632⟩,Z3633⟩,⟨⟨(R u65 Z849 65),(R (R Z5035 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1942,Z5771,Z1942,Z1942⟩,⟨Z2832,(R Z7248 u28 28),Z2832,Z2832⟩,Z3829⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4204 u86 86) u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1189 20),(R Z5304 u86 86),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u108 Z2177 108),(R Z6780 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3071,Z7609,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4750 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1393,(R Z5563 u93 93),Z1393,Z1393⟩,⟨(R u107 Z2432 107),(R Z6875 u68 68),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3425⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4974 u14 14) u78 78) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1746,(R Z5669 u100 100),Z1746,Z1746⟩,⟨Z2655,Z7106,Z2655,Z2655⟩,Z3670⟩,⟨⟨(R u20 Z926 20),(R (R Z5054 u14 14) u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1992 7),Z5857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2857,(R Z7357 u28 28),Z2857,Z2857⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3955,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1038,(R (R Z5234 u86 86) u93 93),Z1038,Z1038⟩,⟨Z2046,(R Z6717 u68 68),Z2046,Z2046⟩,⟨(R u116 Z2910 116),(R Z7450 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4444 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1276 121),(R Z5438 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6809 u68 68),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3255,(R Z7696 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u90 Z469 90),Z4857,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1597,(R Z5600 u96 96),Z1597,Z1597⟩,⟨(R u57 Z2509 57),(R Z6907 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3517⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4996 u14 14) u78 78) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R Z5703 u100 100),Z1822,Z1822⟩,⟨Z2741,Z7157,Z2741,Z2741⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4054 u14 14) u78 78) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),(R (R Z5254 u86 86) u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2079 u100 100),(R Z6737 u68 68),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2948 57),Z7513,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4650,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,Z5498,Z1355,Z1355⟩,⟨Z2310,(R Z6833 u68 68),Z2310,Z2310⟩,⟨Z3333,(R Z7748 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z531,(R (R (R Z4927 u14 14) u78 78) u86 86),Z531,Z531⟩,⟨(R u1 Z1672 1),(R Z5631 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u52 52),(R Z6996 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3595⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5014 u14 14) u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1919,Z5741,Z1919,Z1919⟩,⟨(R u62 Z2783 62),(R Z7217 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4096 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z5275 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z6755 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),(R Z7578 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4737 u14 14) u78 78) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1377,(R (R Z5526 u93 93) u100 100),Z1377,Z1377⟩,⟨(R u62 Z2365 62),(R Z6855 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,Z7800,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4960 u14 14) u78 78),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1723,(R Z5655 u100 100),Z1723,Z1723⟩,⟨(R Z2637 u52 52),(R Z7085 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3645⟩,⟨⟨(R u65 Z856 65),(R (R Z5039 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨Z2840,(R Z7254 u28 28),Z2840,Z2840⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4230 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R Z5310 u86 86),Z1197,Z1197⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6785 u68 68),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7617,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4805,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5574 u93 93),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u107 Z2444 107),Z6887,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3437⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4978 u14 14) u78 78) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,(R Z5681 u100 100),Z1758,Z1758⟩,⟨Z2659,Z7120,Z2659,Z2659⟩,Z3691⟩,⟨⟨Z956,(R (R Z5209 u86 86) u96 96),Z956,Z956⟩,⟨(R u7 Z1997 7),Z5872,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2865,(R Z7401 u28 28),Z2865,Z2865⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,(R (R Z5239 u86 86) u96 96),Z1049,Z1049⟩,⟨Z2053,(R (R Z6721 u28 28) u68 68),Z2053,Z2053⟩,⟨(R (R Z2928 u118 118) u128 128),Z7463,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4475 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 Z1317 90),(R Z5444 u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6813 u68 68),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7712,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z486 90),Z4881,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5606 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u57 Z2524 57),Z6950,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3524⟩,⟨⟨Z775,(R (R (R Z5000 u14 14) u78 78) u100 100),Z775,Z775⟩,⟨(R (R Z1844 u44 44) u52 52),Z5710,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2758,Z7181,Z2758,Z2758⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4067 u14 14) u78 78) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R Z5258 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z6741 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),(R Z7523 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4668,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),Z5507,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2320,(R (R Z6839 u28 28) u68 68),Z2320,Z2320⟩,⟨Z3341,(R Z7754 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z546,(R (R (R Z4932 u14 14) u78 78) u86 86),Z546,Z546⟩,⟨(R u65 Z1692 65),(R Z5635 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2589 116),(R Z7043 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3611⟩,⟨⟨(R u1 Z823 1),(R (R Z5018 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,Z5748,Z1923,Z1923⟩,⟨(R u62 Z2790 62),Z7224,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3818⟩⟩,⟨⟨⟨Z88,(R (R Z4110 u14 14) u78 78),Z88,Z88⟩,⟨(R u71 Z1171 71),(R Z5289 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,(R Z6759 u68 68),Z2145,Z2145⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7589 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4741 u14 14) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,(R (R Z5531 u93 93) u100 100),Z1384,Z1384⟩,⟨Z2404,(R Z6860 u68 68),Z2404,Z2404⟩,⟨Z3388,Z7820,Z3388,Z3388⟩⟩,⟨⟨Z615,(R (R Z4965 u14 14) u78 78),Z615,Z615⟩,⟨Z1729,(R Z5659 u100 100),Z1729,Z1729⟩,⟨(R u116 Z2644 116),Z7095,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3653⟩,⟨⟨(R u90 Z899 90),(R (R Z5044 u14 14) u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5788,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2849,Z7269,Z2849,Z2849⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4242 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1202,(R Z5421 u93 93),Z1202,Z1202⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6790 u68 68),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7643 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4813 u93 93) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),(R Z5583 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2458,(R Z6891 u28 28),Z2458,Z2458⟩,Z3446⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4983 u14 14) u78 78) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1762 u100 100),(R Z5685 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2697 116),Z7127,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3708⟩,⟨⟨(R Z967 u84 84),(R Z5214 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2013 71),(R (R Z5991 u28 28) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2872,(R Z7413 u28 28),Z2872,Z2872⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z976 20),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2022 71),(R Z6493 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2878,(R Z7434 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z268 u14 14),Z4342,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5429 u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u107 Z2230 107),(R (R Z6796 u28 28) u68 68),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7667,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z436,(R Z4830 u96 96),Z436,Z436⟩,⟨Z1554,(R (R Z5591 u96 96) u100 100),Z1554,Z1554⟩,⟨(R (R Z2480 u44 44) u64 64),Z6896,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3472⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4988 u14 14) u78 78) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1787 u43 43),(R Z5693 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7136 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1075 u93 93),(R (R Z5245 u86 86) u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2064,(R Z6728 u68 68),Z2064,Z2064⟩,⟨(R u57 Z2940 57),(R Z7491 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4512 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5468,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6820 u68 68),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3319,(R Z7734 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z514,Z4899,Z514,Z514⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5613 u96 96),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2544 121),Z6973,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3572⟩,⟨⟨Z791,(R (R Z5006 u14 14) u78 78),Z791,Z791⟩,⟨Z1895,Z5728,Z1895,Z1895⟩,⟨(R (R Z2769 u118 118) u125 125),Z7199,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4078 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),(R Z5264 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6748 u68 68),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7541,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4704,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,(R (R Z5515 u93 93) u96 96),Z1369,Z1369⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6845 u28 28) u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3359,Z7771,Z3359,Z3359⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z4952 u14 14) u78 78) u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),(R Z5646 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2625,Z7061,Z2625,Z2625⟩,Z3617⟩,⟨⟨(R u65 Z843 65),(R (R Z5032 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1930,Z5768,Z1930,Z1930⟩,⟨Z2828,Z7241,Z2828,Z2828⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4119 u14 14) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z1183 20),(R Z5300 u86 86),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u108 Z2164 108),(R Z6771 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z387,(R (R Z4747 u14 14) u78 78),Z387,Z387⟩,⟨Z1390,(R Z5550 u93 93),Z1390,Z1390⟩,⟨(R Z2427 u43 43),(R Z6868 u68 68),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3417⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4971 u14 14) u78 78) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1738,(R Z5666 u100 100),Z1738,Z1738⟩,⟨(R u116 Z2649 116),Z7101,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3665⟩,⟨⟨(R u20 Z921 20),(R (R Z5050 u14 14) u78 78),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1986 7),Z5835,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2854,(R Z7343 u28 28),Z2854,Z2854⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3935,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5229 u86 86) u93 93),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2041,(R Z6713 u68 68),Z2041,Z2041⟩,⟨(R Z2902 u64 64),(R Z7445 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4422 u96 96) u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5435 u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u107 Z2235 107),(R Z6803 u68 68),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3233 u64 64),(R Z7690 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4841 u100 100),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1566,(R (R Z5596 u96 96) u100 100),Z1566,Z1566⟩,⟨(R u108 Z2498 108),Z6904,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3508⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1805 107),(R Z5699 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2726,Z7152,Z2726,Z2726⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4044,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R (R Z5251 u86 86) u100 100),Z1088,Z1088⟩,⟨Z2076,(R Z6733 u68 68),Z2076,Z2076⟩,⟨(R u57 Z2945 57),Z7503,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4563,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨Z2304,(R Z6830 u68 68),Z2304,Z2304⟩,⟨Z3326,(R Z7743 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R (R Z4924 u14 14) u78 78) u86 86) u96 96),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1659,(R Z5627 u96 96),Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R Z6993 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3589⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5010 u14 14) u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1903,Z5738,Z1903,Z1903⟩,⟨(R u62 Z2777 62),(R Z7205 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4084 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R Z5270 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6752 u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3020 57),Z7551,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4732,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,(R (R Z5521 u93 93) u100 100),Z1374,Z1374⟩,⟨(R u62 Z2356 62),(R Z6850 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,Z7779,Z3376,Z3376⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4956 u14 14) u78 78),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1715,(R Z5651 u96 96),Z1715,Z1715⟩,⟨Z2633,Z7082,Z2633,Z2633⟩,Z3635⟩,⟨⟨(R u65 Z851 65),(R (R Z5036 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1945,Z5772,Z1945,Z1945⟩,⟨Z2834,(R Z7249 u28 28),Z2834,Z2834⟩,Z3830⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4208 u86 86) u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1191,(R Z5307 u86 86),Z1191,Z1191⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6782 u68 68),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7612,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4799 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1423 90),(R Z5564 u93 93),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u107 Z2433 107),Z6884,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3427⟩,⟨⟨Z705,(R (R (R Z4975 u14 14) u78 78) u93 93),Z705,Z705⟩,⟨Z1755,(R Z5670 u100 100),Z1755,Z1755⟩,⟨Z2656,Z7107,Z2656,Z2656⟩,Z3677⟩,⟨⟨Z928,(R (R Z5055 u14 14) u78 78),Z928,Z928⟩,⟨(R u7 Z1993 7),Z5858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2859,(R Z7359 u28 28),Z2859,Z2859⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3974 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,(R (R (R Z5235 u86 86) u96 96) u100 100),Z1041,Z1041⟩,⟨Z2047,(R Z6718 u68 68),Z2047,Z2047⟩,⟨(R u116 Z2911 116),(R Z7452 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4464 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z5440 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6810 u68 68),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3256,Z7705,Z3256,Z3256⟩⟩,⟨⟨(R u90 Z476 90),Z4862,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1598,(R Z5603 u96 96),Z1598,Z1598⟩,⟨(R u57 Z2512 57),Z6909,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3519⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4997 u14 14) u78 78) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1825,(R Z5704 u100 100),Z1825,Z1825⟩,⟨Z2743,Z7158,Z2743,Z2743⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4055 u14 14) u78 78) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1100 u30 30),(R (R Z5255 u86 86) u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2081 u100 100),(R (R Z6738 u28 28) u68 68),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2955 121),Z7515,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4654,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,Z5500,Z1358,Z1358⟩,⟨Z2313,(R Z6834 u68 68),Z2313,Z2313⟩,⟨Z3335,(R Z7749 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4929 u14 14) u78 78) u86 86),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1674 1),(R Z5632 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2584 u52 52),(R Z6998 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3596⟩,⟨⟨Z811,(R (R Z5015 u14 14) u78 78),Z811,Z811⟩,⟨Z1920,Z5742,Z1920,Z1920⟩,⟨(R u62 Z2786 62),Z7219,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4098 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R Z5276 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z6756 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z7581,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4738 u14 14) u78 78) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,(R (R Z5527 u93 93) u100 100),Z1378,Z1378⟩,⟨(R Z2370 u14 14),(R Z6856 u68 68),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3384,Z7802,Z3384,Z3384⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4962 u14 14) u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1724,(R Z5656 u100 100),Z1724,Z1724⟩,⟨(R u116 Z2640 116),Z7088,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3647⟩,⟨⟨Z859,(R (R Z5040 u14 14) u78 78),Z859,Z859⟩,⟨Z1963,Z5783,Z1963,Z1963⟩,⟨Z2842,(R Z7256 u28 28),Z2842,Z2842⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4232 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1199 20),(R Z5311 u86 86),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6786 u68 68),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7633 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4806,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1458,(R Z5576 u93 93),Z1458,Z1458⟩,⟨(R u107 Z2446 107),Z6888,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3441⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4979 u14 14) u78 78) u96 96) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u100 100),(R Z5682 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2665,Z7121,Z2665,Z2665⟩,Z3694⟩,⟨⟨Z958,(R (R Z5210 u86 86) u100 100),Z958,Z958⟩,⟨(R u71 Z2007 71),(R Z5957 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2866,Z7404,Z2866,Z2866⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5240 u86 86) u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2054,(R Z6723 u68 68),Z2054,Z2054⟩,⟨(R u57 Z2933 57),Z7465,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4486 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5448 u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 Z2280 108),(R Z6815 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7713,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z488 u78 78),Z4884,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5607 u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u121 Z2535 121),(R Z6961 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3525⟩,⟨⟨Z777,(R (R (R Z5001 u14 14) u78 78) u100 100),Z777,Z777⟩,⟨Z1871,Z5713,Z1871,Z1871⟩,⟨Z2761,Z7189,Z2761,Z2761⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4069 u14 14) u78 78) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R Z5260 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),(R Z6742 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),(R Z7524 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4670,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z5508,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R (R Z6840 u28 28) u68 68),Z2332,Z2332⟩,⟨Z3351,(R Z7756 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z547,(R (R (R Z4933 u14 14) u78 78) u86 86),Z547,Z547⟩,⟨(R u65 Z1694 65),(R Z5639 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2590 116),Z7044,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3613⟩,⟨⟨(R u1 Z825 1),(R (R Z5019 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,Z5749,Z1924,Z1924⟩,⟨(R u62 Z2792 62),Z7227,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4111 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5290 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2157 u44 44),(R Z6761 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3048 121),(R Z7590 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4743 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1385,(R Z5536 u93 93),Z1385,Z1385⟩,⟨Z2411,(R Z6862 u68 68),Z2411,Z2411⟩,⟨Z3390,Z7822,Z3390,Z3390⟩⟩,⟨⟨Z618,(R (R (R (R Z4966 u14 14) u78 78) u93 93) u96 96),Z618,Z618⟩,⟨Z1731,(R Z5660 u100 100),Z1731,Z1731⟩,⟨(R u116 Z2645 116),Z7096,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3656⟩,⟨⟨(R u90 Z910 90),(R (R Z5045 u14 14) u78 78),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5828,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2850,Z7275,Z2850,Z2850⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4244 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5423 u93 93),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6792 u68 68),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7644 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4821 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),(R Z5584 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2463,Z6892,Z2463,Z2463⟩,Z3447⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4984 u14 14) u78 78) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z5686 u100 100),Z1763,Z1763⟩,⟨(R u116 Z2703 116),(R Z7129 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3710⟩,⟨⟨(R Z968 u84 84),(R Z5216 u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2016 71),Z6029,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2873,Z7415,Z2873,Z2873⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3915,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z982 20),(R (R Z5224 u86 86) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2023 71),Z6497,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,Z7436,Z2888,Z2888⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4376 u93 93) u100 100),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z5431 u96 96) u100 100),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u107 Z2232 107),(R Z6798 u68 68),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3211,Z7672,Z3211,Z3211⟩⟩,⟨⟨Z440,(R Z4831 u96 96),Z440,Z440⟩,⟨Z1555,(R (R Z5592 u96 96) u100 100),Z1555,Z1555⟩,⟨(R u108 Z2485 108),Z6898,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3501⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4989 u14 14) u78 78) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,(R Z5694 u100 100),Z1788,Z1788⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7145,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R (R Z5246 u86 86) u96 96),Z1077,Z1077⟩,⟨Z2070,(R Z6730 u68 68),Z2070,Z2070⟩,⟨(R u57 Z2941 57),Z7494,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4532,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1328 90),Z5472,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2295,(R Z6822 u68 68),Z2295,Z2295⟩,⟨Z3321,(R Z7736 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z515 u43 43),Z4903,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5614 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6983,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3574⟩,⟨⟨Z802,(R (R Z5007 u14 14) u78 78),Z802,Z802⟩,⟨Z1897,Z5729,Z1897,Z1897⟩,⟨(R (R Z2770 u118 118) u125 125),Z7202,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4079 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1145 7),(R Z5265 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z6749 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7546,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4712,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R (R Z5516 u93 93) u96 96),Z1370,Z1370⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6847 u28 28) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3372,Z7773,Z3372,Z3372⟩⟩,⟨⟨Z573,(R (R (R Z4953 u14 14) u78 78) u96 96),Z573,Z573⟩,⟨(R u65 Z1703 65),(R Z5647 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z7071,Z2629,Z2629⟩,Z3619⟩,⟨⟨(R u65 Z845 65),(R (R Z5033 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z5769,Z1931,Z1931⟩,⟨Z2829,Z7243,Z2829,Z2829⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4197 u86 86) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1184,(R Z5301 u86 86),Z1184,Z1184⟩,⟨(R u108 Z2166 108),(R Z6772 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3059 121),Z7605,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4748 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z5560 u93 93),Z1391,Z1391⟩,⟨(R u107 Z2428 107),(R Z6869 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3422⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4972 u14 14) u78 78) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1743,(R Z5667 u100 100),Z1743,Z1743⟩,⟨Z2651,Z7102,Z2651,Z2651⟩,Z3666⟩,⟨⟨(R u20 Z922 20),(R (R Z5051 u14 14) u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1987 7),Z5837,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2855,(R Z7354 u28 28),Z2855,Z2855⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3943,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R (R Z5231 u86 86) u93 93),Z1023,Z1023⟩,⟨Z2042,(R Z6714 u68 68),Z2042,Z2042⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7446 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4423 u96 96) u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5436 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u107 Z2241 107),(R Z6807 u68 68),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3234 u64 64),(R Z7692 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4842 u100 100),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1574,(R (R Z5597 u96 96) u100 100),Z1574,Z1574⟩,⟨(R (R Z2504 u110 110) u128 128),Z6905,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3510⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u100 100),(R Z5700 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2735,Z7153,Z2735,Z2735⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1089,(R (R Z5252 u86 86) u100 100),Z1089,Z1089⟩,⟨(R Z2077 u100 100),(R Z6734 u68 68),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2946 57),Z7511,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4570,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1352,Z5487,Z1352,Z1352⟩,⟨Z2306,(R Z6831 u68 68),Z2306,Z2306⟩,⟨Z3327,(R Z7745 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z525,(R (R (R (R Z4925 u14 14) u78 78) u86 86) u100 100),Z525,Z525⟩,⟨(R u1 Z1663 1),(R Z5629 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6994 u28 28),Z2560,Z2560⟩,Z3591⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5011 u14 14) u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1905,Z5739,Z1905,Z1905⟩,⟨(R u62 Z2780 62),Z7210,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4092 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R Z5273 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6753 u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3022 57),(R Z7568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4734 u14 14) u78 78) u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,(R (R Z5522 u93 93) u100 100),Z1375,Z1375⟩,⟨(R u62 Z2360 62),(R Z6851 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3378,Z7781,Z3378,Z3378⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4958 u14 14) u78 78),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1717,(R Z5652 u96 96),Z1717,Z1717⟩,⟨(R Z2634 u52 52),Z7083,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3642⟩,⟨⟨(R u65 Z853 65),(R (R Z5037 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,Z5773,Z1951,Z1951⟩,⟨Z2836,(R Z7250 u28 28),Z2836,Z2836⟩,Z3832⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4212 u86 86),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1193 20),(R Z5308 u86 86),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z6783 u28 28) u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7613,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4800 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1424 90),(R Z5565 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2434 107),Z6885,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3428⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4976 u14 14) u78 78) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,(R Z5671 u100 100),Z1756,Z1756⟩,⟨Z2657,(R Z7108 u28 28),Z2657,Z2657⟩,Z3689⟩,⟨⟨Z943,(R (R Z5056 u14 14) u78 78),Z943,Z943⟩,⟨(R u7 Z1995 7),Z5860,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2860,Z7398,Z2860,Z2860⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3990,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R Z5236 u86 86) u96 96),Z1044,Z1044⟩,⟨Z2048,(R Z6719 u68 68),Z2048,Z2048⟩,⟨Z2914,Z7454,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z305 7),(R Z4467 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5441 u96 96),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6811 u68 68),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3257,Z7707,Z3257,Z3257⟩⟩,⟨⟨(R u90 Z480 90),Z4863,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5604 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u57 Z2515 57),(R Z6922 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3521⟩,⟨⟨Z758,(R (R (R Z4998 u14 14) u78 78) u100 100),Z758,Z758⟩,⟨Z1831,(R Z5705 u100 100),Z1831,Z1831⟩,⟨Z2744,Z7173,Z2744,Z2744⟩,Z3757⟩⟩,⟨⟨⟨Z35,(R (R Z4061 u14 14) u78 78),Z35,Z35⟩,⟨(R Z1102 u30 30),(R (R Z5256 u86 86) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2082 u100 100),(R Z6739 u68 68),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2956 121),Z7517,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4658,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1359,Z5502,Z1359,Z1359⟩,⟨Z2316,(R Z6836 u68 68),Z2316,Z2316⟩,⟨Z3337,(R Z7751 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4930 u14 14) u78 78) u86 86),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1675 1),(R Z5633 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2585,Z7016,Z2585,Z2585⟩,Z3606⟩,⟨⟨(R u1 Z814 1),(R (R Z5016 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1921,Z5746,Z1921,Z1921⟩,⟨(R u62 Z2787 62),Z7220,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4099 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R Z5287 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R Z6757 u68 68),Z2136,Z2136⟩,⟨(R u121 Z3045 121),Z7583,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4739 u14 14) u78 78) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1379,(R (R Z5528 u93 93) u100 100),Z1379,Z1379⟩,⟨Z2401,(R Z6857 u68 68),Z2401,Z2401⟩,⟨Z3385,Z7809,Z3385,Z3385⟩⟩,⟨⟨(R Z593 u68 68),(R (R Z4963 u14 14) u78 78),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1726,(R Z5657 u100 100),Z1726,Z1726⟩,⟨(R u116 Z2642 116),Z7090,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3649⟩,⟨⟨Z864,(R (R Z5041 u14 14) u78 78),Z864,Z864⟩,⟨(R (R Z1971 u110 110) u118 118),Z5784,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2843,Z7265,Z2843,Z2843⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4238 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1200 20),(R Z5312 u86 86),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6787 u68 68),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7634,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4807,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5580 u93 93),Z1461,Z1461⟩,⟨Z2451,Z6889,Z2451,Z2451⟩,Z3443⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4980 u14 14) u78 78) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u100 100),(R Z5683 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2693 116),Z7122,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3696⟩,⟨⟨(R Z964 u84 84),(R Z5211 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2010 71),(R Z5959 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2868,Z7406,Z2868,Z2868⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u86 86),(R (R Z5241 u86 86) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2055,(R Z6724 u68 68),Z2055,Z2055⟩,⟨(R u57 Z2937 57),Z7468,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4488 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5452 u100 100),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 Z2281 108),(R Z6817 u68 68),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7715,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z493,Z4886,Z493,Z493⟩,⟨(R Z1604 u96 96),(R Z5609 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2538 121),Z6964,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3528⟩,⟨⟨(R Z779 u14 14),(R (R Z5002 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1879,Z5714,Z1879,Z1879⟩,⟨Z2764,Z7191,Z2764,Z2764⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4071 u14 14) u78 78) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R Z5261 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),(R Z6743 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),(R Z7526 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4688,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5509 u93 93) u96 96) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R (R Z6841 u28 28) u68 68),Z2336,Z2336⟩,⟨Z3352,(R Z7760 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z548,(R (R (R Z4934 u14 14) u78 78) u86 86),Z548,Z548⟩,⟨(R u65 Z1695 65),(R Z5640 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),Z7045,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3614⟩,⟨⟨(R u1 Z827 1),(R (R Z5020 u14 14) u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1925,Z5750,Z1925,Z1925⟩,⟨Z2825,(R Z7228 u28 28),Z2825,Z2825⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4114 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5291 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u44 44),(R Z6763 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3055 121),(R Z7591 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4744 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1386,(R Z5538 u93 93),Z1386,Z1386⟩,⟨(R Z2423 u43 43),(R Z6863 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3412,Z7824,Z3412,Z3412⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R (R Z4967 u14 14) u78 78) u93 93) u100 100),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1734,(R Z5661 u100 100),Z1734,Z1734⟩,⟨(R u116 Z2646 116),(R Z7097 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3658⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5046 u14 14) u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1977,Z5832,Z1977,Z1977⟩,⟨Z2851,Z7300,Z2851,Z2851⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4248 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5424 u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6793 u68 68),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7645 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4824 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u30 30),(R Z5586 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2469,Z6893,Z2469,Z2469⟩,Z3469⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4985 u14 14) u78 78) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u100 100),(R Z5687 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7130 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3713⟩,⟨⟨Z969,(R Z5219 u86 86),Z969,Z969⟩,⟨(R u71 Z2018 71),Z6031,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2874,Z7416,Z2874,Z2874⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3927 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5225 u86 86) u93 93),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2030,(R Z6549 u28 28),Z2030,Z2030⟩,⟨(R (R Z2899 u52 52) u64 64),Z7437,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z270,(R Z4399 u93 93),Z270,Z270⟩,⟨Z1235,(R Z5432 u96 96),Z1235,Z1235⟩,⟨(R u107 Z2233 107),(R Z6799 u68 68),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3231,(R Z7688 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4836 u96 96),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1557,(R (R Z5593 u96 96) u100 100),Z1557,Z1557⟩,⟨(R u108 Z2487 108),Z6900,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3503⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4990 u14 14) u78 78) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1790 u43 43),(R Z5695 u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7147,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4038,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z5247 u86 86) u100 100),Z1079,Z1079⟩,⟨Z2071,(R Z6731 u68 68),Z2071,Z2071⟩,⟨(R u57 Z2942 57),Z7496,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4540,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5482,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2299,(R Z6828 u68 68),Z2299,Z2299⟩,⟨Z3322,(R Z7741 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4922 u14 14) u78 78) u86 86),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5615 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6985,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3575⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5008 u14 14) u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1898,Z5730,Z1898,Z1898⟩,⟨(R Z2771 u125 125),Z7203,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4080 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R Z5266 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z6750 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z7547,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),Z4716,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R (R Z5518 u93 93) u96 96),Z1372,Z1372⟩,⟨(R u62 Z2351 62),(R Z6848 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,Z7776,Z3373,Z3373⟩⟩,⟨⟨(R u108 Z576 108),(R (R (R Z4954 u14 14) u78 78) u100 100),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1704 65),(R Z5648 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2630,(R Z7072 u28 28),Z2630,Z2630⟩,Z3620⟩,⟨⟨(R u65 Z847 65),(R (R Z5034 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z5770,Z1937,Z1937⟩,⟨Z2830,Z7245,Z2830,Z2830⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4199 u86 86) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z1187 20),(R Z5302 u86 86),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2171,(R Z6779 u68 68),Z2171,Z2171⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7607,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4749 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z5562 u93 93),Z1392,Z1392⟩,⟨Z2430,(R Z6873 u68 68),Z2430,Z2430⟩,Z3424⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4973 u14 14) u78 78) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1744,(R Z5668 u100 100),Z1744,Z1744⟩,⟨Z2652,Z7104,Z2652,Z2652⟩,Z3668⟩,⟨⟨(R u20 Z924 20),(R (R Z5052 u14 14) u78 78),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1990 7),Z5850,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2856,(R Z7355 u28 28),Z2856,Z2856⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3947,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R (R Z5233 u86 86) u93 93),Z1032,Z1032⟩,⟨Z2044,(R Z6716 u68 68),Z2044,Z2044⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7448 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4424 u96 96) u100 100),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5437 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z6808 u28 28) u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3254,(R Z7694 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z4848 u100 100),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1579,(R Z5598 u96 96),Z1579,Z1579⟩,⟨Z2507,Z6906,Z2507,Z2507⟩,Z3512⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,(R Z5701 u100 100),Z1819,Z1819⟩,⟨Z2740,Z7155,Z2740,Z2740⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4053 u14 14) u78 78) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),(R (R Z5253 u86 86) u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2078 u100 100),(R Z6735 u68 68),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2947 57),(R Z7512 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4630,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1353,Z5488,Z1353,Z1353⟩,⟨Z2308,(R Z6832 u68 68),Z2308,Z2308⟩,⟨Z3328,(R Z7747 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u107 Z529 107),(R (R (R Z4926 u14 14) u78 78) u86 86),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u1 Z1666 1),(R Z5630 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u52 52),(R Z6995 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3594⟩,⟨⟨(R Z809 u96 96),(R (R Z5013 u14 14) u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1914,Z5740,Z1914,Z1914⟩,⟨(R u62 Z2781 62),Z7216,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4094 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R Z5274 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6754 u28 28) u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3029 57),Z7577,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4736 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,(R (R Z5524 u93 93) u100 100),Z1376,Z1376⟩,⟨(R u62 Z2362 62),(R Z6853 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z7797,Z3380,Z3380⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4959 u14 14) u78 78),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1718,(R Z5653 u100 100),Z1718,Z1718⟩,⟨(R Z2635 u52 52),Z7084,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3644⟩,⟨⟨(R u65 Z854 65),(R (R Z5038 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,Z5777,Z1954,Z1954⟩,⟨Z2838,(R Z7252 u28 28),Z2838,Z2838⟩,Z3833⟩⟩,⟨⟨⟨Z163,(R Z4214 u86 86),Z163,Z163⟩,⟨(R u20 Z1195 20),(R Z5309 u86 86),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6784 u68 68),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7615,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4803,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1436 90),(R Z5573 u93 93),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u107 Z2439 107),Z6886,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3430⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4977 u14 14) u78 78) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,(R Z5680 u100 100),Z1757,Z1757⟩,⟨Z2658,(R Z7118 u28 28),Z2658,Z2658⟩,Z3690⟩,⟨⟨Z954,(R (R Z5208 u86 86) u93 93),Z954,Z954⟩,⟨(R u7 Z1996 7),Z5871,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2862,Z7400,Z2862,Z2862⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R (R Z5237 u86 86) u96 96),Z1046,Z1046⟩,⟨Z2052,(R Z6720 u68 68),Z2052,Z2052⟩,⟨(R u116 Z2923 116),Z7461,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4473 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 Z1316 90),(R Z5442 u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6812 u68 68),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7709,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z482 90),Z4864,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5605 u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u57 Z2518 57),(R Z6949 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3522⟩,⟨⟨Z768,(R (R (R Z4999 u14 14) u78 78) u100 100),Z768,Z768⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5707 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2757,(R Z7178 u28 28),Z2757,Z2757⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4065 u14 14) u78 78) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R (R Z5257 u86 86) u100 100),Z1129,Z1129⟩,⟨Z2083,(R Z6740 u68 68),Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R Z7522 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4666,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1361,Z5503,Z1361,Z1361⟩,⟨Z2319,(R Z6838 u68 68),Z2319,Z2319⟩,⟨Z3339,(R Z7753 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z540,(R (R (R Z4931 u14 14) u78 78) u86 86),Z540,Z540⟩,⟨(R u65 Z1689 65),(R Z5634 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2586 u52 52),Z7042,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3610⟩,⟨⟨(R u1 Z817 1),(R (R Z5017 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1922,Z5747,Z1922,Z1922⟩,⟨(R u62 Z2789 62),Z7222,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3806⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4103 u14 14) u78 78),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1169 71),(R Z5288 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2141,(R Z6758 u68 68),Z2141,Z2141⟩,⟨(R u121 Z3046 121),(R Z7588 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4740 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,(R (R Z5530 u93 93) u100 100),Z1381,Z1381⟩,⟨Z2403,(R Z6858 u68 68),Z2403,Z2403⟩,⟨Z3386,Z7818,Z3386,Z3386⟩⟩,⟨⟨Z599,(R (R Z4964 u14 14) u78 78),Z599,Z599⟩,⟨Z1727,(R Z5658 u100 100),Z1727,Z1727⟩,⟨(R u116 Z2643 116),Z7092,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3651⟩,⟨⟨(R u20 Z877 20),(R (R Z5043 u14 14) u78 78),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5786,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2848,Z7267,Z2848,Z2848⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4240 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1201 20),(R (R Z5419 u93 93) u100 100),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6788 u68 68),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7636,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4812,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,(R Z5582 u93 93),Z1464,Z1464⟩,⟨Z2454,Z6890,Z2454,Z2454⟩,Z3445⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4981 u14 14) u78 78) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1761 u100 100),(R Z5684 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2694 116),Z7123,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3706⟩,⟨⟨(R Z966 u84 84),(R Z5212 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z5989 u28 28) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2869,Z7412,Z2869,Z2869⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5243 u86 86) u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2058,(R Z6725 u68 68),Z2058,Z2058⟩,⟨(R u57 Z2938 57),Z7471,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4494 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1322 90),(R Z5453 u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2284 108),(R Z6818 u68 68),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3263 u125 125),Z7717,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z496,Z4889,Z496,Z496⟩,⟨(R Z1605 u93 93),(R Z5610 u96 96),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2541 121),Z6965,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3531⟩,⟨⟨(R Z780 u14 14),(R (R Z5004 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1893,Z5715,Z1893,Z1893⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7192 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4074 u14 14) u78 78) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R Z5262 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),(R Z6745 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7528 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z334,Z4691,Z334,Z334⟩,⟨(R Z1365 u28 28),(R (R Z5511 u93 93) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6842 u28 28) u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3353,(R Z7762 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z551,(R (R (R Z4935 u14 14) u78 78) u86 86),Z551,Z551⟩,⟨(R u65 Z1698 65),(R Z5642 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7046,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3615⟩,⟨⟨(R u1 Z828 1),(R (R Z5029 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1926,Z5765,Z1926,Z1926⟩,⟨Z2826,(R Z7238 u28 28),Z2826,Z2826⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4115 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5295 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2160 u44 44),(R Z6764 u68 68),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7592 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4745 u14 14) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,(R Z5544 u93 93),Z1388,Z1388⟩,⟨Z2425,(R Z6864 u68 68),Z2425,Z2425⟩,⟨Z3413,Z7831,Z3413,Z3413⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4968 u14 14) u78 78) u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1735,(R Z5664 u100 100),Z1735,Z1735⟩,⟨(R u116 Z2647 116),Z7099,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3661⟩,⟨⟨Z917,(R (R Z5048 u14 14) u78 78),Z917,Z917⟩,⟨(R u7 Z1981 7),Z5833,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2852,(R Z7310 u28 28),Z2852,Z2852⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4251 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5425 u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u107 Z2226 107),(R Z6794 u68 68),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3181 62),(R Z7647 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4825 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),(R (R Z5587 u96 96) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6894,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3470⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4986 u14 14) u78 78) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1768,(R Z5689 u100 100),Z1768,Z1768⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7131 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3715⟩,⟨⟨(R u20 Z971 20),(R Z5221 u86 86),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2019 71),(R Z6409 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2876,Z7418,Z2876,Z2876⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30013 ok30013)
