import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s38760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 828752501456273430) (lf 57349)) (node (lf 12148121765) (lf 1026922978950807610) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933595545776) (lf 9371909858729212428340) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12765570287405265141786) (lf 9150621013826612281444) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 106507) (lf 3277119) (lf 101165808025632) (lf 106507)) (node (lf 3020251173) (lf 1026932874555457612) (lf 3020251173) (lf 3020251173)) (node (lf 127007486189767) (lf 9150620988537844842550) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564941984) (lf 134701986414640) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14027071633) (lf 3424627) (lf 855785095679164458) (lf 14027071633)) (node (lf 3959840803) (lf 1035953267681312868) (lf 3959840803) (lf 3959840803)) (node (lf 121510062301381) (lf 8412670166292385923136) (lf 121510062301381) (lf 121510062301381)) (node (lf 15168258218) (lf 855785093397463048) (lf 15168258218) (lf 15168258218))) (node (node (lf 12684845197) (lf 918833289358835764) (lf 8781650089261079969866) (lf 12684845197)) (node (lf 1414162721943142426) (lf 8486421102795223040044) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14430134467) (lf 8486466156383682871372) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 7010501415318493364236) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335429) (lf 3227927) (lf 7305766419586253045782) (lf 1335429)) (node (lf 10847144912192639614982) (lf 963875882702389312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14161633475) (lf 7822257256844736544822) (lf 14161633475) (lf 14161633475)) (node (lf 15101305037) (lf 1103503963624030216) (lf 15101305037) (lf 15101305037))) (node (node (lf 13758505101) (lf 3293511) (lf 828755800930730020) (lf 13758505101)) (node (lf 846773498580123788) (lf 1026937269984591883) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535120453641) (lf 8486403096093294919738) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 134703462809670) (lf 7047258149) (lf 7047258149))) (node (node (lf 3556941843) (lf 3408255) (lf 101166881767472) (lf 3556941843)) (node (lf 169328347742228) (lf 7527082324569524437036) (lf 169328347742228) (lf 169328347742228)) (node (lf 6375989319) (lf 8486529200181396406336) (lf 6375989319) (lf 6375989319)) (node (lf 17114718439) (lf 7674737322161552801800) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214846487) (lf 1116991672695062580) (lf 2214846487) (lf 2214846487)) (node (lf 12953559221) (lf 8265123224305089069100) (lf 12953559221) (lf 12953559221)) (node (lf 5839151175) (lf 9372062994310682837068) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315284664) (lf 8781415867995595816972) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 6272640667264605274138) (lf 4630585349)) (node (lf 11879637129) (lf 1144019867797536832) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289283) (lf 7896107283534492270646) (lf 117111747289283) (lf 117111747289283)) (node (lf 105785658228184424395685918) (lf 1103489670777962516) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 647199) (lf 3408215) (lf 7674755351953225105444) (lf 647199)) (node (lf 16040468655) (lf 1035945571099918422) (lf 16040468655) (lf 16040468655)) (node (lf 114912455614601) (lf 8486466146488078221370) (lf 114912455614601) (lf 114912455614601)) (node (lf 61029808365607) (lf 7010438362724686807048) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 117657878806662) (lf 918828887084204043) (lf 909835988728627270) (lf 117657878806662)) (node (lf 101717107957911) (lf 7084387488397454164012) (lf 101717107957911) (lf 101717107957911)) (node (lf 12396644407632502292552) (lf 8412670170690432434248) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140753461969072) (lf 6272559594774731063308) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 15100813457) (lf 963870384875814966) (lf 15100813457) (lf 15100813457)) (node (lf 106115691405487) (lf 8264961099116549947444) (lf 106115691405487) (lf 106115691405487)) (node (lf 999917328870719638) (lf 9150611997831264501844) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304358953151) (lf 7674755338759085572108) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 999900282681540634) (lf 13221798021)) (node (lf 10994520700901422022666) (lf 1035937874518523976) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8412670170696942895236) (lf 9150539923744552026166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144036915530088654) (lf 1103492970386636836) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 3288473613) (lf 3408231) (lf 1071957877524906022) (lf 3288473613)) (node (lf 1450159) (lf 1144034161180262490) (lf 1450159) (lf 1450159)) (node (lf 13893198019) (lf 7896107289032050409536) (lf 13893198019) (lf 13893198019)) (node (lf 1108016365720617126) (lf 8191075019440519381000) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10404224882845061103626) (lf 1026915282369413164) (lf 7674755366246876266558) (lf 10404224882845061103626)) (node (lf 106115288719541) (lf 9150449846254446313516) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709085524113) (lf 9371954905720602493000) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859763) (lf 6051225687487578062860) (lf 1859763) (lf 1859763))) (node (node (lf 12013887651) (lf 1144014370239397942) (lf 12013887651) (lf 12013887651)) (node (lf 175926223028272) (lf 9150485879449511854132) (lf 175926223028272) (lf 175926223028272)) (node (lf 8120967253) (lf 9371972927815693402198) (lf 8120967253) (lf 8120967253)) (node (lf 2105593) (lf 909828289731313684) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 548869) (lf 3178765) (lf 7305658333195195957270) (lf 548869)) (node (lf 15369412773) (lf 1116994970222805003) (lf 15369412773) (lf 15369412773)) (node (lf 9445602263833815416992) (lf 9371927873127721943092) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 122610245001371) (lf 1103458883646619656) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155211) (lf 3408193) (lf 8191210140623480274976) (lf 1155211)) (node (lf 3020201997) (lf 1117004866834595916) (lf 3020201997) (lf 3020201997)) (node (lf 7896134315035445444742) (lf 7527136375461634375738) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859683) (lf 134703731900490) (lf 1859683) (lf 1859683))) (node (node (lf 1812127763) (lf 3375481) (lf 101166479114282) (lf 1812127763)) (node (lf 12148170915) (lf 1117018059967332363) (lf 12148170915) (lf 12148170915)) (node (lf 936861435992506508) (lf 8265105220901695832128) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 630829) (lf 936849886690279432) (lf 630829) (lf 630829))) (node (node (lf 14832378005) (lf 963869285632622644) (lf 14832378005) (lf 14832378005)) (node (lf 105015911276699) (lf 8043735273822407524396) (lf 105015911276699) (lf 105015911276699)) (node (lf 8043744303020015894674) (lf 8412697194487219961932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 6272640659568023879692) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597575) (lf 3195163) (lf 7674728322658879438870) (lf 1597575)) (node (lf 12282290339) (lf 1026926274868150279) (lf 12282290339) (lf 12282290339)) (node (lf 55530505150531) (lf 8486340043499488362550) (lf 55530505150531) (lf 55530505150531)) (node (lf 1810637) (lf 1103472078054785036) (lf 1810637) (lf 1810637))) (node (node (lf 112711552835717) (lf 3342667) (lf 8191120070829955956772) (lf 112711552835717)) (node (lf 3288719403) (lf 1117009264881107028) (lf 3288719403) (lf 3288719403)) (node (lf 5436416069) (lf 7896125300132025040954) (lf 5436416069) (lf 5436416069)) (node (lf 134155788370116) (lf 5460866824533992112136) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 117110136283283) (lf 126452897726475) (lf 7453376415266868084784) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 6863008545114027376684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448519) (lf 9371981922920320254016) (lf 14027448519) (lf 14027448519)) (node (lf 17114718383) (lf 7674755336560062316552) (lf 17114718383) (lf 17114718383))) (node (node (lf 4228112411) (lf 1144013270727770164) (lf 4228112411) (lf 4228112411)) (node (lf 1548469) (lf 9371927868729675431980) (lf 1548469) (lf 1548469)) (node (lf 5839052823) (lf 8486466160781729382484) (lf 5839052823) (lf 5839052823)) (node (lf 2105533) (lf 909828289194442764) (lf 2105533) (lf 2105533)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 6494019610548032061466) (lf 2483200005)) (node (lf 12416491657) (lf 963880277192015879) (lf 12416491657) (lf 12416491657)) (node (lf 125907840344261) (lf 9150485880549023481910) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202833862875) (lf 134700241584150) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1187975) (lf 3473755) (lf 828755801064947750) (lf 1187975)) (node (lf 12819226791) (lf 1117010363385823243) (lf 12819226791) (lf 12819226791)) (node (lf 110514207752328) (lf 9150566947541339553850) (lf 110514207752328) (lf 110514207752328)) (node (lf 108203214755541699262988326) (lf 7674521149379438624776) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1543675913) (lf 963864884028997639) (lf 1071965575314260038) (lf 1543675913)) (node (lf 101717107859607) (lf 8043618180232095678508) (lf 101717107859607) (lf 101717107859607)) (node (lf 12396644407632368042000) (lf 8265105225299742343240) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974899) (lf 7231790286609372577804) (lf 974899) (lf 974899))) (node (node (lf 1335331) (lf 1008906381149601846) (lf 1335331) (lf 1335331)) (node (lf 140200686117039) (lf 7379562419573154644020) (lf 140200686117039) (lf 140200686117039)) (node (lf 9076798001593970114710) (lf 9372062998708729348180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388927) (lf 8781650055176219508748) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 581639) (lf 3359031) (lf 7674755346455666966554) (lf 581639)) (node (lf 102815948431523) (lf 1144024265575612488) (lf 102815948431523) (lf 102815948431523)) (node (lf 47833655337027) (lf 8412679167994082541622) (lf 47833655337027) (lf 47833655337027)) (node (lf 53332689952801) (lf 1103489671985922086) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5435957257) (lf 3228009) (lf 7453367402570055188518) (lf 5435957257)) (node (lf 1450157) (lf 1026943867054456843) (lf 1450157) (lf 1450157)) (node (lf 1679437) (lf 9150485886046581620800) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 6272640657369000624136) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12550627475) (lf 1116987274916986924) (lf 7674737355146901635140) (lf 12550627475)) (node (lf 136902151184567) (lf 7896107278036934131756) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728595) (lf 9150620998433449492552) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 828747003226963980) (lf 2007269) (lf 2007269))) (node (node (lf 29140078338083) (lf 900822184887795723) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691389089) (lf 8043699249423435006004) (lf 106115691389089) (lf 106115691389089)) (node (lf 991317) (lf 9150593986731289870426) (lf 991317) (lf 991317)) (node (lf 2105537) (lf 891794097059708948) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 286731) (lf 3293453) (lf 7453250300183650320406) (lf 286731)) (node (lf 125905692565637) (lf 1144016569262653498) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033746499) (lf 9371954894725486215220) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253801626) (lf 1103472077786349576) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1155085) (lf 3178821) (lf 891800694129475616) (lf 1155085)) (node (lf 97318390292621) (lf 963886877550231636) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466157489704943750) (lf 8412580091001303466042) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789635) (lf 1103503967247908926) (lf 15369789635) (lf 15369789635))) (node (node (lf 14161191059) (lf 3473785) (lf 7453376411968333201450) (lf 14161191059)) (node (lf 12282388627) (lf 1117019159478976523) (lf 12282388627) (lf 12282388627)) (node (lf 1695823) (lf 9371909865326282195008) (lf 1695823) (lf 1695823)) (node (lf 1648378493358686254) (lf 7453340364479616499720) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14832279693) (lf 1008905281637974068) (lf 14832279693) (lf 14832279693)) (node (lf 855787295844221082) (lf 9150539918246993887276) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 117112149942421) (lf 8486511192379956658252) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 8191102043237306908684) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 3326235) (lf 7674755344256643710998) (lf 1335443)) (node (lf 15503646887) (lf 1035933476472012864) (lf 15503646887) (lf 15503646887)) (node (lf 55531042086981) (lf 7822284278442500816950) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701911) (lf 1103489670241091596) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 139271) (lf 3244369) (lf 7453277329477995986980) (lf 139271)) (node (lf 3154468903) (lf 1144030862041055243) (lf 3154468903) (lf 3154468903)) (node (lf 4899512329) (lf 9371864826031473524794) (lf 4899512329) (lf 4899512329)) (node (lf 1892455) (lf 7305541231908302716936) (lf 1892455) (lf 1892455))) (node (node (lf 117110136283269) (lf 837764092583575563) (lf 891817192172601406) (lf 117110136283269)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 14966972619) (lf 8043699260418551283784) (lf 14966972619) (lf 14966972619)) (node (lf 17114718383) (lf 8191291192222633558024) (lf 17114718383) (lf 17114718383))) (node (node (lf 6375858207) (lf 864791188308672523) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 9371954890327439704108) (lf 69823350956091) (lf 69823350956091)) (node (lf 122609976631495) (lf 8412697198885266473044) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753864720572) (lf 7305766414088694906892) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 7674611231267590848538) (lf 10000343173)) (node (lf 96768164659336) (lf 981894678989979720) (lf 96768164659336) (lf 96768164659336)) (node (lf 125907571875973) (lf 8412634131997808754742) (lf 125907571875973) (lf 125907571875973)) (node (lf 122610245099727) (lf 134702523744288) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695883) (lf 3211615) (lf 7453277330577507614758) (lf 1695883)) (node (lf 1450033) (lf 1144031962425442390) (lf 1450033) (lf 1450033)) (node (lf 99739700883462732043010058) (lf 9371954898024021098554) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 828747002958528520) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 188425) (lf 981879282806915083) (lf 1071967774337515594) (lf 188425)) (node (lf 135802505322663) (lf 7379562415175108132908) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027448521) (lf 9371909869724328706120) (lf 14027448521) (lf 14027448521)) (node (lf 2023669) (lf 8191020978444014092300) (lf 2023669) (lf 2023669))) (node (node (lf 3422904355) (lf 1026920779927552054) (lf 3422904355) (lf 3422904355)) (node (lf 140200551833775) (lf 8412580087702768582708) (lf 140200551833775) (lf 140200551833775)) (node (lf 712789) (lf 9150566962934502342742) (lf 712789) (lf 712789)) (node (lf 1153061708850118846) (lf 7453178241490100633620) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1630343) (lf 3522871) (lf 828753601639006240) (lf 1630343)) (node (lf 12550791339) (lf 963882476215304203) (lf 12550791339) (lf 12550791339)) (node (lf 98530627489893313900199942) (lf 8265123229802647207990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212065) (lf 1103512761730449446) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9731940489) (lf 3244399) (lf 909818391173873702) (lf 9731940489)) (node (lf 12953460881) (lf 1035951068926492768) (lf 12953460881) (lf 12953460881)) (node (lf 44535388872717) (lf 8043699256020504772672) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621361843598295112) (lf 7453232278088559411208) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 981886983751221386) (lf 819754091852234763) (lf 999906876395864132) (lf 981886983751221386)) (node (lf 16711688377) (lf 8486403088396713525292) (lf 16711688377) (lf 16711688377)) (node (lf 5839151171) (lf 8043735291414593568844) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 8191048000041778364428) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528894275589) (lf 963872583899070522) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115557171377) (lf 8265096207105371308084) (lf 106115557171377) (lf 106115557171377)) (node (lf 991305) (lf 9371972930014716657754) (lf 991305) (lf 991305)) (node (lf 3227907) (lf 6272586621870053474326) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 891813891356016662) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 918839882200645643) (lf 56628540137507) (lf 56628540137507)) (node (lf 15235326147) (lf 9371981916323250487348) (lf 15235326147) (lf 15235326147)) (node (lf 14832853205) (lf 1103489669972656136) (lf 14832853205) (lf 14832853205))) (node (node (lf 9887797121270329483274) (lf 3162439) (lf 828753601907441700) (lf 9887797121270329483274)) (node (lf 97318390243469) (lf 1008922871206674439) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 7822320309438543102010) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504007331) (lf 1103503967650562116) (lf 15504007331) (lf 15504007331))) (node (node (lf 12013756563) (lf 3219847) (lf 8781559999676346351658) (lf 12013756563)) (node (lf 1482805) (lf 1144050653854679160) (lf 1482805) (lf 1482805)) (node (lf 7449747535) (lf 8412724209487914467392) (lf 7449747535) (lf 7449747535)) (node (lf 1958119) (lf 7674728314962298044424) (lf 1958119) (lf 1958119))) (node (node (lf 990895282853200012) (lf 1026919677798285323) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12953559227) (lf 8412679162496524402732) (lf 12953559227) (lf 12953559227)) (node (lf 1098995421161226388) (lf 9150611993433217990732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 7305676342096147333132) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 3162407) (lf 7453205266386399789082) (lf 1089541)) (node (lf 11879637157) (lf 1116998268757737483) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115943860034904068) (lf 8486367065097252634678) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69825364451407) (lf 134699570495500) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 253963) (lf 3391829) (lf 909828290805055524) (lf 253963)) (node (lf 7449600047) (lf 1008923970718318603) (lf 7449600047) (lf 7449600047)) (node (lf 57729796874249) (lf 8412670162993851039802) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029942616135) (lf 7453151213295266594824) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5838921751) (lf 864785695783780396) (lf 104465953521726) (lf 5838921751)) (node (lf 11437512784544503578646) (lf 8412535047308448284716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16040845519) (lf 9150503904843137646664) (lf 16040845519) (lf 16040845519)) (node (lf 17248690353) (lf 5682263784414951669772) (lf 17248690353) (lf 17248690353))) (node (node (lf 6510092321) (lf 918834388602028086) (lf 6510092321) (lf 6510092321)) (node (lf 69823216705591) (lf 9150620983040286703660) (lf 69823216705591) (lf 69823216705591)) (node (lf 122609976533143) (lf 8486511196778003169364) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563640382) (lf 7453367388276404027404) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 11074117765) (lf 3260721) (lf 7453277323980437848090) (lf 11074117765)) (node (lf 1400875) (lf 1026930672914726919) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 8043735279319965663286) (lf 125908377182341) (lf 125908377182341)) (node (lf 1008928926708973774) (lf 1103503965234642976) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 927837190414745734) (lf 3490145) (lf 909828290939273254) (lf 927837190414745734)) (node (lf 11215908654132681342992) (lf 1026940568519524363) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120410416455883) (lf 9371981919621785370682) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108016365720846534) (lf 828750301493461000) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 270345) (lf 1008900883859898412) (lf 7305793463174249873470) (lf 270345)) (node (lf 9076653869361651925142) (lf 8043645201829859950636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 114912724066449) (lf 9371927884122838220872) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023651) (lf 7010438364923710062604) (lf 2023651) (lf 2023651))) (node (node (lf 12013838499) (lf 1116992771199516683) (lf 12013838499) (lf 12013838499)) (node (lf 1144019871287656622) (lf 7896107282434980642868) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 8120885321) (lf 9150593984532266614870) (lf 8120885321) (lf 8120885321)) (node (lf 17249067257) (lf 7453232284685629177876) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 13490004101) (lf 3506491) (lf 7453250305681208459296) (lf 13490004101)) (node (lf 26941055131685) (lf 1008918475777507404) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821735768159698950) (lf 9150593966940080570422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709890896033) (lf 134701583761450) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10805715081) (lf 3342703) (lf 7305703380186586021930) (lf 10805715081)) (node (lf 1466419) (lf 1117015862219309152) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 9150503900445091135552) (lf 114912724082885) (lf 114912724082885)) (node (lf 15235375275) (lf 6494019600652427411464) (lf 15235375275) (lf 15235375275))) (node (node (lf 14832378011) (lf 864790093830291508) (lf 999907975907491910) (lf 14832378011)) (node (lf 32439015923739) (lf 7896125292435443646508) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698586323) (lf 9150539935839179931724) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 828750301761896460) (lf 8523800679) (lf 8523800679))) (node (node (lf 15369281699) (lf 981886982677020730) (lf 15369281699) (lf 15369281699)) (node (lf 141300197695665) (lf 8265105214304626065460) (lf 141300197695665) (lf 141300197695665)) (node (lf 1558297154224275530) (lf 9371972933313251541088) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3449251) (lf 7453205264187376533526) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 7453223278585886048278) (lf 90117)) (node (lf 11611185285) (lf 1035930175722176523) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933595545760) (lf 8265123228703135580212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 122610379350219) (lf 9371981942711529554020) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 221195) (lf 3309887) (lf 7305766425083811184672) (lf 221195)) (node (lf 26941055082509) (lf 1035940073541779532) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023060679) (lf 9371981917422762115126) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445746397716005126304) (lf 134702926594110) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 14027202705) (lf 3506547) (lf 909828291207708714) (lf 14027202705)) (node (lf 3959840787) (lf 1035953265466703883) (lf 3959840787) (lf 3959840787)) (node (lf 114912724033677) (lf 9150539929242110165056) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857051963562) (lf 882806691161735176) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14832328845) (lf 954862082686615563) (lf 1071978764487688286) (lf 14832328845)) (node (lf 105016045559979) (lf 9150503889449974857772) (lf 105016045559979) (lf 105016045559979)) (node (lf 14430134419) (lf 9150548943038434689100) (lf 14430134419) (lf 14430134419)) (node (lf 17114800375) (lf 7453223273088327909388) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1597573) (lf 3277079) (lf 7453340372176197894166) (lf 1597573)) (node (lf 10847144912193109417990) (lf 981890277923356683) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15235375299) (lf 7896044233139708969014) (lf 15235375299) (lf 15235375299)) (node (lf 1843421) (lf 134699302060040) (lf 1843421) (lf 1843421))) (node (node (lf 112711552868493) (lf 3342663) (lf 7010528450110397169700) (lf 112711552868493)) (node (lf 846771849111306380) (lf 1026937272601968724) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7047028807) (lf 9150485882748046737466) (lf 7047028807) (lf 7047028807)) (node (lf 57731139018789) (lf 1103512763877933126) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5704687637) (lf 3441023) (lf 7453340386469849055280) (lf 5704687637)) (node (lf 103916265447573) (lf 8043591158634331406380) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449731143) (lf 9150611986836148224064) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 8191246156226359771144) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228128799) (lf 1116991671687872523) (lf 4228128799) (lf 4228128799)) (node (lf 12953559213) (lf 8412697176895033917484) (lf 12953559213) (lf 12953559213)) (node (lf 5839151127) (lf 8043744303011894837332) (lf 5839151127) (lf 5839151127)) (node (lf 140754200461496) (lf 7010555458514021908492) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 828753601236353050) (lf 1409392645)) (node (lf 12416508041) (lf 918844284206678088) (lf 12416508041) (lf 12416508041)) (node (lf 125907840311491) (lf 8265042165009354391606) (lf 125907840311491) (lf 125907840311491)) (node (lf 105785658223678075989245982) (lf 134700107366420) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 647215) (lf 3359067) (lf 909817291662245924) (lf 647215)) (node (lf 11745452199) (lf 1035945568885194763) (lf 11745452199) (lf 11745452199)) (node (lf 114912455598217) (lf 9150548933142830039098) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808136231) (lf 7231799291609604079624) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 963870385950048390) (lf 918828891312324652) (lf 936857586492899398) (lf 963870385950048390)) (node (lf 105015777091751) (lf 7379535393577343860780) (lf 105015777091751) (lf 105015777091751)) (node (lf 101553310987325458780586000) (lf 8486457146985404858440) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17181573296) (lf 6493920523659648335884) (lf 17181573296) (lf 17181573296))) (node (node (lf 15101075617) (lf 963870385144250422) (lf 15101075617) (lf 15101075617)) (node (lf 140200686117051) (lf 7379535397975390371892) (lf 140200686117051) (lf 140200686117051)) (node (lf 1108007568553951382) (lf 9371972926716181774420) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304358887647) (lf 8191264172823892541452) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 73735) (lf 3424565) (lf 101165405372442) (lf 73735)) (node (lf 10994520702000933650442) (lf 1035937872303685643) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8412670172895966150788) (lf 9371900852629469298742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 134701181108260) (lf 1843297) (lf 1843297))) (node (node (lf 5435957261) (lf 3424615) (lf 7305766428382346068006) (lf 5435957261)) (node (lf 12953460911) (lf 1144034160575987723) (lf 12953460911) (lf 12953460911)) (node (lf 14698537163) (lf 8265042170506912530496) (lf 14698537163) (lf 14698537163)) (node (lf 9076870067985174806694) (lf 720650714149552136) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10404368998033136959498) (lf 1035922479140667403) (lf 909831585313407038) (lf 10404368998033136959498)) (node (lf 12416639157) (lf 9371810775139363586092) (lf 12416639157) (lf 12416639157)) (node (lf 14027399313) (lf 8486529204579442917448) (lf 14027399313) (lf 14027399313)) (node (lf 1728691) (lf 6125012663782550487052) (lf 1728691) (lf 1728691))) (node (node (lf 15235113123) (lf 864793387331960843) (lf 15235113123) (lf 15235113123)) (node (lf 175926223028256) (lf 9371846808334429126708) (lf 175926223028256) (lf 175926223028256)) (node (lf 794709) (lf 9371981935014948159574) (lf 794709) (lf 794709)) (node (lf 17249018081) (lf 7453340371076686266388) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 286727) (lf 3195149) (lf 7453232285785140805654) (lf 286727)) (node (lf 15369281669) (lf 1116994971498381370) (lf 15369281669) (lf 15369281669)) (node (lf 1597507) (lf 8412724202890844700724) (lf 1597507) (lf 1597507)) (node (lf 120410684874907) (lf 1103463281693196296) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1269899) (lf 3440961) (lf 855771897110446112) (lf 1269899)) (node (lf 11068262641749675245580) (lf 1117004865827602443) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8486430125394151096454) (lf 7822284280641524072506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913040483) (lf 134704134553680) (lf 6913040483) (lf 6913040483))) (node (node (lf 10134659219) (lf 3408249) (lf 7453340383171314171946) (lf 10134659219)) (node (lf 12148170899) (lf 1117018061242564708) (lf 12148170899) (lf 12148170899)) (node (lf 990906280989769868) (lf 8412679173491640680512) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 101164197412872) (lf 1957999) (lf 1957999))) (node (node (lf 12684894349) (lf 981883680853491723) (lf 12684894349) (lf 12684894349)) (node (lf 105015911211163) (lf 8265096202707324796972) (lf 105015911211163) (lf 105015911211163)) (node (lf 1744981) (lf 9150566957436944203852) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 828753600296828940) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1204363) (lf 3244315) (lf 7453376400973216923670) (lf 1204363)) (node (lf 15503515811) (lf 1026926277217255488) (lf 15503515811) (lf 15503515811)) (node (lf 46734412161093) (lf 9150422830154240180278) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 1103475376589717516) (lf 1826911) (lf 1826911))) (node (node (lf 13758734477) (lf 3457357) (lf 765702103586127908) (lf 13758734477)) (node (lf 3288719399) (lf 1117009263874179083) (lf 3288719399) (lf 3288719399)) (node (lf 57729796874309) (lf 8043699252721969889338) (lf 57729796874309) (lf 57729796874309)) (node (lf 134155788370084) (lf 6272523563778688778248) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 12147925125) (lf 810742494416699403) (lf 7674755358550294872112) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 7084369473998944649260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966989007) (lf 9372062987713613070400) (lf 14966989007) (lf 14966989007)) (node (lf 17114718439) (lf 8191264170624869285896) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375596059) (lf 837769595309211702) (lf 6375596059) (lf 6375596059)) (node (lf 1548461) (lf 8412724198492798189612) (lf 1548461) (lf 1548461)) (node (lf 52232641470487) (lf 9150548947436481200212) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007261) (lf 936849886958714892) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630683653) (lf 3260715) (lf 7010528444612839030810) (lf 4630683653)) (node (lf 12416589961) (lf 963880280480464968) (lf 12416589961) (lf 12416589961)) (node (lf 112713432342661) (lf 9371846809433940754486) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025162959) (lf 1103475377529241626) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1433745) (lf 3490139) (lf 7010528451209908797478) (lf 1433745)) (node (lf 16040452263) (lf 1117010364661170262) (lf 16040452263) (lf 16040452263)) (node (lf 114362699792520) (lf 8412724206189379584058) (lf 114362699792520) (lf 114362699792520)) (node (lf 131407143526599) (lf 8191029983444245594120) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 188437) (lf 963864884028997643) (lf 936859785516154954) (lf 188437)) (node (lf 135802102669463) (lf 8264979109117012951084) (lf 135802102669463) (lf 135802102669463)) (node (lf 114912858317001) (lf 8412679177889687191624) (lf 114912858317001) (lf 114912858317001)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059))) (node (node (lf 2617548835) (lf 1008906378532012043) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309487) (lf 7527136372163099492404) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510272597) (lf 8265123247394833252438) (lf 6510272597) (lf 6510272597)) (node (lf 140204310257855) (lf 828744804740546580) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1122439) (lf 3408183) (lf 8191264180520473935898) (lf 1122439)) (node (lf 11611234467) (lf 1144024264971190283) (lf 11611234467) (lf 11611234467)) (node (lf 47834058006599) (lf 8486466144289054965814) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510223393) (lf 1103490771497566246) (lf 6510223393) (lf 6510223393))) (node (node (lf 3288604689) (lf 3309929) (lf 8191237165519779430438) (lf 3288604689)) (node (lf 106114751766673) (lf 1026943869671735392) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388921925) (lf 9371846814931498893376) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500738633) (lf 828753600028393480) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14698111123) (lf 1144008871808172043) (lf 8191246189211708604484) (lf 14698111123)) (node (lf 16711622839) (lf 8043681230626878980140) (lf 16711622839) (lf 16711622839)) (node (lf 5839167571) (lf 9371981927318366765128) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 7010456379322219577356) (lf 2007253) (lf 2007253))) (node (node (lf 55528894275619) (lf 918836583665713163) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197744825) (lf 8265060178308352278580) (lf 141300197744825) (lf 141300197744825)) (node (lf 8120967241) (lf 9371954915616207143002) (lf 8120967241) (lf 8120967241)) (node (lf 17248821441) (lf 7674755343157132083220) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548875) (lf 3326221) (lf 8191120063133374562326) (lf 548875)) (node (lf 125906229436549) (lf 900825487650652224) (lf 125906229436549) (lf 125906229436549)) (node (lf 13356277955) (lf 8486529193584326639668) (lf 13356277955) (lf 13356277955)) (node (lf 990912328639266970) (lf 1103478674856214536) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 9887652990688889487364) (lf 3195205) (lf 7674755349754201849888) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 963886874261880843) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646665) (lf 8486367067296275890234) (lf 1646665) (lf 1646665)) (node (lf 15369789603) (lf 134702925938750) (lf 15369789603) (lf 15369789603))) (node (node (lf 10403111059) (lf 3506553) (lf 7674755355251759988778) (lf 10403111059)) (node (lf 12550824099) (lf 1117019160754192486) (lf 12550824099) (lf 12550824099)) (node (lf 5436465227) (lf 8265123235300205346880) (lf 5436465227) (lf 5436465227)) (node (lf 1648386740299874350) (lf 8191210127429340741640) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 846764701211852940) (lf 1008905279020367883) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 855787295844155546) (lf 9371900847131911159852) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 121510330671253) (lf 9150593979034708475980) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 6494019602851450667020) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 3277089) (lf 909809595080851478) (lf 1597587)) (node (lf 127005875298467) (lf 1035933474257109003) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926090784102505085681668) (lf 7896071254737473241142) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825498701903) (lf 1103490769752735756) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 253969) (lf 3260753) (lf 8191147092427720228900) (lf 253969)) (node (lf 4228243499) (lf 981902375571374166) (lf 4228243499) (lf 4228243499)) (node (lf 57729259970569) (lf 7896161328929044070458) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616163) (lf 7453115184498247565320) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 954862087049461892) (lf 837764098019508268) (lf 909831590682116158) (lf 954862087049461892)) (node (lf 34638307581975) (lf 7896026213243641315372) (lf 34638307581975) (lf 34638307581975)) (node (lf 16040714443) (lf 8265060189303468556360) (lf 16040714443) (lf 16040714443)) (node (lf 17248936145) (lf 936823496263729160) (lf 17248936145) (lf 17248936145))) (node (node (lf 1318945) (lf 864791193341919286) (lf 1318945) (lf 1318945)) (node (lf 69823350956087) (lf 8486529189186280128556) (lf 69823350956087) (lf 69823350956087)) (node (lf 122609976631447) (lf 9150566961834990714964) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 7453340366678639755276) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 8191120065332397817882) (lf 11074084997)) (node (lf 101166211170440) (lf 1008916274136809479) (lf 101166211170440) (lf 101166211170440)) (node (lf 125908377247941) (lf 8486421108292781178934) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202699612375) (lf 1103486373048336416) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1433735) (lf 3277151) (lf 855785095410728998) (lf 1433735)) (node (lf 35737416622125) (lf 1008926169741606919) (lf 35737416622125) (lf 35737416622125)) (node (lf 12175202411205714526218) (lf 9150611983537613340730) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805726941351) (lf 7010456377123196321800) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214764553) (lf 1008900880973791239) (lf 114361558171728) (lf 2214764553)) (node (lf 135802505322647) (lf 7527136367765052981292) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101206735) (lf 8412697192288196706376) (lf 15101206735) (lf 15101206735)) (node (lf 2007267) (lf 666609717644263436) (lf 2007267) (lf 2007267))) (node (node (lf 6644129827) (lf 1035927976698888203) (lf 6644129827) (lf 6644129827)) (node (lf 864796144299327662) (lf 9150449850652492824628) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510272585) (lf 9371927891819419615318) (lf 6510272585) (lf 6510272585)) (node (lf 1153061708849987774) (lf 7453205263087864905748) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1122313) (lf 3359035) (lf 7010510433512864399392) (lf 1122313)) (node (lf 12550758563) (lf 963882479772155980) (lf 12550758563) (lf 12550758563)) (node (lf 98531217785703672605851654) (lf 8412697182392592056374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345490641) (lf 1103478677137915946) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10805715085) (lf 3260783) (lf 999890383721447462) (lf 10805715085)) (node (lf 1581233) (lf 1117015860944044039) (lf 1581233) (lf 1581233)) (node (lf 5436448781) (lf 8265060184905422045248) (lf 5436448781) (lf 5436448781)) (node (lf 16040878283) (lf 8191102041038283653128) (lf 16040878283) (lf 16040878283))) (node (node (lf 10805797013) (lf 819754097556504628) (lf 7674755370644922777670) (lf 10805797013)) (node (lf 1116998273120780468) (lf 9150485875051465343020) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 5839151123) (lf 8265096220299510841420) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 693631315408535564) (lf 8121147495) (lf 8121147495))) (node (node (lf 10773348923200854310916) (lf 963872580610506763) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115557171361) (lf 8412670159695316156468) (lf 106115557171361) (lf 106115557171361)) (node (lf 1794139) (lf 9372063002007264231514) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 7453178242589612261398) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 909828289865531414) (lf 1106053)) (node (lf 56628540203047) (lf 954868679756480523) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 9372062981116543303732) (lf 13624729795) (lf 13624729795)) (node (lf 14832853197) (lf 1103490769484300296) (lf 14832853197) (lf 14832853197))) (node (node (lf 9887797121270128132100) (lf 3211591) (lf 7010510435711887654948) (lf 9887797121270128132100)) (node (lf 103915460010125) (lf 1008922873824018516) (lf 103915460010125) (lf 103915460010125)) (node (lf 40136939708425) (lf 7896107285733515526202) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859779) (lf 134703328591940) (lf 1859779) (lf 1859779))) (node (node (lf 14161240211) (lf 3416479) (lf 855785096081817648) (lf 14161240211)) (node (lf 29140480991253) (lf 1144050653250650123) (lf 29140480991253) (lf 29140480991253)) (node (lf 5302214727) (lf 8486511185782886891584) (lf 5302214727) (lf 5302214727)) (node (lf 2089199) (lf 8191237149027105013768) (lf 2089199) (lf 2089199))) (node (node (lf 990895282450497676) (lf 1026919680415924276) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685107381) (lf 8486466138791496826924) (lf 12685107381) (lf 12685107381)) (node (lf 9003002017000365523092) (lf 9371972922318135263308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161192) (lf 7453250294686092181516) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 872488965) (lf 3211559) (lf 6272631660065350516762) (lf 872488965)) (node (lf 12416508069) (lf 1116998270033264704) (lf 12416508069) (lf 12416508069)) (node (lf 112713432342723) (lf 9150449851752004452406) (lf 112713432342723) (lf 112713432342723)) (node (lf 69825364418639) (lf 1103472078591655956) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 385035) (lf 3424597) (lf 936849888569327652) (lf 385035)) (node (lf 11879702699) (lf 1008923973604081750) (lf 11879702699) (lf 11879702699)) (node (lf 7047028745) (lf 9150539925943575281722) (lf 7047028745) (lf 7047028745)) (node (lf 61029942616103) (lf 7674512142180183867400) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 84023517546408279781031942) (lf 900814488306286599) (lf 909834889216999492) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 8486322023603420708908) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1712209) (lf 9371864833728054919240) (lf 1712209) (lf 1712209)) (node (lf 17181819088) (lf 5903624713299868942348) (lf 17181819088) (lf 17181819088))) (node (node (lf 53330676293649) (lf 918834384642424843) (lf 53330676293649) (lf 53330676293649)) (node (lf 96111964126363120197550110) (lf 9371981911925203976236) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135804653068439) (lf 9150593983432754987092) (lf 135804653068439) (lf 135804653068439)) (node (lf 1720444884563509310) (lf 7453376395475658784780) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13221601413) (lf 3309873) (lf 891813891624452122) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1026930675263766600) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670172896167502018) (lf 8265096208204882935862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1144037465621479638) (lf 134700912672800) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1187857) (lf 3514795) (lf 936849888703545382) (lf 1187857)) (node (lf 1369129474381430800) (lf 1035947767908483083) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 13893214411) (lf 9372062984415078187066) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365720846502) (lf 7010483398720960593928) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1261025489326342152) (lf 1026915279751708679) (lf 7453367415764194721854) (lf 1261025489326342152)) (node (lf 9076626847213796245654) (lf 8265006130714777223212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101206733) (lf 8412724213885960978504) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 7453160222693544607756) (lf 2023635) (lf 2023635))) (node (node (lf 15235063971) (lf 1116992772475125814) (lf 15235063971) (lf 15235063971)) (node (lf 1144019321196298414) (lf 8265042163909842763828) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 712777) (lf 9371954913417183887446) (lf 712777) (lf 712777)) (node (lf 2105599) (lf 828755799856988180) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13490069641) (lf 3522875) (lf 7453277327278972731424) (lf 13490069641)) (node (lf 26941055131661) (lf 1008918473160097803) (lf 26941055131661) (lf 26941055131661)) (node (lf 118210990497987) (lf 9371954895824997842998) (lf 118210990497987) (lf 118210990497987)) (node (lf 141302345375905) (lf 1103486374122078256) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 11879456905) (lf 3482023) (lf 7453277332776530870314) (lf 11879456905)) (node (lf 3691421747) (lf 1144037459715145824) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301387) (lf 9371864829330008408128) (lf 121510062301387) (lf 121510062301387)) (node (lf 15973761226) (lf 7010528434717234380808) (lf 15973761226) (lf 15973761226))) (node (node (lf 10403094669) (lf 900818890580885556) (lf 8781650087062056714310) (lf 10403094669)) (node (lf 1414164371814629418) (lf 8043699245025388494892) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14295916739) (lf 9371900864724097204300) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 7453205258689818394636) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517413499043) (lf 1008908580172857402) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197695649) (lf 8412679166894570913844) (lf 141300197695649) (lf 141300197695649)) (node (lf 1558297154224275482) (lf 9150621011627589025888) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 8191075027137100775446) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 828753600967917590) (lf 155653)) (node (lf 15369347237) (lf 1035930178205564986) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595480224) (lf 8412697181293080428596) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 122610245066955) (lf 9372063007504822370404) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 352267) (lf 3350935) (lf 7453340377673756033056) (lf 352267)) (node (lf 3288703013) (lf 1035940071326973963) (lf 3288703013) (lf 3288703013)) (node (lf 127008023044291) (lf 9372062982216054931510) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153045214564843680) (lf 134703329247300) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1204243) (lf 3539315) (lf 936849888971980842) (lf 1204243)) (node (lf 12282405043) (lf 1117018059967332359) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301325) (lf 9371900858127027437632) (lf 121510062301325) (lf 121510062301325)) (node (lf 827469) (lf 891813890416492552) (lf 827469) (lf 827469))) (node (node (lf 10805747853) (lf 963869285364187188) (lf 10805747853) (lf 10805747853)) (node (lf 103916399583387) (lf 9371864818334892130348) (lf 103916399583387) (lf 103916399583387)) (node (lf 14698569923) (lf 9371909871923351961676) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 8191093036038052151308) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1138823) (lf 3293463) (lf 8191210135125922136086) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1008911878707740736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8338874188302428700867) (lf 8264979114614571089974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 1103463281961631756) (lf 14832804045) (lf 14832804045))) (node (node (lf 11610988677) (lf 3162443) (lf 7305676355290286866468) (lf 11610988677)) (node (lf 846773498580074636) (lf 1035944469373550603) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 4899528713) (lf 9371846811632964010042) (lf 4899528713) (lf 4899528713)) (node (lf 13134550210374361710628) (lf 134704133898320) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 12147925139) (lf 3506559) (lf 855780693203468336) (lf 12147925139)) (node (lf 101716973625493) (lf 8264952087519248678956) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449862223) (lf 9371972915721065496640) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 891787499989942280) (lf 16040911023) (lf 16040911023))) (node (node (lf 6375612447) (lf 1116991672963498036) (lf 6375612447) (lf 6375612447)) (node (lf 1581245) (lf 8486484153190006341676) (lf 1581245) (lf 1581245)) (node (lf 6376054855) (lf 8265105231896812109908) (lf 6376054855) (lf 6376054855)) (node (lf 2105589) (lf 7453277316283856453644) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 7010510430214329516058) (lf 2483134469)) (node (lf 12416589989) (lf 954873081225707592) (lf 12416589989) (lf 12416589989)) (node (lf 125908377182403) (lf 8412616117599299239990) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025195735) (lf 134702523662358) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 81605370723245044590002182) (lf 3391835) (lf 8781559996377811468324) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1035945571368353878) (lf 12819226795) (lf 12819226795)) (node (lf 114362699792580) (lf 9371909862027747311674) (lf 114362699792580) (lf 114362699792580)) (node (lf 108203214782563847118798918) (lf 7305586267904576503816) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117659959222406) (lf 954857684640038923) (lf 999907981276201030) (lf 117659959222406)) (node (lf 105015777091735) (lf 7527109346167288709164) (lf 105015777091735) (lf 105015777091735)) (node (lf 12396576851988690042896) (lf 9150539933640156676168) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 828743704692031500) (lf 974947) (lf 974947))) (node (node (lf 123708011454609) (lf 981884780365135883) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691372719) (lf 8264979113515059462196) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108003719927611542) (lf 9150621005030519259220) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358887615) (lf 909804097522712588) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 188423) (lf 3473717) (lf 7453340374375221149722) (lf 188423)) (node (lf 102816082665643) (lf 1117002667811340360) (lf 102816082665643) (lf 102816082665643)) (node (lf 8412670172896167501956) (lf 8043744286519220420662) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6510338129) (lf 1103478676869480486) (lf 6510338129) (lf 6510338129))) (node (node (lf 2214731785) (lf 3457383) (lf 7453340380972290916390) (lf 2214731785)) (node (lf 12953460909) (lf 1144034161448697946) (lf 12953460909) (lf 12953460909)) (node (lf 14698504387) (lf 8412616123096857378880) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755045) (lf 6272631650169745866760) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10404369013426501148682) (lf 1116987274648551468) (lf 8191291221909447508030) (lf 10404369013426501148682)) (node (lf 136901614297269) (lf 7527172396562072010796) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101206673) (lf 9150611991234194735176) (lf 15101206673) (lf 15101206673)) (node (lf 1108019663920054450) (lf 6272586616372495335436) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8338730055520019054755) (lf 864793392365174842) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926222913568) (lf 7822338320538517733428) (lf 175926222913568) (lf 175926222913568)) (node (lf 8120868937) (lf 9372062999808240975958) (lf 8120868937) (lf 8120868937)) (node (lf 17249018049) (lf 7453376399873705295892) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 548871) (lf 3244301) (lf 8191102048734865047574) (lf 548871)) (node (lf 99517413499013) (lf 1144016568994218042) (lf 99517413499013) (lf 99517413499013)) (node (lf 4765294659) (lf 8486511179185817124916) (lf 4765294659) (lf 4765294659)) (node (lf 999920078253867210) (lf 1103464381204840456) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1400971) (lf 3522881) (lf 7453367399271520305184) (lf 1400971)) (node (lf 97318390292645) (lf 1117004867103031372) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466154191170060422) (lf 7896071256936496496698) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504023779) (lf 16443179112) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403094675) (lf 3424633) (lf 855777394668585002) (lf 10403094675)) (node (lf 12550856883) (lf 1144039658134208523) (lf 12550856883) (lf 12550856883)) (node (lf 990904631520952460) (lf 8486466149786613104704) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438291535) (lf 7231979435594699227144) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14832377997) (lf 981883684142137396) (lf 14832377997) (lf 14832377997)) (node (lf 102816351084699) (lf 8412670155297269645356) (lf 102816351084699) (lf 102816351084699)) (node (lf 5704818709) (lf 9371927886321861476428) (lf 5704818709) (lf 5704818709)) (node (lf 17114783959) (lf 7010510422517748121612) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335435) (lf 3277083) (lf 7674737329858134196246) (lf 1335435)) (node (lf 12282355879) (lf 1026926274868150283) (lf 12282355879) (lf 12282355879)) (node (lf 55530505183301) (lf 7379562420672666271798) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034775) (lf 1103478675124649996) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 7527046280383705464964) (lf 3178833) (lf 8781415881189735350308) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 1117009265149542484) (lf 4228259887) (lf 4228259887)) (node (lf 44535120437257) (lf 8265060181606887161914) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099004218327990436) (lf 828739306377019400) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14295408773) (lf 819749693805658123) (lf 909823888732012592) (lf 14295408773)) (node (lf 9002857884217955877012) (lf 7379517379178834346028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16040730831) (lf 7822338331533634011208) (lf 16040730831) (lf 16040730831)) (node (lf 16040911055) (lf 909801898499457032) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228112407) (lf 837769590141796363) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 8486511174787770613804) (lf 1564735) (lf 1564735)) (node (lf 52232641372183) (lf 9371909876321398472788) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007229) (lf 999900281742016524) (lf 2007229) (lf 2007229)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 7305676349792728727578) (lf 4630814725)) (node (lf 828759099600830600) (lf 963880277192015883) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125908377215173) (lf 7822338321638029361206) (lf 125908377215173) (lf 125908377215173)) (node (lf 140202833862871) (lf 1103492969715548186) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1695889) (lf 3539291) (lf 7453250308979743342630) (lf 1695889)) (node (lf 16040583343) (lf 1144031962157006934) (lf 16040583343) (lf 16040583343)) (node (lf 114362699776136) (lf 8486511182484352008250) (lf 114362699776136) (lf 114362699776136)) (node (lf 131407143526567) (lf 675614717875765256) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214780937) (lf 963864887586111532) (lf 999910180299456586) (lf 2214780937)) (node (lf 105015642841239) (lf 9150422824656682041388) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027448525) (lf 8486466154184659615816) (lf 14027448525) (lf 14027448525)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987))) (node (node (lf 2885984291) (lf 1026920779659116598) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866551) (lf 8043645206227906461748) (lf 140200551866551) (lf 140200551866551)) (node (lf 5839167561) (lf 8412697199984778100822) (lf 5839167561) (lf 5839167561)) (node (lf 140203773386943) (lf 7453160227091591118868) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1237127) (lf 3424567) (lf 909811794104107034) (lf 1237127)) (node (lf 12550774955) (lf 954875276826345483) (lf 12550774955) (lf 12550774955)) (node (lf 56630687899719) (lf 9150548930943806783542) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401457250336) (lf 1103492970520854566) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 5436088337) (lf 3342697) (lf 8191246172719034187814) (lf 5436088337)) (node (lf 12953460909) (lf 1035951068658057312) (lf 12953460909) (lf 12953460909)) (node (lf 44535388921869) (lf 7822338327135587500096) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621353597059760200) (lf 7010510420318724866056) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14698373275) (lf 1144008872681259052) (lf 891820485338775620) (lf 14698373275)) (node (lf 12953526453) (lf 8265042159511796252716) (lf 12953526453) (lf 12953526453)) (node (lf 6107603027) (lf 9372062992111659581512) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 7305604284502109274124) (lf 2007221) (lf 2007221))) (node (node (lf 29140078338053) (lf 954865384644313146) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691323553) (lf 9150503893848021368884) (lf 106115691323553) (lf 106115691323553)) (node (lf 794697) (lf 8486529214475047567450) (lf 794697) (lf 794697)) (node (lf 3187075) (lf 8191264177221939052564) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 7453277321781414592534) (lf 286739)) (node (lf 8412526040113556504708) (lf 900825487919087680) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 9150611980239078457396) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 134702523547656) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 9887797105876965343236) (lf 3227973) (lf 909815092638990368) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 963886877818667092) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453701) (lf 9150449853951027707962) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892579) (lf 1103490773510832196) (lf 1892579) (lf 1892579))) (node (node (lf 12013723795) (lf 3539321) (lf 8191264189316566958122) (lf 12013723795)) (node (lf 12550824083) (lf 1144040757645852683) (lf 12550824083) (lf 12550824083)) (node (lf 5436465223) (lf 8412697187890150195264) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538181550126) (lf 855758702970912776) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 990879889287708812) (lf 1008905281906409524) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 846779546229620890) (lf 8043744281021662281772) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1098999269653364932) (lf 9371954907919625748556) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 828755799320117260) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597603) (lf 3195173) (lf 6272613645666841002010) (lf 1597603)) (node (lf 127005875364007) (lf 1035933476740448320) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 8265006136212335362102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825498701855) (lf 1103492968776024076) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 385041) (lf 3293521) (lf 792723701350400036) (lf 385041)) (node (lf 4228243495) (lf 981902372551442443) (lf 4228243495) (lf 4228243495)) (node (lf 7047094345) (lf 8043735281518988918842) (lf 7047094345) (lf 7047094345)) (node (lf 57731273482311) (lf 828743704423596040) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1237015) (lf 864785695515344940) (lf 936853188446388286) (lf 1237015)) (node (lf 11437260579116744491030) (lf 8043600165833586163756) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14966972615) (lf 8412634141893413404744) (lf 14966972615) (lf 14966972615)) (node (lf 17248936113) (lf 1071931485487693832) (lf 17248936113) (lf 17248936113))) (node (node (lf 4362346527) (lf 900819990092513334) (lf 4362346527) (lf 4362346527)) (node (lf 69823350956063) (lf 9150611975841031946284) (lf 69823350956063) (lf 69823350956063)) (node (lf 118211661586583) (lf 9371927890719907987540) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438225983) (lf 8191210129628363997196) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 765696606027989018) (lf 13221568645)) (node (lf 101166882275464) (lf 1008916276754251848) (lf 101166882275464) (lf 101166882275464)) (node (lf 117111747289221) (lf 9150503894947532996662) (lf 117111747289221) (lf 117111747289221)) (node (lf 140202699612367) (lf 1103489671583268896) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1695879) (lf 3318163) (lf 882806693175001126) (lf 1695879)) (node (lf 11215908654132681342992) (lf 1008926169741606923) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12175256455500821782538) (lf 9371972912422530613306) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 131407143297191) (lf 7305604282303086018568) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 270357) (lf 1008900883591462956) (lf 122058139566174) (lf 270357)) (node (lf 7010591510958326464662) (lf 7822284272944942678060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085556937) (lf 8486484168583169130568) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007251) (lf 8781316788803793485836) (lf 2007251) (lf 2007251))) (node (node (lf 11208532131) (lf 1035927979182309430) (lf 11208532131) (lf 11208532131)) (node (lf 1144019871287689398) (lf 7527172400960118521908) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 8120967255) (lf 8412724221582542372950) (lf 8120967255) (lf 8120967255)) (node (lf 1153061708313116862) (lf 7453223277486374420500) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 4899086345) (lf 3391803) (lf 7453232291282698944544) (lf 4899086345)) (node (lf 6862972516324592599178) (lf 981896874993221643) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217821732469624815622) (lf 8412724203990356328502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025113761) (lf 1103489672254357546) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11879456909) (lf 3285391) (lf 8781650069469870669862) (lf 11879456909)) (node (lf 1450129) (lf 1117015861950873696) (lf 1450129) (lf 1450129)) (node (lf 5167947789) (lf 8412634137495366893632) (lf 5167947789) (lf 5167947789)) (node (lf 16040878251) (lf 747672311913824264) (lf 16040878251) (lf 16040878251))) (node (node (lf 10805797005) (lf 837768490630152203) (lf 8191291226307494019142) (lf 10805797005)) (node (lf 1531963) (lf 9371846803936382615596) (lf 1531963) (lf 1531963)) (node (lf 6107586627) (lf 8412670172889455689804) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 8781343810401557757964) (lf 8121147479) (lf 8121147479))) (node (node (lf 11611185315) (lf 963872584167505978) (lf 11611185315) (lf 11611185315)) (node (lf 106115557105825) (lf 9150539922645040398388) (lf 106115557105825) (lf 106115557105825)) (node (lf 52232909840411) (lf 8486529217773582450784) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 828750302432985110) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 999900282413105174) (lf 1138821)) (node (lf 10846928735012479320070) (lf 963875882433953856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161600707) (lf 7379535399074901999670) (lf 14161600707) (lf 14161600707)) (node (lf 1810651) (lf 1103492968507588616) (lf 1810651) (lf 1810651))) (node (node (lf 112709673787525) (lf 3227975) (lf 7453232293481722200100) (lf 112709673787525)) (node (lf 846773498580123812) (lf 1008922871206674443) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436416071) (lf 8265042167208377647162) (lf 5436416071) (lf 5436416071)) (node (lf 1859747) (lf 1103496271203270726) (lf 1859747) (lf 1859747))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 909828291610361904) (lf 7748434236364146507923)) (node (lf 169328347856932) (lf 1144050654123114616) (lf 169328347856932) (lf 169328347856932)) (node (lf 6375989323) (lf 9150593972437638709312) (lf 6375989323) (lf 6375989323)) (node (lf 1958095) (lf 882780300735184904) (lf 1958095) (lf 1958095))) (node (node (lf 990895282853150860) (lf 1035926877187244043) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12685107373) (lf 9150548925446248644652) (lf 12685107373) (lf 12685107373)) (node (lf 1098999269653250196) (lf 9150621000632472748108) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140754200477940) (lf 8191120057635816423436) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 6493992588950267789338) (lf 1409359877)) (node (lf 11208532105) (lf 1144019867529101376) (lf 11208532105) (lf 11208532105)) (node (lf 117111478853827) (lf 7527172402059630149686) (lf 117111478853827) (lf 117111478853827)) (node (lf 69825364418591) (lf 1103478675661520916) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 647179) (lf 3490133) (lf 7453340379872779288612) (lf 647179)) (node (lf 11879702695) (lf 1026938371845161046) (lf 11879702695) (lf 11879702695)) (node (lf 114912455614661) (lf 9371900854828492554298) (lf 114912455614661) (lf 114912455614661)) (node (lf 65427989127239) (lf 666607518621007880) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 118209782145171) (lf 900814492534374444) (lf 936856486981271620) (lf 118209782145171)) (node (lf 11437512784544503480342) (lf 9150404810258172526636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 44535523156041) (lf 7896161336625625464904) (lf 44535523156041) (lf 44535523156041)) (node (lf 17181819056) (lf 6051198665889813790732) (lf 17181819056) (lf 17181819056))) (node (node (lf 10625756967207516225552) (lf 918834388870463542) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 96114251522628260181950494) (lf 9372062976718496792620) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135804116066455) (lf 9371954912317672259668) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884026638398) (lf 8191246158425383026700) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 11074183301) (lf 3326257) (lf 909828290133966874) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 1026930672914726923) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7822338331541218279556) (lf 8412670160794827784246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1144037465621479630) (lf 1103475378200330276) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1140957193) (lf 3391845) (lf 999900283486847014) (lf 1140957193)) (node (lf 11879702701) (lf 1117012562409111563) (lf 11879702701) (lf 11879702701)) (node (lf 13758980291) (lf 7527172407557188288576) (lf 13758980291) (lf 13758980291)) (node (lf 1071983720075411622) (lf 7305631303900850290696) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1269787) (lf 1026915282100977708) (lf 7453376422963449479230) (lf 1269787)) (node (lf 9076653869361651826838) (lf 8412580083304722071596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027432081) (lf 8486511190180933402696) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 8781325796003048243212) (lf 2023603) (lf 2023603))) (node (node (lf 11476983971) (lf 1144014369970962486) (lf 11476983971) (lf 11476983971)) (node (lf 1581121) (lf 8412616116499787612212) (lf 1581121) (lf 1581121)) (node (lf 991319) (lf 8486529212276024311894) (lf 991319) (lf 991319)) (node (lf 17249067233) (lf 7453250299084138692628) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 900799099506311300) (lf 3211583) (lf 855785095008075808) (lf 900799099506311300)) (node (lf 3288703019) (lf 1026932874287022156) (lf 3288703019) (lf 3288703019)) (node (lf 127007083520195) (lf 9150611981338590085174) (lf 127007083520195) (lf 127007083520195)) (node (lf 1153045214564942032) (lf 1103489672657010736) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14026940553) (lf 3359091) (lf 792726999885283370) (lf 14026940553)) (node (lf 3959857203) (lf 1144037459110920203) (lf 3959857203) (lf 3959857203)) (node (lf 114912724082829) (lf 7896161332227578953792) (lf 114912724082829) (lf 114912724082829)) (node (lf 15973761194) (lf 7453250292487068925960) (lf 15973761194) (lf 15973761194))) (node (node (lf 12684845205) (lf 918833289090400308) (lf 936859780147445834) (lf 12684845205)) (node (lf 1414164371814629402) (lf 8265060173910305767468) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14295916691) (lf 8043744298613848326220) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 6272631652368769122316) (lf 8523800631) (lf 8523800631))) (node (node (lf 125905692565667) (lf 1008908580441292858) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197630113) (lf 8486466143189543338036) (lf 141300197630113) (lf 141300197630113)) (node (lf 1558297154224209946) (lf 9371981940512506298464) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3383707) (lf 720658410730946582) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 7010510428015306260502) (lf 286725)) (node (lf 12148056197) (lf 1116994971229945914) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933327044768) (lf 9150566944242804670516) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 122610245066907) (lf 9372063008604333998182) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 614411) (lf 3375425) (lf 7674701306558673305632) (lf 614411)) (node (lf 3288702989) (lf 1117004865827602439) (lf 3288702989) (lf 3288702989)) (node (lf 127008023109831) (lf 7379562422871689527354) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214430625952) (lf 134703463465030) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1812111379) (lf 3252619) (lf 999900283755282474) (lf 1812111379)) (node (lf 12550840499) (lf 1117018060974129252) (lf 12550840499) (lf 12550840499)) (node (lf 990906280989769924) (lf 8043744292016778559552) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 827437) (lf 909828288926007304) (lf 827437) (lf 827437))) (node (node (lf 12684894357) (lf 963869282075574283) (lf 12684894357) (lf 12684894357)) (node (lf 105015911276715) (lf 7896161321232462676012) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698569875) (lf 8265123241897275113548) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 738667311682322444) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204359) (lf 3424537) (lf 855766399552307222) (lf 1204359)) (node (lf 11745419427) (lf 1008911876090232843) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 8412553067204515938358) (lf 1613893) (lf 1613893)) (node (lf 1810645) (lf 1103466580496564236) (lf 1810645) (lf 1810645))) (node (node (lf 13758472325) (lf 3195211) (lf 7453250307880231714852) (lf 13758472325)) (node (lf 1433647) (lf 1035944471856726100) (lf 1433647) (lf 1433647)) (node (lf 57729259986953) (lf 7822338323837052616762) (lf 57729259986953) (lf 57729259986953)) (node (lf 125909316706469) (lf 134705073422430) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14295408787) (lf 3539327) (lf 7453367408067613327408) (lf 14295408787)) (node (lf 103915996881045) (lf 9150395803058917769260) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027448523) (lf 9150620994035402981440) (lf 14027448523) (lf 14027448523)) (node (lf 17114718415) (lf 8781541966586139164680) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080595991) (lf 1144013269854748683) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 9150566939844758159404) (lf 12685058221) (lf 12685058221)) (node (lf 6376054807) (lf 8412679184486756958292) (lf 6376054807) (lf 6376054807)) (node (lf 2105565) (lf 792710507210866700) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 7453232287984164061210) (lf 4630618117)) (node (lf 11879620745) (lf 954873081494143048) (lf 11879620745) (lf 11879620745)) (node (lf 117111747322053) (lf 8486403093894271664182) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025195727) (lf 1103489670912180246) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1187979) (lf 3440987) (lf 6494019617145101828134) (lf 1187979)) (node (lf 16040452267) (lf 1117010364392734806) (lf 16040452267) (lf 16040452267)) (node (lf 936859236700815496) (lf 8412697184591615311930) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108203214782563847118798886) (lf 7453160220494521352200) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214780949) (lf 954857688331354156) (lf 108864000032838) (lf 2214780949)) (node (lf 135802505339063) (lf 7822257251347178405932) (lf 135802505339063) (lf 135802505339063)) (node (lf 12396644407632502259728) (lf 9371900862525073948744) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974931) (lf 7010429357724455305228) (lf 974931) (lf 974931))) (node (node (lf 123158188531856) (lf 981884783653765174) (lf 123158188531856) (lf 123158188531856)) (node (lf 140200686117047) (lf 9150422829054728552500) (lf 140200686117047) (lf 140200686117047)) (node (lf 1108007568553853078) (lf 9371981933915436531796) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310388959) (lf 8781559983183671934988) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 319495) (lf 3522869) (lf 7453376403172240179226) (lf 319495)) (node (lf 11745468587) (lf 1117002668079775816) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 6510338081) (lf 134702523793446) (lf 6510338081) (lf 6510338081))) (node (node (lf 3288473609) (lf 3539303) (lf 855775195645329446) (lf 3288473609)) (node (lf 11879686289) (lf 1026943869403299936) (lf 11879686289) (lf 11879686289)) (node (lf 8043708269824413548682) (lf 8486403099391829803072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 57731273498697) (lf 7453223270889304653832) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 85232590957989897410068490) (lf 1116987273641295883) (lf 999903577860980798) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 7822320301741961707564) (lf 12953526455) (lf 12953526455)) (node (lf 8265082710607389065360) (lf 9371972920119112007752) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040053) (lf 6493947545257412608012) (lf 2040053) (lf 2040053))) (node (node (lf 1351717) (lf 900822189115768890) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 7896125296833490157620) (lf 106115691389105) (lf 106115691389105)) (node (lf 696393) (lf 8412724223781565628506) (lf 696393) (lf 696393)) (node (lf 2105569) (lf 7674737328758622568468) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 6494019608349008805910) (lf 155659)) (node (lf 125906229502117) (lf 1144016568389681163) (lf 125906229502117) (lf 125906229502117)) (node (lf 5033730115) (lf 9150593965840568942644) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867162) (lf 1103469878763061256) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1663115) (lf 3547567) (lf 7453376406470775062560) (lf 1663115)) (node (lf 103915728511147) (lf 1144026463994478603) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466157489772093574) (lf 8265006138411358617658) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876195) (lf 1103489673596534846) (lf 1876195) (lf 1876195))) (node (node (lf 12013707411) (lf 3449251) (lf 7453367404769078444074) (lf 12013707411)) (node (lf 12282388643) (lf 1117019160485757030) (lf 12282388643) (lf 12282388643)) (node (lf 990906280989720716) (lf 9150548936441364922432) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826438291503) (lf 7305766411889671651336) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12684796045) (lf 1008905279020367879) (lf 12684796045) (lf 12684796045)) (node (lf 855787295844221098) (lf 8486457131592242069548) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1531270608053633044) (lf 8412724216084984234060) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783927) (lf 7453232280287582666764) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597579) (lf 3293467) (lf 891795196571336726) (lf 1597579)) (node (lf 15503581351) (lf 1026926277485690944) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 7527136373262611120182) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825498701915) (lf 134702523580428) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 139275) (lf 3211601) (lf 7010555471708161441828) (lf 139275)) (node (lf 7449485359) (lf 1144030862645379156) (lf 7449485359) (lf 7449485359)) (node (lf 7047028805) (lf 9150503897146556252218) (lf 7047028805) (lf 7047028805)) (node (lf 134155788124324) (lf 7010393326728413020168) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 14295670933) (lf 819749699509993516) (lf 8781560002974881234992) (lf 14295670933)) (node (lf 9002857885867424645268) (lf 7527091331768779194412) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 13893198023) (lf 7896125307828606435400) (lf 13893198023) (lf 13893198023)) (node (lf 17114718415) (lf 8781559980984648679432) (lf 17114718415) (lf 17114718415))) (node (node (lf 6375596055) (lf 837769595577647158) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 9150593961442522431532) (lf 35738356244535) (lf 35738356244535)) (node (lf 103367511432038389123694614) (lf 8265123246295321624660) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1810621) (lf 101164465848332) (lf 1810621) (lf 1810621)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 7453250302382673575962) (lf 9463472261)) (node (lf 101166882275492) (lf 963880280748900424) (lf 101166882275492) (lf 101166882275492)) (node (lf 117111478853765) (lf 8265060179407863906358) (lf 117111478853765) (lf 117111478853765)) (node (lf 140202833862863) (lf 1103478676466827296) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1433739) (lf 3162463) (lf 828759099599880230) (lf 1433739)) (node (lf 8781505959783715651750) (lf 1144031961552699403) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663051) (lf 9150593969139103825978) (lf 1663051) (lf 1663051)) (node (lf 127008828350631) (lf 6125012661583527231496) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 270359) (lf 981879282806915079) (lf 111063023288394) (lf 270359)) (node (lf 105015642742935) (lf 9371783753541599313964) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085573321) (lf 9150548940839411433544) (lf 123709085573321) (lf 123709085573321)) (node (lf 1666396739890462770) (lf 7674512144379207122956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2886000675) (lf 1026920777309929483) (lf 2886000675) (lf 2886000675)) (node (lf 140200551866543) (lf 8265006135112823734324) (lf 140200551866543) (lf 140200551866543)) (node (lf 8120885333) (lf 8486484176279750525014) (lf 8120885333) (lf 8120885333)) (node (lf 1153061708850118878) (lf 6272586620770541846548) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1368199) (lf 3473719) (lf 7453223284083444187168) (lf 1368199)) (node (lf 11745452195) (lf 963882479503720524) (lf 11745452195) (lf 11745452195)) (node (lf 56630151012419) (lf 9371909859828724056118) (lf 56630151012419) (lf 56630151012419)) (node (lf 123710025212113) (lf 134701315325990) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 5436219409) (lf 3162479) (lf 7674755353052736733222) (lf 5436219409)) (node (lf 11879686289) (lf 1035951066443415563) (lf 11879686289) (lf 11879686289)) (node (lf 42336231399437) (lf 7896125303430559924288) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757368004680) (lf 7305658325498614562824) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 120409073868947) (lf 819754097288069172) (lf 936856481612562500) (lf 120409073868947)) (node (lf 16711622837) (lf 8412616112101741101100) (lf 16711622837) (lf 16711622837)) (node (lf 6107619411) (lf 7896161338824648720460) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7453178237092054122508) (lf 2023543) (lf 2023543))) (node (node (lf 55528894341157) (lf 954865381221548043) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744801) (lf 7896161325630509187124) (lf 141300197744801) (lf 141300197744801)) (node (lf 991329) (lf 9150612001129799385178) (lf 991329) (lf 991329)) (node (lf 3195139) (lf 8781559987581718446100) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548899) (lf 3211535) (lf 855785094336987158) (lf 548899)) (node (lf 1368103) (lf 918839886160166976) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 9150620987438333214772) (lf 14161584323) (lf 14161584323)) (node (lf 15101305051) (lf 1103486371437723656) (lf 15101305051) (lf 15101305051))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 6272640672762163413028) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 981901273039798283) (lf 103915460059277) (lf 103915460059277)) (node (lf 4899528773) (lf 7527172404258653405242) (lf 4899528773) (lf 4899528773)) (node (lf 15504007363) (lf 1103496271069052996) (lf 15504007363) (lf 15504007363))) (node (node (lf 14161207443) (lf 3187075) (lf 909820590197129258) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 1144040758518464614) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6376005711) (lf 9150566950839874437184) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 7305793433487435923464) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 990895282853200020) (lf 1026919680147488820) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 855786745484361882) (lf 8265105209906579554348) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1098999269653364884) (lf 8486529206778466173004) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372063017957162926262) (lf 7010528436916257636364) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 7010483408616565243930) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1116998269764829248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 8412580088802280210486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825364451415) (lf 1103496267310956556) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 647185) (lf 3342673) (lf 891813892295540772) (lf 647185)) (node (lf 7449468967) (lf 1008923973335646294) (lf 7449468967) (lf 7449468967)) (node (lf 5436416009) (lf 8265096210403906191418) (lf 5436416009) (lf 5436416009)) (node (lf 57731273482279) (lf 7305577260705321746440) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 3691241495) (lf 864785690750451723) (lf 999903583229689918) (lf 3691241495)) (node (lf 11437512784544503578662) (lf 8264961094718503436332) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16040714439) (lf 8486421118188385828936) (lf 16040714439) (lf 16040714439)) (node (lf 16040730801) (lf 5534689831825006821388) (lf 16040730801) (lf 16040730801))) (node (node (lf 4362346513) (lf 900819985864507403) (lf 4362346513) (lf 4362346513)) (node (lf 34638576148527) (lf 9371972904725949218860) (lf 34638576148527) (lf 34638576148527)) (node (lf 135804653068487) (lf 8412724220483030745172) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884563640414) (lf 855760901994168332) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 8781415875692177211418) (lf 10000375941)) (node (lf 101166882259080) (lf 1008916277022687304) (lf 101166882259080) (lf 101166882259080)) (node (lf 125907840311429) (lf 9371864823832450269238) (lf 125907840311429) (lf 125907840311429)) (node (lf 140202699579599) (lf 1103492970118201376) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1695919) (lf 3342687) (lf 891813892429758502) (lf 1695919)) (node (lf 1369121227842879504) (lf 1008926172627337306) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12175256455500754599946) (lf 9150620990736868098106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805189808295) (lf 7453178234893030866952) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 172041) (lf 1008900880973791243) (lf 130854232637544) (lf 172041)) (node (lf 9076653869361651925158) (lf 7896071249239915102252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027432137) (lf 9150566955237920948296) (lf 14027432137) (lf 14027432137)) (node (lf 2007219) (lf 6272568601973985820684) (lf 2007219) (lf 2007219))) (node (node (lf 11476967587) (lf 1116992772206690358) (lf 11476967587) (lf 11476967587)) (node (lf 1144019871287689390) (lf 7822320306140008218676) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 794711) (lf 8486511197877514797142) (lf 794711) (lf 794711)) (node (lf 1148553160883421374) (lf 828753600833699860) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9740205138888510980100) (lf 3440955) (lf 828755800662294560) (lf 9740205138888510980100)) (node (lf 1417261) (lf 1008918473160097799) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768226848774) (lf 8486511180285328752694) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345490593) (lf 1103492970789290026) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 14026940557) (lf 3309935) (lf 7010555475006696325162) (lf 14026940557)) (node (lf 12953460881) (lf 1117015860944044043) (lf 12953460881) (lf 12953460881)) (node (lf 12248998395249496195084) (lf 8486421113790339317824) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040681643) (lf 8781397851398063046664) (lf 16040681643) (lf 16040681643))) (node (node (lf 12684894363) (lf 864790088797028363) (lf 936857581124190278) (lf 12684894363)) (node (lf 34638576050203) (lf 7822338316140471222316) (lf 34638576050203) (lf 34638576050203)) (node (lf 14430150867) (lf 8486457149184428113996) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 6272613637970259607564) (lf 8121147447) (lf 8121147447))) (node (node (lf 12148056227) (lf 981886979388424203) (lf 12148056227) (lf 12148056227)) (node (lf 106115288670369) (lf 8043744285419708792884) (lf 106115288670369) (lf 106115288670369)) (node (lf 50033349713947) (lf 9150612004428334268512) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326211) (lf 7010483406417541988374) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 101165136936982) (lf 1204357)) (node (lf 10847144907794593103878) (lf 963875879145439243) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235342531) (lf 7527109351664846848054) (lf 15235342531) (lf 15235342531)) (node (lf 15101305045) (lf 1103496267042521096) (lf 15101305045) (lf 15101305045))) (node (node (lf 11611021453) (lf 3260743) (lf 6494019616045590200356) (lf 11611021453)) (node (lf 792728653582860428) (lf 1008922874092453972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57729796874311) (lf 8412616119798322495546) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 1103503967784779846) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3383707) (lf 999900284157935664) (lf 1220629)) (node (lf 169328347856916) (lf 7379508371979579588652) (lf 169328347856916) (lf 169328347856916)) (node (lf 7449731147) (lf 9371954901322555981888) (lf 7449731147) (lf 7449731147)) (node (lf 1958063) (lf 7453376393276635529224) (lf 1958063) (lf 1958063))) (node (node (lf 2214846491) (lf 1035926879670681652) (lf 2214846491) (lf 2214846491)) (node (lf 1548475) (lf 9371909854331165917228) (lf 1548475) (lf 1548475)) (node (lf 1761367) (lf 9371981929517390020684) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 765688909446594572) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 7453223280784909303834) (lf 2483101701)) (node (lf 12416589991) (lf 1144019866924613643) (lf 12416589991) (lf 12416589991)) (node (lf 125907571876035) (lf 7822320307239519846454) (lf 125907571876035) (lf 125907571876035)) (node (lf 105784551419033653416149022) (lf 134702523645972) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 385055) (lf 3539285) (lf 8191210142822503530532) (lf 385055)) (node (lf 12819243183) (lf 1026938369496236043) (lf 12819243183) (lf 12819243183)) (node (lf 110514274869385) (lf 8265105217603160948794) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273252903) (lf 828744803935240200) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 100065692762246) (lf 918828891043889196) (lf 107764488405060) (lf 100065692762246)) (node (lf 105015777091763) (lf 9371765739143089799212) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750395977) (lf 8265096218100487585864) (lf 53331750395977) (lf 53331750395977)) (node (lf 15973613744) (lf 6124985642184786214924) (lf 15973613744) (lf 15973613744))) (node (node (lf 12953329809) (lf 954863182198259723) (lf 12953329809) (lf 12953329809)) (node (lf 106115691405495) (lf 7379517383576880857140) (lf 106115691405495) (lf 106115691405495)) (node (lf 1108007568553951430) (lf 8486529211176512684116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304358953183) (lf 8781541968785162420236) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 936849887898239002) (lf 13221666949)) (node (lf 10994520702001000833034) (lf 1026930675532202056) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8412634141899923931268) (lf 8486457137089800208438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144037465621446862) (lf 1103478676735262756) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 2214731789) (lf 3359079) (lf 101166210678822) (lf 2214731789)) (node (lf 12953460911) (lf 1117012563684425818) (lf 12953460911) (lf 12953460911)) (node (lf 14698520779) (lf 7822320312737077985344) (lf 14698520779) (lf 14698520779)) (node (lf 1108012517094375590) (lf 7453205256490795139080) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 50031738740763) (lf 1026915279751708683) (lf 891817186803892286) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 8486367059599694495788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206729) (lf 9150593976835685220424) (lf 15101206729) (lf 15101206729)) (node (lf 1859795) (lf 5903651734897633214476) (lf 1859795) (lf 1859795))) (node (node (lf 15235080355) (lf 1144014369366392843) (lf 15235080355) (lf 15235080355)) (node (lf 35738356162593) (lf 8486403092794760036404) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510256201) (lf 9150611998930776129622) (lf 6510256201) (lf 6510256201)) (node (lf 17249067201) (lf 7453277320681902964756) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1138699) (lf 3244351) (lf 909828290536620064) (lf 1138699)) (node (lf 24741897609229) (lf 1026932871938015243) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211393167559) (lf 9371972910223507357750) (lf 118211393167559) (lf 118211393167559)) (node (lf 1013431976714698912) (lf 1103503966308384816) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11879587985) (lf 3391859) (lf 8781442906086034505770) (lf 11879587985)) (node (lf 3959873587) (lf 1144037459983581280) (lf 3959873587) (lf 3959873587)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973564586) (lf 7453277314084833198088) (lf 15973564586) (lf 15973564586))) (node (node (lf 14832328853) (lf 918833285130780683) (lf 8781587038866296668234) (lf 14832328853)) (node (lf 1414164371814563866) (lf 8412634126500250615852) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14698602707) (lf 8265105227498765598796) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 828752500785184780) (lf 7986798647) (lf 7986798647))) (node (node (lf 125906229436579) (lf 1026922976333217803) (lf 125906229436579) (lf 125906229436579)) (node (lf 7121298999747529801888) (lf 9150548929844295155764) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1558295504352788506) (lf 9372063005305799114848) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 6272631657866327261206) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p38760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3149188814a63b0b8406c483980c620e20b2c08302c94c6e20884d6a4db49b406253198562494298bc10326254c5644d88a79232229a989c08d05760362988c063018a205448b87ff00ee001c929530f85de0362986c7b50c854c2e2ad8742a61300ec04b481d818a207446a88f70e294bee073851b25f54c1e2898063082212842395257a4ae0312982c55d01b1207e40f80c4a6071ed41de5301818a205448b87ff00ed4bfe0828160a35b19a48d652fd900622c297dc4a7113b018c44e52f984f20b5297bc8150189494e929821e91ff246c47f874ea5eb0ddc1dd52f381ce4bc61ef82daa5df19a42a3526da4da088a440c8f511012086410882aa4c3006406292610fdd4bb646a884c910706a40418882a5d7241c44a52e983ae0a82973c10b2555228e44288a291070eec0b0888311aa20ba404c80901894b9640b80c4a4c70ddc062926302c146b60628547235a2052971c2c10e754b861a18404a5bf200c406425b86ee096a96ec62d1bf14b6e15f83d6a5b3021412d52d787620f8296ac92110eb246c43a52d391ea212a968c2c907ad4b3e12e92cd81264b2e42688d510214b26486888aa58f1dc43cd52139242231648d88c490e7484c439490d921e2432962c81d018922e648d88b8a587051c18f51dd85fa0c7a422c84523ba0b52960c1cf250f4a1c92852bf87c2486e90d8872a57b08e41ab52bb8ab61d0295cc77b0c621eea95bc2fd063920e692887ed8fda20e295ac2f308014ace17f83b906f9247648f891d24714ac629680d8a55f0b4412a52ad8a721972955c06d068a04fa94dc2fd25354aa6033881b107e03143868224a54f0974952c0c524c2211a951c91710894a86483883c9007241c401526f80ca0314937813aa53f031440a87ed8fda4a7642982daa5370c74905837ca533247c439529786ce0f6a3f9c83d0fe64a564788710a51b0c7491ad2350f35202e946880aa52709e4948c25d251f211c946d27505ad474602891d0a51703ac93c52899232202a3fec7fd123a1eea93dc08500ce073c93d928784ba20ec942c919108d49b6936883ca4d7070c204484180ce49ea404c815122e20223fac83910821fb43fa87ff114249aa40cc81901892276062881510321fb43f987ff113a49ae9358076a507241c44e5281881a49ec239927f90822354450527d90b60b5a93dc1cf043d49e606288150fda214c16b527781260b54405927592322152939c08f24e3149c06c4821920e2082937c82124db241c40c485b8fea216a935c00908e549a647a882ca4b7496c41c5267922e20e2414c9191051226648b8898a4cb0314931c82924c3246440b525f87da0f5a92bd25710394976085813e9047208c47a883ea4b7245c3ff525985e6102292bc21d24ab1fd44205253908203143fa881c82e3022c0b85251839e08720b8c11302e1493e16a80c510a6245c40a524d81960f6a925c08b02e1492629a8660a3271dc48c952478fb61c843e848718ed6111c31285948ff71fec43852458ed6047c3138596a417482c43952438ed61e82920c2f3247f1fa43a1523d8e9a17ea91dc0a10a1d48e63b887baa3f747ec4395237863e48d6485886192362182916c76d24591fe648687f911160f82919c2d107c148c63f688ad0a8948be1d487b0a45b0c14195522b8fc248a63c491f6a44f047c18f52258f121d9c3f283690f411e7e3b387e10f3d488e3ca92218ece1f843ce521f8e9a0c7a90ec1db006d486e3fe8886a42b1d9c2bb9214a4331df43dd521783720f8a90ac12f0b2d484e3fe888707c548461f18339241f221c434c91f10d1218e43183e30ff2222a906c91d2417247c42f52098c4e1ec2903c2fb063d481630d87b0a40704e419c52018fca1d9c1b887a0920324043a748bb921e22ea8ffc7830fa147f646588db10f1230e48f88c2a3f7247c48451f98aca1a1a8fbc7670f3947d60e18686a3e71fe44368338a3e3243c43151ef85ee0b8c06c51ed8c5202840e08198a3d70e943d851e9858a09d28f3c61b09be141a354c7690d5147963be83b3066d478e00f803308b90a4e0eb829304e947862dc85b10239171e20d85c68f471f8c3d151d5a3aa3ccc2518f20a3bf0b5c41c91dd922e214a8edc39d072947663ef91d787461ec28eac4b5093a3c928e5c659239617128e9c07109161e4424451d180d603e403e51cf913e23d441151cd87360c1c19451cb8cb21e3432e51c981a2035401b41db83b2076c3b251c780e214bc24451c58f061e1c32d51c380e21e743c287870921470639d8743058246fe29c80d8a37b1d643af85c2a37714ac32c51b98fca1e8a8dbcdff0f1a3762336c62f0cd9233e48b88cea36b188428751b38ece1e8a8d8c7670f061e828d7c543113246b648b88ac8b8f023c29784e68b83171c3ad85c0a35719ec33c87b08ce719cc33787b08ce319c43d851a98b8617043c891a6a343023c20a91a0a34f14a403884bd0826122a8d2c06b0a52130424551a380d603f4261807ca34313e429384e6a33f14a4260848883ff084c0ff8036a33b18a48cdc3ab0f61466631487b0a32f077413a48dd923623728cac6210f6115862a7856101b1464e3cd87b91212464648f891ca31f15ec2be8036a31b1d2418e518b85fe0ebc1bd518983ba0b0c11b5187a30e17542ec8ce2a30f33842f58d08a30b343c68e85d319d1) (ReplayFast.packedGroup 6 0x408c03680c5032a20f482c90d121f6020c0d482b506ee073c131884d11aa20bc10f813e90cb056483c483d90ca49741568085107a3f448238ed71ede00f40e780e704f64b3a41ed25d055a01b40d48377107a04fc15681cf26b520f60428f8f1fb209ec083931e832b408c41e8194a657020c996483d818a408c41e886590ca3bf2979c69b006d4976085906c90cb01b409f810b10a3055c7ee484790ca23ec428483d818a408c41e806d2656211c76b903902a649747e8484780da4bcc92e8846a5e70ab40e78107250d211e1568085039e0ddc13188471232215475c92f31fa54cae0368ef120ea054c92e8fd8907b408c41e81cf055a01b409f8105250e4174726818b031a03cc23781c723561f9c3a152ff8b7222563f3867c907b03148118ef100da04fc08581571fb1031681180c5032b41640ca90d0843f020c97f4195a1f60ad40e792cc818b408c44a80c5209e087c41e4193832a1ebc0c952f98492429a41ec06d24ba20f2927c5170a42444c2609110907b41e40aa8fdc843f06a404182ad00da03e40a2813f003e041408a810b00fa20f47cd91031fba010c07080f91cee0924853911703960a0c10f83dd25f20ea4196483d831a062c036813f021604540a2910301f239dc124832d25f211be1fd87b0843f019c16a924f10ae241c3f88837107a00640f9821f08de1a8c88884bf221d4be60e383730fc61e763c3879c818b0ab404281cf018a4be49958f6f207209ec12e88471232215416c532b839e0ab49ab8fa901c209ec995535b820a4a1a9abc1cf26ae09ec13c935984923e0a9abc2ad010a0ddc13188471232215416c8f7b01c24cae042837704c6213446a8811250e001404942d9855a0b6297cd2f920d741740e78085055a092481f827920d6097297cc1cf055a4b36943810520db01b409f42d981d60b62835c847123221544248907107a013c0788067055a01b403e821f20d603bc0759093212a130435f908ea0d70ab416b506781c209ec02192ce902f09ec13c8f82818b01b409f801f020a05140e782ad250e03140d8906b0b72419c82e8249207e41b413c86bf24f50316156905d00da03e403e81cf010a019c124903f20da09e493d825d0d7e211c83389190b72130440b906b018a41a2943c08503520ddc97c4895855a433482381a906ee225483a927587be03ac1bb82ad21b20214124909d039a09e442282629cdb49d44234895810a01b409f80310056007c082811502163f6444a8f8f01c209ec02192cc912b01b407c807d105b124c07c80851cda062c0b0882b105a241c47a88951096098c12f8017000e073413b909d015a0924274832b042a1a7c224843521d1408e811928721ca448c885913320ca4cac9a9d08501064d540759352a6ab09e412490bca6a7073c948c2ab25214cae04193531f660aac04181cf04f60974423891910aa4caa9a9c0f9055601ac027913304924a4c85e807d22c603bc13c916124f6130435f915ca527073c1558249252642f2943d28720b2434487d90152647020c0d4837702120ad40e792f9a5f2098a943c2ad20564c8c94390111f360ccc9a69351a14e0924881534d81c24d2603381cb0506477c10e5287855a02140e792871fe63d6c1bb8263108e246442a827b2657038416b52878666073c0428067055a4cac7b7827b250d4cae19981cf010a019c156837726994c8e15690cd208e402c7c7808503520ddc084827b263f097c97cd32b109940ae960902b20224be40a79078a5f306140a58fdca4a3019c1249323214d40ae156902b1fe60ccc0e7808500ce494441e89071092097413c92f5a07e092482e502b839e021403382ad06ee098c4248847109a241c48c88d5107a215441792f501de4c7c0e78067009e03c4156806b206201f481984c1043e1afc81552f586ee06a403382ad24a24cf4199934b04923fe480183df25f14b069609046a37719d48dd52c1a01604240d490cd06ee02141568161105a23d44258263039a427412490d885b30f7c16c5023a5823c440a89022a5834b0497a8ef120164d240a69074a69306140a48fd8a5eb4b0415a92f506663fcc80a8ec72022020c0738377039e098c423891910aa4d249788ff8a697020c0c28161020e3f329a4c18502ae3f3297ad34b1dae3fcc0a69039029206147e852c1a6924b0497a90d1219a3bc48238f8f055a02141bb80e7007609ec966d2cd04bd4bd619992f51fe54b069a492c126924d2c778934f82a2402a248c07109214d2e15a806701064d2c1bb81cf269b098c4248907107a49429a5d34720214d26872912320ca442c7888fb30556020c0e780e704f64a42960d04720b23dbc8278067056a020413d92c0a68f054477e53458cba197c9a1c57f0c254d0638d87db0fa94b4e969882ca5eb020c15a8333202a3b1c8088f5b01ce0ddc0e7827b251e098a203c2b500ce06a497a840724a14cfe3d387af080121fe15a81a906ee49441de8407907a241c43f43ff880e1ea41ff533da1b20ccc80d533b8c622e52454c88511514ce62ab8506a66f00cc231533581164c9a952d2a504c5468e02a91a2a66709e493c533180ce087a997c55f038d031607785170189206e40d80c4a65b041c0b0532b91aa20bc0b05329820614a406c532782064c9629580d8a647072c10e53218abe1d0a98fc33324a148c644c87fe902b)) (q (ReplayFast.packedGroup 6 0x4fe09f90d91f1e494484e82491de200ec070827b0552202a928c0e104f60aa492850f1911a0f8a09fd0f1018a04fc86c52cf8832105c3b252c18356236a09fc345030a402c7ec813f02923bc2878d0f121b14a4e28c85448f8b0b343e283d8a3871f648d850f1a1e23bc4062929323854aa633b87b0a5270fa407981c7031605248059291a556051408a839507a60f54166928f8fba1e3432687cea4ff21a442f527b855249de13c9251839a448e947825ca1e306147ec813f21b143be3f091b2a1d303cc8368115072a1ec41f781c70fba0f52441c0f3015a085422487b10a0e0fbc33d81c684bf20dc424413f8552092484e90f104f20734024825d10924a1441b885503e60b5c35180ef21d2468c87740c5818a097c09f905921f6448c0e782b306bb0ddc1a5c331077504fe09f825f06960d74885910320f2220c0ac8efc91073e6c83c83df25f20aac07080450506461a1a5c0c504be0d7409f8f9b11060cc49288efd0696440a93ac1010acd1a9e88a8140869700ec070834b24aa201403b84bb222d0d2e1a0834b1cee0aac198821d0392072c85381571fba042c192805d028204cc0c485770eca05042bb926d04ee08543538594a4db00ec070880aa4a34d44815c0e105564d22441c35520220cc444193469017202c0494883855609249a690a686bb097c0e782ab027e0314198835d1ede09ec12e88492542490a1aec1cf05560d74131825d06ee09ec7d9413f84be03141988883027e40ac77e8865030a2142815c25f027e031481592511e220564842487d84c64a1443e5251839e0aac198924310764a1413183771dae493e0ac9038a22b1e541ab502ba0563c440c2906b82ae3f8a815c331039e0aac921883b250a098c1bb8ed7043f06140ab8fd0827f097c0628331110604fc12f80c5066240ac10f90792216440c07582ab0492429c0e5821d24ce214c483421f843e41ac8325047820e245a10fc1cf0556490c41d928504c609741bb821ea057097c09f80c520560d54885935320c904fe12f80c5066204fc441d12320b243ec1598377039e0eee131835d90924a8410e435586aa1d741ae413f809e03c412f8067018a0cc4155813f209e442c04181a900fa124c44183bb07ba440c0e392510cc6210c92a9267116e4b14429924f222a19d488982d70a9209dc27480ac9107124c15580b701de444c8d184c1221e445c888840d0d7e20b611187eda4fe11ca1ddd10305561fb4928413f84be0aac0628331039e490c41d928504c6097413c813f06ee4bd209fc04f01e201f4042813e84bf411c87290cd21a20ddc15983bb1f1e09ec070928f04bd0eee82390e503524334159837721a20314198882d1de2494c83a83df077621f49428263002a220a929c157238706147ec482d8112411c87281a9219a0acc1bb90d1018a03c49609275009e41d40c2807d1fb2041c94381c9105a0d0486c4845855221128c3c08124ed46160339252923f019c936491b856e4aa248cc08725f520e615588388feb01a43fa491785664a1a43fc06710fd096e042825a921f145c9774907855a4bc2482c0872635240e292930c92031d9c8e148fba30e461247cc071265123de040930891eb0ac493d407780c601da0b0c08302c10876033821c812f020404b409b8102026a130c08504c10976042825c82c7020c0b141678106059a23ac06908e911ce03484728127020404944d3810e134a238c06908e111e6034847888ef01a423b422180ce0882112c0670449088e03382228277019409d44d1810e134226ac08709a9025604080948133020404c4263810a098a26bc08709ad097e042825e8f3b1d9c3ce48ef921e2402471c90f11c521b6487886c904f243c413484f9236213a3f8c9070fe123a648388e8906f241c41b48db922e4bda452c91711dd223e48b88a4911b223c446487b911e21ea433c88f10cd236646d88d89197236c46548bd91b622f2472c8fb11c922ae47d88aa8fef247c3fb48df923e237a442c88511f123b644288ec91af221446b48b7910a22da44bc885112d235646a88f691d7235447548d391ea234a419c8f510651fbe48c87ee912724644494835923220d23a7c9050e9d23f6481874e8fef23f43a740198fee00623f8c7f100311fbe3f78018a5030ddc0d482b30775490e0339318a42b067c99551e98f0a47da8e6c6272429471e3c39242a37302348f447a38ece1e8a149c08d0525467e3b391b8a32f01c48cf44e7811e139a056c08901591aae3b486aa865b1db4196423780de08da13ac08d04e9462604691968b2f1dac2cb448b80e2122a0a2c06d028901f6035807c828701b40a1414180da0502357c7690d5d1ab63b486ac8b3b1dac2ce45998ed616622cac76b0b29166e3b5859a86571db4195432f8eda0cba194c76d06511e863b387a0891b01c4246448f80e2123a244c071091145863c29220a0cf1db48e650238836471a426c06f231120f63ee87b0832b0b3495840c5a04603148728195210a20f4788815324ba3f8a422c84504b920f60ca90852216448c10f906501d6073c0419290843f4d548994195a216073c832808322460aac92e8fe3032a419c7d94195a4ba3f8c832819502ae3c420cac0f30106442c891806d009e01f409fc13f09260aac03380b701de45848d184c122b6458c8ae86bf250104fe9499132818b) (q (ReplayFast.packedGroup 6 0x91484e5129861a0e52893c3ab05453e967d290d8a23b0afc993425f839a097412f81f2a22f1a5438050e98aee21c2868c66b0a8542c62068470a0f71c7406c4fa58496026e04d8fa5223941664428842a02b042c0a1419580da06527efc33124853e9604d911722053bfe998801708e52046198822290170aac35d87108fe30b348df47ed8a6a16e424744378d1e1c0209fc535091103160a7806b010a019c80d810b20da0cc49219255258a144406c82cd22a21464291914b0982450204dc0c5086e04fc86890fb013641ec3f691871dfd1fb67d290d1056241ec06f8429049242c2214c27f25e9026e04d8eff02ae3f7c97381512029026e1f490fb039e0ac40338fa501f209240e390b1053e188c022827f04ba4bd442492ed01c62044895809b234610a48e884c1225a23d435f91288853449c82c80831fbe1674083858d0fe21c04214868f171904fe21b80c5027e1fb440590e902a605347ee92e7202141e617e837a901703ac83c8f9b10163bf2977d2b724160dea891c4f1012941e683c814f22464bba98dc6250b2d4bbe7598ec700864b9c75c512f9f761afc7e25123839e03ac124931aa0f3073c07582ab20f23acc8919358a0f303ac13d92ee8fdb04fc21b80c50fda3e6c83c8efd02a240449738850a0f30384405c2ab0492429c1418045101504fe09f90cc886f031421b90791dfe44bc8c3907aa54714a424451df863a218444483e0a30f054c0a68fdf25ce4052897d119030a40540a48fdea22314a42b35079886e03148888efd225e3f749739011030a053483c512fa25e054c83c512fa2320524808511987d203cc0e3818b21850a6e14d87b0a22f04fc3f6827d230d44463f681592545443e01a845e8e9f1d9c3d845418f521d0a21bc541086e434487d82b1009e03c403e91a30492124c2609127225a42c489486a3009a1afc20688f5108209dc41d80ad112613a421a44378a82013c078935b219a0aac21b46ef85561aec35bd1df266110de03e91a30492124c260910f222e429c888804d0d46072c35f840d266220ec4218893114623b421b84750b9e1bba2bac6bf11e91506062857521a244ac044806b01e21d3c82c808321f60ac40e7912d0a8241ec0cf80ed0d6e46122a0c0f1009e44b403e849321f60ac4035808907d2071c33186b711ea210413b8843015a22dc27485410e9f144428c80d9059a44ba35bc6bb0d7e44bc99591288aeb03149ad90cd222603bc82780830556019c02780f100d6022403e82490926445c853935d04ee02b4274857520f2067c40a85110a32036416691188aeb072c077904f01060aac03383e9038e06140c5866321863f742a49011020e012445888af116a069c3f892a11052216c0b0821d2662058c16d82ff0efe1adc2ba918b10f61d3a9aec1cb05560b5c42b883725424cc435f9111097e443c02686a303e54d6e03992a2a6af04940fb8036a30f03ac8c353558982220e44182770aae02b29a9d2e726a94a8e062813f0fda4a8c973935326ab053c763532d8a22145428c932ca6a74b9c12480eb2246053c801532d9e5e3c7c166807101b14c7e46a8712a5474a8c0aa8eb8a547092495181551fa94c36380868f0d3a0852796cf2f0d763cb2951c0eb22454a462098490a2ff073c93392a322fb0874131833106ea0f4a8b9c1511eb51fb609f87ed21d3039c13e9186a11b058496982629f830dd40b04fb983b608527c1c07724b6490a730c80300ed205e3b6876706e51fb609f87ed1cc203bc0708eb31f82468c7dc8fa9039e0aa412488171f0609740268849106e07cc3518fc49cc3073c98f932d1d65220e8b988f48fdb04fc15488831dbe03c4027807d09264c3405b80ef2126468c260908d212a423c20686bf0fda2102441c13f018a220c0778e611e52061475c8f0701e60fa40e3818b0cea19ec0a58ec7068a4aac0a28115072a0f541e9878d059a1f3a730c0ef01e60314044804f00fa398412490e904ee02b42ab9352a1d301f403588f521d213048b9d14f0d7e4502730c24f01de45cc13c8e60a2e7062c07983e9038e013c03e806b01de022447a90e90aaa0a7405650e9a2fa1afc35d9173265645fa441c0c51106061475c8f07031603cc1f481c702963b1c861c3452521220e07980c5027e013c03e90c3230e09dc0568557030a09249a89353009e03cc05684e9031a06140c5824900fa124c74490e906620d4c1a692430656210c44188b70062076c2a281410b66145c8a653538492452a9a8cfe10296406a861c24f039e430c805534d8e263cba860c529092139860c6818b1cc243043d887330dfd4d263c687cea63f4c7c12481cf1f524cb613d900aa6570b34994c53701b14c7e0e7931b902e402a98cc5570e854c36891906f049241fa891c1cf055209e489153098f9a0b341ec52fb8f8a1bfa862c2cd01b1430e02780f304ee02b4274818b04f2073c15483e90492398486181c700fa46ac33184932182152445888af25424a1410e884104c60cc435d8375218a0b341e95187839e402e1549122827f04fc83a80c5230e3bc486c81531fb24b9c0a6900aa5f31fec3a752f781ee140c056527d88261182928d27d1009461e09f9250908b09ec1548085230e001c42252f5808a0734977c09325960972928d25120e949de0428279039a2112928c0eb21b20aa412492772139) (ReplayFast.packedGroup 6 0x3160e79382807b031401e924f007a03140b2819101360acc062803d02b20ac40e7908506ee098c83f88491006425412284bb20de00fc03b44298d3a4bca0c8c19125ce056483f43bd8d961b443b243bb86ee0eea0c8c15902a23fe20b2c15702b23f4a01ec0c505660ac404d803d02ae3f4482e8185048a3dbc214903e807b026c06282b3056200f40c88165057e06240c391291e5a3f320b2c09b0566031401e819110fa0ef407f81c70cea054480d925d0662059489943bd81fe0ac40e381850cea05442b0925d06623cac0b2c7370562073c033837703524a94131884910964a849348881044a05941de86390e1a46020c8c2b1039e0fb40c8487d81360acc062803d10fa0afc1f68189030e44a47d28fcd81fe0fb40e387dd26993e9601e82b11e5b06149738f2c90fb21f489981cf00ce06a49528917020a04248a591412036145c0a085b9229921f615881851e560ac40e78377122e098c084884925424e142b0cf5b08520914801419187ee21f4899403d81fe00f42b081911f9a0afc1f681c7225219e433a867b1f4a066c7eac39f07a61cdc1a987ce9f9b4d742b0c03d01fe0fdc2b081c721863cbe0ab81511f9915861fb82b1039e019c79780890ac13cbe79780ff038e23e433a81571fc63fb47f281a90a424a92797c0ff0582071c33a81571fc63fbc7f681a90a4a4a9201ec0ff056200f479782bf07da071c8948fa51f5200ec8bf87ff00ee452c25c914e9f4b064415f808926b614443279363057e45f20c8c19120353cbe01e935c832305247f0403d81fe0ac41fb8191038e188c01e819b073e4da4796c24522e6054483a403d87ee064415f82b1223205448188fcd007a45fc3ff903300ed064615881cf032215862b08f2b848a3f522b0c2451f49064607f82b1039e019c0c8906b0562073c033837703524a9413185111092212c95092690ac2022406c806d26951586199924283230b0483581a9254a4a1c0838feb0a323fba062c2b30562073c04d8561018a3b5c76f8ee71e0e3b5c0c893531e2106460c882b1033e073c0338377254a4c8c1318ec71092212c950888126da073c158810b1e5601b4288810301120362795c2c120da3cbc19882250e1a0ef270ec69d0e0106467838f291e563c44158819101ea4db20c8c2b1033e4db470e82b1039e019c0428089265a4b1492a8191031e4dcc79693309e57067c0e78067254a145c28a8f2b1e3e4c8c763908f8216411e2dc81409dcf3b7c0cf8eb9028e4dbc82340c58566026c77380c48aeb3dec8379095211e09fc2ba4ee7848e0ac412590b901f6013c9aa807c9d133f840aa907e818b026c125905d01360acc125824722b6026c15980fb1dce092c0448e8900a201f4158907f033e0312744cee70322063c1259359039e019c899914b1d124a9428c937322a14506899914b22821454952515b856242e283ac42920053b9e07d935f04964d740c982bf0112013c773907f26a2067c9ad851122f93b9e0c983a505ca065c31480ac8ac30acc158809b20ea1584773913b8566026c12391d1234606148ad825f11ea44ec81f827f1edd456e07f83ed265d158607f82b1039e158476b8eb9208e0fb40e386751e56052c0d5936e8ac34d7c07f824b26ba0afc1f69129038e1f7433c86750ac2066c1cf83d30e6e1e3c3e7456180d60224027856100f941d604d82b3056241d48ad8ee7830a3acc2148ee7048a3c1a43ec37710fa461a8adc09b0496091c15982b1030a42e67d48429217142f6326867c91eb0ac499e425f85623ecc85e9163008a09fc12f88f50d461afc8ad84bf22b941d604d82b320ea41749cac09b056641d407f935d057e0fb489481c70fba4d3e38d873aa0eb41d4929c24b1dad41d607f82b1039e092c75c9047242a052c7634fd59f6610a485e4fa5922e3f5408384291e993bc6794824b22950ace7d28ef10566056483a509d883e10743b242b39f4a3bc415980dd24a63e3a159c2b321b13f6645184708567026c7d28ef102ae3f640c28f8f05664394973934e85670acc214909ca187430c9b45263810a0acc931539387520ca2952c08505660ddc95252cda50a098a92dc6210a0d395e92d933087fb064472b818f25e90fd61fe83f50f610d2e0e7837706964b329c8c52909154e3e099862703314e362bb8594a69b3a243d840b781be3ea205ac0b7016a23c439b934ca71723bc46385f8a71341fc076914aa70f193c3ee9370a67b073c1bb826310924a8499e9385a4860cc492e53838496411e78890471d714e063ac87a0a6ff0c14194537d8496440a9bdc53509214de628b88daa06712e481953778cea071a1f8c3f10f614dd63c687dd0c9a1f4a7ead0471fa94dce39a87b0a6e31cbc3e7536f9d8e3c1c97393691d720dd4083908ca42b0f9c97393691d720dd4131884b24d2485476f81c721870e7c861536d9d6610a41228ee6a6d71a3c3545369857e0f9c1a283d2a6cf1c6c37f512987ae0f641cf9128a6cb0f4c8368115072945f615881cf010a019c40c92c525424bb48be5363835645329b0ced726bf092c82e533d84964cf49214fdfa5423f7a9aed133039e245c0838fe0a2770ac412590b9229e44ec351804d04bd4d6e03680d8a6b306a40cf9084a5eb1ce43d851bf81fe46ac2b3518787ba0fdc940833124ba4cf2896c7df0fa144ae31287b0a13b)))) (q (q (ReplayFast.packedGroup 6 0x280c7e9906b90ee47c48ee48bb8c460e7c45d8aa50ed628ca45dc28f162a1dc40418087109615b446391f1121a22ec190879b0b1e079c35084270d5e2c0a819c12f0bd22a927d2c26d23b5191e32385790afe2a942e78ac294671f9c3d846478bde2bbc30b811f0c8e183c3068a3316061da43f3817d0f6128ce38290328c8f185c1478b150ee218ac3228ac30c8e24843dd8fa514060ec451987eb23d61dac2e78aa49f4b0a3c58a862b0ee2191c4908fa50f7541a63838b03207f1a3c37d503389be2a127d2c3ad0c2e0a3c58a839f02da0e443ab830d0f62274c3f583b31465191e323861710c221d47e98a0302da3e927e9c28f162a020c042838125660dfc17e89d3075a0ec44ce8a3306c20ea43f581c308053e96494807f073e3f4c1c88395058a036479691ed03322a1404f8fa49fa70be41838fd2a0630eb41c8501b8c36137c30650118c3a400e0b6860e9ff31a3c7f7c44d0d513fb634980369fd71ea439d4fe58c4e16522fec62f0bf93f8e3f492589fc30b141eb4fdf912622ba7eac7e90f610a3e3ed828e9fa70c7c4ce4fcd825a166a7bdc6930d2200da75cc5790c19245e3b487b0851f1c6c48b8aef051e2a142ad873a90cb0b74987428f922e2bbc75c892900fe3dec43287510eb21ec438489630dfa099c147887d0e8121963e883ad122e2bbc3278865119a21ec494807f010602141bf8a03079e21f406c8fcd0e813dee48b8aef0c9a2b0c327892900fe187c3378aa50e823dec3e882bf01b23f361778fa58e12258a7bdc7831ef53ae648b8aef1d72187c552871b0f9e1e343c18ac31ef7173c5884eb98e362194466887b0f9e1f543a883ad1d721ec2759c39d0f6138d6394872701b23cb42b2868290cb2194552891715de3acc494807f1c6a154c2b2855f14c61734561878d0f9e3cbe39480d89c6b245c5778e351d6619f2432c91715de3acc71a88650cf93ca696483e290cb245c5778eb31e521f3c3938729125201fc4324f2d83820362794c91715de38d43b58eb30f623ca45428f2b8ab619f2794c78f0eb21c244b1871b26821bf48ec839d04ce0f4a77ecefd0f613c1e097832c9dfb0e941cf8eb914660ebc5014eb38106021c31586490c9a2b6c561856f0c0138d604180870c2e187c78349179c6a245c43c88cb0106021c313861d1e0d245e77e8b031c6a245c04180850c522a1438489630d1e1c6c3e886fd075a09b47594f0795b6212c5524efd9c6a1c143148a849de31d4c37d4e359c6a280c1cf87b10ea61da4581870712c61c6c773c26d0df938d648b8083010e02040428ee716061c143838a8512c61c6c1d580ab0f9e1f443d88e350c560eb426f837f15b621e446585fc9dcf3b9c5528083010e02143b487b107520eac4ce896305fa1c241c08a8510f21a3c38d88cb0df6212c26f8ada9dcf245c3b587b107560e7c4b187090e0e2a1458184530d1e1c6c35687d10dfa0b141494edf8d1e1aaa763c26d071d3ae60418085073e3ace1bf8a029d130bf41c04e7785ca10023e5c7cb0721245e3c68ac30f06175458848f5873e220e30e87b090fb14ac432c56501b121460978596909715b42ff47d7858a0e2c1ed46d18f1a1f5a342c06711424a0c92a881900224cc233fc0870a3e236a33dc08901e603622bac61b0c251586944889a8a7b104425383fd88e60eee918807686bb0404992434b8082039c259807685671a5437d421f8c46067209fc11320d90316328857f0c1902de35c8710816b1a143d3867e8137104c2dc813e807b026c01e90cd26fa3bf4432910326fa3bf405b80b501ba06147cd40b5816e4df477e904f1cee06147cd803b018a4044973925d2216061c19882b5048a429c0e5821d016a20ec92a85112512201404a807709d2124c29e91bf222503169be9346816f4df44288efc816b020c03382b50352495a01ec09b056600f405a80e501d2037405b90931ef60ff40ab8fd2816f02dc06281851f5105961f681c6818b02dc0ab8fe0816f02dc10f8f6e816f0ac40e780b7030a05447ad92e724ba0d747d940b79e5e02dc0ab8f4c816f0ac488c834b20d502d604d9361016a00f4159809b018a05941dd8f07007a036c159809b048e014403e84c10ac202dc2ba4561807a036c028807d0982220c15943bb8562073c1258edf036e053c76392e702163c441bb826310962204940825f866241b20b2c2b1039e3b9c1258e88818b02d401e809b2712059412580ed1e5102d601e80c5016a3b5c0c2913b1ede038c83440b5818a02d412f913b1e0d097e01e80db01360acc06280b504be0fb40e382bf22521f740c48561021642f40a040c5816a417405a803d01b60acc04d939526a24d7415f83ed038e44a431186750cf60eec062819a87770fb415f8fd48323062c3d840c587da071c15f91290fba02240c5935b26ca193c1a99370816b0acc15881cf0136494c05a80c524ba4b9c125833107763c42062c09b007a036c15982b1039e02d4062824b242902d62b0803d01660acc15881cf01360fdc0c8913b1d8e042436882bf225242343d98375016a3f7c1e946d18212073c48b8f108ac300f404d856101da3bc22b0c03d01361584368816520fd1b4636881852296038c7d4425f9e0e091c8e8818511ea097a368c24b1e52038c0c28eb28ac34d440c8c1910296092c763419184963ae20b2c24b1dbd) (q (ReplayFast.packedGroup 6 0x234383843714010fde1b683a5207a070c2f789fc876f4e8c044808d01160db41d2903d07ee0fa47b389d11fe20db41d2903d07ee0fa47b380cf011e022403f808d005a3b9475583b71df20a0c7ab83331f113be68078333218d0ede11b8243076d3aae044808d21ee0a0c7cb43b78d6206a41db83b91df23e6c7ab8f931f3e3aac032891901ce3e6436a8fff1f413be63588283008a403c77c90fd21f6019406e853d21f21b5487f8fff8a3e2072772c36d074a40f41fb83e91ece0f74067808f01120234016903b2146425c7ff8f7d214e427c0d483b7046e090c03280e121561ac47728919214a1b54856867f253940ee13b808f003a0234016903a9ecf09dc0478089003a02340168f6706ee3e8c81d8f809ecf09dc047801d011a00b47b38f61207710dc10a4ff19eca3fc4824904b06660a0c820823b20753e8e13f82791f4542be4858861256d3d9e044808b04fe09e47b34f819f0209ec85753c3811e02242ad850aa783023c04586490c214efe31181c303312a06047808d0e0e2a0284bd0a31ffe0ccc84b538f811e022c30c93baa4071e0490143fb874a0224015801d01160db481e83fb03862be49c7819b02661dac3d8538f8c4e22fe2f18aac90cf219c45f503d811200ac00e808b271e064a7b0c089011a022c7b0903b04f640f29dec089011a0a829ddc5790c254ebe1d393aea7731f849d053b787464ed229ec51b0a794eb619c93ad0f354ed6044808d276124be4e8892e950310dc54053b3811e02349b353b185ca0a829d7c201054547ce8f98922a75b1fec48a4a038eda280a9d5c64d0d012746047808d0e0e27429d4c62f0bf54d0e047808b2685274621b89d0a74f1ddc17f831f274b49fc19c52118eee0bfc1d79210a74700ac83653a18f0e1e829cfc8ef12452b6e1d18adaa73b1c6c3a0539b8fca1e829ccc86105120c820f0c1e103c61d929cbc08505524b129cac3ab22814e2698a84d6a70b147c20886c308f14e0e3618476a6fb021c28e88daa6df0ad40d88818a6db199c3358f30a6d31994320429181ea0a4405653658ef21ee29b1c0ff01b14d8629b848ea6bf0aec146935183ae09d2927c05300f919c692781c726a219c49af878d24614d7e1ec82bf26bb1f9c39e53599c024d563838bb88ce30dcc1d4876d0ce1247648e89088b6f16042db841f0ec94c960369324a00715fc80153538c4621462bb8850a6a3493c1b981c70c460ea43b687c50f614d3633b80d901160e529a5d34b148610bc53e534b886210ac52d534789da13ac7a4524f838e188c3b387870fc6493c1cf87b0a67b054479b532da42617ea992c0710b810eee08080f31e9d0cf628a84a1077611da19ac3350e920cf2991c5f509a14b2e13d92caa5b3017409952cb81264b2c96c530f8daa08da979c7e30f61493e1e9924f0196071a973c1a702120582943c7d923ed4a0615f83d2a4b34bf42a25257a512025233bc08d058a03620c8c18d0321046608c924a8ce319dc33847ef8fde2002929c061006d493e1e983d5059a1934918c7dd0f9d48563c391d98fc647da736c2a905aa39b496c51bf8552073413c825ca30f148c35c8472a30314d4247474f8a5e1d3a8bfc30522e70ea4195515d87160b141e9515b871646e28a8c78906ca1e8277ec0f501592c568f8888a96230efc186838e960718a4055819c95df23644924adb85ca1022561c371233d2a961008328950b1f943d849d38c3e1ec2455c61f0b29191e2bf860e8c031a3c27bc4490d510a3e27b8aef0c46191c58887e311562b6c3b3828f162a020c043879d23ee2b0c3c4856f0c6e274c30088cd10f63bf227bc647162213dc55287e10c8e2c443ce85cb158513de31384f7150a2c0a27bc4f7089a41a62ca875f0d512a16383917294c715e44384963858a0f62455c8ab07560e7c4b187070e122c0c54284df1dbe10dc83488c9858e0a4a455c61d22a113de3238b110fc213da3a7c41b091513de53184f71156189c55244f789ee298c3a788c9154a16543ad915a8e9f191c3a78b10a2b7191c8fb8b1089ef456c55284f70b2645748b9c9630c8e2c443b3919b0c8e1f84588516381560a928add15d12c6456c531515d94c645cc8ae845322c545ce54287090e0a258c5818465840a3b7a22dc45b004611928adc3ab22b5458e3838b0289ef298c27b915d954a23248adc8ab22a3191c588914f8ece452e3f087b0a28303dc056513b882a1172899c1e71dbd24a68fb87590d5523263d48647162247dc3c385cd158522ae2ef862315dd13de1478b150106021c040911915b624a4312861f150a2bbc29f85fd119222ac27b8705084e4dac58149298b2e15dc2ed8ac28c8f191c2f48aa51252165c89d857714c6176456149298bd22a944948b030c4a44ca89dc6470bd22a944948b030b3a111c899c7051509446630c85790b2d444e1838394a21718dc30050cd8af2166a861c3b106fd424e0b6819a9253424c53189290bd62bba85cc7e905e61cf2849c92915de191c2f085d5154a2b0c837c44d0aee1662494d06f0c4641fc8378623125201fc84950958fd619f2849c7e72642157c846c0ff210b470433e507f8fce157c343507585f60ecc19c506f94c6191c2f285d9154a2b0c819c61f1fa715dc2cb4a0387421ec24cec62b247122ee22986ac8c8f047c2f78aef0c8e2b6c819899d1176) (ReplayFast.packedGroup 6 0x3aec311818926da4244249807100da407425884b722d240b42c985a715213ade75b84a51d6e01c40368ebd1e3712ec8174ebd82a23ade370862b264a124c7fd86e10c563adc75e8493282e3c6c519541780e201aca198fe7894612bc78b4ebd8f52061c3404eb780e201ac75e8eb69d7701c475d84a51fcd3aee038806b1d763ada8a1c4a5096e450a9b6c07100d612948ea5175896212ec8b650918c564c94038806d00d63b749b68ec51c43169c55b46e19c4212943704e9f839e4612370c6e1284e38843f3849300e23a7c25884b722d23a74a1c941690830ac44204e9f9c4212eca1386e11d3e19d4038909100da01c40a6902e9d3f1f9c24980711d3e12c425b916b22ea50bca164e219c4201c403591d4923b24749635417a82e1a1aa1cc0290036164ca1ac62108b93c16782849d1e113886a1386e11c4219d4038806d00d650d42518ec5029e3b72a1bc83510a950d633a806d00d63b340a78ee2a86701c403594319e4a125c78e4f31874a19ca78dc02900361dac3b484609c43124c038806b1e46127424b8f311e3650bc3f38e20a85f00a400d85010b261172710c06b1c4250b6a0b8680a857009c00d876d0ed604caa14c16d061a0e429f7c78f27dd509e2f683690be22bd2a12c4b7097645da7f3c4b71fcd1b86a12806b00e21b8475b5425894a01ac75ec4a31d79508e3fb89089d77127475d542189323c62a0fc68d0d5550763af87590b89506e0358250a3331db48cc54198f223bca99bc7e9266d3fa643083208dc312ec7f446dd8dc21d6436e5417830e1ec2a0ac7db122d504e3b887b6a823137c37d540f8fd247aaa06c0ab0a1d502e0e593e6a7e31e2c9f85409876248e2a03c39f07ad501620884d0a8071e34779540190c20c729ffc36b2737470c9cd43fd802e001c1fe53fb874a4822943c7ff113211c22b0c5610129477e038806b099543d617d91dea03b40742e585df1495407652a85cd156d0da61b48ecb250e403606a807100da197c9ff865c9ff73fec55b85ed14953fee2eb85db14a93bce038806d1dc315dc2e24ecb81aa1e1c9fd436986d23b847798ecb00da03240e381591ff53bce1b8901c9dc30da40a88ecb80e201b40358ecb0b523c8a1b4c06d00e2170480e8ab71de640341b48a1d019201ac0dc81c71dc10da6036806b1d960da44e0814f21ea0fa4770500da03a0dc403680710b822adc50e8151019201b40dc81c71ff53bce036806f00d63bcc0a8900ca7fb1e0c943501da7fa01b403885c100de451480e90dd0b521e7c3c28ac10d7e45529fec0d500e201b49fe87d90cbe19743c393ff8afe17129fec0d50f424e849fdc7830cbd460e0a78ebe90470894411813aa2f70e940e350f580da01ac76583331e2543b68bd90f321da1ae487a517ba30645e435d917aa3071afc3619182a737034c037806d06aa1e241ad939b061a0f5a9fcc3b324324fde1f093f5911a249a581c3ab16054fce430831ea7e301c403787210dc146661d49198a7df01bc03683cd061a0d7a9f6c06f00da0c141ad53eb8d1a1b7a9f4c6f70df21b629f3c2ab23091fd63fa9330a7cb483c1f153e3881a125c23853e183964f7e15b9330a7bb3f940994e618a86398445853db809e03c403e53d9a392122a9ebc53709154f5634a8702a7a71f6c9b853d18d2a1b62965c4ff101f105427346078f1e1f4212dc607249505861bb827b04b6058400280152595096e417926925da203c12d800701254f3e05693cd873e46629e5c5f502cd4c0e0d882b926054b2e15492caa793069c084813aa78f01940d792c487e70fa41f9838ea78b16049e1c4230ec9136630d84d901894f061d58199043e043492550418c9a4a3c9ba87dd2066410433e925d069a15dc3b585bf0b2a469c3658764a22f3cb488b4b1187322c429dfc06d028200ac06c533787321ec294ec721248f1e2c3e751d78aee46c63ca8764a2771fac8eb50c18992430426651178c461a0a464c68f086e232437d50ff89be143287dc68d0d5143e635586a900c244ea863c68f04ce1bf2856c7950b7d429601b918f024e165a84fc62f0bf1425e1d580ab0541418621f8451006d412e00f9336a0930ecc1f15013811e023488b4e5795d60eda57fc089011a083c1514aeb811202341728201053d2b5e72b807693a344247d7827b22410ede1db89d11265251e047808d0eb21c021dbca01128e0edc497c92f12d125363c59246925f023c04684370fcb1c1c58543b7876e1f949d087e5125e0e943b3894d23322a02497c3b70fca24bc3158ae523622b5a572c08f01161874308492f876e1f9449791b10b3e0edc9d180d1019e0f6c32f808d0116418489b83770272404a56bcaeb15ae18c45724aeb8c5a18dc57f4aa38c424f0a4a3c94715462baa820c5770c9a1e342e14ee5811e023421b8089005e00747724aeb940240ec47ec70715d522f645e88fca077023c04684369547251c551900f8c4e0e947554aa38bc2023c0468707086e2a8a7f8c6290a152a063848a809f271c2c3dc4f6784121aaa77cc6172781251e500846f8bde25621fdc96112850ede1b883fb076e4edc2378627128d11be23789478bd2251a237c36d0ed60e94237903c9dcb1434285855508c13aae3b58fd492c3023c0468705086e25821fbc205053d0ede1b883fb076e0fda500c3a50112022c9df49d1811e))) (q (ReplayFast.packedGroup 6 0x55e622690faa44f489c2cd5577861a0f341c85575861a0f341c7557391120f92ab8c5772971548e3ec9522a9e718bca79556f84821b72ab6c6370c5e3762ab5c625014e115428755698ed6189499b55678fb64f32ab2c30d23ad558e25a84af094645a2ab0c6371ba9238e3b0838e8d8b238c362555f882a557602f845eaab71a4c0fc86aaaab315e430c85949b3f1dc43b98d9eaaaf1e443b254578f26515aaaac6190af2554e030805d0b3540c691c815d206155463b3830d0f121d923fcc7f90f35553e1ec838eaa9b0c341cb554b876643d2a6dd4db0b7d549e1689526a47718a491d55498c4619f2aa3c2e9264155160308460aa8718a499b55418aae5032a9fc2e9212d54f63a887530db154ee47588a0aa7318c43db48df91be2422a9bc2fb0efe1fdaa9ac2f50e853fb635786ab08ae3fb2a99c3ad24652d56680870716a94b8e9718742aa63547414283e0aa5f079c355552d8f0e4882a95c39f229d54561cf816d2a2954a617994508d07156c341552783660f9298ec2f5263954962ab873aaa471e0c3e75521aa3e2e42a84c7732a11547e0f7951d85f60c729e1c4212785546e3f0873aaa33507c36e82390e7d545e2e785e11ba9545630795138eaa1ec2a86c2fb2a1954462929278aa1f0b4414e550385d2540aa5dc3b3297554360f3831caa17149c2998740aa131b943cd521fa43e163aa83c2e90e8554163c886d8a1e343c44935503840a0a72356c4150d5954063b887791c0153fe0a48a54a9fb463c2ca54fb8f1a1d92a7cc7910dc5528e1d194a2a9ef023c8c785950b2e10540938036a9d71894a7554f58e8e1eeaa79c6311b9953c631284551f9953be3ec9488a9db052453454eb88a61652a74c14914c9539e0a48a12a9cb057474454e38066008c09954e18e9a17faa6fc55901b153760d983e2a5e71d9c97954db8ebe1b62a6cc581006d535e0d98198a9ab0ba415254d38efa0ecc3dc54d1823e05740cd54cf82020662a66c55b29971f9c39d54c9919624943db54c790ca1d02a62c7df0f9d482e90590789e5718843f38f2aa9870ec496391fb20f147f68fe884a8847108c20a86a8a983078c0eb86aaa937526c49154bfa41a1ee2a5ec44921f552ee4319206a9731e1c2df54b78f0a1b626d1c62f0c62368aa5ac56d213d52ce2c18764a96318bc48e54afa40e2c541f254ad8c5e4fe2a55c0ef1029231e8f888c6a9530bac1524a858ece2a12a53ce8924164adaa52c3b119a5528e17282a4a9430e8c7ea549f80c2143aa4ec5570892131aa4dc90d258d526617694508d5b0814356549787624a6aa4ac14912f5524e10286aea923177c2f08d64a91f0814355548d82922912a45c7370db552263c187d2a90f177c2f085cb1a9d521617382a4a9074b543dc53c18bbe17845f04e6181d239829abc623278105861568160a54b081c9ab52638352498a7d1c1a925493e067d18f80a6df019c9b753698a2e4da219ec0e9067902de29180b6908b0384422483981ce20e2a2dc08928b5059607f81649d77011475d5175894a45d29e5c1ab279543fe30d90fea3af1dac8eb53838a464e0a891c0e32245520615f9362a7571f749d5510b8ade442a990c7e72641243e076890e920f03ac48349038362240aa39c61d28e5505e8199416a84f010ca13540d8c52503256dc7e915b53b963108ee4a0831e34820530f85964c3aa3fc3b32431400e30e900291ef037447b547d8d860a3a896c7df22590a4e162829295ff0e9c57f547b8fc64e824b0c70912c14a763ed929ca3ff1f648ff518985864622a3cc059042951dea3789fea8eb1b0c3fa547382da1842a38c60f0ec60e52a37c083010a3a22a36c53928d70b1c06c5469861a0d5aa33c785240151963ad91f6a25b0f1c30343fd8f1a44b2110c3fd0441518e3b1835a8ce30fa43385461881a11d216cc27905b11fd61fe87f4a8bf14e43e6865ca8bb1f743e954258c3e165a8ead1d5094a5092924c5b12491096e08d825aa8b701ac07887f0a8b315e430754578eca4b3ca2ac699006d514e20992a2a8a31fa43a0544f87b60f641cc83948c17046c305924a886b013425586a30869513629886090cb9512e08992aaa8931a6c26e86faa88f188c1d58a32a88b008c20a93c5060a4f72a21c10b068241b2a20c1d5046d50fe136829c9fbf12a4278804701c614542068fdf27c6226c9418893116210cc2f185429fbf12a4278804701c617442eb84331fbe150aa1ec5d10bae17746dd5423a8462a6c2ea8a90a84717842e78ab6a7bf1b94a11879a8dc31b0c9ef414982921b84252806d00d6128c76650298c520672761c06d1d86126c2509028a87718942cd54398e321b72149c3830525505e03680710b82035488c94030cb91b860a586e09e371d6c3b1835e82931b84a0b814900e201b478d5435a86a12b42599176a86b45a425c916ca8670914355542f89663a52a16c61b0a15506e037941aa82f505c370542781be0252a10d325158d505e035807100da052c762536d8c4e3f4a848c0290036187ca1a502d8ebe166a7fdc07100d63af478b8f219e4212ac7924ebd9d7a3c7424a8f329d9301c403787910dbd3b0e036806b1d8612547644ebd893e508275dc283012d3ade3f3868287f30cc448f43f187f20fc2370ceb70c461b8475b849301aa032431485668dc33adc370862b264a) (q (ReplayFast.packedGroup 6 0x5b2621084e6ad5f05041ad55abab5617acb57486390c60c72b23c7630ec2591ab63c55b22815b161d48761283a0cac092906cad8714d424556c18efa41d2b5fccdb075e3212b5ec5c1290d5aee1d883e2ad73483495b56b78d1e40fc38081d72d395ad618291b08d4f1a9c1aa56b3aa3a49fc83a56b18e3240fab57cc3f1886178462456918e865a4439e56878f26598c3b24dd1ad0e3742b56c3b118395aaeb4e903ea2cb17bc8b256a98bd63262b53cd03076232eab52c35b2d47045c3b256a181960f5aa59c79529655a7e355876106515a76380871f04e95a6e35587610d221a4c1969699824a00dab4bcb6d0bc22d9ab4ac309061600dab31c30f2cc559be03780d32cdd4bde02d92f6ad272dcc5d785df172159e62bf9678ad2314b42b35663862200daadbc5e90bde34fa6e8cc95077230ea6d7d1350cd641f26d1c6311ba12b866d18dae8fab56dc3ea8dba93f70ec43dd92d506fd27c657d8ae10c5a2b324f6c9ed13f6172c4f84aaf955e172c5665661acc659822c1c7950b060c443b250a58c4e4292b45c62314655a26315949aab6b5a2cb4495b4ad1f02ac7f8568da15a1e543b18356a9070ec4a41837e98470ec41d98c22ab6356c46304c218bc23082ad6d5ad19d2340c2ef8d1cab5b56b42f285e119c55a2e6b68dc90bbe37fab44c5e50bc23582aecc3b106f536be6d286371b5d322e2f195d89863322c1dc8c30ad0f0ecc1d88c2aad0b345c3178d1cad0721b449156818c464bcab3fc10f02221d92b3ec0cd038d59ee314850cacf318743065677a56e0ec4905567585fa0bec6125673838e064a857d0af258d3e8e0e78fa2acdf01b41eb8354ab4b027c0cc53579e5a036404f9356a8e3161c3074c198f364b1c60c46ad87561a3c13686fd2b4a1ab40b6861d28e20e4c16687cd22511ab6b3786acace30ecc9d4566f84da0eac0558205054559b62b785fea937526ca095621813e0a82ad2c7692c425694356c26d0d1e1c0437e85330d5a139ab35c3c101b159a6311913a85d70eac04f82eb05415986b308d02acc717a4b315667803600a4035807108c61322b32c5350995598e2ee8cfcacab59542f385d11a9d59862e88d0eacbf17c45eb565d8bd217c45b3565b805658dab2cc5e90bba2e1ab2bc7910db559566d585db1a89594e5c885d11739594683685c4ac9f052449e564d82da184ab25c0cb07b1592633e86870c9e3cb2b23c4252b215916209848cac870954927824eac83157c265563f86da3f8ab1ec62b28fd58ee2af873ea78b0afc1ec45818b024f14212562d886258b2b1cc64d253958de00e81332b1d42f63ee90bcac6b19148015633a7ea1ee2878c3b321e2534ab18c78523b14cb63bd86370ade4cb43db562f90fa1a1ab16c42f1a7158ae1e787290fa138d63ee86231c6a1f3a4b2c70712c958a63838ba6ac4f189c2cb56258bba3752b11c5d51b4d588630e933696f71c145bd4be98e0a2fa2b0fc705170958763f491ef0811586e2bd957ca8ab1a5ca2a5339888e4ce2ae1c6992b8540c62b6890b121223148c890310bf558661b392b4ac2f155c92052b58fd24ad2b0ac5d50bc22e1ab09c39f2c2305b44b1560f837204e47fa560d83ee081c01b560b85f61df44775609890613129d4c62f2752484c90c56078fb61c8494e873d223a1ceab02c2f50ac61cfab01c7270cb158063be87811bb5219e433858eabff49fc18f55fd9036234c31f55fb89061b72afcc77b0ade18dc99687baa21718dc885921328fd57de31b8d7eabeb31c41d98deaa053029c81455f385f6048c18f55f182ba065aaf7c627271957b61b7879ea67718bc99d55eba8fe57a6906951cabcf0becaf2d2172bc72c5418f55e18a621962a6fc54b29bd4ca60389328a777189c0b693baabbf0dbc8e155dd8b86171429a865cabb7015c09955d98bda175c69e4d498bce17446a447d58bda35121fec7df07fa19643ea55d7822e050aa7dc58129f557562c0847b0849574e2c08764842704ac109832caba356fcae7c05b0335573630e914eab9741843544963872a258c1c855c98ef23532ae3c12306415716314914eab8708ac36f550589065412ae0c79309061b7aadfc197033603cc05655bd804200d422e53a98ada4ea2addc20b0d5d56e63299002ab6f178c2f38d5eab6b36f42f58d46ab6717bc6de55b198f2177c62455af85f61ddc19b51a9a4ba46a2ad6d5ad19fd30663b98c18a7834f045f08c0f0bbe2fd29e0d5af278217ac5eb55af97b617945f855ad8bd6337aad5cc5b0bca310aad4c5310cbd569e04580252b3156963148769266d568eac8838ea90f568ca4385ef287a36aaad1d5a72b4a568aad3cda51b76176469f55a58b9e17946a455a39abe17346ec55a18ee21ddc3b98c82ab3f17c45ed552b8a6214cca914c098bda175c5ec4c018c4e54aa5fbcbf7181218b46004bf78c6218bc5fb559d88060914202559b873e562aaccc39107260234ac855978bae2e72acac08b011a0e4aac9c0c7038e40f28b2c5dd0be23522843d08722ca19ac84450878cce1994843559186260c5401b558f811602240cd558d838e0662ac5c197033603cc0e355898eea1ddc63355878dea1d92ac2c7df07861f4aac1c1bf080956063c982310d1a1b6a913c5690e9a489a9fbd3f70f7155fe349868d27b155f636f86db0a6e1222abdc7692799) (ReplayFast.packedGroup 6 0xc94a0b966692ab079c53c9019156e4c943158029003657ac57d940308c60814384895495cf079c0a48a551c422bd47648aed0ee60db44c882fb0bd22a6c2268ae70dca4a32b97c06f00d60954a33c2e912aa052452a807100d6132c2ab870914f13b2680c8ab70d2a3b229f6c36327d94fce037806d0ec21d641ad50199c42177457a50098c321ec23f7c7ef00ed3886038806f00da0da43159019264a2adc71085a52011406680c8e2186d218ac9928e20a0334fcc4c8836f00de01ac12a807100da407c80c86bf15da1e14b9787350f414fce9ff89c928ce0dc49fe8a250192071c4e482fb01a601b40358afb07b21df41d990751d823fdc435815327e5519e038806f00da01ac129901f238640640f38afb0d7e1df457696b328ce2892b9ac7db0c0d5cce17f83af066d5cc63f482ed0e793b1e1ce8ec6ae5f01c403786dcae5b3b9c13688e2ae0f167ca118aa90b962bd2b72c61d2dc958ae3ed962aacf702acb3d563f874258fab26c61d2c994ce6312933884270ea410956d78fc24c62a1fc39d287d3aee0708ebaa9131f64a4455738c2e5c1aa38c61d28e151161cd96d6a733042c0a050418c3e4102210c42128893ffe0438ffe850f0a1c9cc9572ae3f187c34354898f061f3c1669488adeb0eacb4056f380a201f2552c3a715495b9eb03894cadab1aa4aad9060ad3f0e9c3d855e382024ac2794cf290f353cbe3938f2eaaff0b049b154a9879203627b3d5e32d751a363468f66a10b18bc90c501d813e52a2371c6fd23121b8a348c769210a0ea4104969f0d560db41b1875f0ec21d64348968b04260cb4092812f2afe5b9cb28862929fe4074b4d54ff81160224b795085852242148f1c3ab01560814a6a508585221da48f187e72e0a156cb8f87430e760b44385908529ce53a40a48a6913ce1dc41d893f6a10b0a4431491e30ab62a8c3f3874305ea1f9c84251e385225c8c314955b2daa5c7ca7f84532d961abc35481e70ebe1d843ac859b024e5cac01b806d01a60f5cb7a91e2ae570224047850ca9ff5b7ca7f936aae53022c0478612a9ff1a3ca7f5727827a1714b6185c2ae4b04f41ad56f586b208ec1af54ff8d56079caad82912e465b54b8f84432e4a00ac3b496f52d6e1d3ca4395b50faa1dc4a7f94b3acc652cab92c0371bd2022c04480c72ce52b96045808f268a2b92b91c4572b755c86170871f0e7d5c7e31496f98ed2503ab6ac2910d1e1aa4221845708a61da4aa196d52dbf52342f494e8adab569c347839f2ab61da4ac8803702d2521ca598962ab4f0e7c045808d019e44a4ad3429188ca0a42b67c0f101595b2e34884450d5153b61d281c31fc505860708160818b18740624291a6d65b3cb7c87e70e86154c39e96d50522556c347969d29da15e4b6554edadaa1114b8e96cf2df21f9c3a185530e7a1da4313940f0522556c347969d0d565b2cb6f81e729d95b3eb6a971d0c4e5be4148955b2d9e1ea439e87430d1e5a74b8894f6ad9f0a443b496d50c4e503cac996ceae3b1164add56cf8c4e1a3c35486ab088a11640f381f92d9e15e4a7690a4ae3717bc2f88a56ae331d843ac8358ae2f08a40f256f985e65b5431382910d1e1aa4355844508b2079c0fc96cf0af25b7ca76d49529ce0524a7696f913cd5b7e9c790a4adab0a44b6a56bd8be234f2b58c6d30ec956c61d281c3043d163e2b6858eab5718ac340559d803600a422e54ffa78256b4ada95ab2bd65acc31581352d79031606280d8871b1e4c36f42918ed20e7cb82868f0d521aac10581f90522189c22293372b260e3485251e3a92a539c0a48a69136a53fc1d995eb05f6199c431438dac9e05243848a4285231da4b82868f0d56082c35490f908ba5ac4380838d015a4bdc14880f10e861fa4b8c971a871b1da4b82868f21f21c0481f871d0d521aac105845d2d62478c1cf959d2b625b7cb898de92b7e0e340e380f92e2e5c6aae3c8612b8d5c6e426837304a956c6b8287012b3a117401487a72b625c661869717aba6521aad8c84d06e656c4b48874301fa0952ad8c2f5262556aead595b0ab3b478c1cf87e905e65a440df959d077e1f5c6f48192a03b4074a4657158d2607f43555713833a066408692d89bd3017c0994da3aada368c6f456bfad7e34aab88c0c901aa159ab87c03702d25662ae9c7952ba55bde1d4819d03320494b7b54bf876252fc95b570d8bde35cab85c71f0df95c260bb8680ae0f19143235597ab2e2ebab82c39f2d155c0e2368de4ae0309e41f056ff891619742e456fd8e321bf2b7dc27920f15be61d89677292e4adc12c815d10be1bf430791910e1618ac3de56cfad6e5b34b6581d72d9d5bde0458036adcf5b9c34886aaadeb1a3ca0f87192d6e1bf487bd1892dc5428e045808d07293e067c090f71f2e0a0c85156f3818e5632b69c08f2da55bc63d4873caddf0ecc1d88b28addb0ec41be56ebacc646c2b74c52b0cbd5b9e1d486ab0d5e1d84109845cadcb0ea4092816b03355b8e36e9657204551c60b59470a36315fc8d856e185760b0437e56df8d1e1da4b6f87b10e6a43e481f56df873e5b56b6a8edeadbb0aec13a56db875a464ab6cc0610d51448e0239122adaf0c1c19556d58d1e43e4b5b56d3882a00dab68c4152a16139ab54d6a9193a179465b56a98bc25aa2b67c0d704e95b3634786fd0e021c74b65c42309cd))))) (q (q (q (ReplayFast.packedGroup 6 0xaa440d50098ed64022bdbc62f282553f631394fcad9f013cb6757b580b24502bd9d0330c3e5ec602f8594af5f0ee417f837aadfb1a54b7e57ad90ae0b5abd5c4fd00ae4502bd4c10d0222183a9bfc36326fd496e2ad925aaf4f1c6415957a5811a0b1caf157a38f5a1eac0cb57a1a2621afc869482d8d7e0ad44165055810a020c82a46df8f22570c36f8036af3f34a464983b9187151d62919474af3b037403b579b834603b440f57998a52123a95fd18b075e4afabcbc3670462093abcac6250b395e4e9fa9048af232c2c4b481ef1349460e0ac9182af1b1a3cbc6578f8212058abc6d6e1264d5e2e1d28198af13078413a57879e4617d478f57858a62203abc1c61f0d010b5613d82a905a95e0620c845eaeff07848dc577d897a514abbbc01f2eed5dee17f837caef302140418f64a53f0abc94f4e6d839a09e473652779e863cf493b8f40aeef00cc22f577581f61d0abb9c03500660c5c9675771828e3d12bb7d0d7066644c2bb6c7e30d0d5dae0898140aed30144099576781f2071abb2cdf51b7e178470057638a5e106c24853e18d764f8442188ed0dd95d8634284732ebf004cbacc017230954461549510a1a3127486847178a4a1c5aba8c06500ce0ceab73c3a305ca0a72affd1a30e8515d626f8574a4a3185c324860e9703039c928807696ff189c2ce4b79859651024a1c1c306e51a363468b792bfe17745c1468dabfe2e0c34687590f222e0437286e916fe2d94354844d2ea11a36bac868d2bfe2e0c5b286eb16fe250c49f86e917025b9c148575b8bc22ddabacd5ff17065d645c086e516fe5d6cba8575d8a261512badd5ff170615dc22688ab0bde2df2bacc69509061c6436c575780c20852affd5ff16f248545be90ef0d1a2c841b58371165e2d4c17d93fd170a0eccaf2811f02464db45bb55ffabfe17445bb55ffa1de1a34590975716fa1f8c8fb93fd0eb61dbc3c48b85284a2cbc08f82fb06e22d4c09c95ff20e95d5e877868d16424ff45c2922b165e0bec1b88b5302720ecc54d574d85c20bd411f80d90e461b6a346c68d17061f843468b8306de46ca9c0c36f04125d3419487a927021aaaba6c7610d551a36ba6868d16fe1bac5b287190bde2df4baac55f29955d4e1cd832caea317a45bb48958c3e157c44a574dae9a2e02ba7c6950ec91b7e34b84850dbd5d363728b7f2e97082476f5749825e45fa9cfd39f0f755d1e29884e6ae8b04bc88c57439722178c5d757418bde17a45c55653acb2594ab9fc6250a1d5cf634a86daae77542c38e86faae731ebc2cb56b387425acab9bc3a104125acab97c4e50c191b163628922ae0f0d8491656b386c24dfab33c3a305da1fa4202561380c25b4ab07c77d2d65451e36186bb228d47ce3be91f32431579e1ae85290b7d49c6045810124e1528607785448033228c00c530180c64c02a33c4eb08694f8e29093e2a8b3146c2088470813712f404d5423820e067c0b141e384ea078c37d5421881a125c2c68432a82f1a3c37e53fb8e361cf2576caed11114fb638d86fc9d971864a2c4e218fbe2c061d28af58ed64822544c9551c422a249fe89ec9567039c03b4aaf8d2a3b9a54dc77b23e64ae24f6c9ed12aa0524038806b0baa508c5258ab3099127b64aa85d712aa27b4563836913e244642f18a9093db27b47108acc93db009c00d813312aa27b44f883691c422a262f78ac693db27b454d85792ab225542ea836929d225f6438844d12fa2a2254dc369246e2b1a4f6c9550c6215e4aac814914aa21c454d495d92aa2574580879906d21e0c3c4878715f627c44cb89ed2232047c2eb8acd130a2bd4af349ed96021e1c3c1836913e21d6c765861d0c1e057480889550f12265c333895d0f322bec55789ed256621d444496ba960325542f78b00a46f17bc4aa4b0192ba255457d81b91601406690691dc9603257457d875d01aa2c0458c8e2128422b1c315865d0f2a584c4eb8a0728fe3b269fa96ba9c43175c4aa4b0192ba2bec3c6878f16022b1a3e5c75d0eb605b4808839f0f952c064eb8955019201b40e383732c1d2bee4aa8a3706d21e0c3c38a3d143b18c450e4af5943a0ecc4e04a7d82da28961cf839092bb257453e8a2495db21d455b4ae78c3a47aa53ec9550baa0524525875b00e201aca11887114de13240a48a4b089a29f255bc2fd06f92ace2238a9b889a2a0e5378a7d8e0a2af2512c95d144a2b0cb838ac694f3057495949f192aa27c4318862f15652956525863114d128963a887e927f5265e4e0863113b92576512895d0f0e1e3406a94e921d24c94544865d2ab211344bec705160d2576512878d0f2203540a4895d14c243a49928a830cba55642268705160125763ad878d144a25f44cb895d139b18942ca495d944a1e344be814912ba0354064856714861c2449e89b98fd20bb43a149978f1a25743c38751132e00a400d869108bd265e0a484530c4a296c38394a1127925763c6879501aa43a499294170cba047caac844d132e0bec4ae8a7d246e54224aec6190ea21c1438494a112b9265e4dc8705139925f606a93250cba5564a4a90e9089a25f43828996944b25542f78787139325542f18aa893231e549f6495592aa272480c8ab70f2a388457a8ef30bd22a6a4aad019156e01c4037806b02922954b9784cb0992519c2ab825115ce28944aa89910412) (q (ReplayFast.packedGroup 6 0x3ac4bc8900106664262757c2152f812c4606783b707a528d614f8f8112d127564a39220937b09e47a146b59e7a1a8c7a443798cbe185c309403da456037c9d98b0b163a023c017801d011a5bf437f870116261c2c3af87610dce1de453383790d6a28ec01e8af9037258ccad38a0a807b023c044808d01162a8c990855f151a091c12082e9049600f4bc88f7f09da42ea35ec28712d11ad6015801d05e61fa4990874315f2130c9ee8599117d0de61b18aa51621037e9d980df20260de49158b1286f3275406f89bd0d7a1ae435a8a3524560de49db8b118e0e25a21bccb1d1416033c047802f003a023404583d714760ec477d8f111da64d941bc89211a8623fc3af85f715be4e3c2ba8aad08c62a342188f0c946b48ac58549d581be033c046808b2a9a2c4489440dfa02626f49d98ecf0d7e5e1c58b89d50efa033c0168237011e022403f808d01161c2c6a1803d0ec2146ca278f23072e28d450283b32c663abc7698efb033e037c1588e9e9d9f033c0168237011a022c7748ecf1a861d84a278eed1e460e5c1bb89e5135e0ecc5085787811e023437f53d191465e6a9d8c0d10cba4854330511387663c02791c089011a3c7c1db83a327613c7e046808b1d893b761d18e769dab0234045839d07253b161cc83929d630234045839b222526f680989bc94e71e2c39093d0937b031c017802b003a5fec76a9803137a0dc41b5906d1d8a053c76e81c71546590422f49bd811e02247588f1f1e2e13bc4de86292e5526f6015836b2a5a41b44de8a7302723b1276acb0b0dce299cb2093b3163a2c2c068808f005e00740458af91daa4d1432e861b271e2a342318aad08623c5a76ac08b1daa023c79197870c622b7c565857f0c29600e4a3879eaff72c4c01587e1245627548368ec502721e7456257eb8f52541a18bc03500660c5a816c62508a640b445d57e1857e0362becc03702de5662beac68f006609b418a8ee7086e476c299816f09cd1a4e34981fd11755af61d3820105394d263299348ac670ec4b1996baab631eac3d286869cc7388c7318ea4a8030b3437e53ab8a6e4d6a846d3b7076d40ae3d287429cc712847504e1791ba50043a586a492871ddc91a951c843f087cbea81230ece1db42f185e913425f848468c0e843f5f543b3876b0eda385c10f8bf50bde17c4bfd421f9c2e5f5410f87570f5a1e943b3876b1286198c731814b02aa055c2f685ef1a8a40acbee873d0e863a347248e5b1c460654bb38e932f4a0d9c1c797ea9cc7250c10f82e90cc61da43b3876b02ae17bc6e0974303de388c1238e62a0571e9472d873d0e861ca4af149438ed61da470b89431b6e1d9c6dd85f12b6e1e9438397410e0a35cc722c2e92631385e3b597d91521250ebea98032d7a4eac4a14e0f84da0a824a1c21f023e1d5c3d687670ed6052c0aa8157300e372472293db1c2a383c706894306ce05d41a283912d4e385a722c7ab0f5a1d9c3b695b1033640ac1988e44b00f055c0a5821f023e1dac2f88d470ee24b1c4848869300e56c4815907519bd601e3b587691a821c1c5b380ab300b1c1469656bd8ece1dacb5e8daaa0573a34711824b0492090c7408e631c7240ac7374e4586e604fc72249438ece1db470a89431c1d600ebea908ca7571eac9ba928f217a4eacc00c2cd2bc55ffe0e18680affb09b458857fb97ae42345f843c9a6ea4a3c85e93ab0792578abfcc70517d546be8d79458afe712f474d456181c651642768560afe313b4730570b8ea65c2abe8c71b0fa15d363d2873ca843195c9e953c18eda1d9c3b593c10ed25a4c0f78dc1292237da8e0c7531a8702340478700843f5f448e097f10ed617c4adb97d123825fc42f897d5023e1da43d6876b2ff25d342c68d4102aa055c3728d432842087c9ed8e0ea8435fe42a997d90f4a5084bf98f2caff35f643d587a50cfa4b8c34387430c964d8aba6d7d123825fc42f897d50ed21dac2ad845b1d0a17a40aa8d411caa1b946a197d90ea61d443d294212e9a1cf2bf8d7d90ed21e943b3876b2faa5fc425184b5097612bcbfc87d50aa615942ad845b1d2a386403e93db00464e44bfd94212fe60362bfdc11f0f5a087abfcc7690ed63a5c70f8e9d2fef015493e57f58ed21dac93e57f385c21cf2bf8c7670ed61db46a297ef82462f82bf6c7051a715f863b3876d0bce2f828e0d7d12fc24702bf5c7670ed631846e483b919754706bea97dd2fb24702bf4c5ef1b7147068e080d8afcf1c146ce57e58e0a3642bf1c7290e795f863d282e12fbf1c7c39e57dd8f4a54d62b19534afb70ecc8f957d5823e5f52becc7510eaa01b4bebc0710b895f563d587ad2b1d5f463b3876b0eda5f445ff81231b555f462f487690f4a1dac6d386eb0dca34f46d497d12fa71c6439d57d18ed61da46d385570e0a35ba846c7ab0f4a4232be7d57f0e7542362af9321211a41fa8e0c7510f4a1d54066847f0aa247042df57cd8ece1db40918c16a8431c94af1404b80965082be5c7ab0eaa0344b948658a53f03bc94f550f875e462c1f082592a1d5f2604f82a4af8f133c15952098ed60eac90452ef85fa4bbabe2d67f006d5f0e3ef83a3078e39da134c26923b5443e010910ea96752cc01b557f8a7255faa39c4df28e55f061b9824eaf7f14e429882b2af7b1e2c39586daaf7715fcb6441bd8cd206f2bdcc06301ce) (ReplayFast.packedGroup 6 0x424430b861f0c424dac330899f14890fc69fe8a690fc219bc3a189890f5e0b443b391f723661e241f889b527f2284a337c53f0ab60524521899b0fc214fc47691f70f1246cc0a489b527fa29a43ad866f0ece19cc2ad89890052006cace845f284a3b7c19181e712f657aca0794e691db0524476853f0ab62624038806f2122187c9b59161148a29844cfd34b22e243ac35f916a91db14fc9fe855b1486262400d87e10ece1e648a79395074a23b47598709127923b65348a1301a601ac1eb89e707623c4c7da91670e0a23b24cdd36b0e0a296a4c4c7e123ee18ac29f921527fa26240a48a69149618dc52849898eb614fc3f08617229e183c30b97088a7f01c4014801b27fa25541b4899b0f0a1e1c4ae898914aa5c449c0845f1ff650d429f85ad1d8514fe5608a6f0a7e2af421686e722dd266e1b4862b12aa01c4036814914d2295431785c90afe29424c4c3690c561d6c3c3901b13e125ce2bb9556908b2bbc33643b7825e0ea4313958e850f007401682150bee262206fc0df0b9e178455d40df952a175454f403d85d2037a012c03d12c200741438089005a0094017803d2dee18a41db403d908a00f4046903b2dfa266c372899e92c3022404693ae917f155c4e14845807a0c644228287146a023c2f788bf2e36256499c8a80917f2a8c1db484586320a1c044802b003a022c09981928fcb17a455343f78c4a114cb95429192f21d846a14287818e0a440e383a5276e0a1c01583b70c523aacb1b4291850e2a8c14883f70bee0edc35ec089011a449a2fbc01d005a27921fbc291050e007401683f7131208521fbcaa30112023414f83b685232a8c3118769052220f41d583b685232a8c143803d0f320a4499082e9076f2a044b0868c850f0a1c06381c706b30ea43b6968a850f0e843f7970704c306243f48a0283a75e4ca3f403d811e00ac04587e5007a074c56f938f04c218741d289b32686184cb1b81410eb61d8c7588aeb076e0d841e3835884c34e3c01280c7011200bc015801d005a071c143826102650a1e044808b0325098630e96f683a700f43f28af9018e022404581d304c228ec0e381b903263d7c08f8287134a28d435e4261874a4ed401e89690fca2be40e98261074a40f4047801d011a178c556876b0c4e0fdc98683f51ec10fde01e87e515f2098481d979084c30e9475883b72e0e04bc45f41d3807a1f940e98261050e2bac1fb83b6850f0ea4a7f8629151a25843828aff1615098601e87e503a6282c57c80890116269417e8261032640f451a811f074a25a451d81b92bca0a1c4b94261807a031c3f281c7074a074c2f98af901a2022400e802d20764ecc58e865d0c5e17dc9de82612f2208547c245f79416033c00e808d005a497c1729791042a42a41bb90be84c340ec1d283dd003a023401693bd2f22085485488452165074e2f98af901a200940478089005e0074046808b06ea3ac41cf89a51d5e428cacc9593207a276c17c83ad07860fb41f48b1d0cba18bc90c91f3223e45347d6910712464b9c13d85f72c1620bc0e992ed04c12796174821493c3023c044850a938f1f6ca9249c3811e0224224850893670344572403d807a034401791612a5a12424d7c7a70f5253fa3f2c03d01a200bc3f292152c6212424bcc39921451f9604696fd0fc924be174873c8fcb00f4017801d005a00ac9ec8aa30abe2a344b082e92fd64ef21fbc9692e6e1f9201ec3f7007a0d8c1828aa5245624ba4b9c089011a022c7af83771eed00f680983f71d62033c01682370fde0f4c01e8a0b13ca28141b791c3142225ccbd0403d87ee1fbc01e89af14751fbe7588e56807b404c067802d046e0fdc75893a3007a031c1ee83d3136626bc4ed83af0efe25e44e187ef1d9e1afc58e902102720534565908326ea071a4e1c3f7007a01cc0638089011608241928b0b0dce299cb20967292f3033c1fb9013005a08dc01e807304a60824100897893670fdc8098b13135f0dbcc0149a9811e02349ea498d8eba1d8436c43f787ee0ba44c4c3ab27790fde81d803d07ee25e63f2896891db00ec378979d11da201a4b9c3b1076626ba1fbced3019e0224015801d01163ba481e81930f520e7c08f813324520f4c9c793fd276255c44bc83f713c226a45688a1105fe0ebc8ee878102724e921fbc973005641b44d789f513f20ecc1fb4973805641b41d8898912e6271c4e18ed50c6e05348124989876226cc4c683f7131126ce3be91dd1daa217c0a6886920e925e69fe89791366279452082fd23ba49fc9c787b30efa0ee49d883392ae204e45104ee99da6031c0e387e3128e47da76ac2fd1ecd3b4e067808d011648949008f230eba1e0ca274ecf8d761afcb19814d20411fbe031808f011201fc046808b219641147c690e5200e438c84d81cd01ba00ec08484a708221fba757c30d21452c4635f8f26946b0eac81e403da07600f24eac7e10e790fde09c86372049037e044808d07ed00f6067801d005a037c01e89d513b6404c58982371d9e2c447918a3b146a0ebc5058eb11daa3aba51ac089011a5e841248a349623033c76983d3276e2c42769c089003a02340168eb11da608541ce82a09da73ac412797c107d20e6481e4ecf93aa404c58980cf005a08dc015906d13b6091c17982e9049628ec76797a107a63ac4bc890b70d7e4262767c3af1416))) (q (ReplayFast.packedGroup 6 0x453634a86f70db5449e99e8ea8a23f03ac07390eb9e76013475450e58dee3d52865c2af05b50d0e1a18f46913f234c44f50bf8b5a11da85dc2d71d513c4e7a18f11847e3d12767d2f11e8523ce038802501b219dc15382c9057e3d0479f8f43039e23cc9988843110a202a31ac2b70a2214d4294852f0e2a3d447a78f4d097203a473886350a8d26f60749300906b14dc2484221894e1afc110482d81fe4d6a376cf49081a1bb235ac2411e223d0a026c2d70099101e16593aa85af090c7a2404da1763cfc7a9802501f201ac85f8f49095e01347a7852d05ae3d2c20684071e8219dc1638f4706ba4d6c7a88f370a420ccc41644079e7e3d4c16b8f4b0d7e42ec0268f4f217e3d24257802501f201acaf182cd1e8e1ad44208f371086228ca30859f0b4a0514bb58f5106623ce49bb83dd080d1ad619992431086228c2d4946085af01347a784c11069013685f90bb1ea6009407c806b1e263d2c29b8ecf1e82036485d8f3f1ea60b047a180ef1d86073c1588f491e7a1ad4026827905ae50dc0f948359e7e42ec7678f41039e3d4c85f80f9249e01f479e86b5004600e49eb86b1108220ec41a8f4503e6092c4de50bba17642fe02a8f5301f201f48d184bf1e9e3c4c7a550bb9ea63cfc7aa8f49095e3b0c79e86b527c142de20794669d9f14dc07c806b011a51aa479c0250d7e1aec7a5932b1ea9208e7aa851901de1ac415380d70b3e120c4798f3700ca06b41128f3f05863d047679396844b06b403283331046206493792a1002a0892411c00f0022208a479c48511e542ce79b834f1e8d42a608a96a2a1370534848d06d1e6d34160d781ab1a0a3cda83ec5b91ea141de28b91ac9db33d3c1dd80fd1db141d63e686f720b30de433050458d763d4a81ecec31e79409603580fb01b1400615582b11e864c5c7a04ffb8836465a7d6d2cf24a50d267a283491e6d3e362398f858d7e3d4a7c0c49d1eff00fc7b04f67807e14f27b0c0e900ed3c4e01280f900d63d84009801708223d347b38f130a663dfc35f8f3f059603627bfc0f9093a01ac28a84770b3e16a42d28f371ea25dac9df957f0fe23ce41658f431e8e06a479f80ef27cd3d867b08f679eaa02dc7af4f6181f2127428a8f1308e611c435f859f0b52169479f8f371ea20b2c29c93be9e27009407c806b1142495478992831162127428a85391ea219947938f5f9e86092c7a24f2781de151a789c0d9054e0b1c1658f411e7e073c35f93309e2302dc7a942d784f20b5a77dc3491e891bb635c8f490d6a12648c3953b0dd90d0e1a18f449ddb019c40f91851152005c26b4e9f810a3a7a370c0170dc13ba60128f529db33cec0ac8ea88fe71aec1558ed300221fcc9984ed38556019c9628ecf91aa1c42508c6bb15ae2842761c2491e893aae0608f4f016e3d2c7618ecf1d563d1a767c1b103523d443048f389d87171c2748545101622d646a88b49d573d3c05b8f4b083601c40128e251d563ce40d381ab1e6e3d442dc86052ec605040a2801f0d2a5a1a755c6091ea206bc79b8ea3a8963d1256bc00300222b5a738c0870a264c42735c1ad1e6e16e4bb54e63a0b24cc272bc6650a8d02de15786b90a2a4a5415780ef016e0b5c35c849f11d21c1c37640b7855e02dc42948a59e860abc07784a128ea3cfc452823b1e8922967a18f5309420abc0778f3d007e01dc3ff80b7914a02da6e8c4a31ea534466888f3b20da00cc08a8113028a3ce42cf81ab03523d447a391e107d219c47a59309019603341dd964b093a3d541e987b30c9a194cacd862909ce3d34a2c931f114134460cf8d05827e3ce2662c6e11e9523ce15c85190912122c2cf85b90d623d443da81b10e2a4da446988f2997b41ac55b4c9187060eac8dc4821a79220849734c838756027c0ce4c6f85ea1d0c07e825698c71e3c618c7db079a5f423eac7d5185317c4adb444b8cd241da03cc44b00f21332610c7072c3d2d8e2f485ef1b6d2d3e65d85e3199d2d0617496bc967f52946914aeb95a22bac3838aee963b5e7c66c83af19052bbe63f8d25075e3352575c70715cb2b9461b83b919212b961d983b1184d2b7ebcf83b3076230a2568cad116562d041dc8b6295a35bbc59f83af169d2a36077900a934b2a344d285e30bd237fa560d44104ad2af676c81511fe92aee8c1907c952b3744b5f4a8d9ba22a341d8897b07663082546cc310bc229be61a83b9191d29563828b8294a35d04ba14a458b7a1d92520c6290a0d28ee075927a83bf00d40ef8a358d56118a509c5150cd612742a344eb89d65d72508c2b7262117de2fb82a29417282c35d86bf1d45282e73886b91cd5281602d97f49407398c24f84b91c3527e620a846093eb1c64b9e49f18ec21bd4a2749e785d2079ca1f40d58fc203548fb49e599fe2fc462d89db876651fc17d91f31242249c430888d25860f8a4bdc3b1076630924a3c65d13660362476c0fd2de5035647680d527fa1f843ac894712f6262443e49c387665ab24d2cc63197a0ebc682499f998a31bc1d78d1093371c245ba4989adc25f7a4bdc7872dd123b647696810fc247dc3c3873b0e3a4ff432f48ed81aa1f8439d871d25c61d0c8fb894726c61e1c9fe87af2eda197a339c77b2b9119be383853f8e0a2d921f8d0f908b503560a487e10cde1cec38c89890a7e485406a807100de4ff453083f125e6) (q (ReplayFast.packedGroup 6 0xde47a383431e7e044c79c81170186041401984910d62135482c8f50856b057c7aa83431e7e1b0c2a7415f8056009c07280d901b60de47a383431e7e019c0898f390106045c08a80c30066389423985bd1e9a185415a88590eca1bd44f88f41066204f40e7924310764a8494288a71032098c0af83f8856b11cc0728e250226045408b83791e8e16f47a6802b004e036406d8f39018604141a983e907b60f641ba83dd23de3d0c16d885510524f2c7a885bb056918567128113022a045c1bc8f470b7a3d3435883bd0a9e3d2a2dec6f30dee0fa43b2454f8056009c07280d901b60d0c79f81131e72030c28d84d7033e3cec02683bb093a1fd475444d79ba25d8226ac067010606ac48f881b066249a41ed8375279511ce015802701ca036406d83791e8e0d0c79f806702263ce40418117022a030c0198e250f661f243e687651ea206ac3798f4d0a3a17d440d881f11a622a4321859f07f31a5426b883508223d2a1f4c7c906a6513a072c3e906f23d1c1a18f3f02263ce408b80e90d9e3d3c7aa85290a56149c7a58f510c2a3d3436185f507f23aa407380e51e863cec25291711aaa153c0b243f9809a064a1f4c51106f23d1c06183e91e8a0d1468843e98a220d0c79f806702263ce404180c3258a206440f9255250622a41fc8f5507d214bc2938f4b1e9e1b0c3708511093a11ca1f4c1131e72020c061851106863cfc033881f11520fe41bc8f471e9a3d5428880830186019c40f88a9258a235481f83e90bea3d4429a8f4b0d861c421f4c5110066007c26b84d50822103c2748f4b1e9214d4294845f1ea23d3c25f83e91d510fe628885370a7214cc7a58f510b7a3d321bcc3431e7e019c0898f390106030c0d483f90d9e0de428885370a7214cc40f8f4b1ea23d3445485bd8bea24121bcc3f90d9e044c79c81a906863cfc0418117022a030c71285bd0d620ef47a587c71e820de437b8f511e9a14842fa8eec8f8f030c0e7837710821b5e966883a86f31bd437b872b0eca1e441bc86d68b7b00ac01380d907f21b3c0898f3906863cfc08b8115006621642de88a51e9916f601983f90b7a1c5c7a586cf02263ce404180c303520d0c79f8067022a045c015802701b2216440f88a90822019c71284d70be61b5c3b286f5113d1b5e3e385bb0cc116f61fc86cf02263ce404180c303520d0c79f80670066045408b802b004e036442c881f11521b5c93481051c4a3d445228f4d0bea4f2c1bb8f410dea1d9426b84111e9616f441a4a459e72229603386f7113f3e8c7a048599c4a21647a885210a3a3d2c7a6889d906a1bcc52248599c4a1c5c7a585151e9e216428d8f4c90b31594379871b0eca16ec32f47178b7220d236bc3f90d9e044c79c81a906863cfc0338083022e045406180270056389440d851101b21b5c7a887170a2a144c7a58f4d0b720ef4bb1471787f2044c79c81a90106030c1a18f3f00ce1b3c40d802b004e144406c86d71ea221647a783bb264e3b3c79d46d78a2e3b62367c0270056036c07480d90a5a3d3a1fcc1131e720d0c79f802700563d541fc80db01d203647a785290a56149c7a58f511e9a17d42d29385113e240a1fccf5502263ce40d483431e7e019c04180c30d6a1b3440d881911a64a0c1fc859f0d9e3d2c361975908f11b3e2cf81131e7206a40198027005616e47a887b512064da42f985f51e9e3d349c894df0b8d0fe60898f390106030c0d483431e7e019c36692c511aa0fe47a890450f6a030c38b43f98d9a00cc9bd8f4b028a0d0c79f86c302263ce404180c303520fe2366c11502261494291851f1ea23d2c7a691e12ec51ad635a87910f26051235ac117022a3894ba743439df6045c08a80311c4a08dc1a18f4b0d9e1b5c3b243439c4a045c08a8031046e1b347aa86b102263ce4061846706860b5c754889d0d6a06ac7a885310a563d347a78f671149227629180e91e9e149c2958f4d1ea23d4c20885f5094e4e2423946b59c4a1b3416b8ea91eaa148c358808311390d0e7128117022a00c411b86cd1eaa009c01580d906863aa435a80fd1e9d0d0e015802701b2036c7128117022a00c411b86cd1eaa148c35881131e72020c0618343113b129444e43438056009c06c819f1e760eec9b188a481870a9c7898f550062030c1a18719046d0d0e0618f111e860ab41a14f679e9608dc11c86b12ade3cf47548f671ea53c4e06182af1e253a8e09d91cf28b11b3636696b0856b1f3483a85870cc1030e79f82b51e8e0aac7a1802b054e030c8128ea9004e52041f3c1591e75030e79f82b11e820aac7a182b51e8e0adc7aa82a71c4a400406183db24be0f5c1888f3b07ce1bd4b5283532ee23cda061c2b71eaa14cc7a685371e96104429c8f51004e3a8c7a782b11e820ad47a380c3020a0dd41c58f39279620ac941849d1f19400615b872f1ea93a8e15b8f550a5a4002468c7c92b0d19c63e787590df50fa6031851701d24cf40ac8ea31e8a3cec79c834507d24aac0418145020a167c33880cb01fe592c1e98f430f660dd49b488d111a620a440d97b927960abc7a090e51e9902fe05f81b11a220d147a351ada5fa3c9a83bc1a520ed18d635d82b72662210c45b88850c69465e28c82b91031461616092b0a2e31c2c23386dca1d7021499950b1809a053c79d40e981d203b48754495892a42c28b5c2b71421) (ReplayFast.packedGroup 6 0x36205fc0051e9e01bc7a9851b007e0134754802501b214b47aa86b9055e246405bc0bf1e890016037803f05a201347548f53004a12e406c80e90b7a3d2c05b8f550c2a14e429982371ea23d34198854f069216b47519459000a228c40380e481d301347548f53007e447c04d81cb1e961b5429a852f090e3d547a88f4d046208ac0a180e90a3d072e01f80b70e5a3d5205fc0bf01d306bc79b403f807e3d0a072c4a11ec100fe7a980e5007e009435d86bf1eaa3d2c1609328807f00fc0268ea900da4cf201fc0e5007e3d54012804d1d520adc074931301b23d0423c82bf10823d1c41f888111a6072c7a585230441072e02684731d5103a615b8025009a3aa406b851101d208847a588f90a6a14bc7a78f511e9a12e47388635035606c40e78f391e8e3d041c5935f03963cf2110c4a70fe903a60268ea901364cf41fc88a124aa2044836403f804a0134754837905823d3c06c80e90a2214dc29985391e963d347a89307010e228494192550a7a00fc79e82391e7e1cbc0268ea901364dbc1108f470662426c1ec83ed1e750b6683e8f3685af12ac275404d9ebe3b0c7a983df1eaa009403583971e9e03f416c852901b23cf416b8f53054e447c0268f3b0d76072c99886ef254209e442b8f41120e0b147a343df9ea6009403583971e9e03f416c852901b2447c168804d1e760b1c1668f4707be3b0c93b42d9872e3d3c07e8f53004a013479d806b1e96190c35a8f550a5a036416582c7059a3cfc7a08f4710824a8442b82d920791ad67a583971e9e3d4c76191a30dd9190e07e8f53004a01ac35f86b91e7e3d5416592b0872f0b5c7a9804d1e76026c8588f370c861ad47a586cd10ba22dc25a890f072d1b360268f3b0136241c7a392ab1e891ad61558515093e1afc79388b125064a8477f46858a660b048124643809a19ac79d46159eaa14e47a8806901d214440ea81dd1e7a3d0415490eb0a9e34122decf43223e16f40ea81dd1e7a49ec7a045bd8a5e3d3429a8f510a6e3d5488f809b046e153c85d851f8972147a2a7c1af036242ca28fc063010e0abc28894ab26024d1c01c84132391135e01f80db00ed097e155809b10064a84003825f2679135688f854688f33aa488f8f4301360b0415e82bb1eaa3cfc7a086bb1082210c45184791e96129c9c1859f02824cf223ccea9223e3d0c15e8f3f05823d5435d82bb1e82210441f88d311020afc7a38473a67a026c0a0906d0b3e16e41988f510f6a4c0c481887f06ea17cc23943f981b603a47a78025223e3d0c8c28f5511f203647a5852707f210447a64473a4963ce21fcc4a7230d0fa61999090872f411c7a84379820646121a1cf850d0a5d7c23c42d785ae3cfa003cab3000e0872117c15f1ea9026e04d81179e6e42c489340e59e223cfa061cf45047649ec79e40b38a6a14bc7a885f51e99026e0618105006638940898115022e3ce404180e50166026c7aa82c1059a0b1c1658f431e8e3d0479f911f06ee019c35a822f1e961c5c7a8889d1e9a4f2c28e9264845f039404d8f5505963cfc1638f41039e030c1178f85266108be072809b1eaa0b2c79f81131e720b347a382c71e820ddc0e780c30dad026e072809b1e860aec15e8f411e7e08bc41d83430d6221021a1c22f1076039404d8f43057a3cfc15d8f41039e3314072809b1e860af479f81131e720afc7a382bb1e820ddc08a83970e16035c019849123c21b447a88f530f6a1aec66c422f82263ce4072809b1e860afc7a382bb1e820ddc15e8f3f039e030c966409b81363cfc1a18ea900c6044c79c80e505923d1c1618f41223e041411786cd24c50d0e0898f3901ca026c79f82c91e8e0b0c7a083771e8e013479d83df223e39b411e8f3c8137447c05981131e72020c04d8f510a4a0d0c7549045223e502c81e43438166088c15ac4bb1ea5088e8b58f528137030c15a85190a46147c3668f4f1e963d3435885b901363fec7a48ea91ea60d2c3ff926704460cc40a242b58166447c3f98f528167039406b80cb02263ce40618027005602cc06081ab033e06a47a88f3b1e8e1fc402682c91eaa3aa479f815f1e961294a3a415f91e63d4a072c1131e7200cc013802b06863cfc07280d901b6057c7aa82b51e9a0de47a583e91e7604044168f4307f206ac7a885b90912124c7558f5287f300ac01380e501b20fa479d83bb02be3d544168f430a32036c1a18f3f02263ce404183f91da50fa61bc8f4b02be3d54015802701ca036401983e90a4a14647a88f4f0b72158c95143f982be3d541a190451e7d0fa60898f39033e0d0c79f815f1eaa41141a18f3f00ce044c79c8083018600ac01380e501b2036c96288d502be1c447aa437982be3d54015802701ca036406d83431e7e044c79c80c30d86148c1bc42b582be3d54015802701ca036406d83431e7e044c79c80c30a3e0ad47a586c306f30de479d819f09ad0de606d804d07761274a3a8ea8856b0ad40728117022a00cc712837909221e2cba74379856a1ecc0af8f550a3e00ac01380e501b2036c1a18f3f00ce044c79c8083022a030c2cf91e11ea206ac2fa881b11a6190a15ac15f1eaa147c015802701ca036406d83791e8e0d0c79f806702263ce404181150186041415a8f4b07d204f48f083db1ea20dd40d5926527950fa615a8f4b02be3d5428f84cf0056009c07280d901b6)))) (q (q (ReplayFast.packedGroup 6 0x1b4626f93668d9f0e2c12d46cd84da0e7415146b58fce465234bc7e713a519fe76f806126d5190e10194d48c835e9cb7e85c727d118d63ed82e12fc51856b6a955b1ef64184add45bdaa3a4834a6945b58e322aba2a7c71f20f514f612c837a8a3f0eac0cb44858d2e121436c4377a27244241bb906289d7120c9f544d7874e08049bf436187420c14b598361257a1002239d43d08e617a42f78da489ab17a4bf44487811e14c406c409b81363e9c7c382791f3d11cea1e84731bb111e62aa91b488e750f42f18daa87f30fe47e581571d7d0fe60a8814b1d690fae34d95d287d340fcbc086fa87cf460c55e43df8aee53aa1ddc28b108e0c721cbc76d2d3d0de6223979486931d647f743478e16505a117c22f0c4e1e443ad85dd22ca1654438844d068735fc3828dd486830ea478342d98e0a32b2167c70519950b0e27286fa856b44cc18e4263829e218a12fc3390b4e4862117c7910bd217746d242258e0a313a111d0112b525932110c7071761087600f81252b7d072e136870083470d1c1f587c107b1059e220859882bf0e7c57a41178ec21d641ab40c3840a507a05fc5170362236a05bc06b214902ce1d284048137026c87e827f2169026e141827b215501360769378807f0e84b834007860e5d4a002c117000a0134754800701fe0f9a01cc6690c81001e0268ea9056a057c0038f4b0b723d440268ea91e8600e479f800501b6097c458803f1e9e145c72b403f809a3aa4002810107cd001e7a180391e7e0aac0af859f000e1ffc44c92671ba23e14998801708e9001e04d906d009a3aa47a180391e7e057c2cf800501b60324063809b1c4a0cc43ca80071ea216cc25284d700ee3cf402080c303b63eb47a440078556013475480050a4200fc0d28f3b07761274072800700123f64421403f800a036c1a1403981363bec8364005817e3d2c01c80b3000a14d405b8f50800b02fc7a580b3000a3cdc0d68f470072069c79c808b00e206bc01f8f50800b00140afc09b028103062098488800b057c7a380b3007202fc7a58071000a3cdc0d381af1e723d44045803f8fe208ba002c0c11e9e00e405f8f4b000a3cfc01f804d1d5216e47a884b70cca097c45884d482bf02cc05f8f4b035a06c416c40b381823d3c01c80bf1e9601c401f80051e7e0aac0268ea9223e026c0d18f4101663d2402084ad01d24c043ff80870022499c7a6821d0a5e0cc433b83e91e8d02ce0d18f41011a03047a78039017e3d2c038803f000a3cfc155804d1d52447c0318413016620640438f4d0a5e19dc06c8f47058e3d540af86b110462b5c249902282bf001479f9045051d02ce0d18f41011a03047a780bf1e9601c401f815f0166122c33b80d909123d1c16388228167057c9508039017e3d2c01f80051e7e447c29b852f1eaa3d3404380b3091a1ac476940b3809a3aa4031803f223e00e40028f3f055602fc7a5852f1e9a021c97288290a6a3d449be885305b60f7406b81a31e82167c0e58f4704421ecc1ec8fe106620dd41c5821d1e72005405981668443167c01f80051e7e0aac88f804d1d52018c01c80bf1e9614bc7a68087103e235c0608f4f0a6a4da47a841cb807e001479f82ab223e01347548063007202fc7a5852f1e9a021c40f88d70a6a3d440608f4f0a6e3d543da9368834703047a78039017e3d2c01f80051e7e0aac0268ea9223e018c04281cf1d3e4e5c40c86b125da235440180e91e92104c0af93d709163d5406b929f04c61c4c1ee83b122fa3d1a0afc04d1d5200fc0028f3f0926097a074c041095a3d82060c039017e3d2c038803f000a3cfc155804d1d52447c031852901823d4c01280d9058e3d0404280e910323a7c40186b10696469c7a440e9818202fc7a580710a523d4c01280d9059a3d1c0d881a91ea239ac79c40c19ea603a40608f4d010e3d5405f8f4b0a5200e401f80051e7e0aac0268ea9223e018c35d88f31e8e057c7ff867f123e0ecc42990ca82bf3d1c29481ad0362068c79b8f511e761fb42dc8675129a197a074cf55017e3d2c2948039007e001479f82ab009a3aa488f849304be088c7a9885711e21aec47990cb0e2a0ed47a340c19eaa00e405f8f4b007e001479f82ab009a3aa488f80c11e8e03a4bb1874f09263d4c99e8a110b7206c47a840e9800a02fc7a5807124e600fc1688f5501820b3c0268ea901361ac40748483267a050c3c9914c81d3001405f8f4b007e3d540608f4700723cfc155804d1d52447c811859f044a3cdc2dc8f5103623d4c25d8a108187026c83683411e89030605f8f4b0a52057c01cc04d1d524cf405f8f4b00e20134754803f000a3cfc04d8e2520da050419885b50b723d4428b85250a3a3d3c7aa8f4d1ea63ba420d927309760b1c7a0924324ce1ffc559834b00723d24b319457234d02fe04d80c30182045c05f859f0281030e0028f3f1f0a00fc155804d1d52447c25287f4817f045c03680c30a3602fc7a640c3807e001479f82ab223e0d0a05fc0bf1e9e01347549273094a00fc0028f3f05560134754911f28ea3d547a982c70d7e3d04420884324ce228c3ff847500122aca05fc03f000a3cfc155804d1d52447c25085151f0a1fd2002c00505863d0401f911f0185001603780051e9e49cc7a680e9017e3d2a074c0051e9e01bc29480e8817f00147a7806f017e3d4429580e99dd2) (q (ReplayFast.packedGroup 6 0x4b3617f82fd17814b2e2a6855d128d41a622691f70f4e41a2964c1392c1d4b163f08928a5833cbca54872ca57b58545cb85cf17154a960198027225a4a949bf48f789da23da958c7a50e754a9e1d5829ca393022c06c4bf797ee472460152a38f4a1eac33e529f8fd21cf294bd1952d254a566f7862f1bed3dbe04080871edd4a1e30285312d9122d66fb8ddf0b96370238aceb107ad148e92a88b50e2911de29184768e2b14641578714a4ff0e741c752778f2a1714a0e876324c949be30f859ca4cf463c2cd5265aba652ca23ec47d1319497e2c38585006d495628c8546a4a7157c26252438fba517434098010cf948760e585331dcd483e2b28740a41b073c158825ca4031a7413586fc9c1f0e7470742d781de0b5a8ded1bd2cad4786046946ca39f020c9604d979a6e35dc2178d96a393304431b8bf8a38f55846fc512b8ed644aa8d4c399071d46562f285e116d9455e03580512f89451e8ab914721bd461e28c94aaa30b37242f18dfe8e07034427186110c261fc43af8702a2fb1d7c37d4819810a0aa440c51718b3e45942eb8d5e9f3302140408f989e933d2498a9458a2d71d743b197d6a2d31f6c9fd514d84da505a896c36322fd449e1b694eca23f1d8c2bd857d2c1a0d02884d1651a9e17b46ec50fd8eba1d8436d4a5594aa36643848bb494ab1c1c52a468d8e0e1c1434650ebaf7e1962872c1e7256d432e299880ea17f09ac34e9716917753ac3af88baa177057457650b58e163d4a859c7790c5e1eea858ccd30e0a32ba44fc89f07c542ae12c837ea13b0ebc4398fe0a13730dc3828c2ea123270c652507dacc600dc34e91d6a0f70ec480e507581d62462576caed07c540f63d787a90cfa1a1c315903ca0c714cc2735059875e0bfc9d3831f10c22224823c14f07c54116a5d92070366217c34091912c7917eea7a85faa07b06cc0e95025859a0f5a80ec3e325924b1a80cc2670dfd047609e811ca0135c54ae5500180e2132ca734fff83ea080c01b4ffb8aee22aa7f7c1b32b553fb694d8ca29fc30ebcbbd4fd98bd25c327e5c36b274121561d782ff10aa51fa7d3c1b31da93e8e121835e9de725747794f93909a08dc16594169f1b0cfc1ea4f87a03250227c2c1e7292d2bbe3bc94be95cb2b945774f7f8e364d227b3c3b1156d3d861dc92b89ebf0ee490c4f559b4637ca290c521217d284e0768a129ea71deca9c49738ed625ca16ac0e105a93d461d295829e9f1464a504f4d874a40727a5c3b72b253c1e783894c82c306a40b04f498a3650127a3c4b91efd1f1e3a987c698671fac61947c98fd21f2224ac51509293d163ed97d0890b1e442424685811e1a127a1c3672f853d0634a97bc9e7f00ecbce4f3d857e497a77dc5a527c500be0178efa9d73186475c4f3b8f1a508279cc0812ef13cde2bb97b288431e542104f2187525a6a78bc5310cb93c4e1cf970e9e230c44b524f07a7e2581a77fc62729ed3bee00e95a69ddb1db4b5a499193225952774c7e12a493b6630e95149da7408ca29850a9d9f1bec380853728d52b0656082549d871824af04ebf80ba487275ec39f07565b721f5c06d011a075c085805d006e46e41c3925d07d6050275ac05b082a13fc22f4eab8eb6518a40ec1b10f6a2072754cea9094a3af2754cea909623c82754d169096e3c5a3e3c7590ec21f1a751c12d024e515274fc8a1238d39de1d78d3c9ce321c43ad92209cdb21b419b4e6b86ce100a72bc3a505e206fc20444038fbe100a712c7212259195632a93d29ba3133494884ca9aab113c2cc4d498466079269ec2ff240534463bd83b125ae4fd43dd4d05823e57c2662c7910906536a645c4830f2215dc2df4c338c465ffa56bc7e72a911a5e3b586968d071f9c3108682957b0e8c3f48e7695671e442e246a78d4e41b2062c0c509c60362557c72b056529163c796ae94230e7c30e816d2b7d27c61cf95cc93a71a3c27b8690932317c42ee85e91a7924bebe78742923f322c6a48d3f0bb6369248cc085254d24168d4867c920703fc0e348f98b8a042cb2848f382720cea469c27303c922a68389005029a3baa452c2c9046d228e3158eca86c30f1c1b0440388061f4a450c5771fa6165402f845f0066106420985c520da510c8eb489fa41e0cda44ec3b9169914f61d6853c91030bfc47f487f8ca621762bf901a90b3199c1f14857966648ac5ce47458d121d147c986fc90ab47cc490892710c222348ee81472d75045e08b86da90a70ec495c4847a3de1fa4059484388521c02420c2cd0f9a2104421808b10a621543d2962f0a720b343e688411086211c1d2885301165874956816d252d2156420940f108d214e4208847074a0674420942b281d211e16687cd1082210c29c930907ae0e7c0b68169033a19843ca8847003601b40388ee1132204ca423c2cd0f9a210442183d702da517c1cf808b2d1621f4ad8484383325e2ca0348418c3a188ca2f483f8fc224ba201c7df08061004abf87d0907700c401a95bd1fda118241ad77500f9208e38d912c90230ebc1dc8cea8fff149c273451d8a3a4c8a072c0e50a2a4a1a3fac19900ae065a3f9c05d00b2066a3f6c11129b11f261d190088f8f427424647c18e361cb63c687db0fa11c5e6118c328e271c243828ba28ddf362c3848ba68ddb1c04151853325951b866d18dfe8daf00d413a82c72891) (ReplayFast.packedGroup 6 0x290e00d83c71cd50d863c78360947b02ac1514a2b84623d0243ec01b0fb64e1c43e94c693db0b140f189ed2efd28369fe8a0c932f4d9c4cb93ec941b28ac6968d31192e283469c8d350ada34dc51e8c3d0f1e1dcc34587db0e361c1c5b286070f9e0eb43158a4305fa135c5ea4a17a2d2285c39d4a4391de4e2c43b84cf06f609649b34a3d8ee61a2c17f93de94631c6c85c4a2b8e0a28aa338c01b0e361f6c39d9169276619c437d911d0eb23d12515c70916de28761749168942f006c3c78607223a1f3a506ca730b8e2aba4f6c75b2d924a1c9b844578e5e548a1c2c01b0d1e137c3808273070a5c8c92f43858036137c347870104e615d404e89ed070a115c22197d8940f0e7458343839d9618642bc861309c61dac99b8271070e1be41c191b107b10e0e1c18a330cbd27b600d901b09be186c92d91e70aba4b2c2a782710dfd027600d857502de406c26f838b10861bfc3f8855d013a50b2471c26d11c6072a4eec5392689275e6a2962d1ac9273600d925f2e5e00da4e4c6170c921d7c3ac860d0de626aa4e0c39f212526d63b28429803610a24d5c6492461268676186fa932f1a6cba3497d813e383a4b7d171221125561cf83ab16850da622089cc8193006c095969880df006c05583f905ba0bbc314819b2392153426d968e80d742a40a0401b80362b0c00d82f300de01ac064836880df01ac037801b29d228743b5896f1de63cc4992406fa3be2552035c01b00de01ac1b6825492ab5b7c4aa861f00361fac8fa496f8be228c24aac9550bde53a24b2c7e922550cb63f583a524d501c6038832c92bb185c519493f8c32433249ec7a70e8124d68ec875b284905261cf942881a7021c0418ff280e31d8c2cd406d85f61df41d994d31242248c878886110da4b0c19c402784020d0200dc01b004e01b400d814900e20324a748a610bd21774a469419149501c64aa801b12fa17bc587406d8292458453080c9127d006e013814900364ff43f091f70f0e01b453480c906de2a22036c0d300364ff43f091f70f120f643c38027029224d4038806f00da24fc06489b514960ecc09c900720421afc813401b927a006c4b2806b0292299403782e904a2080406489c91de62a2249ec93d00e201ac264844d0036009c06489c9127f48841b7895c927b006c0138149126a53a49fe836f27fe29a4a4a89b50fc254b44948a4b03ce4b2200dc01b019248da00dc01b029248dc2ee85e9149624f47fd948c927b052452d948d08a6290c91b869707561c24b274029875e5c048c5401b8e0a542448588dd0d161b9434f896f084e1a9438381e7003601c4035893f0995006e0a480290036117c49e898585d20fe24b7c14912de290c383893d281a156c91b496f80e201ac264493f92de155c49f497d80e201bca1c496f85d2506a1fcc3ab22c50da68b4895d00e201b44f6900d0b810326038806b2c81009e036806b004e006c51e80c90b162a42064ca3d00da01ac013801b152203244b78a3d126a01b403583f92806460c08f836912fa24d4037806b142d0da6036806b07f2047c8c1836927de3fd21b4c36912fb17744c2436980de009c1b491dd063e26ac17c8a4486d301bc0368861111217741f189c1075a0d52064c96f06d22aa43b580c900da01ac1f383f9038e06240c3883c92df28f45158369126a0324036806b12de26845548b1907ce0fe48c181c7023e061c0b98ed5140e25f44eb8963132e45ac563497d80de01b4755897d1155265e49a80d306620ecc1ec899692df28f4036806b15760f9c069896f06620f64036806b07f205cc0c381b3126a01c403785dd13ba3b843ae8963141a054478083331dd52776036806b159a444c1d98151202d25be036806b07f205cc0c3811f036624d451e8071150625bc4ee8ed51356258c3b1875d0b8a3fd62ee89c0950703240368a2b038e01bc75593f32cde22ac4389565089a17745414abb80da01ac013801b152304cc1fc4a3d80da01ac1f3876d06d203240e383a90c462a4451e8abb158d28f61b48a3d152217445544a918192071c31183a90eda2a4455dd2a926492a4651e85e90bba2a42506c06d2422405c1d98a0c947b01b4035812f07f128de09783a90b321d8c1954a2b86d228aca748a1d00da052403885dd14961e547704a318bba292a515c06d00d60f9c1b494e9029226d449a80c900da01ac0d981c707f2047c50e812f292a481c43085dd1112292c1f19041076629a250ec5e92919285e95794ae932f01b44cb85a9202d0da69cd8368932f01c4037806d142d0da649a80d3019201bc036806b23860f643d193b912aa0da44cb81c7037222a455d83331fe9285ebb79020926b539c49a8a3100de01c436e8a1d147924d68008a1d00de01ac12a82e9126a01c40379146926b24d4a738a3700e201ac3728a2b293a285a800ca1d00de539c0388a3d80d628f257dc61f0cf9285e3848a16947b095439b84ca946f28dc3f08a1d0f462bec3d04a1da002255450e8a3d262a1e0c3ec879d06de47645445317a8221d7c80d4a1da002255450e93158bde28da50ec9552a5a28741b45001a002539a988c61f20fd40062af806b20014c1e0df95a4a60709cc1ca52fd80be573a583c26d1f4a0e4c3ab8761061a1ec43e28ee692cb259458352f38df61c041639788a5e31c1465552e78e0e2d0a971c2cf1959))) (q (ReplayFast.packedGroup 6 0x3fec5e1811f120a0bec3fec31f0c561ff442f4ca583f633ac65285ef1ac1329665285dd1aa24d4c8198be3023e41625ebc7d524d607ec1ea8811177e499c9398bd70bd2337a5ebc35905fe17a45eb83731d06511c5b3826383de098cb0752738bd23502938c62b10a949ae2f48c98a4cf07ec928c5e91a8d310e1d58c3f815618a40cc4bbf83f62efc2f78c42977f312c60e8c3f0c4e30b43f38b43177e49442bb9033023e1654932c9050c563e1a8dec13905fe0ee48de9202a4bf04e454d51bd90d647cc43a862b237a5dea91bc1390c6e47ca84ec1d3213a18ac8dec15d1d9544ee30f913a96870edc09786271685325e64b80ab246d02ce3f581c30165424620d85c0990f18841cb4c3f8bd230fa4e1c70b237920464e18c2d1386204464349c3a1220ebc4e18c4a83f74ff40fd49a18e361f047a293410eba1d644d0839085c744acbf641fb83f61f6c58082e2a4b71f6c90450eba1d64a725a1d11f0b2d27b63ed8b4283f727b417187db241207ec3838b730bde2db2530c70716d127b6171876b288e496cb828a610cdd265e7a287cf13da265a92dc2e30ed6511c5b787092e0a298469a52519892177462052439c6a165a8f6d1ed0f9d07ee6b285ef1ab501c61d3859b00e215f42bd820d03f600da32bc65701b148de31391190b2e15f4918d24b0335290e1d28a42992f189c88c85970b3a15f42bd924b192d0ff665183fd253548be5f085dd17b148466b285dd1a9546c609794449ea3547490381e7023e2c6278fc3af03724f9469e4c97a5fa117a58ccb032a4e0fe21fec3fd17c128f61d58a3c961f094c12780fb00f92aee6ae85d51a9913ee097912c87fb07bc5b942f78c4e1dac91742e385ee13ec17183c385e60f0c78f87df1ea20ff479d91b087fb0f0c78f87df1ea20ff43e58f2f0fa10ff61e18f1f0fbe3d447978b0f07fa1d64b9d42e387863c7c1cc87df038610141718aba961f0f0c3ef8c972b092aee6198eab14b513ee9fe84fa94b7188c55d44fb85ee2c3c6a08a5b290e60143ed870716ce0e7427d4a5b94b62c62587d3fd161d006e00d9266a3c3006c8f051c9803647228fac01b24ed47be00d925ea3db006c92151e78036499283ec01b20f93afe00d8ebea23f006c88f4fff80363ffa381c01b0e053b3e00d8ecea013006c8044ea380363a8a062c01b0189477e00d98008807006c201492f803624ba8edc01b2639210e00d8842890f006c243483b803620ea3f6c01b0fd9445e00d9116a387006ca2a48478036211a2a7c01b0a9d46c600d92c0a31f006c9394fad80363eb28c1c01b2c25431600d90c4a2e3006cbf0516b80365a1a7bdc01b1ef5251e00d8946a2c7006cbc65147803653f236fc01b0dbd447600d97a4a227006cad151098036579a797c01b1e5d433600d957e8c2b006c30a4f1380363c4a85ec01b2c8d3c8600d8f20a153006cb6950a580365baa851c01b2cd5424e00d90a4a0c3006cb4a50418036598a806c01b26ad401e00d960ca003006cac84ff58036566277fc01b1dfd3fce00d90609e83006c9894f3180364d8a33bc01b0ced3cb600d934c9df3006ca4048658036219233dc01b0cf53bce00d8f2c86bb006c1ae47f180361fc2770c01b22393b0e00d93349d57006c9934e6b803647ba0ffc01b03fd036600d80d8806f006c01b4e358036463a698d7ed1ac92c3e17b8b0f1a62006c3c6962b1e761f6c1cf93cd0c521d5c3a990a301b21574050923b0a1610542308f4527da0e2c97e4d3185ee34c43c687db2b722d0c3374d318f1a1f6c69a95b90e122dbc5a1c71b04da2d0a66ec71b0fb63b9c13687610eb24d9c8ed8ec30f9d325eb0187d0961f521c9fe8b0e9687265c3e74b198fb619bc38d89ab04da3b9c4cb87590f9d2c3e17b8623161e0e7cb2d8b43163217a4bf64b4380360e7c35a87510ea658ac9c38f4527da03641c591ec963317a46b24b0f8c461f6c4e44b078d3653ea566c4291dcd2aee00d87dd2c9120f69158c4085ef4ff417b46d18e36137c368941103c61d641e4c2c51e890bde1e48abb00360e9430e87db0e364ecc3d887510ea619547a294c50df652a430482f7037e5e8c983978b2f561d02324c3a50c3a192441e4ac78e122dba324c01b1df219243a88e3495770f243ed8f7f1356521a4e4c76d245d26ae38d8649135627249a0875b0f1e4fb48ae92509513006c0558b03281a59ec938819a94e70f8412c82d1212d290e3c78a4294cb1c1466e4a578e0a325a1e4d3fd079123be34582fd075e1dfca9b88ef10be221c43b951d07c20f8c51d837a941b48ac62243c994e60f245448d408793006c5328a0d0792521c79d8a570bc2299c55d4a5780360f24a438f3b14ae2aee960855d05ee1c6ca2843c98036188455183c913212abe3838b1e86131d743b083091e8a46e49f64aa98e0e2dca548d2e7193d29965328d4114e62a263838b669507133cbd34a6594e6299494b87072922356a539ca69141913ee53987b100363cec3ed871b0f820ba43a0855d09f619dc9b34a7380364ecc38d87db0ea21d4c1748f4527da5cec3a082c5260929a600d83ab0fb6467417493bd212e1d4c38d973b04ce4c143a04a65941a298600d8aa30ab61f6c38d874114c2193c98e46e38d2a1b8a530c71b0fb64d043e7878f2501296e310855b217a2642525c7db233129161d286291509) (q (ReplayFast.packedGroup 6 0x207606580cd037e0f6c423452381de148a392c52510391b7639286dca69b447c99f874323be1022240c4810cb13c86940873e89d71e4427542139e421aac3b08212874f0e9c5a0820105d221349a382a49b2f10ac6cb534ba82a1a429a4d6cb21254d1e9ed8250a13b0eaca874d8f8e1642725d5cd8f17554d0ea388d9aa67b217c43491e4a67313e439f530b8fce4c2a8e1c1a525151b6e8e186da942f5c74b65955b212501ce50b8072a6570c149c953238756245a977d2810e854b9e1d59502a587028c285521180b201740ce47298fb63cec1e8953501b10f461e887292e6947ae45586af0af615f46cd4fcd8c461fac8f54f8784124dfa196c36705ca0cb26cdd55b041600da587c1111bd101ce0398b0f26420bd4baa80250a9d01ce0398025161e556c30a801f1b36113471a81270b31369e9c686192bb9366e3cc847300e62c3c0128d638c2a160e3b4868f0b0535762f085cf1afd34d65e283b1179d32ce1b38ca185e648fc96192e696bf32cc2ea8cb6961f01cc3cc869095f71e54b93499b933634ea221c0371ef6110c3544ac7ae6226e48ef8abc89f715742a680d880e7285c6ae87e7004a358c57d84fb00e61e642f8921089f7358c6ae87e7004a2bec8f68ffb1e6e1e5427d861f0ed62284887845f1dfe1064ab2944723da117c20c910f2eae2c3c8c4870082b72b1c69a40739aba358c3f38e83004a01cc0ad8afb8abe209e57d892f2621056e37286eb0bba3532039cd5d1ac613ec37586e50ed61f9c9778e83004a1e542bb8f3720663fec8f6811f024e2d7c65095470abe2bec988843d0c56192c0d981c119d6424c75f91db04521cfc128870b0fe201cc1af81352646504c491882702b53286819811f1ff615dc3ca8d6b1f9a2f7c20984190b7e55943158f8719412d7e673954716bd358e6b1932b2672369a5dbcbb70e12366a6d3cd5d2a8e17a45c64d758bba17a46d34b8d971a1c246ba5339a3da3572999d07f125e19f2995cd5d1ac6551c8f6868c9ac74cac6b186e924e5358e741932b1ac617946df532b8dd63a0c3728d5d23da1c1469b4a178fb6009438d8a16a65317846d44d5d804a357499486e9265617bc6ad96250c4e15dc999533585d250fa999cfd3271a47d4093843d20f9363e3848d8ea65735745b153299aba3a0c2f78df49abb35743728e830bde13542ee8dd721d25f92993c7051b014c96174826d212d2d7e3838b5ea6471c1c5dd4d5d9d061b9437585ef1ab94c7613683ad24fd4c564328742a6270e641df9618a60b1c1c5c752efa1724bbc17987e90e8600941b382f30fd2477c1d28408a5df0d9c973c3a52569471e8e38de6a5971fd4056978a83c7078c37f52c9aff2302a961c3c525014b061e89280a55f1dac2bc8764a52f113c26680510b314a062a8856301b149deb118db6a4d70f4406c526587960362671cee10e7504c60988ce2a45f1d7c2d886d8a3eb5ec42cb51ed8fce00948b5c55b224f3cac49787fca23f1e9c39e509d85a21cf282cc5650e853f3679b845f1ff53c463838ae89dab188c779907e9d4717742f78dda9d0708c43c989f49a6310f401b4ceb8c4e1d8c820844f1f99193609e91f4871b19341c64ce3825200da178c1c506ce0bc41ff41178f260afc1608116962b4adc58a92d6871b1f748f64149879a0522119c2330719329634a916a97af189c0128bd6990f049c01b4bd795123a8c7e94aa99e225aba544c2312b812a0e1ce972c93f3156c1fc968f281a01844fc49c9823e1662477c70b2db5219e3148a888e730abc94543fd8e16079c2de42f7804e098c6248ca307fa357c0fd8d6d1aca0bdc5f08aa905da07ec6b683b91a62425c1fc825903ce4bba17bc7e90e720bdc6a2473985fe0ee439c8d570c3a272239cc77d210a18bc2b68921273e231434594b5150635a21fec02704c607ec6b28d6d1946449c5f081c30c460e943f48c4907721ce41fe815d2f161fd4b6386868e73070cb33944707b60b14b8540718ada219c8ee402784c62f5c6af81fb1ada33a46518c491aca009c5f080711a8a1ce46ab81b921391ce61dc90850c5e24840e993f92bd621d40dd927b231501c61dc87050e0e34e45b98629075602ac6438d5709be5e9c6b488ef0ad249c480d402784c62f5c6af81fb1ada33a46518d651892299c39c8d450c4e04bc38287071a722dcc038845508824184013473987520ee453387050e0e34e45b98629139202ac6438d5709be5b94b4787330e724804a2483f9041a00da643d3a90c5e0574a6b81d297af2f5c13181fb1ada328c1ea8c491aca0ee43838b7306e63a0ca234bd784c635943f387050e0e34e46438b7297871c6485c4bbf8e0e2dd2482c7e72f051ff63f3855b0c421a1a131c263201e1f54131908d0fd2188c0e18c330d0e159417980b30fe242e21dbc2f30165098e0fd8811177e2f5c6528bc304c60edc2f78ce2876f189c4b78fd3023e04bc2f78bdb274e053c76a4263977e2f0c17f81fb10222f5c65286270eee1f9c13185dd19c215dc9a990331ff62f2408f87fd1209098e3f382ff0c4e33ac1db920904c615dc8198ffb120a18ac8f9814f03a5098e91782ff0bba098c5b443b7825e0edc88f942499d7189c2ee8d4b0aee4d4c8198ffb17ba047c9324bc383f620445df8bd7194a2f0c2f78c9c9787189c3bb87e70bba326c2bb93532066) (ReplayFast.packedGroup 6 0x2b4758830723620cbc34d82010df64f0c1d3847d21de1e5a23ec0ad1d620cbca22925d0d36080437d83611e2e42421d3c41b090a52dc239436182da18742c284e50c25082606b83d8840308040568eb10e321c7c2a7807b05ea2b02100d0ef015a46c43ea40ad807e02b419794ff0c521c5a056c209074e58140118033006a00fca24869b0df64f8c27280ad154a0804174826708fa08dc12740ad815a5b7488f8360874f082401f869b127a1bec55283a70836263249ec023006600d4a248aeb27c6139427082752dba032c0568567127a0d823f7c41f0df51e4635d86b921c50d86925958c841300fc104830b06c218a4a7f832f08264664399850686c30d84197871792c20fea1b0c209061600d420f930f06c20804174824e8617023c20d832e84130824314830b23321ccc2858a410112029c1978035006610641b08201276a1cdc1fc46d7865e127634d842d8dae4fea185c08f065e1374104c20906161e7c3ae8759154a4e4c0fb83608653334468f83af18f50c2e185820105d22d0438c884d049d0c2e1048b43061607dc23996c506c10c2e3b683290ec61d743b092f28413082437b8b408413023c197876d06164f0c10490ef0e321e5a195c717133d08263b686f3011e0cbc18593c306564e4c1048415007e10b43c8849d007e1cdc047832f004645041048415146e1bdc1ea871f158223b452889a50fde4d8c565449d898a1274013442d882a10b2185c08f065e105451b875d061657b42394c238efa1ee473689228e2f1c5c1dc8c231919160637486eb1b7d1276ab1858122de12748b64b8d9e06056a5bbcea902b519be5c687050e0e2dda0adc66f02b51606254849722ed10b63c38580884b1394212442b885a10ac6e04d998e325d52575c69b06c10af612b82bd04a52a063ac8360885f082452a43fb95020fea215c42b085e3662216c42d085e35e2565c55714a92ab63af8d431c691fbe886912504f63eda3efc3d515d50e86b7e86952f4e1c6487b436da27244c424f913486c35a7437d403f807e1f7c1b087ef07420db43b687e905e64d343d843dba5ba37c206fc0df155a2be42e58aca84c30bcc990403f87420db4130803f065651143b087e9256a26241ed53ff9a86479a9fdc4dd0e014fd6b958428a7e74ab478b86faa7e31c146fb4f5580f609526f2c7091b39368e8c786fa8dc3368c3708f550c5a37929f7c7071bdd4faead0879a84c30984b1f53e98d361d7c57d84289fcf1fa49a64f49ad8649742e14f1d89de3d2278ccf1d097612bc25a8f189e0745d47f38f029e671fc4a2849738d2a25ca78ecf1d096212a47994f1d9e3a12dc8b753e7acba179c5c853e5806611828a4c7e9223e418620491df08011b8e38c86e295b75dac1aa4ac7958e2b6a6ecd3e51dd525be6ec896e826341840984dd9a2ca37627d5c6250a193bde0a89004937b26f498080dd1f553bbe77786bb0d7e4522777d0d70d724382588cb111dde1ae477b53e5a1ae128486d53e38dfa1bfc0478428a27f017c2304ac7a76e2b1a588c6bb16213c2684c8f8b04fe4322781d175286112b678484ad097212ac78144ad9e1612b489f51439bbe37bc31b8e049bb317b42ed8dd89e0b450c782413182620caa89ec0d707b53c268a98f09096644f28f5c61d122d475e22691ea9ef73dec82091d691bf237c3cd5249915622549249252a7c317bc2f48cfea7bf0b2c3e84693a05a114c3498211003517de04680890bee0a829ecc6bd10ca5f2406c53d58ffa06148da4d6f9ae617546b753d38bd617646eb53cb8ade54da9e4d1db0e814efe09681271ef54ed6a0690a92d1d4ec620680e49a6b34d460843978fb60e5a57fc7db1d65084e57f8212a75f1f6c3a053ab83f6351a15ec2bd046d4c1e3838d0a883b123420e8594a213035c8844117857a045a917c791245d098e3cc8262871b1e341c6406f875601ba907c7e7241d4a961d19306a4ab0ea495250d181de495241dc02d107500e628b803883bf07540ef4b0f81da43420dec0ed037916462c88b0ea36b156c8da49c18c3a2702471c39d11c53dfe3ed8f7ea6ef04049bb4d6783f6359a7b7c0831edd059e2bd816684bf1dec12f46ed8dda1bf2210c03308413a7e3c38e9e816f015405b5187855e461a8b8c08922e14426068910881cb1284072483b804220ea026c1a5009900e60d2803883bf00840ef421d87520872868c51521a106f60d281bca7534654b495163a076458a889d59522254e9e2239540a74b1dac30f93a18fce3aca8cad697232a17ac5c5539b8152190a9cbc05f08c54e467798196a24f156c551912695d72bac89c538b8f322d8c9c4c70714a11c5606787149a7b0ee469e4f2d879e3cb29c2c5ef2c49214631388509dfb1ea414e429985323bf29c1c2ff07014da62f79368a7031134a494ee19dc21f3a9bec44d0d5d2e061558b80a28f451c849537b83ea38d4b1381271ffe451e21e91468dbf120c36f51c7a9e6471a9bcc27101b14dd695b951d184d4dc60b48ffe963b0eac052864295bf2b7c58e536f9e5e1cb293bd51724ed4da62f48c5a904f157c3f38826a6c713543728b62a6af17a46e3535385e6095c12a944105964a7a67dc6270f22120c2bb88f91fa532c667d83af19610cbe197820703ee4d4a185c76306165942197c3a927260cbc0959060a6a70ea406490610655)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b61d480c9000e0c2405684d71f0e1fb2184c3a901921db43ed8883143a0c241b79392908748ac056442f860e2a942179066885710ac4eb47eda4562952398cb3f1c091c56164936e8c070f4c7a244e18a661f3a212c425006d0dbe19289c3072d03261b783630191132611b88a527bd118e3ff873a872f1d649f6436f86de001cba58a5486af37042f18df6864f1c6c9d7430b8dfa1bfc34d84e6840f00dc3f6810b0b85001e00384d70193009c1cb871b05d2447a003d74b0192001c38c89a91e0e3a0c056412989f6141a003c00701925d241858129019251141cd8eb109c2081c0fb8603000e0c143b6832727fe0d5c9f484290472155c086873f0dea0e52094c30b09c2180c00380c902520c8e1ab823926160c8a094c30b09c2081c0fb8603000e032401f8327155a10b40948730885b216421643278616138400380c90f321db48bf83270d6a11ca185c00701925d24185441f95b60e42185c7990192001c30184e106160d5c4c880c9000e180c270830b06ae118ca22879912c607dc123841f272e412c8c1869b0df61c7439b8dd0883f091c26484cd21825d8c20f835b8e6e1bea1abc20703ee0c1401f876d0f2a4ffc1ad83570d3604f438a900688c71e6427081f7040e118c4cb8991048e132442190c08617001c064974909c208e4003822d040e07dc18280c90f321db41858eb1073651144cb93ff085204341ca86f50e7e4a049f449979322258e990847286171db42708207000e0c140fb830b27fe1a6c06483fb065d0c2e27081f7040e118c11e80c90f32264486084c906162baa486c54f0df921ce9328390884b47bc2124843aec62baa231d04b08c6460c575472d98422eda216c429085a00da36bc03709ca210a161d3e3011a10a416180368c07001c182876d18c61e3c9d984e103ee081c92a86d689c3032499580078f32009c38d84e10736001c94797550d2e2642270c0270e361f6c4cb873b040e07dc9d980c90eda180c4d08e3509c244ac4b183270f1a1cb4a1d977f23424d9a270c3cf064a21cc3ac8aeb082a13849f688ab121926860648997004e1c6c3ed873b0f3226844e3855b0fa9268630181f7004e1db41e7832510e61d6457584e127da0d644864603804e1f6c38d876d13420c9c3d889c327da4d9c3ac86030f9d270e31a93509343009c1849172932f009c064906706124e4a439c7db0e3621cc19287410eb25b749f649638fb61c6c2ad854d121a4fb43ac86590f9d24368dc8659268121ce19287ff1501216638a8d4302825c62398d73924591b5e214803727861bec380873104e911ee9c78c8c86470ea401f862929fe1b5a098cb5f0b9e178465f40c98192258c1b180270fb61c6c01f876d1356187c5199755299a0e6c19183250eb61d642cd93ed0df6443cb6e96d081930d8c01387990eda03241ac813108e60f3e3ed871b0f1a3dfc4cb43418e0a2d12192c7db0e36265a098c3631496009a064c027000e1c6c9478d750e0e5962003c30707363ac4013876d0e361f6c4d083cf000e419c0fb82070e764a040648131160e25ba064c0270736268475883cf0e361f6c39d92810fa9001e01383250192001a192c24522d103260138eb10e360494095842927c61bec13980c909c204de8ed9168804f5d2c1ac80ad06de00fc1928027152a17bc194402786822d0412c8277015a0dbc01f8325004e11ec6ff8ccf18f22bcc68e8af70efa462c17f92bf10ee21ec43a886d124e2224b9983392432534c1f182b7026e1494945447b804e0d045a08259007e0c9423d885919a231ec3bb887290b300fc192834116820964013847b0ee221644398b4326d121ce8c582ff10ee21d44368889208e0ce242cc3250bd22d0c65b447b9a32347c6478c350ee2177417f97af1a1221dc43d890d10da249ca848339066e48e43dc847b026a085c31589c2804f02b41b783250bde0d045a08259007e29bc439802710b2178c5a18c6090b31df442c918a804f42c42f685d70bc6009c66190e9197521ce66d8c85037221cc8c54a6f9a4630ec6958c950efa5ebc43d8927210a1eec3dc8d170c561c2c98b870519f1216643d8875124e222442c87ba92f71c146444329865225ec5374341868202b41b78b9f14a93aa638c86952a092b06382870716f90d06056836f007e0c945cf83411582380463e8e051a4637dc669877f0372074cb19862b0c5e1c2c98b8dee9cdb57d46894b9f815a258e1b7896315832d0c9c4496396862d8a1a0c36f2dfa1c6434a83a1231254142ab90fd2e424d441a0847288f717bc68d432596861db41cd968b007e2e7c056830715820dbc192869b0faa11cc23d93f30b810c9619289628e271c4c6c44d978e0a1c1c5a945b78e9e3ae4b6185b72301323621492ae985f155c223973e959718ac3859316864b0c1c1cd8eb1015a00fc192812b024a03242148aca973f0c1c1cd961092c7001c183839b1d6200fc803816912c52b2e4698273044e553a560c13f12c528de3839740934b26940ac814f1d81269676d81511fed05360a690268cc314e4330499fa0460aca4c6d3612f321cea4b0c54f279124f638393a8906b1c1c5cf40ad875202b23cbd24f048e41622c0c42b0b021ba46cb4717a71a25ba23ec055234620d21d3c3a707720ecc64443a7983e0ec461740ad8eda5a2c0564201a102053c80f40ad8eda) (ReplayFast.packedGroup 6 0x136c0f1510d89b6499257dc30d15f51b8ebd390230dc543de13589cc95774f4c55d4aad814a2ab21cdc54f07353ebe3ab968a9e171f6c27d939c96830efca34471780620c3c11496ae84a7094c0558277213e1e6434f800705d22c747078a6907aa1c5c2ab855d04c61bac1b9807d1e1644847d79139055a49b238bc25305d2425cb4782bd8dee1cfa129c007057a155c2ad909f0c521e6434f8b4106e61c5c27c845523465e9c12940c98eb61d7c06447df873e55ac87e8a248877137421d8a40857b0af48f687de95471ff44b0c1c112c11f7e3cc909f057a001c1b98aa31d1a5c143ef4aa395461f9c9ce82e114b521c655197550e3e1c7476a43638eb621c215ed09f146e43f4ab5869f057a0d8c87485f104c65c8487b42bd938e0af48b250fd8882137452050f7873e00bc8008a4b2a9d25863d4818b1fe2023c26d89609c3b1f6c9a742bd8fb64e7479d93b323b5094e00390c104a60af44268e1ca0ef18a4053949e9dcb3b94003940d2d1e136c87b80ab075618a458190770331216634e8858a1ef3bcc43290e384ce425a3efc69f0fbd430610a81d7261942c60b4839493bb137401b43a987522772833c5e117412776833875f13b90ea6314839f0752544c83343a982da0ea284fc00709a9273630e9471139930a626e843b0d3657523ebc5e92b6515662ac923a89ab1f5c01284d518522e7c6e844d58fae1b9461487e924125cc438c84d4985330a434687d6985328043f483a52256585c614509586d2424a7a6c4db0a5a29023ebc3a50fae25947a65091825a40a2270c48709c141de0868de89e9b1f5c7a6907705ca425c4dc911d2e6141de3eb8f4d015618a41d2971329453d363eb8f4d2c2e2d02834d4490dfa09cc01b506789be593282cc5e90bde2fc23f6c6fb04e21fb24eec62909be5044a39816d13b9401e87f924a9e9b1f5c500c1c30d06156c50082f32a5202cc3f880a110813c8e2f785e9196d34168ee8d05156d28968038f1291df04fc836831514491f5e518900f0fad207613682ea8faf1a7c1d287d70bee0bb43f48dd1103a1d0cb98870b0e3e23bc1d691930e0a17a46bd481d903a0bb43f4826d05d65a4240ec81d0fd20bb4b484dd185da1fa41d28623038602cca2387532e762d1c7a6809f2e252d1e6e880d8954b1c1c5a347d78fd20bcc3eb90b90e861c2c38f88ef075a464c61048ef9e464a023ebc79905e630843ea80b311de0e94b45875301661bf490787d71549032606493ec9fef1fa41d18ff6a097109c352503d87ca461c336501fa2be1b0c87340a9873a09b436680a90146325c044900122263cb4797901989b61bfa61dc39d04da50fc3668c970152444c1048c3a93671b3475c80a92001136626f861b136615fc26c901b203e142c05189470a9e406280fc733203213ea565d4d3159651fa805c26d2a9d401e1399112938f1c6c4e34ff78c36137c902875328221c7c2a784fb2585027626f81cb11c61d7c04e4fb9a822406c38596889f6f1c64b984f87899e427a469c31311a53dee4848915232222343dc8d8f07c13c0e1868eb88c9f1f743c78f2f0f9e181c327926a9db747eca84487d8fce1e3c38d93b310f93b060fd8d3a9d733b1ca99943e95131a54544487d87a221f43e74eb190d62184350951c9bff1d7c30742198432402a6e8c2c512190d8e383836299f7001c67d4da78bd2597a6a4c2f32f2d33ee383870516410e1681d838491a71a7446948678756219a540c6991501084e1078212992f1a6c9fd43698af60da21a4c34920d132362bb8da69913188c9c84c518756325a5ebc0071f710e0e1c583828e4b0ae439240ed81da41da59fcbd719f5273659f89cc8e07033438140b7887a02da61dc0f522e12ede0e5921d09cd2e7e3b5913a96f71fa40af4b5fa7a211c25a1d55924912d063cc893c967f022c04786108e271c4c3838b7a92db0eac8f5493992da24cc1d8893896730e7caba4afb8452234a579c68f0e02432ca0b4aeb8f1e3d12275c75f277e166220fc795083d08c611884ea957b0d9c55e4adb8aee111457d845988b211147bd4aad8c4e007c0969230954b070c31183a525952a061878d4888070f1c3c7840288a3114421f8f1294df1874b7c4a4b84e6424a4f6c71b282d07163f594510d0e07142a749d7875a41e24e1c52d0a724252376c39d04da1bb24d4c5f124a1209698f882493432ce43848c50932f185c30749638abe40f2464c09f299d21ce925860290b309ac376484386c6565a240c7db0e4212023f6c4db01b10e5e136839713d9180e3f995be89af18740b5821c8533016414c44818f16491ca8284810db110c66c985e31af110b63bb82ff27590c8e1918d928753137c30d85750c221d7c3e1941087374a04a4c43638bde17745cb432f8e364d9c37d875901910c8e2e58d8283ef137c464412b9b7610c46c9403fa5f239da013c4fb0e7d001e01f839b004e0d8c91683071d62001c3b693cd065e512426e871d0e663fc40bd80a110e5009e01f80070eda559c013403f8c06009c1b184d7007e0c8c003403f800e0ea401f8603004e135c1b1912d26fe04ac09281f70859180e525800686470c8c995447dae0635b2217c7db0e364ecc27d93c887930bd490740c98792180a056c47d04a1001e06480071086577c003c007019210bc056436facca3742184c0c700f9)) (q (ReplayFast.packedGroup 6 0x293c22e8d4f0dca1c1c5b4826d266a0ba40f38e0f251a1c144a182f91a5e310476380a30a9e4064932445d8d3e07ec6a8845d19c248ac3f08c410766132c5b481ef0b7a363c87a44cba66a12b61fe883e88bb293c22e8d4f06e21d9c1cc82f31fce4cda22ec31909aa1c1cbfe8b688707001c5ec43518e32293c34a97a72dfa408c1a8951921f63c1c8d084f921f20754061838307410d461a886951a963a0c17b8ee714c10d4634a899f296d0c2600e8308843b5e148d0867c83ff1e6c96381fe841f35b467483b1194507fe3b98d6a83ab07e421181d509ce4dac76f853315e61cfc146805283ab108c0fc808f0ed212b439f86f30d521aac38c806103fe075411e8f93214a5d8c4e084cb08b907fe0fc84ad0e861e9c3f085410e7e1bcc354887306a207e422884ad247e1cfc21186f70e861f8437986a90d561504030911309ae023c42181ff06e61fcc36d8735223644048699135039e09f454641ff8d561d0c3d3820f043a07fa26bc84303f212b439f86f30d561aa403084230a661d0c3d3845106a2023c3b490a509ae22724e0c1f9095a1d0c2a0873f0de61f8435487a710e5227632f860e90e711349a5484383f212b439f842306a21bcc228944d011e51c46cd86aa895b3b7c256845106a25134211808f2685180e5a68709195d13363188d10895b1a3c3558423011e13343d784ad0c051fce9b48c610bc631e239ac3b91e462d3a36dc7d7230919c644e8b3c899b133439a91ea8c830504852906c899b108c26646038c1e135e2c38d9a899b1a3c9b586fd00c23fd49af44ad8a62023c8ed445183f2023c3f387430e7614cc8ed4323864635e21b1d35f0e7907e69b58edf06c607e40308527139a203a1b1c36306a2035434843639dbe1a3c04785632502153c48690c700a50d463ed93410e361cec8b1873c845f356c0dc8ce4833b06740cc810d2ed1077634a8d430e325e9cb7e835106c63bfc0ee96e313ea36642f7822e87b71c1c42143638c4e04b48fa91190eb619021a8c6270b3a008401881dd0db60d8cb7142c588c6014c2ab90770c0247e214cc3db238e378202ec5512331014e14c805d04e247e4029806108c6023494084cc80bb48d43d3829923f2017400f87a910e61f84aaa87e714aa19bc2f08b8c85331da414c87e72e0a48d214cc463011a0a641628271250105460a781511dc50b1614c97b508c602340eb936b1fe6018427592352d6e1e9c3d487e92342273426b93772e250a66231936b03ae023414c845126be491c39f429988c602340eb936b1fe60b148ad91b9192212b438e83510f4e1d0c12382991df2064c085824507cd0d469b58ff30d1e1da43d893370c064dccb3f87c50a9e068c1a88f54895b1cec39f87a70fd20a64481819888c712b431187e7246a0e7c48b91f90046018402e8059242227048da81c10fce023451984630a9e3bc2256d28f03ae001c256827526be48d406580d70e3e5c8431a96f10f4e159c4e991f92eae51e400f90070fe512b6947839f04e24abc256869126961a3c338862721f112b613892af000e075c8fc9757224251e40118053095a1e9c5bb4b8d95822eaa5bbc08d16ee03348cc911117192dde4e084632f4e122c5c644ad83ae001c8fc805300465d5c13892af073e484496084ad0e324f5c5bb44ad83ae47e402980070e7e0914bab84ad02b54b06003975724ea14a45c652afa51e023427d90771c3a274c8fc44638dee118a947c7e1246a1d9c0af97052a5a247a91ac1d704ea4d7cbef51f983ae001c10a4ee18e361f6c9d9867122d2387408185271e824fb43ac8ee11e893cce7d287610395112622486909033032c1e940e181c2206240ac0ef24f2205413b84e92d9d0e261c4811885370a6c30143dba38e0f6a659c01f27c932869e184e6849b0934554d22513870d9c6504553a46a0c82126ccb304990bc63ad8aa8849b093493682f106ce1fac1e282f308121ebc8fc8f3285e3070c936424da4da0bc41b3824d00fa007c0a08355045a090406c933f0aa5093693682f30fd60d9c76e82f1267e270c1aa824d028200c400f8214938708b406c85539386154ca94526da45625ba92ac07323250ac60e782b1123113ae22684eb0d5145c63ca9170a3cf1d9c3ec919c9e6703642a98f331d6d328665092548b07556c3b4868f23ce160a92ad22d0d21110eaad97230885160eaad8edf0b065adc8c1936aa4a313ec28552498f1e3d144f683cd2371491e37a86f72d5548ee87e907ca45b0e94201520f8eea1dcc6eb52058d1e50425fbc62b28e22fda8f3c30d0d521aac03091e6a3f7359c3178d52a3db13ec28751b1a152142a8ccc54f0e75461e49392b88f271e4cb7e918913e945fe1d595cca2ef1d8c18791f5228d45be1d28409080206fc1e2916ea2e70c341748e0f1f4a09b404f890d1fff1a6c0b484291ffe0294366517186225c928b7c0d90a9e542c0f14d559aaa451a0fac30f03e91666313812d25fa16628b6c4db148135560968d5495531d7c3b18aa8884b24fc0968127085210928b2d4f1212544ee3c78f45258238722cec36921261154096859ca25b0c347634be396ea07bc5f1512583de2eb2769d0231da6143285fc30d079a3b1a0fac1f5217d1fb6486854f0fd911f623e8e0698631e3c61883249147228c3dd4d6f8bde567a6aecd5d1add448602e8214a23f) (q (ReplayFast.packedGroup 6 0xfac86780ff01f6134a1f5c4b51aa2436c73382ad055e0aa486990e121920fac7c584ed1d7642640eb912321aa018479f8eeb01f21b2c6a590708d9703340638413097e00dc24591d30d9659fa1f5d0c91aa2436c73380f101e63bac83890df1e8e054c45490991fae0a541f5482d896a354486d80db0a8613b47c580f51e4e433a006c00d0c7f3e2c2a3c0f101e6134e775815920e101de25a8d5121b6036c2a3400d9aa2436c86e8517096a036c040800d200a01940d788db103e22b446b854309d213b486c85c70be6169c31f400d9aa2436c86e8517096a036c06680cb018e003483880f9105a3bac867803b235a01da031ceeb0076354486d8517096a5fc2006c0811aa2436c86e851714a6167c6ce888f009a003403190d909da134a031c0631dd601ec8114d9d896a354486d80db115a150c27884ed21aa436481184bf1b1f05647754a53a1ba06940408d5121b6145c25a80db14a6236cafe88ad0be6150c27484ed1b1d294e0d984b51aa2018c775807b016a294a25acd5121b612d486f4d8f8b8e43626b4c6f72191354607e810304a935369cc8fd69a97509c7eb4819903219da693ce430f6133863b387d92799335eae289d296ef552c6c785bc92fb02ac87f8b7709be504490086ff0ebe1d843a9875904ce15d44be8fad054931e60cd825929c931060b68a06987f0eac963907b0762242c48a81b310ea223461f83e105a20574855909697e7001c5f94c17875e18d25dcc07312392dde0b585870ae90a761d582a5053a029487b4b13a08244524bec6292d1e3b0c306444388862ee44be82c51dbe2dda4bec44317722c4c4be8b771757274cb6644438886335c3568baa97b3517c78b86fe92fb110c66b8c790c3a05b44be8a07177125f64be844319ae0ea46f24bab9c02110c66b826d05d23542589c7db0886335c5898e012af636743568bd896271f6c2218cd71626110c66b871b0ea63b9c9aa4b13a79a5f9a4bec6230886335c1cf897d0fce245c9ac4a7385a2096495346358c6a047c8ee885f10c24a644448a7320f118d631480ab07562c0c0cd81b32175110e2218bab1c0e25f492d8ce11bf5110e5dc8b77177237945d58e0706ea2c4c22180310c6a09d44f64bab9756310495b8861182d310663c8d270762310483c8875182f222460b4c4183ce3104168825904f24a9c5dc4c4198f2349c1d883e1162a22240f3887520f209641408bb9147a36743828d4a982f31e469392d7182e59dc0f3828517720eac6208d9d0e0a3b7c7004c1798f2349c96b82d10632096413e8bb90756310414e90e51b3a31e469383b1182e217c4309299111241e496b827d0e0a2ee46a5c4651c0132061d880ab18822224430887523ba534455b4c41ad764b5c0d982d1187e0fe40ae8f8492fb31e4693897d075a352c6208e07076644b46404c418e3631026a5cc4112fa31e46938cd707621c6c7034c4192fa0eb43f38c791a4e352c66b83af076232043038e0692fb1f9c4be82e90e82156c6ce8623264631024becd691a9a0b343f38b130c464c8c1748e0112fa37142ad97e692fb25f43f84dc58fce2c4c38e91169ad3353c3f38cd70c46511c1ac9323182e38041748dc52f9a477442f929920f209646a8d0972fcd353e3b594469a9b0eac3118d4d2a8e4d2a6a6d5471ad2511c3b582e91d2627e422d85811d1d352e17487e70e82156c6ce8705229a380240ec9b92e6214b436bc81d2145099613282a082df05bc36b4d2f8c4e13ac9a54c9b8fd22b9a63ccc9b1bf631e43f4920919c3178c6e24c9b98f21fa49048b1306b23742648c7691f9931e65dc8de50c522ee4b7c8b7698831c147004bd98e122ee25d5c007182d2dde3838e0096d30b14b7e4b4f952a094c5724b418efe1de46424aa99b4232bc5f6967719f12a36304974694c314ac06c4841a8b62102527c5f30cb5293681d8aa894930d9ca764847908e06fe0df80d8883f0b1435543bf877e0e64186841f168127060968e348ff35bec3fc499fa416477244ec139240647cc436862b1116537434048738efa0cdcb41921890870bec1d995e488bb15dc3c395ef2c4e11147a488f887073b244294351870611741a88a3119c111761a88ce108ba352c34884d508ba352c1a88ce10d2220f63b483a50fd2220c76f8a4526d60b14579435186a2354438d845d1a96505c34783511aa21f6c41e948f08ba352c91a8ede907b11746a59417229a19ce1628ede86a311746a58a4f0f660d44385869109af40fc3f0951b0e7a149c8ed43518f6611746a5869106a216f441e435189ae326c1a8867303ce210c9fb82d1287e0a145b44843876631043d9845d1a961fce915869089af0d4433982fd0762135ca5f87b903ce24844938875111a576496b825905a209e49538b6889af11746a5870b0d1e505c12c952f2ced11761a88d4d149a292434f81fb1aa219cc22e8c9b09ae14f46a787e10fe607bca5f8d8f16291fce5b48a49149a0d446a6869f03f63544339845d1936135c29e8d4f245620fc620870b0b7a534c0f38921124e21d42a0c88d213914f61d886e520f6530c3839193123a1fe407581a52a21135e22e8c9b05fa0d4434f81fb1aa219cc6a68ce109ae353c17b86e50f3642bc383890b03ce2da41b3887507464ad429e96e689af1c1c5b484d586e22b1a22ec3510d3e07ec6a886731a9a) (ReplayFast.packedGroup 6 0x110469c406180be45c43ca803716260afc1f68165000e05cc2c88a5b03c244a200bc0092c860134838853b264248fc0e3400d801a12ac86f400d9f1613c402384270a76005c030800d00ee023c86c8509081e10cc003858b005600744c0813302463f5a03bceeb09e2038c026907100d64964074400d802e3bac7c588970019005e7c584f1008e038c86f8061048e4264351801721c24a4c45892eb11d210e42f486f0802f437c0308f8b048e426435184f1008e01dc41b92eb086a42dc00b90d903e61bdc784407789e2011c071880d0512025a035c5190a2e438486690dc80c3437c7c584f1084e038c867806b208601dc030854480ef14ec28a85130a2e435c86c90dd08362a34314850e80d7009427880e30012018416b8f4f0a8a436487085110a2e431486e90d3090e0b1c0b090c880c322bc9449122809b013403040638106433c12788150a8a0ab415488af21a6432441481d7052a3f048dc404da1be018c09f80732ed61e54089808b02b23bac0048e67277205547eb8051000e01f436f8133088605fc02685771dde45dc2df87f10d4d018e03181551fad018e0ac8eeb0012399c028810b000e01f4bb4804d00c641b40a0922b2bde10f486f802500e62cfc58984430fe23bba031ce6702b23bac004805100fa001c0859769009a435c0d990dd1d96018c8d1859121b6437c05a8669004a169405b806b215a4972035c1431b961c5c91580732ada46da031c10b02b23bac00397692bde4e62026c627097e1654af782f12bad011604082750dee09dc87080930572202201dc007026500364038f3e801318fc00690dd001241c46a890db0cd2145c25a80db010201dc2a188af115a22cc9448833037a025400080450076013484c8eeb048e433c1698098801300247eb80f90073055c7754009801a43740b990430356002401c81d90196033433d8f8b010203e4775803b01fe433c6a890db001a437428b84b51e7e26f440082ad055e0aa494490d321c243241c382750dee09dc47b90d88073032c066867b1f16020407c8eeb007603fc8678d5121b6003486e8517096a426479f89bd0506200415782a92512438486488f70dee4362006c03920e2003400487610eba399c0a7806b200900e600680090ec21d7473380f91dd601ac77b400d807203e4838800d21ae16e4030c14f2009003600690d501e23e2c0238d5121b613c42cf849511364a2403140398b3e003486a8d5121b63bac01c90d700824ec201cc5b91ded00366a890db001a145486b85b900720d5403090d30826002425a80c701f603e402a84bf07fe4004b61894d1021018677b8eea801b003401cc00900723bac77b8157069a49747eb403980121d743b184b51aa2436c06380fb01f2015486790710cd600e42e28413097e400482096c3249a1ac43d987cd0a46438201cc0090eba1d8c1a681150b725942006c0cd0196031c86985471f16003483880f91e623bac86782ad007206a4821815702e63f5a01cceeb0076020425a80db2601003686981591dd601540ac8eeb01f6433c15685471f1602042cf8009096a354486d80c702aa053c7eb90050b72497486b904100d2102c5af40098c7e0024775800d1aa2436c01c90d51dee055c7ef8fd7211e435a01cc077018e033400680cb00c241c479880091dd6354486d8e671dee055c7eb9399021616ec2dc85b3259e3afc01c90d680ef354427990da80c3363c004c0f11f16354486d800921aa13c407c90710cd612d406d9123102622dc2a440098012435c07d800d1aa203347338413097e5b0c24485b1077a1cfa004c0f11f1603e4838800d1aa2436c0638e6700c2435402a800909d213b486c8415250e5e1454685f32086067c03b8163020a04244da90050b76050203bc831116e284a004cd5121b6145407c907101e23e2c25a8b0f116222bc9419289284e3f5c031800908e2167c2d493992009018e0788f8b01b60252030c0f920e203c47c58d5121b6036c2788047161e495c4574039a19e42641f592df1d7500360068d5121b6199486e400da1ba003486b86cb1f1601dc83880f90072018c86c403981f23bac01d80391aa2436c28b84b51cc203fc86780f91dd602040348d5121b6145c25a80db019a031c73384e909e21bdc37990d52192105440782a9017e212494292ed10064b949e383eb0356401403090430226190205fc27b055201a412e91bf039242648c184d301c206ac0d790430226401203bc08100d2354486d84b501da00e46a890db0a2e12d40ac8eeb01f6433c15682a921a6432403b88b1115e4a0c45386f721b2104427694590a3a13442d690430be640141c581708073438405f90cf01f63bac07f907100d212d46a890db06a6243c45888ad0a42233c38780391152054c2cf8d4c8a4312d494184770a42167c80281531a990d4e83880811aa2436c25a80ec817f02040348d5121b6145c25a80db019a399c15790d101da22c445788ad20e2200c94488db017e473c07c83eb035e434c8218eeb00c6401401d90d90226025427484f120da5dac86a83532f76076c8c146cb81ea03c412a43eb9dd63e0484c400da1ba00341f590d90d963e2c07a882c8d97437400683eb21b21b2c77580fb105b433c15782a91ad24382365cd5121b6145c25a80771162134e4018f3e87d7354486d8517105a22c445788032512)))) (q (q (ReplayFast.packedGroup 6 0xeb49639255122a1c2c446914d0dfe0f846db82d10e0a383c6b980a3221901ae0359313196d01ae0268b8b00d63edc6dc406b9b761dcc039879b121601dc43a8861009a2e2c17e92b703ce5b9c12c837b075a2af2026c06b18b6024c67f8bc31b72025c6dd909f1b6e1a3c0264097812602565618cfe812702540498dbd0fb61c6c38387091b6e35cc347873b207e13e43544093800e2fc40358dbb18b61c1c6db868f1dbe01340f38db92a961c64bd38709012635ca04ac06b18b62a7c0038bf127fa36f43838db71dbe0ff426b406ba45601ac65b8c631b7a01ac65b87071b6e1c246b980951b7601cc13b8a9f0f66526c1c2858315c102563838db70d1e1c246b984f700d632dc13b870b282e09cc924869081270b4499c86a880d748ac6dd806b00ef001c5f8406b80e60dd413b82fd0e0e36dc3c98db90ee61e6c48588610569018e940931480c31874620404d800e2fc435581e712861ba469f870909ee35ca025c3b327ed00ee2218a950075011e29b852d098901163b98b40808700ac018864c80775e8489c4039a2224e54b4540198a02159c30f845a802f042c028803a801b0bec99e9206801300240269071001a436c00c8eeb1dee055c7eb939924ba1e5401c8017038e45ec91287d50aee44244b29274802f0134838800d21b6006477581571fae061c00b40399cce00240269071001a436c00c8eeb02ae3f5c2af81c722f606247ea4019809a41c400690db008619e433a91a321aa00240e180191fae49bc0a5900500720c2403e801f00460504836838d28f601148d285291de6045cb2140458b1a435cb468497075a351c66f8d4500e6407201cc00d21b6468c86a80191fae010c02690710cea437401c8f8b0982435c77d889b112613d40254019801a436c0269071008619d486e867923464354476805102e613042aa80072086437c86b81ab004a3bec00c889b2ed2538c41481052f521ffc03081628087003486d91a321aa00e47c5804d20e2010c7eb88ed00a2124c260800721be435c012840d02e6410c00c9769020a04440859005034e16a402285f328e2058c9bb835d105620bc1ee82df2506216c867847505aa3bbc16390c8808b003486d80450a56472a022c5c121de11ca00cc04d20e205cc82190d5081a01a401c8f8b008e020400690db228e57bcaac81c923764e6486e90051df6042400c4043801a436c8d190d5009a41c4004811f0b1a5d9c8bd8b7f00861e9c314861d02f2410c02290d9011e149c7359148808b00e47c584ef1ae23f642fa843121ba47143d04043801a436c8d1811f009a41c40a5900516fe00248bd976721aa00e47c5958f0336044c09f976b08060efc912859f24621f542f9857f0926130485690d7289a3c7486c4039801a436c0269071030a05d40c6818b1fae010c01c84e909fa140c86c90d5081e011477593db092613041bc90d70a36012c448958b11322a14a1e8470808b01348388185008900e60269071030a3f5c01c8043009a41c40ba818503160634b678ac72b15010e026804320e1005e73391aa801b00340269071030a3f5c01c806b001a4f6c249804d20e2063400b8e6707ea41c486b851500d214ec39f90cf02ea410c041818b031a061403183ef21a606a4156881480c7093c86780ef1fae410c0838e6708020a6ca2d84e921ba06ac031406b801a013483897670087062c0c6804280c317d486c40439cce28ca00bc00d0a7601348388e67002e4f6c25f90d521be06147eb814b0b1a40140ba818d16fe062c02197670f4601840a282f100e636ac95490dd132e19f46d987dd0c6e3722030c53b25fd010e006804d20e2002400b93db030a3f5c0a5900502ea410c04184bf16fe43542c684930112070c8cf847308fe16e49ad8e6b21ba0a9c86785170356199454c8814802f00340269071007206147eb400d8086401400b800d21aa3e2c29d804d20e2018477b814b1dd63f5c8e890df092612fc03590d3057e0fb41ec8077120501ae86b85a9004a01ac03280e3010206b404990dd219a43847779197250611da049d0d701c6020433280930d0a436427691ae81274384777872480c301348388355057e0fb4481806100ef296c01290de80c3013483883550662401479e83751dee052c7758fd723a205cc25f904321ae16a44104043802e010c9cc8fd7007201348388141005600c4733814505e25dac9cc8247000e48ac12697670c4650940cd83ab1d7a3c24b29404582ae3f5a021c00d21aa0024030906d24ba007c7eb804302ae3bac25f807c80873e2c026907100c249747eb8043002e41b4015806b003e167c071853b0012435c034804521b21584249807d1bb10116026907124ba3f5c021813f208641b40828031001201dc86981a924c6432415d88ef008901de836802b057e0fb477c816504121e343ee84e080c3167c00b800d21aa3e2c02690710f2a45c40308fd70086437c012807301263be40b2947b012a435c03b849f2b86158422190d90a663bba04ac53b0a6e532a049d0df004a3e2c00690d5002e01847eb804322e2167c353830f00ee104c5898055007101de86f80250012435c24f856121b242a402a8eeb067a3bbc160853326b5018600690d500be45c400b8f8b0a7601348388e6721be00940398061006a105c20c841508263bb486c90d71bd213b424f93b9228e) (q (ReplayFast.packedGroup 6 0xdd417b80730f362454446890b10ea42bc0f383b129864b5c3fc82b584b20b449538b6e8563359c31883510c56400c8fd4219800e2f720fcc0731ace0e748c98bb90e1607e46ad968b0ea63b9a0fcc62b0baa47ec801835081fb0d9c76e40e981d23b7a04cc265181e025407e84651816062c84f4095812a303407e899503f208648b08c0f013201cc15840998d2a1c64a0896fd04ce4a7404c90eb05de195a158c095181a07e48b08c0f01fa16d40988bcf187e304210cc1f9012a303438c80fd0186302c129883f181d07e65f580fd012a303406181f8812b025410c80732456303a10cc0fd143a025407e82190562303c15a8c0b0dce0ba45ed96d72ff10ad61588c0f01fa081496242b181fa1b9413682b4843330445e781310562086215ad2e7181508665e094d3124621b4490887523161dfc07e827700965cccb1980eb04310ac609892cd179e2f0460883b30efe025407e898f13261c3438786bb10e60ecc13b9733113e21b40d2888b25164b5a04ac6b1179e03f413b898f012a30443bc8265181e30644858909122a21d48c88869111a0ad45e094d328fe1c2c386862b057204c4b5d92d723165ccc0d280eb05610ae607e826d229a2a0c7738c0b04121d7c129901106150ad63588265012a303c60c8915111a24248c88c110ef22f3c07e8277131e264c15a925524723ca41f0870d0e1e470a15ac0fd075a44b469a426584ca1f843ce8bdb0bb62fe2132c265069239c49644265aa5a2fe412ac5d1009909361ce900a812b4ff404a41f98e0a302a04ac0fd012a2fac38284651815025660787730f36242c46e80fd132a478c1d586290156302c17482a50d16094c0f38094822b3d14a998f0a812b0f4435284271e16025426d886481fb03f415a868f04ca093460793fd0fc248ac08a81f9286646ca0fcd36b0d1e1d0cb9d84f90ace592c0fc4115856a3b7c1328463086d03f61268c0f0fc20ad434789891dbe099415c922528820bcc1b8924104aa03f408a4265849a303c3f0879d27fa2b0c1268c0f24562f045fc8c110fc22f3c1d98265180648dc96685d10262057c0264265849a303c3b387e1182248ac5fc8bc102722f3c15d8b25132a2fdc30a826485772f041d991f3259a23d409842b9849a458460742b598161c1c592424d849a2c943838c0b053719cc4f6429389d6118c4f6424d964a0934132428989d61a4213acff90d2109963838c0a84bb1cacac0424d8f3209344e98bea849b1c2459241c98fd2072210ac5771aa907661ce82dd04c9043e57c810f0eba1d8c3d28d9303b23afc3b087050d5637da0ecc1d91b2611149f841d983b2364c9f887a90f4e10fc9a541d980be2be408787610eba1d8c3d28ebf1469075e3b4868f083e2b9c5d541c986ce0bcc8b741ad99064a9408f815d197906a618b8b06826304c40d48edf040a075c5a5418b86ce2b1a098c18b0262076402681ad0b9e3aa465f413182622d2c38381d7199504c60398ccd0ee61e6c485886111ba07640038bc5042a079c18e874b05f20724665876903fa084434793ff026108560038bc503b201340d682150aae22e4430806f281a047c213921e842b32b476f82ce83b3001c5e2922b199e076410a8ccb049a242c7f4870716960ba40f383f905b1093603989fd2a124b1c6668f0719a108560d6922b199e01cc0038bc52af24df466681e70ee6154a0ecc1ad13fa07642758cca83b3047c0d6837905b1075e0d687090c0232b20e4c1ad0d4a1c142139541195906f63128692835b06b46678c9d0bb654b465f41ad8be232720d4cccb05b206a45618c8f0fc2001c5e28c2527fa33440d58b4b03de2dda0d5c7e10ece46720d4c253199d0636a868ede828b051480b418ba456333a0c4ce231d42126c74d417f964e048c5c841798c9226aa0b2ccc3027230aa0b0cfed17c105367978acc82874ecc89d4133aee65572094d0ff0af224fc0bd8574822f4c4c84f4115a346493c3574111800e2f82084d6d90d5504164978ad681df44c42528f0081db1de49fb405381da014c31087690fce156c4b087b081db1a3c02984f70ab61a0c70e80d513a5014e02987e70e7a40ec3a185650a9d014e347903b00a603b4baa86a90abe075438e90cb1df2185c75b82f50fe103b6029868f20761f9c76f86a908a20fc430f86970526505c38e87371df21a1a029c68f1dbe1c0414680531dbd03a61b1941681c72d345de83b116c102fe05f87e70751038685191a8817f137c47a87552c9902de0b6861d15fe55dc3e587db0eae0ba432a8ed914fa3cb498488c90e8102d69ed819c81471a3c0e581fd04225f54272803681330f443ed84fb0e8102561e88128812718a41d580ab18f228f203bc77311be1b1a011c03500460852035cf15029a422a026c06b012a01ac03b806b0fc201346d2879d00d501360268b8b0756001c19883dd00d6167c9fe95cd1b7a2b844f24077a456316a035c06b1b6e01342328b8a80d736ec03582530e0a35ca035cdbb00d633fc03b8cb701261c2c04b871b1b79025e1d89254812736ec0358cff00ee32dc0268b8b153e024c6de800717e2025c6db870507a235cc1748f0a812f505c12c8edf03ce4adc42f97352532275a049c07300ee32dc83d83b11772069492a92c7122a22341f08a99009a149454e873880ef01345c58073153e42fc136912d1b7a) (ReplayFast.packedGroup 6 0xbcc3f48a4d078a04bc977828704ad04be3f48b0129da1f52089c76b0fa9011e56382f3078e011c9164027804e093a077c3eb013101f60898be080774db42bb8fe507560314313803b0b3201f409781270266496c087876b26960584904869706e60eac2fb8429027e0bdc1ea81e12aba077c62180ef044e59f48e981da83c3105420986fb0e663c1209fc429059208f203ed1d100fa03c40cc4133abde189c7e9810f0aee1e1c47c8413024e2b0c8e683ab00761664062876b04d61f8c4d781df047a3afc0f08a3d0266507c167403b85d24db4093817b025a0eac10a82a10076022c01b826d09ca492a01dd36d025e05ec1d5812d024e022c10a803705420c3c087915d15ea1f84062862726960dcc0b9813f24b609b421482672f4e1bec18b82f7046e1ccc92582d700760db457286eb04010c3e313876b0f924cdc92541db83b621620d4c00703510b2620a81ca84d70eac89580c5122e3a7a065c0cb25dd085697482a4818b57bc2268007075617dc874876b0c4e085413592010e3e09a49b9962101890a363828dee84d300d434e826b06ed08f601b900104d105863f49208821f15dc0038151061e0c449b682c9021e42a49ee410f800e05443b0830f06224db416483fd061a1e541d585770ed61bec380808d04ce00dc20084590b26104c21e88a10f6242b42e28539069a478404f8161290a1d8437d870104b20a3408741618c8a4032087c1e70a721f0c315870b061a1ccc9a2815d02e60ffc3cf810f02c201cca4d908122a619ac6b0410f861a17c40878aa9047a36ba200c00702a20c449b682c90aee4f721fec3f50e02023401b84412cf50fd604789dc85934db402b82c886ef1bf4831870085930eac321423d8e0a1cc20b0c20f02c1089e43f84d882a305449b641dfab2600da0a8c795024e0ba41d585770ed64ef409689b4826f05441fa409b9e7640ec09b4047804a0224046808b06ee2744499403d8e5222fc01e83fa804f09043f4874303be1fa411e804715860e940e1824326262b1c2009189004e0224012809b08de25a2013c2c9069e03e48ef8a61004e4a0488885c124d9077e3f48047074a4b8420440478486011c1d282410fd2102407c84010592077c113918f2f4d089e39f86d50e46131418480d883bf1fa412095fe808f0ff40108243047a011c3f496170805011e1d28243256a0ff4113802d00420e9412182410fd23f8c07c807d01b23c84023872703be057c89e43fd874a090c1fe440398de01f21fec8a525690e46851839087ef14d448043f59d9a05647fe43f188c2016c15243efa3aa591478c43ed800e2ff2077c2f7169e03ba1f5d1dd02610efe0038098877b4e1c76a42bf9e5e03643e882bf0e810ed60208b80871b1f84a83438b82d2325c9e6842922261f1437e41d78fd2075a1b7d3210abe1e8cb18824b06de2b5a1b9c00706e50e1e79d83d101b10e163a4836380e61e6a1aed1f103190d5e32f901a859f0d24af782cf08b90d561cf862702da0ea450395d086a706e41c140e192f20382021c01f00850cf681d8d6286730eac55643078c4e1672178d3b71fed0b7e34e8afa85b3350c48642d78ed616da16ac0bf0da108ce34c8232834f069cbc741bd87ee06f2169c08d14950b3e2268ada858f1f9c3cb42bb8926160215ccffb19190ad68f189f885630eac9ec424d96c60d5a117c49327cd073e2b688bd0b1d044e01487f30052312c34887e12ab61da433f8edf08ca03549b5883d03ce118c5b489cd185a505c6238af30e161de49e694bf183903f608f8a108053044c0148ce501fa29140ad41139aca044c9394029822635040148c9f1ace073c622830d049a02fc1178d5305623594155839f20610ac60e78a0c855701cc963422f8c5600a464f80bf23f63cac6ad41cf81fa00a464f8a5f055608bc315815b039e1a0c3a981c10fd90aae07e8029193e356c11791fb017e056a117cd6701fa2dbc9fc8285000e57ac5ee41138052327c6b3876b022633941558c452e0a073c11781d285570aac9158d64855700a464f811319ca359c52c8a5f14ba1dc403992c71212244c48a919111b2223412684e9017e354c1558d5b2f6e47ec38587bb28920eb41da903d03660e7c8488a24855700a464f876b2e09093607e815a822703f40148c9f2ad2056a07ec0fd19ca00a464f8a5f0225073eb8282b11ab5044e1768e0f02261d840e58ee70e3e26e40b7c0f7231d044e40e8ec681fb03f40148c9f14be07ec1ee81cf1aca16d413682ab1ab617541a882b5049a3e9406580d70e3e0b740ec890d240250fc02c875f0eb21a6c566816f02265bfa15ac029193e03f46b38c450ec20c1c7738bdd0e16279c2de42ab83f60f7410cd44703f309b43ab970b0499073e07e8c450052327c6b3800709962f720e4c505054903f69158029193e0c346b2931d03f100a610c80fd141a03f43b38a5f005233941d282f306e23f9c7ea40299ace0ee43be82fd14b200a43dc947f0a4a072442f886110d24a644448339066e462cb7692d72d76069c0e782ab04fa41d20e4c0291ace51fc90395f3023e35043138fd306a218dc8de8d528053359c19883751242249c4308875111a4dd48c592d703ce00a415a40fd9ace35943b8837505ee01cc3cd890b10ea42bc0f38a5f057233940e487e92dce096483c83ad01f90ae66b38d650ee2))) (q (ReplayFast.packedGroup 6 0x5c47ad81a91f86003c05e80b901760cfc3da859f147e283c1d78825027504cea9680b70102021c01983eb1ede40947d9917f02e23d6c0d48fc30b4e0e4206bd17f07d602dc01981a90756115cae28081010e02147cd80d71ede492c08d811902e23d6c7e1876707ae3ecc09985370dea3eec3b285ad0f0e0e42099c08701023f0c7e3903f0f6a2c343828a8e806706a41f5917f016e1d9c040803301ae54ac299852f07ae06ac09981710232182c26d86f90eca0f043c4878507fe0a3c4268401069900ce0d483eb22fe02dc3b380331e7206ac150878323ce53bc1c48ca085430eac0408085204a3e5cae2808501023ce40b88f571f3a171c1e08f990b5a0e420d5c0b703520fac1d5952303564b6c15041ab810202dc0428fa10352548c7ce8f3907d645fc1d58f97067e57141e0403383520fac8bf80b701021bdca9180330f0e1e243c283d5051e5d8c4268133069a05c41fa41338352548c1f5917f016e020c04380811ee23dd47b5833f0f6a04cc51f8a0f15c62ac41d7884b13be233443d8f6928de0d944d340338dee06ac01943f588020ffa019c3eb22fe1d9cb6485c709ce3284019924b07e910061c88081067e3efc2d68f5c87ff02047da8fb11eb216b455c8acf0c5e2ad21fac1a92a460fac8bf80b7010602047b88f7529720cfc7b58f8d1ed10cfe3da839115fa18b457141a9a2fe47141f580b70ece020c040808507fe0fd429897470cb2197401993c30352492c7b28f690dee0cfc8ff43f5a38a1d9c7b7811904b61d94200865d24b6001c1fa868f15d2178c55044018102021c29c85350d2a3f1c7dd828f0d723f121ffd1e70cba14c42958ff087fb0dac7d443eb816e0fac03f826d243a3ffc79c43eb80fe21947074391943e2b3c1d889f2816f0eac3b383910fb2220c05b83910fb2001c05583eb24120fd61fe83f50e0a29d21fac083010e0fd442543fd8e0a29b21fac3f50e0a25fa1fac8cd10f651bc38289ea87d702dc1c887d9000e020c043846513fe2b644cc946f10f24824465884b154102de05b839087333e9418a814c816f02ac1d580b7072d0e461c880ab0756020c04387e1241257341f583f50d5a0e6453d8a1914ea17f431788cb124a51fc4dd830d1f490e663828ae9145a3e94186839887eb2a3c38286ad16190fae1d595cd0fc248240558083010e0fac5078ae3151e2ac442588cd0e0a21ec586946f0426269a1f5c3ab2b9a1f8490480ab07d60fd453a870508ca2b621fac7e10106021c2fe862f119a232c43d892507ea278ca378f5f12ee45444d843f58106021c2fe88cb124a233443d862f010a430ca3f922b13590fae0418087010a289c56a8131009a47f486143c7800e25da1c8c7e107210f1643d9186878305c42e387870c1617221dbc70514310e6604189cf154259c456c439183061d9c8cd4105adea04121a6cf911f921b0c7de4105835a001c1a6862300fe1f8c83f855f02090d363f1834d12561c244bf807f22d50dde7f08970869b0d34b40436d925a0d563be89fa869b0e7c1a69215073e1f8c1aa836d13e6176c4f4436d8672047c49a434d82460ce4498805306990d5650d8a9313de51bc43b886d1cee48a44df434d82461c1c19c89fe835b2b0c0d642c98e0e070e0298b08835b0d3416496690ea6001c4d18355075a188c0e187eb00fe0bb4b9d86d7141206b45a3434d92ce0b24648834c86ab0edc1644311a8de0c3a164c2c906222b0c56e8083010e001c4d185e31556388458d85fd119a21eca378b7b14110d363838b08867341aca37431195860c4218bc087010244bc7c740f582da18741d2807f0106021c04080850fd24cdc76c87571c963934713853107221bdc07a80f728a10c465378b090e0e259c178870515150c3e00389a285af282405f8a8b0e0a1ab458442cf83de529a164cac315ed0b16162941684af1c146cf41a78e0a1c1c12981a7049e2d942f58b7c834f095c313876b049e094c84f869f0f320eac8cd8f4b04d63f94bbb910f0592069c17b42c985923ad48c186cc859309b497d88e2834f095c84f825307563d2c1358fe5084e17ac0d3426b8ebe15f42bc857b04d22edc19c8036834f427c12b86eb04a61a7c01d95890f36242c46e8d7f19e609ac34581a70d4a279c971426b84ae094c0ee8d9084af093c1298257009a1c142f28d3284af178412782530e0a17ac696424f8e0a093c12985dd04ad069ea84890910d2464448586e50d161dcc1298707034e2cbc627920910a61f6c62b41a790ea0ebc8c58fe12e662204216920d0ade4b4c0d342578bde35fa127c705213e094c383824f19e62d4c06285e119d9093e77082530e0e093c12b803b0c4e21445c28b2f1fa62c8408f884284af093c77082530e0e3aa412b85e11af5095e84f82532eb617846bb8c4d0dca54241d9890b123a21d4315862f1ae21874030864714f2329a127cee104a636547548253189e0ecc3838a7714f636443729509123a464c48a85250e1e22341f091c3203908f638d8f3b1efe1f0418583971031088e8008394840309c427d41e18af2088a0efc355127d076e3148a410a1e029c1fa413fa00226d2097c2f30fd2009ca76874307324ad41e0829116f64a0456187d4804f1fa472b813f24561fa472b813f149a0bcc0978ac722de0a1c013413f85e642342a7929e825f2f0c9a983a5256a) (q (ReplayFast.packedGroup 6 0x318c1478b1b0ef217f431788cb124a1c1c3db8b090e160b1476f403381060214019400f8006020c04280071346003c5048033a94e079c0f780219dbe2c22007c0030752003a009c003061e000c57b801312ce000c0108a09035a28e40308add01422c6c53483968043000c0d68a39182e007e545870508ca2c22009c1ad000628e404180850026282495f8285294d004e1cf800315ee06b451c807f0106021c00983a90c522b740508b1b003e217c461870710962c246978aaa803f547ca0a8b088027000c007c7091515000e0d681050042040c00f87d900062b540af85e3152d000e010801f0fb2001c007800319c2057c00987d90bc6272c132815f01ca013200fc003000e040c01980210ece01fc00f805b1396099405b878701ca013431385772bde3f4c8fa88f9024e104c09f40e58106021c42588c72be5016e00780330206001c001801f00421d9c3f093cd00b602844b580b98e122a3a00fcad5138a262c571801f05f6497c4218ab5023e048c9b68a9681430ecc05040b78106021c57e89cb22162ae2050c083010e17f4909908480b724b438489ba80b31c1c586401f938a0ecc5714013928a1c245364003803e1d9c010830d0f12000c9e180b90206016437c955124461622001c08701020ff40108003073e02da001c083010e028402d8021061a1e24081839f0ece000c0cd81930c5259f46504003803e1d9c010830d0f124f0c05c810300b21be4aa8858904e601fc01b804f014e171c3ff836b0b3e004c00180831da2416c072905e803f016c010805904e20c343c48103001e1d9c0b4807f0106021cacd87a70c52007c65080d91fa23dbc07880f31dae054c81c401f82d2007c066967d279e064a05ccc010041016e02d836b0106021c040905d02f63ea202dc02100b209cc18687890ece01fc041808127861be48ab967f006e015c1b58ead1ed205cc0ac8f7880b300840078103000e0dac186839f072a05a459c87890ece021c040808522063e549e18f17030605ec0ba910700b2428409980a700b61ffc35780b915d2255c0f78264826702143b3830d0f12021c88193c300fe0b7c01b4059810a3f6c043910301023e5402c80d701722bf41328ad50c6e2ae47e9811982460132081c9f1004100ce51380211802178c50d4021806600841b58083010e02047d4810320b902861b5905c806700840198083010e02041ea80a10266283c4d683b3023104ce019802101420f543b38083010e020409989df075e41947d981810306452a099c033004202841ea8083010e02041d88119a0ca040c7d940b78306453a050c083010e278c51f8a2713620ee4959887910f6232c49385fd24323d84511862b2cf2287a010c083004218ac050922b016e278c4d892b325aa3d7a05bc00724560284010862b0106021405b897506aa25c205bc00f004218ac050922b016e046409889ad023706e40e94119810602144fd94a70ef21df40f381ef051e507c4e740b7810602141b68930814300cc010944d15fa48ac5078a3f0ece020c04083d513be0ebc7b587e1032206e481b4021810a028405b80210102040c7ce40b7814202dcb7e828e816f008408180b68173112c88240b78042028405c81190f0e020404280b71f2e182c7ca944b0b8502de09980b7023504ce1d983b913c5046e4d883b1135902de0408085016d04660198081010a040c08d81331f2e02dc08c41338102021405b83d48237283c51f8081010a3e848128f97075e02dc4ef40b98d62028401080332ec6046c05c8133159e040c2d28f988267020c04286310ef227cca418a1e8237028401080330d625d8c08d81038306040a08dc081010a3e643618f8902364b447cb411b810202141c885ad2ed63d5a08cc7b5147e283c1d789de820706048a740a181421bdc3f0873d0a4e040c7a040a18dee546a010c0a10dee0284007918901060204a8d89d52dba00848b0828f01ae3d8c7ba86bb1ee5035e27e914081a7202c35d8e628143020c0428f3920a6034c08c9051282e003c3b387e10142035a08cc4fd0a4e0c2c37e861d1bfd028679c8083010a028206bcf1112ad034e041808520a61f843858f3900661d9c0418085032240d433380b9810602145138afd0262520c3bc9161051d02863348191206900ce019871b2a4500ce3c18f450066003c05c80a10f9a0214041905701a61bf404180850d2a0a3cbb1904d0d724152069c0a11e7254ac3ec8767010602143298191061640d431487b1031e05547e740a1aa561e0c3b380830102462437c86f723fe5dfc33b92870c0a028432c8f631eea16c4a7c947d1ed902e60198783001e1d9c05c86f72a4647fc367977e817300cc05c952b0fb21e0c3b38081010a034c3048171249604646508f57021a18a43d8800502ee051c7bb40d381020214a77948907a602de1b58f9480671f640078767006602dc0438083010a413c00780d7237200c43ec80330ece064481c905d029e4aac06940d78f063d1205cc7d90ece02de0c081830f6100ce3c18767010e02040428f9b1ede00cca7791ff04b61bd497940338102021c0428f9b1ede0ff48ae400f8ece021c0408085016e45fc1f581a900663e6c7b7800f29de548c925838902362342007c0d7016e00cc0408087010a3e6c1f5800f1f665a8433b400f810e00cc04080b702663f1c8bf83eb1ede) (ReplayFast.packedGroup 6 0x6a40d584ff003601dc0d6c253139d06ae0438085214e0c6c7ee41a9810202147be831b000901de001807300fe00c4469869d150241a410b828f0e1601da07ac01312124644430807f063e047c81680f50ebe15f471a906904e61c2c16f80270006094c4e794d327da2c3207ac01310c20c7c08f931a81e7009c48a888d10c201fc13680f3192e26cc01381e706420c7408f82f91d8e0eb41f181b3160503ce01383dd00c2009c0098915111a218407981e71d721d8c17c8761063e1bb44e440f390c2004c00186ad00760e74462831d0e9a00cc3828a710baa1a5c53d40338106021c2ff8ad8802721d403f80f501e6004c536803313de02740d491e3154100cea3780328353004c07a8a6d01e624544468a97006623144308083010e06a40f394e10639004e07a80f3122a223446280030106021c04080851096004c0d581ad03862b64003813304da094c03980ab1f3d070e0f3807f013a070c0bbc00702ed070e03f809d09be21d443088dd00060c6418e817104a61d2cb3d8073209506b60438083118a212c43a802707ba06b20ded46f00c227aa0d5c087010623144258875004e0f740d581ad94ea01844f5946f000e25fa0d5c08701062314425819315b206a400381028353000c013831902663c0c129419390ea000c03f80870102137c04e800702e2094c05580731f8905de43a8027010602144ba90c31fc20dfc4d38971075a2baa009c0f310ea478c003869f12fe51bc00940f381423b7c0f3818101e603f643a8087010623144258081109e02140f3828b000e0b44430820b02ee25fc53a946f027e03f419041778d1e000c3cc817683030284347884f00061e64040808514da251414582d102ef1aa48b48448814305dc05081770e0e03ce4a080f3010e020c462884b12a221d4a3780bf126105de4628875004e020c0438085154229fc4258ad905aa02fc58690c313fd03d638280f482a71c244af413b804e0f7476f8ad900c2001c0b840f5800617a443a8aa10e122514003898328de1ab44f740a18e0e251202dc02707ba09b4541806100b5011e00194bd07be29ac2f28ab0804f009c05080f50006020c0428047213e045c1558823141e529c0104047827603d40508003008e2c349638bc3051e1ba40bb8028808f28c405040278276000c0508047213e009c5188b0c804f028409d8027000e054c49080470006427c56c80f5258e2f0c14786e9005242e4130870b2f6e2ba2023c047000603d41558073027602845868e250301011e0f380a1000603d46a480468277009c0508003248242e42328edf027601cc9b58bc32342469c97b828f16f20c5a09dc0a100061e6403f89c3027506460038998831f001c4b8418d8106021c2ff89c483031e6c3b9828e808f54241474027808e001c050931306ce009a023c0a114de011a09dc0f5000602841798bc322d24faa023c0030142427c02380f50052273c3bb813b0dd22f0c147404781ea028400181810556011c537818c808f1c1c9898367008e2b1c4b5418d80fe290c58641818142000c84f8a6f02ef09840bac5ef15d104ee3cd800281eb0284485813b02ea001c43a80f502ee000c84f8875104601cc3f48ae70eaa1d4c382818128de283c7dc89ea8303000c4d38fb912fd05de08b800281eb03d40b841759216001c0a94173939e54744cc4153918a054c807813282e351dc4cc4133918a21d40418087020605c4a37813282e3231443a89ef28de040a0a9c003022e1fa4041808715b2212c5808aa0827704ec23280030f32014c1e181d68277242c09d80030f3201fc4e1413f926223144308083010e079c18e87090e9a27ac2ff96b709be27da09dc87510c2020c0428007027651bc9c189708277001c4ba818d135904ce42589f68207020c0438102820b27ac0de89ee8207260c425898a8143000c0818053145a028412983b68143001c0818053145a1f9c311800300fe041451f8707055624dc48583ab233621d47d7875305d20284b9d8e0f1d8e027c9324105800e25dc0818053145a020c0428c6310fa278c16789368207000c0829133145a069c3838937000e44cc516800300fe45cc7418102820b289c0018083010a041451681a70e0e24dc0038977294e278c1868c6300c23b1c51f8a23075a18bc5dc4105878e000c513879900fe020c04294a713c60e7c69785e11435040e1478edb014103ce003892a81cb486c96b40b78e0e00a2050c97728de278a02dc209061500ce00389828043001c4d3401f8e0a273a009c9eb0d5a29fa007c0bf14a9000e001801312ce0b2400740138006007c009807f0106020404280ab04da1b347b28c9726e1004e00183ab001e06b451c807f010e0204504831110f2232c0098add02f22c6c1d88021151602ac26f897d204a3eca010c003001e1c140e140138006020c043884b155600ecb368ac8801f000c57b800f12ce001c4d1802115ba00cc466887b002651bc504401380062bdc0108add001e259c00989d90102021402d8b1b0c5e1ab4136912d16122f643828f9d01562a2a02dc0030026276400790bf12cd00ce0418087109617f4555925b16350086001800f12ce0b5c0d680031472001c4d1800f12ce020c042946f0672529c43a811f03ce222458c8a8b0e0a0082007c003061e09dc0018af7002627640078add0066282404180871d06))))) (q (q (q (ReplayFast.packedGroup 6 0x441b18773051e006c54481fa803f000c009890b00220d8c3b9828f0eea0aac567810f156217945448a6a803717c400140118022007c008800300a6272c2f585e1136e3fe44df4011802624844858003004e0f743cc87770f36006c1d994d30e16004435886bb0042505c4268373001100460098027111221ac00880bd01761c4447892a12662411c19a40218006004c48587770f3621aca8486bb2b5e064200dc0030026242c3bb879b00660a3ca8486e900363b84586401b80361ab4010804b1dc225aa010cee10041012e76f81e70d1e020404282fb07761c24168916914d613dc54740338d2a006c03f85b52dfa3c1c4b58707083e2c3200dc003004e006c01980131216283c444804b07c20eb43ed871b129a03a4147950913fd012e16891688067009c0428033257e0b4402591690041012e04280270066462c43b91f100064afc009890b0eee21acb9980af002202ec02595092a3e1ada025c085004e00cc8c5887706ba4afc1689169161900ce0038971010a020ca5381e71dbe007e0d489cf0e0a26ea00dc01b003e020c042802700061dc4a41870b00262484a04888925ae5aec168866726ba272a00fc083010a009c00187712906004c485886b002202f405d9733257e034c963401b8026248401389ad29a61c2c001801f034e006c4ff401f8026248401389ad29a61c2c4858003258e006c4ff86eb2eaa27a200dc68f207e505c08484232982000c03f90930bd227ba009c0070066004c001801b03ce028400f804b217e0aac1b1830d15621dd40a88ace8097006c0f38033003e1b34a1f80a1004e0f7403b8061014a028c1cb802707ba018413482d1073a09b402d870b0582553c3b081cb1dfe26fc0258ab080ef009c1ee80a91875007e43a80270106007c03b837712e901de00f801b03ce0284019887510c2000c03f946f13de26b4903811f1dbe05c4129826b2c4d007e00d81e7014200cc009887500060aac1b18775003e51bc507925b13dd007e4c1810f130d006e0098003010e0254019809d003626ec356801e8037218400d809d01e6547401988c500ed03ce4c1951d137d025604a809d006609b401383dd00061e64040808501560dcc7ca40a3918a000c3a3877703190276019801310c2000c85f82ab06c646344d340958026000c043c09510ea2184013808301e5006e01980a1013a021c00d81c30e364812043c09d010e020c462884b0b1600cc4308133020642fca8e89c480370274050803300361da4347821103fa0eac4b6861d139a1f0c3df9417207e0b0c14a86092cfe066a00dc0a3013a05e400988610006006c04ac09506c5028e04e8179014200cc430807f217e028c00d409d8066009c1ee80f500c2028404e887501fa05c4382897f28de27aa07ec0a1040a00ca04ec03300fe02740e181f7240a186c3b4821103fa245c38e8a3323de089c1ab40f5810e020c462884b0b16004c430800302062b8ca8e82ab138902860438083118a212c2c580330026009c1ee80031dbe03d40c980a102662b8c1558c3a81eb021c04188c5109600cc43a802707ba04ec382897f037a29d2050cedf0b1600cc0548193026500ce0198007020a03d438480a1030203f476f410583ce3b7c01980a10e0a054a07ac01310c2000c495951d063a0e1449640f381e63f84a37818e81e725d4a8e89ac812b21d44308083010a1d241c0831d12e900ce003876b002621d4001803301e65c1404a817081e7004c001817500060256a8481dd051d00ce001879900fe09d41498ede8037000c0d381728027001c04a80330036004c49580030f3201fc383810d13310256019801b0026009c1ee8003000e4e9404a803b0baa261a03bc02707ba020c043803b00c2261cb36898a806705dc00dc875063251bc00d803312621c1c0b8813f1dbd00ce019801b0632004c43a80f303ce01dc45d817080ef004c00d803310ea51bc0018253021e27cc03b84470bb227a203bc87528de189446288610106021c094922700ed03ce274887528de000c18c858b118a218446e8083010e0c8418e951d023e1d2c3a689ad020a01cc0b886a5084e04a403bc5ff13ed00ce00d887528de0c644f5870912621c1423281708037004c46288610106021c079801b01ea00cc0f38321063a047c3a6893f00ee1c242ff8a74821b0e7c69740778106021c03b403381ea006c0798013118a218476f8627244e04340d58032821b0e7c03f893f02da0d84096812720024c0c01b40f5803603cc009810d1dbe03d40d5c7070e0a2502086c42703ce043407a80030f323b8413a410d8006218418e874b2a3a237438386a500e624b207ac95f0e1229fa00dc0f300060c6400988610102021400d81e72a3a03d422a8453088e43048fc81a91d6a01cc7cf40f58026218400d81e70642047c0b3831d0e9a01fc31280f30b3624fc2be8d9b01e9015e26d8f4d0df5006e009862501e6218400d84550d5e489c02b84df01eb2314041808701e9015e312886108aa489c4628083010e3eac02b893f01eb00cc38380778bfe254200dc01306d2004c07a80770c4a01fc00d8273248501de03f801b04e6321a00dc2fb0e9601fc00d81ad03563ce408680371dbe01dc0d441ad80fe020c0438085209e1c040868428835701fc27f86af035201dc64341a9835a000a00dc2fb0e961894001807f205a) (q (ReplayFast.packedGroup 6 0x360c38d94cc8357037c02981bd0f061e2c0d5844301be05e46d9878f18c21e346d5800717ea370434593cb10be54820dec0df0fba1d440d641ab8356037c3ee87510cde06b6311919a83571e3c3c682531ae906a607580f483270b440f3829c81bf1e0c3c694870fb6037c3ac8e1d13124a020c8c705031f3574191418daa8a0fc20c0c845216505de20f8baa80672c44019402782ee1f84494824523650026013800882ef1f8481d89290416556c9a481772a5a014c48f41778fc247dc3ac898920764bba0bac3d503aa5ada0b9c70b15dd05c63ed873d0fa2338c3e7415191f6043cad6413fa4b60a6a00fc01f1bba04fc102815082a71a3cbea826d086e402487c4151803e3b7c6ee401f803e05442218043121621840038bfd027e0ba43828d8107f202ac0f392b71c1e33020a8d22b003f4c9c00f8de302a2069c22191e7027d054600f8de3027e05440a98d8082a3479c1298442803f31ac00f8d0d000e2ff409f81511bae05c46c082530c42110c3b387e31d66305c660417182a6375a0a8cc6b264e001c5fe8151003e343409f8921124e21844468f5082a3007c68683b3159642146e7413f973605c45cd813f1736001c5fe801f1a1a014c9158dd702a231aa09fc13f088505c63838ddc803f2b0c22181711bba427c00f8dd70e0e0cb45cd4171888604fc2328b9a803f05cc0b88ddd158a007a0b9d329088505c622183ed0cc61c1c5cd81a71e860b946f18171262633020b8c663034e01cc3838b9b215e1c140f383f91b01054e38280531bb9054617d8153063a0c7ca8f95f303ce047c6ee8da9205a05420a9c1b910c222242f7904908864ff46f1413f827e05463848d80827f1e6413b829b13a504ee04d869082671e4480f4109873e2892082d1670cce422a04dc465053501fe04d8d0300fe4f8204dc07f009a48843c385d719f901fe0298d0100fe551c1748705056a33b203fc05316a9018e2f5804c8087018c03983630ee61dd496380431d06378a021c0630086014c1b1877300e64b1c0828e0301361dcc58b80531c061f9c12b8f2b0c9601fa082c063008601cc9638d992f4e404c4d4876b0aee40cc79b84211949026e1b1877300e64b1c6b585e50e0e371c0878bba80c70414021c3630ee61dd402180632766026c7839329241d026e021806318c61f6c1b187730ede050c55d92090dc5018e0398043258e3a8a021c073258e018c04d810f00860f7c08485eb17621c246ca410980c60d8c3b98073258e04242f78dfc821301cc031809b00860f7c08792c70462266a021c09b021e01cc1b18773258e028c2f5810900862eec3838e0282132efc01440a3844237e2021c76b1916120c11980a300860424068938f0cb904262bb9281252e34c4b04409b80e64b1c3eb406386c61dcc1e887db01360424031804d0bca07ec09d8df515e21c1c1c38bad05de4bba031cf3b01361f6c1e8807306c61dcc96385e10bd64eac09d8aa700c604ca09dc721129a4a7424195fb245e0d3c55941338f324c14bb2410d954a32e2084c5ef021e026c1b18773020604247838df482131c1c0ee8bac820b1c6c9d983c90c9d040e47e89588007000c29e40fd800657f207ac00324c103ce001930081d3000c9e340d38006207a05ec003103502ee00192e48173000c48d40af800649e2054c0af01521f9c34f81fb00e63a0c0ff890b10c221d405c81ef017602f41749335288e0eac35e82b5254e1d4c12c82672e76295c8ee8e89023e057464440bd8bd22d9a05dc0af0fce1a7c0fd8007017648245f140bb8d2e1dac05780b903de3a0c52486230fce000c3b8919b12aa24ec5b8853d16a102e600380b90e0a2f54557855b1dc902be03980bd0e0e02ec3b586231466077405740bd817602e63b5862314661c1c05c40bb800e369c039870701760aac857890b1fd2048c5238b6722e6326205dc69f24cd02a674181e701521a5c3838073017202be34f81fb03fe02bc48540b9800e0eac58f40af90c24adc4aa40a99d06079c34f81fb00e6001c05481ff12161c1c58f95c716cd02a613b944705d20ad422d8e9b1d023a34163823b1c460ed473740a3846a1b72050c3c520f102765ac81b9174102563838b5881273b8403b40878e0a33c2042c00717d1020e5c487071b6102061e8878f0aae18a44f083bc80ff476c98c407780fe37cc0418d5900ee0d246f88e71010101de03f8df300ee36d203fc0851be201fc5d487990e12274c6c6408580fe1c1c5d4407f80fe11946f8407f8f32020c6ac807f1b6a1c149d38d8c810717c42f685db1be637ac90a8dd280ff37cc03f80818e0a363203fc07f0bc237aa03fc58b0fce1c1c5d48e4505d20ad203bd52d0ba2374a02dc05b04fe0a0c739405b9cba09ec72f4059843e38fa025c7a50f5a101440b4047847e27d2019cef51e4a1b0c79a4027a2aa1afc8a240219c0a05e46fb401f9c420a2200dc629282a335a009c11f012500461cf816d06c21a3c084841f0445000e0018013121600441b18773051e006c12e801b003e000c009890b00220d8c3b9828f0eea0aac56780470171006e00f80030026242c00882ab00b2007c0018013121600441b1877500361c1c55f401f8006004c485801106c61dcc14787750556007c4b5894b2c7217bc4ab401f8006004c485801106c61dcc1478a2b003d006e00180131216) (ReplayFast.packedGroup 6 0x9dc02a8023048e551411c957d091a062202ac277008e024402a80d703965df41058e1900ba0064107c4af1c45082e02e804703965df400c81178976045a0e5c0d700ba00640e592f7031306240fc942f1c3507e624c84a71c31072e71c8e33094e382206bc24b039638bc02780d683971d4c1ad41138482017402387530ea2522cbcc4055839601541258e8a80ab072c048805500ba00640898e1f1d3a129c75241cb8122015413b805d00320294501811380ba281402e8f190031029602e80470f565b3c0529023140a141a052c24b1d0e092c02e8019093e3a3202ac05d0032011c3d587690ed638dc0528e3108b63b4c2858e33082a128423080551c11029602e8019095638e2048c09100ba006402387ab0ed21dac0ad81cb022605bc769845b03f207ec0528e1883f712cc2558e1e83f31da43b5805d0f56011c048815b0396044c0b78ed308b6006412581f7895e3a120b7c0190f561da43b58e9d095612e474a816f1c35044e02e801903ee044c2578e948397056c0e58ea103ef017402390232f4e5e620e5c15b0122017400c80470f561da43b58ea51d423b4c22d84a91d35056e02e8019094a056c0e4ce23038b092c746416f88b632cc41d80552361056e02e84a30031044e02e87690ea61dac22d84f906b501768e0805c81f749dc45a405da3b61e94066805c816f12ac7424047816e1d4402380b70ed21d443d2876b1d1a3aa4bd389f52fa600641208e1509663a1407bc4f908b502de3a98d43016e03ec3a987a505c2153c6d19198816f02dc8e080f705c24a0207bd1c1016e1cdc170801901ee388c089811789623a6a089c7690ed613ec22d40f780321da43a9876b095e03dc22d84f90df503de00c87531c32129c74a874f0df502de17a92b10ea6350c2a740ad8ed605c2052c4b91d2d00e602f927c803300e400c40718c5e044a014c3b310d6480a00cc01922c201c200cc019188e03dc67380a50052082c0038bdf0e0e2dc400c8d6b00e21c1469b84ad015900e69158070803302dc1d58019041600e40148071229e1c143148d3a81ef2b0c038403988ca02da00cc071004e00a43f080b70ece001c41f922b0e1600648ce870502b62f5200cc0b700e220fc38f871d022e080c91582e9071a13540f387e1004e082c3b38a15038a3acc1ce826d1c1e553c28280f7007205bc00c90bc838b01c405b84d5245630b40038bc9107e1c2c10588112bd24d9208bc071004e00a405b86b1022e13540568a64822f045c0388027005202dc358883f24561c2c38280ad02b7071461e40ad80e248ac41f82e90fc2056c3d781c9053e213437b80ad0a19072641f871f24560ba41c6829709fa1c0434e8237268d056e174838d0392453a08bc071004e00a43f080b70ece001c382919d17a9044e2b6939e816f01c4013802904162efc0148117022601c405b815b0fc248ac06a8b2d038a1c2c39e94cd262e0b445b694ad16d507161d993651242248c493886110da223490396c1028e0f8a08bc007155d044e0388ac316a202dc052c02700e1027e04f80a5225a0c349328fa5243a05a4214407da0f606cc03e40a9a0463b3c34a87c680e304ec01481fb00e202a484f82f7039607e4129815a815301c409d80b703f602a40e28117022607dc99280732b5a56d461f96a883ef465403841138c521fa41d281130f61045e807807103f600a408b81dd000e07dc1d581ff8bee07fa100c2dd21c507fe05583ab0ed618a40ff830725ea08520ffd56b03ea42520fbc007005207ec038893b163e2dd45b88a9116a21dc4001411783ba010c4849191022e0c341d4802f039e0eb41e584fb21fa55ac169953f16ea2db45b890b316d5073e1cf838f04021f7a0e2c071027602dc01481fb038a045c29f802f22e50716038813b005207140548043121246444858861000e056c1d5810f0bee0d44628826b023e04b47f280ef2abe1c141f490b51d810716038813b00521c142f48d2c815302a40144111875617dc8b9407d87623412038c07d00e204445b98c630d2202da088c07d00e2299c8b9407d822207dc624813b03f635b43be81ff1aae0c6417d807d038a3514bf785e3039e357c500842a83ef084409d802900e21a2c2da8442838b01f43f4807104220e7409d82e3005101f6624813b03f635b4674821100e207fc6ab807d1abe18bc4f395ea80fb084409d81fb043201c609d80292fda01f45b981fb1ada01c41d58d5f1946001c5f08a670c5202ac6408ce905da08542f183071a8901c60fb8d3903f601c41078ce9000e2f8403e8b730c6a328a038c00717c201f45b98ca303fe355c53382ed173e3514bf78071085618842ad81c480fb02dc10b8331000e09dc34f807c842f09dc17b829b0d2107fe0ff821196e604ec05b407d853601f20ffc1ff1a7218741d5934b03ed07fe0ff820b813607ea0ffc2f119d202fc651861b1ada001c5f081fd875632020fbc7050051072e01482632e0a069a0e1d2bd0e12063a0a6c3132605022e136839f03860a8c70782e70406022c799808f0731022e136839f03860a8c1018e0f05ce022c0a641c38112027c0528399029b05a40a6417181be1c6c9d98170837b1cbc88f40638bca018a0d5c7dd0e36156c95d82f5057d037e06f85e90355037e06f80530e36037cbaa81bd035617340fd41bd8f061e3406f8ddf0e0a))) (q (ReplayFast.packedGroup 6 0x79c08f806f014a017c05a80871a2902d6021890b10ea21840398771076201f43d38f7a815b119402f8073014a30145e68c3f17d1029602f80ad016a029405b8de702c203062f08db0816f00147e640a5815a029438940b580be02ce84f8367000e04ba056c4651462075a02fc05f1b160a34232805f0ddd01de347817680bf017c3d9807713a637ba052c0050c52503a03bc0050c52503c0528cc900be345c1d88707174e18d403b40a580be1ecc4e98def264a58a2048c39f061a49949bc838e80f7152c8b64077800e301a02fc07714d201dc5d3809b27dd01761d9885f10c24644444947f1fde0f8a02dc915111a242c43a96bb25ae28ecaec4059804e31ca028c0eb015d013e0138dcc80970ee417f887710f621b44938f5f04be18ac6628dcc808f221446a80d301d2019c19a404185a24c8200bc0ed07c21aec00b403981d6008e0d280ae802f222c43695ae800b017401c804104920294002821f0b3e02da002c04b0072008c3d587ad0ece1dac3b68017054a00140ce807b008e11ccb29805b223a47849514047809600e43d587ad0eda1dac03d804104865da408580312cb6538c0288023054a1d443ab8767040e1fc48f0835f00b6205c0598a50800b008c3d68017054a012c3b3876b000a4c8452840178ece012c01187690ed6016402f8091002e38ec35193210499005e01c804f01121eac3a887a50ece1dac3b694e3030a5da400b8031008e081c3408472812300e43d587ad0f4a1dac6938185002e396c0a78e4880bf00e43b58e41030a005c72a814f1c8d016601c80230f4a57fa002c0231c7638f414180048097012c01c80f90612153a02ac1710bd22e4a025c0390f561eb43b5876d0169011e020803900461d443ab88411f46012a020c041008e00e401187510ece1dac3b6875508e6167c02c976902161714260902a808f3a3400c804709463a1a023c01903ee00e43b4876b2fed01063b487670ed602942af855b00323a3422d8e850e320aea01cc0470072010401187ab0f4a40ac99097dd0a56015439e40478072008c3d587a50eaa1d0c39e8563008e5ca42a74047804600e499087a50e7a0104956803900461e943a18563008e017c3b4876d26de0a1c1284047808e029202fc039014a157c020875300be024405697cb1e0e21349f640ad8122017c01c80a50abe158c02087530ea21e943298481099200b438a9280812300e4052855f0ac6010429580230f561e944a382cb0e79011e01c85570abe1dac023405f807202942af8563008214ac3d5822d015a251a02ac7cd059a251a01cc0550122006401c84a5096e017c2ad8e9c80ab006401c84bb00aa0292048c76b0ece1f5201cc0a5007203047064039803204d401c820f1c3100e605287690ea21d9c3b5875508b6156ca4380dd0b8a00e4705405f80321da43b5845b22e901063b487510ece1dac3aa80a501ae010400c805f0b7e45d422d855b290d017e020801901ae02943b4876b00be156c22d811680bf010400c80d7022e010401187690f5a1dac209913f2a8a063402f80dd1c750176011974c808f1da40234041808202942ab87550ed21dac3a885bf0abe011e3b380f680831d443aa80410b8602dc052404180461e94052873d097a157c2b1804701ae01740208e7f1d323a9c74880e7055a0d2c402885b05b6241c1ee81c71cb101761a293a30329010605280d70ac6157c01187a502b212f42a887510fa601047478e7b1ca63a4c073834b004a20140e3884710b60f7415382da8083029406b80470ac6157c01187a50e7a056407d80230f4a029439e855f0ac6011c06b87ab0eae1eb43b3876b0eda010472d8e81223a1b6c0e3965b07e639e439a83dd080e20e4737404181ae010401187a5014a1cf42ab855f0ac6124c02387570ece1dac01280f31c9e447420386db00ba071c1f98e731cca1cd40c280911f0503ce02081b101ce0ab41a580f3100a23ac38c87690ece1dac36d93630c6604ac37840fb897a008c3ab87670ed65fcc73e8e55004a447420381c70db60fcc73a8e6907ba1cd441c404781ae011c0ac8e5081ef064407d4047814a035c02380f70032129425d80551d0d03de080932e808f008c3d687a50f561dac3b6965b008e1cf206ec7670ed6521c2cf821e81af02943a8875501ae170c05b40d7814a03060118e130f5a1d9c3b5876d016e167c10f8e0b0216576c96c8e09054a38441418a51045e157c00c40b78ece1dac239855f13210296011902a80b7008c02d8e2d1c5209e4715405f80321dac03193c080ab14a43d587ad0f4a006408b80c100aa167c02f821f1a4d024601180e701ba38b202ec02302ae38f202ac7690ed612f493e404780461eb43d290608047011c02e801900aa008c04880a50a6e030405b8e190e6e07ea05bc0a50226092c745805d008e008c052824b0a6e030404880b700310296048802300aa0174174873702b6386c74e8247014a05ba048c0550391008e02a8023048208fc70a40238122017402387a5131a0244011805d00321da43b380d714160ba422186eb1765035e0e280550ea61bec7118055008e01748118e1b00321da43b5849f03f203dc70f4091aa7a1d4c023805d20461bea02ac05d008e015481187a52f4e263202ac05d003201542528ea080ab017425d80188047017400c80470ed21d4c3a8876b0eda) (q (ReplayFast.packedGroup 6 0x3e442f91dd19a60e7c0b693bb029a3bfa07cd745182a4a6407c8ddf2c6a55cc3228cd302ba30cc7b38d2281f3464488c81790ef603e41cf83a502fa1cc445141438cc609320a0c6630c5618c494a90031bbd01860b6861d04da018476282eb0e06428a09fc3ad076644b463e412f87560382072c0e51ecd04ae669886123ba4adc30e811f02ba147c5da887505fa0a04aec81299c0a045e16a8a54822b001c60a409581162ed413b809514a904463828bfa8213042408887e1022a342c38380b516ad04560138108822333bc38287090222342a084c1091a1d004e95b91dd03ce004a084c79902125982089c799027e0a22088c46516ad04262f78d0901062d5c2f88019144217bc68491d7260d03f6b18801e800b00148cd40fb800a30c207cc00512b903de00289b481e7001419240e9800a0f3a073c00527fd0386002888281bb00149d040d7800a1ad2069c00514650306002937281770014bc440b5800a4672053c0052e090296002967e813b0014b454097800a550a04ac0052acd024e00293cc81130014759407b800a1ec201accbd026100267388008805b1e044794009888e00249ea83788013298c87489c70cb602240168035001213ac03d961707aa024a044c089185d01ee03d86e081270dcc5a7913681130224183407b849e0a6201ac093006a001422385590c4a5cac9e680090b36059c3af857d012a01ec084906921461f1204ac625088e166c3b18559073e01e405390290a96066c8e481c704e2038201ac625088e5cac1838005025a111c2ac86252e560e7c004803500f60424139814d21460e2a049c39f088e0de42aa8479024e076c0bd814c80af047c07740098aae189422390e90a0e136c26e8e830922494c223940d1ff2002491590e907b64e12004c44700120de402b88aa801343a431284472e5604a403d922b0aae290403c843b19d63a0c22184910286131c32d86e100121d7c9fa812728750026049943b024e076c11490ed0dee0794124800881271d6c71a82290e2e43b412486f703c9015e223855921d2189422380930ebe350c02b89c101b208a413794011e35024e9cc81410afa166a042c005288e069a041c005288d017e0af8c2680bb0014aa98bd680b317c400c404f800a3f5200bc0051935003600296688007017c00680031a0e005c025c5db0031000e5618002802f000ca96800306de000c561800d1a0e175c689400d802e00340018007004e3012020c26d24fe553c10482cd0615005e0028003002e1f848ce800d0109005e0068707000e2c8a006c04b0e0e010433180930006005c17d83b3001a210c92f8627023e3f4c0274017802e0252020c083002e025402c86270106024c00182fb076601043f1805d113a481c08f9033009d0106020800280b3020c00b8003013a009c02c80971b61027600b8093001a31c204bc0030fc6188c049805d2be5025602c800281071c1c025c05f000648ac02580831b96024c3d983dd18e239b417d920310d621b4430888b240e05541f140838096020c00b80950c4e0eac8a78002812b024c0068c590b963192043c5ed0031020e025809307ba000c5d0809d00be4cec0e9922b1669017ea9680028097000c025805f242a2e5202fc0930096005c59a83b305f6000c3f186231139012e00280030fc606b2006c00d0766210c90b888b10da052cb60400d87662b4c02685d12be6048c42f8861001a464444494d328fe0f841f182b7034a149407580fc8083009c6f34017a456000a00ac3d10f1e0452001c093014a017c3d98003002a020c13b80771a2a31cc1d9809501a64b1c0258ded0dd200640038c05010e005c0208de6809700540528003010609dc3d98077012a31cc66382ff1a2a0eccb7e871905661a5412c918906f6012cb714095800a1ecc041827700ee0054b828de7010f17bc02f4083800a005402f8083288e021c6f385d51b9a00ec060408788ca020e00a87b300ee2e8a037c1e714e50056002800300be094c34f81a7288e1c4a001c05f00862454446890923222444472890b10ea01cc1988771014a01bc001808316b2253c5a4907b25ae025ca0481a5055e03ac29280b501762464414801503a2058cb76408380be010c03780030f6601dc38380d280070014001806f00be1eccb8280770106021c38385e11bcd021e002805f2e0a419a001c00500de017c03987710f6602943138275010e000c1cf8eaf061a28cc3838b590e26073c1d6809d1e51000e043806f014a025402f808703ba01bc0398771014a035c4a78b49174a41ec0018b2306b2027206bc707010f1ecc13a805f0086021c069c90b10c2029468a8007198e301405cd2b705fa016a043c06f0f660e7c75782891746021cab285770d3a1a6c8b287091b11021e00287b30512189c1cf8a331bce017c2ea8dcc80df001402f83ab08ca01bc313803b010e373451985d51bcd021e0378465010e02b61d5800703fd021e2328087000e0442043c00500de189c1d58a33010e01bc01d805f015a1c146c340ad808624248c887051956214c6be4087814a021a037c00500de511c056932500be04c42f08cb4815b001c0378465015a044497840ad875617dc8b98cc680df11940378007015902d61d895d906fe1d2c181830102c620bc93488d5017202f438880690d9101be1d5805f0086242c43092b723ba) (ReplayFast.packedGroup 6 0x1cc0b8879903ae016a008c9092322004203bc05300e705c400a85e91b860214680807300b2317403b862312c6034a03bc5e900ed01ce2f4807300ef17bc0264073808617a400a80851a0205c46e1807300ee029c086408580b217a4b0b866e80ef242c43080b880e7005404280530bd22fca008c7710f321a4476f955b08ca180403b903b002201ca042c0070bde026203ec86502b101ceb5b81d5075a46e41a387b880c72174001405b8d1e1e6404d805909ee02fa00ac70500b6018c0518015075600ec0b08cef0d2e1754679405b80b6028c0318015007601cc6c280830baa3652039c01524b6018a02dc0730146018c00a803b258e242448a9191111a01f4a04862b00b60214003809910a62f9a042d6bb0366241202dd2c705fa016c857407d802a020c03e81310146018c00a803b0baa32a203ec3dd00e6028c0318015007601f489683ad17724e940708003296257da03ec015073a1a5c0d3407380c600940398059104e069a031c015010a02ec00c80630166010c48580bb0032179403f8171000e005405183ab10ea21840398623014e1c145f28d7b00fa329a05dc0152a8e028c3828fd88167062c00a40a3802a094c021890b00e6028c05981e71fd2047c70b84270402219a059c9850029028e00a8253000e1a7c04180ad20b1005605980148103183400140559d96000a00ac0152766020200ac0150e0e037c1a080151b2e01540218115019233ea040c0150e0e01540218915111a01cc08a887511ba037c00381710fb603a438d878f07a203ec0ee85790c0e19540f180bb075a49acbb193ed01b61a2434e8425084e1c143528b53168a2c841f0927b20f1005634f805501021c1c07985ef008624544468b5b0206005405140f3810203cc0048a3681e7020406f801901e617ac09840f3800e02046b7801901021c1c02a8043022a218417e92b700b617ac5ad408181020162064c8610d3e0bf495b805b0e59020602a80df019205e4040878f01e5032643886230abe037c02a8043122a22343838d9701923adc315890923225d543859413184103260d981c107ca0f8c16889390a9e58ea02ac0df00b2069c2af8d990c461f9c12980c9020e1c1c56881171212464402a899d0cf9045e3f3855f2a121f94999411581be242c490804300b2069c2af8d990c461f9c12980c92b42041c33e95090c564d5c56f87ba820f188c3f3807b16864c4444a8187223250947e9821d0ebe198437d40c982e205e419780c9112a14c440788aa81c30c340ef814903c2049c096879508f5037e38280a7034e010c48a888d00e61a7c38380df000617bc5be8b5b12a6318c05180e1075a0f8c1f0891d232606d40db8639055e02ba070c39f1d5e0c340e7938a81bf029c1d485ef1581037619883a7196102fe76f903b02ea02f6008807681571e640e1409d8bca006204ac5cd0031003e04a800f01bd02566fb800f1a46403c0a140218ade3d4c996892102ba23147c38f32801f045404a80211c0a003c053811a801f02541cf8021001e38146ef91430ef602ac3dd8927111a027490b8df68157008404a839f1c0a027409f40958042003c1ee8e0519a61cc417e80951bbe450c3bd8d110f760b44490886110ea4adcaec81e704b209e49538bb4812b008400780951bee334c17e83dd0e62000c70280ab02822ed47418443216624844308875256e0a04aec40958c4602541d580d2812b188c52a855b1546034a010c021012a334a010c7b3017a02fc6a78020817f02f41ba8a550ab60c9c17081bd085d02f66fb85e31b8202f452a8009010d02f66fb85e324b6370200bc5d30031003e007857f000e305400b80bd14aa21fc05f81290aea334c398815d029d02f600780830281003e0078e050fb603841d58116801f377c09780bd001e334a05ec77b002e348c0038c1506ea0ec417e80bd0f7624844938875111a0df41f181b3025502f60038c1505fa005c69183b10c3a17cc315863d017a218443a831f063a57641be8107009207340ae81630c2220ac41b81f304ee137c52a40bd8c7a18ec00b8d2307621dec0038c15160a222449083e307c21ee407582af017a49a40ab8cbd024603746e041578c7a001c60a82fd002e348c1d8877b0be6058ca118573133e0c7c12c885f0e8a1fda097c01702ae348a07cc7e9025d037633180f8801f185c06e800e81bf02dc69140219c0a198c01080df01060dd45859387035603ca0accefd04ce0ac20a0c03b0499046e055813f1bee2c2c0a0809f14aa37dc0a0813f017e000c08d83e31112221c46291910f7a1eec38587472a025f1c2fc411b837237da04fc30d00c23e9404f800302ba383c0ac9232815737dc63e80ab19a6050408d40ab800e04fc6fb8c15015618bc84293f92bd6248449381e7050a21d42a08bb48157305409f83dd0006215430e857f0c56183c0ae80ab01ca4a6c0c98a5482af04fc6fb8ddf2572249c4469216827f0f743d98731076631f418683ad1bee2c2c09f8a55039e050a09fc3dd0f6604fc39840ab9bee348c60a862902ba2c2c0a78cd3073e05b40b48141000605641f082d102ae2ed405581d907f247b410a918324a105664448887118a46442fd41579a460a14af58c7d1d06110c859892110c2231491e831c829f348c072863525360a145da40f99bee189c010857922325d148fa811f182a)))) (q (q (ReplayFast.packedGroup 6 0x22e2ae854d012101ee00880bd02c500de0088ee1005e02f4007803700223b8401780bd001e178c008870701c100de38380de804305b4010402f852200ba010cee102e2008404780c7019e03440178161016e251a010c0a7073e05c403d8ee1006e00840c48161031a14e48be4037873e09c41ca83930ec25002010c17100420e7c0a6808b0332065c3fa8f13200200dc1ca817b021619dc0c680f10df202940d183e6811705c4045934502c1022e0df80d901fe04041cf808b057a44a2045c2bd072500860be8185031900460458083002205b41cf802080230e7c008802184da00841c9401182ba032c9928011020e18bc01085b511c62a0c8968169099e1c2c02294c90bf90046356801081971ab40079325019506060bf894682c305b40b8819080b7001c00d402980b64584014405f8076058a02ec13f0101016e02d8455004a285c58e816280b70094014805d0456016c3ac86d32126105437d405b8052009450b805b00be058422f84f92f4d058638c848480bf00a402e822b004a5df4849871908321b6202ec05b005201743ad875f0aee586a02ec025142e189c02d805f0a52104cbbe91d30076468c02e91db04a1017ea1c802880b711340048163089e130c014802505d2016c128822b228d016e227802526f500a677080570052016c0d8800f0012032a02dcee108a6119405d870901a5015e01481b300ae016c004844d0022041a02dc057005206cc0d88453020e119438480de80af00a402f8029089a06f400480570052016c0b0810c80b700a4226801080af00a402b8181089e113400781bd0e0a0024012805b023506f60048162830300a402fc13b0361015e02f800700ad017e1d9802902d214ec00a81b90301015e0149627023e210c00d4029805206f43f081c280532b0c3f094650f3a017c0d980270fc2001c01480990bae2fea014cee1005204246ea8de1248a210a014cee103920bec0e38d19005221840af80572c4d06f63f0879d004e3b8402f83310366001c8d181bd038207140e58c090131072e3bf8ee105f6012c0848dd51bc20ecc0dc889f0d7643c20e4cd251bf23c7c0af8cd4838f04e417d8ee106622a6c0af8ae4838b007c7018df51826348431882fb02725f6a0e0c043003e3b840e08d291bfa3c7c0af8cd88383005c68d80990272583c904912480bf48ac561805e837b0dc49a9405f836606f40e087e10f3a009c77081c5186e31fc63481b90706017a0e2c1bd0fc2010c0e1c55724121a320e0c02718ea010c2ab8224837b06cc9158c770fc21e742eb801e836f047c0dac015027e165a0d9c55f036624d490a91d90f12047c3f193fd1586001c30f8053036a012c00f804318d106d60258109003e010c5fd90451bc106ce02981b182d2010c007401988d200620d6c46b003106ae252801880eb01d400c41a7896200620cec5e70031066e24b8018832b11b400c41938bbe0062001c60f000506463088002831b184c001418b89be000a0c4c4e300050616272800282ff1944001416d82da000a0bec585000505ee2c3800282e31874001413f8c32000a08ac57f000503ee31481fc81e7009c13a40e99dc2274a042c7e7257501660b88dc2809f0e7c027401b803603ec770808502f6003c383870500b204540419325013203cc2f180e900760d4c09f417b9dc21a3c4e981150e12523c02c401b801a0e9402c87070e12003c00d811482d71f9c2ad97d2829304ac31581490c62217408441538b52409a07cc7050219027e1f78018813b1c1c06440618e0a044a020c2fd05f6027201ac035013100fe3c0803e8043010492d932504da0104053839d05d24b9c99a8203277a003c01d804f00c21c1408993e30006041c05d870b0041010699280a7001a01041e6823d19b90106003932504da029c1d680412076054a020c00d2dfa05a41ce800f0bee1a2c382810d020e02ec094877900c2000c038862f05f2027c020404f862a42c2006c00d02c2013c3ea40cb8e0a02ea027c0cb009e099c9db839a809f032c1d1804f276e153c16c94990dfe1a6c07c86290aa2139a065d3b705da1fa406540a182d6000a009c86110ea004a037c15701760454083810d0156044c08d86312bd6133403780a082f31c1c00740118e0a003e008800e82cb00440b24177802205fa071c01101c505d6008860282df004433841698022110a0b3c01108f9058e0088a5482b7004442b415780222a520a7c0112d4d052600896848287004463641418022330a09fc01117fd04be0088c948257004468e4129802235e208dc01118a9045e0088b82822b00445f641138022360a086c01119f1041e0088d928207004454340fb80222f4a079c011178d03a60088bf481c300445c840df80222eba06dc01116c1034e0088bbc819300444b440bf802234aa05dc0111b4102e60088cda8167004464240ab802232ba051c011169902760088c2a8137004465d40858022306a03bc011167901ce0088b9c80b3004459340438dce006200ac5790005004602c80432a8e00540088043270203149c2405b83ea451a021c0110012010c02d85ef1719016e00880091dc2041a021c01100120fec0898011808611940084043802a00440418b62802301cc02d807700220cf430080aa8023016c04e817100222e4c03987990e12274c6bd401180e605c4008804280b7) (q (ReplayFast.packedGroup 6 0x313202dc7e10005014e0ce8087009900568778002800b000c09f80150b2a10f401291e907ee5d8c002404fa29e000a022c0450093000c0138df90fc21c1c9048bb0808b067402640418c4e0094b22841c80770dbc001403186d6000a017d52d000500ae91580028043046404c401b9586000a00cc0190336069c78740199e1a06ac8ac40138c4e4054aeb85968023175c12a400f871a000a006c027000700340018ee101e5003600c801b1dc20044009800d001e000c0128705022602ec01d80aa80371f9c00980032412058a00cc01302c50036007800d01f2004e02d801300060024012896e80273b84007808300261c1c06940138006004c00d8025010605e4039802b05a21dec1d880090032003c0b5808502d206c4385868b0d8a1ee200dc00f0106008438380a28027000c0098d4f001a006c0074013801a003c009801b8e0e036a009c00d004204bc7708013015a000a00ccee1001a000c010805b0032006c018802f0012004c0a88ee10042016c00c801b006200bc00980030012009407d8e8302cd004e0098921001a000c012815700e218d405f92b9025500be017800d001e1c14020810c805f00bc00740418062006c770800f0e0a02ec01dc353020d00c600c8d4f000500be001802500c1006e0078021005e3a0c0018025028205a40ca8009003500be7708021001a055c1ea8003001a00941b98165028900660078707003100763bd87bb0c5618dc02a4019801a008402d8ee1001e000c01280e301b6028c03980d3037a00ac3bd8069035a006400e87bb0f7218ac31b863d055e01540ae949715da32f40f581f101d600ea015cd1101ca18ac31b815d00a90076490892710c221d444692b723ba41e455b96bb03d6012409082a9033e06a200dc705015500368078002800b005402e4003800e01040018163000a1c24770801b01a61a3c01781d7083e1aac05180db2dfa505c0f3817302d10016020800302c61a3c77080bb022e001c00d802f03ae1aac0ba810d03ce017a001c0410022014c0068031008200140018045021900161d5808d003a00ac9de93e302e20302001c0310082000c76f800f0e0a05c4041800500c6063a001c00300620104041806f009e063a037c06f009f1c14027406f822a020c0f382771dc2040c05d811b020e0ec403781690ef201dc00d82fd2536218cb3b8b15297e067c0dd82a90e1a02ba03bc795022a0c1410680f7024a028408e406f8d2a5bf477682592cee006a001c0070005018e08a806302fe01f2031c1710102062403e4003875e0cc41d580411dc2003400880310036119400785f70e0a02ec0b8808300de001408a88550c560204001818902ba4a6c43281e702b100c60068041002200c4029c045015500c60208ee1006202ec022c70508ca003a018c03100820044094814f0e0a0114007801b00a6030c76f804d02d2079cb5c90b2806301042f180630e0a003c029803080c7020c08340458e0a084c0074041800e006c0228079001a018c02080fb00fd010603180070036011403c800d00ee010407d812a808301040c9404580f200340318ee100f602cc0038045017d01ee03b8ee1008256d4045807b1d0605a2045c063008201e4006807706ea053c1d88193025501ee3bc8007003601e4006807700c601ec3dd8013124101ee07d814880f301dc02080e9127a003a03bc04101d2003c3838077033a038203bc3ab01ad018e03180d7075603a4007870700ed018e074800f0e0e018c03bc02f0145018e02080110136064c0984041808203a400780630e0e594a038c109182e050a031c0412a8e11ca020c0791dc201c40068011008202fc05c80b3000e011660b801a808303a400780710756035c03c8ee1001a00440ab8ea902d201143458557000e0ba4722972100361cfc3d380410e164d9449088ff00c615b4009809a80c7062c03192c3030101c6770807901d2003c7548169008a1a2c383802f01c2028c069816f00ee0bfc00396170036036c04780df00e249c40314079ac2e1e54074800f18521c1c77085571d5205a4345807b005e032407080a301b6038c06987790116006c17e862900f2410404780df00e204540c5818d014203da047cee101a600bc05187fd02ee3e9a045c0e9001e1c1c1ac8a5080f7001c1d580e90aae30a42fb82e9273607d4820873f01ce1bccb47405facee09f458a404f840a003a01dc12101e900de17d877d113d009601d807b009e54b401b81b1004a15dc4b9805f0c4a0da48fa9001074100dea96807b006e0084770900f06e6055c1ea913880bf01eca96805e80f7013ca96813a809f3fe4a968009018a058a01ecd1f243230d201bd22b006e5c7401b813b0aee00dc01e906f089a001c3ca93dd027a0ae201bc04f0f4e3f2c0278625006d013e9118fd3001e0084093812d006e043c24e809d20f900de087816280631c14384800f08ca037a017c0111dc200bc05e802182f2029c0088021012e01ea010c01101920e7c77080d3004200c429d808b06620c3401b808f2ad61f7c87e83ad05a6013c1ca923b02ba57e40ad408f802201ee0648ee100f5022e018801101be3b8406980210c5e036c03b866b03a500c60088ee101be034c010862f01b600c403b947f124a23640dc866c806300440648ee1017a058c06f808b006e55ac87e8009212600c400b923b00e5) (ReplayFast.packedGroup 6 0xc00c88ed00523c540d5915e8003001c04d813118ce376c04c92cd1baa580400080ed2c6652fc0668022806b00940058033001a3754383800f172d0076012800b1ff2002400e80b500660d0a016c0b90b290076042862700b60094053875b0b2e165480a80890052130c035400b810a016c012800b003a189c0169015006d00b6313805b014e1d6c2ca84bd005200b200ec00b010a016c0128627014e1d6c05085950b2e0104014801c805b054c8af401da2be40540a9401991da0062005c0b500660efc0198085063200b401a800b009218dc00e9089124221840aa80ee8017189c019805b02ba002c08f80378172165a01ac03300aa06d40ae811f001500ce02d971e805b18ac18c8025149e00b4019803c805b009452781312cea18ac18c8085005a1dec3dd8033924221840db80ee805b009402d804518f63fe40568df901a637f4009868b027200fc2d0902080373fe406387050179002e8438034800b0014000870b006200ac06080b7001a2682002c02b0e16016c35887b300150006003800500021c2c00d80b7001a01ec382808e8037016c19886b10f661c2c005c0bf0e761cf401982e100e601d48764005805e1ecc00283b306621ac4385805b0e7a263403980cf0265001600080070e1600bc00680b72eaa02642eb811101a10006005801b0d861aec000868b05f60cc43bc86b1005a1ed4199800511fe23042d78070800b016c0278569004a026c002856f027e0204032902e805b002c016892105f621ac017825f013500b6000800b0ef20bec34588ff10c2481c08f804f004a026c2b781b48017006c033800b00021a2c17d870d0e1e1de41d980392d8204d406c80510c56222447f85690b5601a405185c28037002c00082fb0e1a1c3c00d91e51d6200da00dc01b005a01fc04a8070805b000400d80430d160bec3bc80250136065436488e111ce23fc3fd85a30675006e00580010d160bec385802d00ae0eb41dc80b70e0a006c541806e800b026c2b7856b00fe06d400290150b42168c81740578ef20cdc435886f11fe23942b486c908ce015c2d0809a80cb40540da4057816618ac439404f80fe15ac038402d80021a2c17d87790d621c2c016807f0c4e02ac3ad859500ae3fac027402d805e026c2b588ff10d600b2005c70700030cc435887b30e160004032800d00b61cf439d82e100e6002c35d86c3011602fc019917900eb1ed403e8132806714a43a787ef0915002e00680650e161ecc02d873d00e60b8439d8097001600cc3da8eab21e500ce198807d21cd002e00680650e16000402d873d00e6021c04b800b0e1a1c3c359809103da07a404580bf0066026c029c0250176014a019c2fb0ef21ac42cf802d015221ac01990ed11fe01d431e85710ae603d2045c0b70e12022a048c2fb063a217c434802d00e300bc04d406580020194b60807123e2052c903407180020194b6083b31116411a032c3b310d621b4430888b2a6100063858001001a0304038400b801a0242000c2fb0e1e1de41d980c500ca000400580b12ea2583c43681f3111620dcbd683e0818b1c2c06b80c501460ecc17d870d0e1e1de401c91e52d821b0409a80d90c56014444488ff0ad2170a028c3e300a20f8206bc2fb0e1a1c3c3bc870b01ad03660e9805127f1035e00683b30182256c01c9202818b00340608b9880d30bec04d83b30e1a1c3c3bc870b0e0e01a435d8337007203044a4406981361de41d987070d160bec385806907c2222443088ff063e15a408f81230182589c5c340698e1a026c3bc83b30e0e1c3c01b806700725b0402882fb07c62224430814b063d01460d0805080731fec436892711161eec1f1803907c100de34582fb07661de401b833710e60694437886d11ca222c36483e100d2014205ac0890c4e165c3ad80aa8113189c0c3804e802b090c00a408784960052039c23f002900c600a80310e0a1c1c02d8089165e01cc8938b3680e70054018870701121c1459780730e1602dc0434073802a1c1c018808900e606e402e8b3b0ef21c14597805b2c66024c5944089802a016c018869f011202d40624089802a030438f82e900621c143d980d700fa022206bc01500ba0304385803101aa314c60f87792c6606e40418c4e81ab016c05a408980b60e7413680891c1e060c1c940cd84360abc61140238d16276c06681ef05f61df4011806700d25d4443788e50d421b22011c0eb0046276a066c52529a62484491886110da481c0a396c08153123c06680a881a3175c5f34081a046460404040c781a2031c62b40d38a6a189c0128491252215ec2ca401b803625ea01ec01b0079034600d80dc819f006c9e240cb80360ca2064c01b0655031e00d83a6800724d400140c58036426a061c79d0005030641f8002817f035400140bd80362b9205dd215000502e6a328002816f3ba400140b3a972000a057d6d7000502b68f480028157488400140a7a3ee000a052c7e30005028e3c3800281431e14001409d8036346a04dc01b021101fe00d807e812f006c5174091803628a2047c01b1795023600d8cf68117006c67a408580360f5203ec01b07b101ee00d8bd080f3006c6904077803630e2039c01b165501c600d8b5c80df006c5a94063803634a2030c01b1925017e001921501f901768b08002804f000c3f0802718ba1c1c3828b31016a))) (q (ReplayFast.packedGroup 4 0x674008c0010012003c770805b0006030c008809b000a36b42f18ddb2a8e20d2008c00100b6030c01d8010802b0004002807e8013003c02d800d0006030c77080010012001402c85d11bc1003e00780010056003462e805b01861744634400f800200ac0138017001e0ba400a855f0339005600080ab01463b8448f80af0029005e05580a30e0e00ac2e88b32802b1c14015803118ad0016002806c8007000c01780148007005c05d8002802f00bc00980158002026400a85e317dd00562eb809880270294061803a80170ecc903885f10c24644434888929a651fcb6083e107c6001429282af035e03ac02387108013000403f85d10135000e000819d00962fba000c00100b6057a000cee1005602d400185d70001000e01280010cc6000c52781b5202a016c05680d3010a026c064801f134a06e400a908b21061afc839400380060004042802500260024843800b1349002600180090035002e313805b098600b2001c05b004a029c0508003013e021c3a1400380b6029c313875b0b2a00043318085004a5ba40148105002e0322000c001019602d4019800b004a000c476901500b6029c3ad88ab005204da005c001019602d4019805b004a029c001875b202a22ac01484c3026d000605a800d00ba00d4012801d0016021400f97990002) (q (ReplayFast.packedGroup 3 0xbc00b801e800700140038002800b003418c800500160174008400b86320014382870700ba006406a80148003003404e8df5000600040058030802f001c0024009800e003402e819d1dc2001400780110012000c015801700da1c2c0608707002900060008020803300046bb40178002317a00ac001171d00460008dbe801f00046e3400980b60024049805d0002016c03f800500060184770802b00c601dcaf9885f10d234f4061809a8013002402e80050e0a0232004c00500ba01e2002c003001e00240088005012a000477080150e0e2e4c04185d700990016008800f0006005c000807f1dc200140298dac802f) (ReplayFast.packedGroup 1 0xba005c00380090026000c77080010006003c6fe85d100bd000e00185cb00ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38760 : (runProg 6 (evenMask 217) (s38760,get4 s38760 0) p38760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h64 h78 h79 h84 h108 h116 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R Z7205 u28 28),(R u1 Z3 1)⟩,⟨(R u84 Z901 84),Z4400,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1654,Z5389,Z1654,Z1654⟩,⟨(R Z2321 u61 61),Z5855,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3610,(R (R Z7451 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1083 54),Z4532,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1797,Z5501,Z1797,Z1797⟩,⟨(R Z2503 u108 108),(R Z6526 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u71 Z369 71),Z3837,(R Z7643 u28 28),(R u71 Z369 71)⟩,⟨(R u57 Z1253 57),Z4674,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1961,Z5611,Z1961,Z1961⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6839 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z686 78),Z4272,Z7841,(R u78 Z686 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5263,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2123 121),Z5720,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z6950,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3425,Z7258,(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z4436,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1703 65),Z5421,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2388 126),Z6018,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u78 Z288 78),Z3649,(R Z7502 u28 28),(R u78 Z288 78)⟩,⟨(R Z1126 u118 118),Z4567,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1825,Z5527,Z1825,Z1825⟩,⟨(R u54 Z2573 54),(R Z6646 u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u12 Z443 12),Z3882,(R (R Z7695 u28 28) u116 116),(R u12 Z443 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5197,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1995 7),Z5638,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2856 120),Z6864,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z710 7),Z4306,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1539 126),Z5285,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2191 44),Z5752,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3120 u108 108),Z6981,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z7320,(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),Z4468,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1743,Z5445,Z1743,Z1743⟩,⟨Z2426,Z6138,Z2426,Z2426⟩⟩,⟨⟨(R u7 Z315 7),Z3718,Z7552,(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z4602,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1851,Z5554,Z1851,Z1851⟩,⟨Z2626,Z6755,Z2626,Z2626⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4211,(R Z7748 u28 28),(R (R Z541 u76 76) u79 79)⟩,⟨Z1370,Z5222,Z1370,Z1370⟩,⟨(R Z2051 u56 56),Z5666,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6889,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u78 Z799 78),Z4334,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1581,Z5320,Z1581,Z1581⟩,⟨(R Z2237 u108 108),Z5777,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3244,Z7022,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R Z7359 u28 28),(R u65 Z71 65)⟩,⟨(R Z1048 u53 53),Z4494,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1762,Z5471,Z1762,Z1762⟩,⟨(R Z2453 u79 79),Z6378,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u7 Z337 7),Z3786,(R Z7596 u28 28),(R u7 Z337 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z4646,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u117 Z1909 117),Z5589,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2664 u116 116),Z6790,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z620 u14 14),Z4232,Z7782,(R Z620 u14 14)⟩,⟨Z1421,Z5245,Z1421,Z1421⟩,⟨Z2074,Z5692,Z2074,Z2074⟩,⟨(R u121 Z2962 121),Z6918,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4368,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5361,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2254 44),Z5806,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7131 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3372,Z7220,(R u1 Z7 1)⟩,⟨(R u84 Z905 84),Z4415,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1658,Z5396,Z1658,Z1658⟩,⟨Z2336,Z5954,Z2336,Z2336⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3615,Z7458,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1095 54),Z4546,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1813,Z5510,Z1813,Z1813⟩,⟨Z2507,(R Z6546 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z398 1),Z3858,(R (R Z7650 u28 28) u116 116),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z4687,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1973 u118 118),Z5618,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6843 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u78 Z691 78),Z4280,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1485,Z5269,Z1485,Z1485⟩,⟨Z2131,Z5726,Z2131,Z2131⟩,⟨(R u121 Z3048 121),Z6959,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3443,Z7267,(R u65 Z27 65)⟩,⟨(R u84 Z945 84),Z4445,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1718,Z5426,Z1718,Z1718⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6046,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨Z292,Z3670,Z7509,Z292⟩,⟨(R u7 Z1132 7),Z4582,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z1829 44),Z5533,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6713,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z476,Z3955,Z7712,Z476⟩,⟨Z1336,Z5208,Z1336,Z1336⟩,⟨(R u71 Z2010 71),Z5646,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2860 120),Z6869,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z719 7),Z4312,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5291,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u44 Z2198 44),Z5756,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3203 126),(R Z6995 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,Z7332,(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),Z4477,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1750,Z5452,Z1750,Z1750⟩,⟨Z2430,(R Z6226 u116 116),Z2430,Z2430⟩⟩,⟨⟨(R u71 Z319 71),Z3738,(R Z7568 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z4615,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5564,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2637,Z6759,Z2637,Z2637⟩⟩,⟨⟨(R u12 Z548 12),Z4217,(R Z7753 u28 28),(R u12 Z548 12)⟩,⟨Z1375,Z5227,Z1375,Z1375⟩,⟨(R Z2056 u56 56),Z5673,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2941 57),Z6893,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z811,Z4342,Z811,Z811⟩,⟨Z1588,Z5340,Z1588,Z1588⟩,⟨Z2241,Z5788,Z2241,Z2241⟩,⟨Z3255,Z7035,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3572,Z7383,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,Z4510,Z1054,Z1054⟩,⟨Z1767,Z5475,Z1767,Z1767⟩,⟨Z2463,Z6418,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z341 7),Z3795,Z7606,(R u7 Z341 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z4651,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1924,Z5596,Z1924,Z1924⟩,⟨Z2674,Z6806,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z631 78),Z4248,Z7798,(R u78 Z631 78)⟩,⟨Z1427,Z5249,Z1427,Z1427⟩,⟨Z2083,Z5700,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6922 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z869,Z4375,Z869,Z869⟩,⟨Z1638,Z5365,Z1638,Z1638⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5821,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7156 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3378,Z7232,(R u1 Z13 1)⟩,⟨Z909,Z4420,Z909,Z909⟩,⟨(R u1 Z1672 1),Z5402,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2345 u125 125),Z5974,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z247,Z3632,(R Z7472 u116 116),Z247⟩,⟨Z1105,Z4554,Z1105,Z1105⟩,⟨Z1817,Z5515,Z1817,Z1817⟩,⟨(R u121 Z2541 121),Z6590,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3862,Z7667,(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z4703,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1977,Z5624,Z1977,Z1977⟩,⟨(R (R Z2848 u53 53) u56 56),Z6850,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u78 Z696 78),Z4286,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1496 u125 125),Z5275,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2171,Z5733,Z2171,Z2171⟩,⟨(R u121 Z3058 121),Z6968,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3449,Z7278,(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z4450,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1729,Z5433,Z1729,Z1729⟩,⟨Z2407,Z6070,Z2407,Z2407⟩⟩,⟨⟨(R u7 Z303 7),Z3691,Z7516,(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),Z4587,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z1833 44),Z5541,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2613,Z6724,Z2613,Z2613⟩⟩,⟨⟨Z486,Z4199,(R Z7734 u28 28),Z486⟩,⟨Z1341,Z5212,Z1341,Z1341⟩,⟨(R u71 Z2018 71),Z5655,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2866 117),Z6875,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z725 7),Z4319,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,Z5297,Z1557,Z1557⟩,⟨Z2226,Z5762,Z2226,Z2226⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7002,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,Z7338,(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4482,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1754,Z5458,Z1754,Z1754⟩,⟨Z2438,(R Z6310 u28 28),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z326 71),Z3752,Z7582,(R u71 Z326 71)⟩,⟨Z1182,Z4620,Z1182,Z1182⟩,⟨Z1893,Z5571,Z1893,Z1893⟩,⟨Z2656,(R Z6769 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z4223,(R Z7758 u28 28),(R u44 (R u12 Z555 12) 44)⟩,⟨Z1385,Z5235,Z1385,Z1385⟩,⟨(R u120 Z2062 120),Z5679,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2949 121),Z6898,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z828 1),Z4348,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1597,Z5346,Z1597,Z1597⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5794,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R Z3259 u125 125),Z7062,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3579,(R Z7413 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1064 117),Z4519,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1787,Z5481,Z1787,Z1787⟩,⟨Z2484,Z6446,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z361 71),Z3821,(R Z7621 u116 116),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),Z4656,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1937,Z5600,Z1937,Z1937⟩,⟨(R (R Z2692 u20 20) u56 56),Z6812,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R Z651 u79 79),Z4255,(R Z7815 u116 116),(R Z651 u79 79)⟩,⟨(R u84 Z1438 84),Z5253,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2097 57),Z5709,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),Z6929,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z884,Z4386,Z884,Z884⟩,⟨Z1643,Z5375,Z1643,Z1643⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5827,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3321,Z7176,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R Z7250 u28 28),(R u1 Z18 1)⟩,⟨Z932,Z4427,Z932,Z932⟩,⟨(R u65 Z1695 65),Z5411,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2380 126),Z5998,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R Z271 u14 14),Z3642,(R Z7491 u28 28),(R Z271 u14 14)⟩,⟨Z1114,Z4561,Z1114,Z1114⟩,⟨Z1821,Z5522,Z1821,Z1821⟩,⟨(R u121 Z2548 121),Z6618,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3868,Z7677,(R u65 Z430 65)⟩,⟨Z1288,Z4730,Z1288,Z1288⟩,⟨(R u7 Z1987 7),Z5632,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6858,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u78 Z702 78),Z4291,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u126 Z1530 126),Z5279,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2186 u108 108),Z5741,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3071,Z6975,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z7301,Z35⟩,⟨(R u84 Z997 84),Z4463,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1738,Z5438,Z1738,Z1738⟩,⟨Z2415,(R Z6094 u116 116),Z2415,Z2415⟩⟩,⟨⟨(R u7 Z308 7),Z3708,(R Z7525 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),Z4595,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1837,Z5545,Z1837,Z1837⟩,⟨Z2619,Z6742,Z2619,Z2619⟩⟩,⟨⟨(R u12 Z503 12),Z4204,(R (R Z7739 u28 28) u116 116),(R u12 Z503 12)⟩,⟨(R Z1364 u28 28),Z5216,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u71 Z2023 71),Z5661,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2924 120),Z6885,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u12 Z777 12),Z4326,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1566,Z5305,Z1566,Z1566⟩,⟨Z2233,Z5769,Z2233,Z2233⟩,⟨(R (R Z3233 u61 61) u64 64),Z7010,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3548,Z7347,(R u65 Z67 65)⟩,⟨Z1023,Z4489,Z1023,Z1023⟩,⟨Z1758,Z5465,Z1758,Z1758⟩,⟨(R Z2449 u79 79),Z6338,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3762,(R Z7591 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1206 u56 56),Z4627,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1899,Z5580,Z1899,Z1899⟩,⟨(R Z2660 u116 116),(R Z6783 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z4228,Z7769,(R u44 (R u12 Z564 12) 44)⟩,⟨Z1390,Z5239,Z1390,Z1390⟩,⟨Z2069,Z5686,Z2069,Z2069⟩,⟨(R u121 Z2955 121),Z6908,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4363,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1604 u79 79),Z5354,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u44 Z2250 44),Z5800,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3291 126),Z7101,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3595,Z7428,(R u84 Z183 84)⟩,⟨Z1077,Z4526,Z1077,Z1077⟩,⟨Z1791,Z5492,Z1791,Z1791⟩,⟨Z2495,(R Z6486 u116 116),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z365 71),Z3825,Z7636,(R u71 Z365 71)⟩,⟨Z1235,Z4668,Z1235,Z1235⟩,⟨Z1951,Z5606,Z1951,Z1951⟩,⟨(R u117 Z2764 117),Z6818,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u78 Z682 78),Z4264,(R Z7830 u116 116),(R u78 Z682 78)⟩,⟨Z1464,Z5259,Z1464,Z1464⟩,⟨(R u121 Z2115 121),Z5715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),(R Z6936 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u84 Z894 84),Z4392,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1650,Z5383,Z1650,Z1650⟩,⟨(R (R Z2316 u46 46) u61 61),Z5842,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3333,Z7196,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z7209,(R u1 Z4 1)⟩,⟨(R u84 Z902 84),Z4403,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1655,Z5390,Z1655,Z1655⟩,⟨Z2323,Z5856,Z2323,Z2323⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3611,Z7454,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z4534,Z1088,Z1088⟩,⟨Z1799,Z5502,Z1799,Z1799⟩,⟨Z2504,(R Z6534 u28 28),Z2504,Z2504⟩⟩,⟨⟨(R u71 Z370 71),Z3840,(R Z7646 u28 28),(R u71 Z370 71)⟩,⟨(R u57 Z1254 57),Z4675,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1963,Z5615,Z1963,Z1963⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6840 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u78 Z687 78),Z4275,(R Z7852 u116 116),(R u78 Z687 78)⟩,⟨Z1475,Z5266,Z1475,Z1475⟩,⟨(R u121 Z2125 121),Z5723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3045 121),Z6953,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3427,Z7259,(R u65 Z23 65)⟩,⟨(R Z942 u20 20),Z4439,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1704 65),Z5422,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6022 u116 116),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨Z289,Z3651,Z7503,Z289⟩,⟨(R Z1127 u118 118),Z4568,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u44 Z1826 44),Z5530,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2576,Z6650,Z2576,Z2576⟩⟩,⟨⟨(R u12 Z456 12),Z3883,Z7699,(R u12 Z456 12)⟩,⟨Z1326,Z5200,Z1326,Z1326⟩,⟨(R u7 Z1996 7),Z5641,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2857 120),Z6866,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z713 7),Z4307,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1541 126),Z5286,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2193 44),Z5753,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6983,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R Z7322 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),Z4470,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1744,Z5447,Z1744,Z1744⟩,⟨Z2427,(R Z6162 u116 116),Z2427,Z2427⟩⟩,⟨⟨(R u7 Z316 7),Z3733,(R Z7555 u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z4603,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1857,Z5557,Z1857,Z1857⟩,⟨Z2632,Z6756,Z2632,Z2632⟩⟩,⟨⟨(R Z543 u76 76),Z4212,(R Z7749 u28 28),(R Z543 u76 76)⟩,⟨Z1372,Z5223,Z1372,Z1372⟩,⟨Z2052,Z5667,Z2052,Z2052⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6890,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z800 78),Z4336,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1583,Z5328,Z1583,Z1583⟩,⟨(R Z2238 u108 108),Z5778,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3245,Z7024,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3566,(R (R Z7360 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),Z4495,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1763,Z5472,Z1763,Z1763⟩,⟨Z2454,(R Z6394 u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z338 7),Z3787,Z7598,(R u7 Z338 7)⟩,⟨(R u120 Z1217 120),Z4647,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u117 Z1911 117),Z5591,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2665,(R Z6791 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R Z621 u14 14),Z4235,(R Z7785 u116 116),(R Z621 u14 14)⟩,⟨(R u84 Z1422 84),Z5246,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u120 Z2075 120),Z5693,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2963 121),Z6919,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z856 65),Z4371,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5362,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5810,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u126 Z3302 126),Z7139,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3373,Z7221,(R u1 Z10 1)⟩,⟨(R u84 Z906 84),Z4416,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1659,Z5397,Z1659,Z1659⟩,⟨Z2339,Z5958,Z2339,Z2339⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3616,(R Z7459 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),Z4547,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1814,Z5511,Z1814,Z1814⟩,⟨(R u57 Z2509 57),(R Z6550 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3859,Z7654,(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z4688,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1974 u118 118),Z5619,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2825,(R (R Z6846 u28 28) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u78 Z692 78),Z4283,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1487,Z5270,Z1487,Z1487⟩,⟨Z2136,Z5730,Z2136,Z2136⟩,⟨(R u121 Z3055 121),(R Z6961 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3445,Z7272,(R u65 Z28 65)⟩,⟨(R u84 Z947 84),Z4446,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1723,Z5429,Z1723,Z1723⟩,⟨Z2401,Z6054,Z2401,Z2401⟩⟩,⟨⟨(R u78 Z293 78),Z3675,(R Z7510 u116 116),(R u78 Z293 78)⟩,⟨(R u7 Z1135 7),Z4583,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1830,Z5534,Z1830,Z1830⟩,⟨(R (R Z2608 u116 116) u118 118),Z6719,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u78 Z483 78),Z4191,Z7718,(R u78 Z483 78)⟩,⟨Z1337,Z5209,Z1337,Z1337⟩,⟨(R u71 Z2012 71),Z5652,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2862 117),Z6871,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z720 7),Z4314,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5292,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2202,Z5759,Z2202,Z2202⟩,⟨(R u126 Z3205 126),(R Z6996 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,Z7334,(R u1 Z44 1)⟩,⟨(R u84 Z1013 84),Z4478,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1751,Z5453,Z1751,Z1751⟩,⟨Z2432,Z6246,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z321 71),Z3739,Z7569,(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z4616,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5566,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2651,Z6761,Z2651,Z2651⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z4219,(R Z7754 u28 28),(R u44 (R u12 Z550 12) 44)⟩,⟨Z1377,Z5228,Z1377,Z1377⟩,⟨Z2057,Z5674,Z2057,Z2057⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4343,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1590,Z5341,Z1590,Z1590⟩,⟨(R u44 Z2243 44),Z5789,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3256,(R Z7043 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3574,Z7385,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1056 117),Z4511,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1770,Z5476,Z1770,Z1770⟩,⟨(R u44 Z2472 44),Z6422,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u7 Z342 7),Z3799,Z7609,(R u7 Z342 7)⟩,⟨Z1222,Z4652,Z1222,Z1222⟩,⟨Z1925,Z5597,Z1925,Z1925⟩,⟨Z2680,(R Z6808 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z632 78),Z4251,Z7800,(R u78 Z632 78)⟩,⟨(R u84 Z1429 84),Z5250,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2086 57),Z5701,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6923,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z873,Z4379,Z873,Z873⟩,⟨Z1639,Z5366,Z1639,Z1639⟩,⟨(R u44 Z2259 44),Z5822,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 Z3306 126),Z7158,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3380,Z7235,(R u1 Z14 1)⟩,⟨Z910,Z4422,Z910,Z910⟩,⟨(R u65 Z1689 65),Z5403,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2346 u125 125),Z5986,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R Z268 u14 14),Z3633,Z7474,(R Z268 u14 14)⟩,⟨Z1107,Z4555,Z1107,Z1107⟩,⟨Z1818,Z5516,Z1818,Z1818⟩,⟨(R u121 Z2542 121),(R Z6594 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3863,Z7673,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z4704,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1981 7),Z5625,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6853,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u78 Z699 78),Z4287,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1497 u125 125),Z5276,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2180,Z5736,Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z6971,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R Z7281 u116 116),(R u65 Z32 65)⟩,⟨Z958,Z4451,Z958,Z958⟩,⟨Z1734,Z5434,Z1734,Z1734⟩,⟨Z2409,Z6074,Z2409,Z2409⟩⟩,⟨⟨(R u7 Z304 7),Z3692,Z7519,(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z4590,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1834,Z5542,Z1834,Z1834⟩,⟨Z2614,Z6725,Z2614,Z2614⟩⟩,⟨⟨(R Z490 u76 76),Z4200,(R Z7735 u28 28),(R Z490 u76 76)⟩,⟨Z1358,Z5213,Z1358,Z1358⟩,⟨(R u71 Z2019 71),Z5656,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2912 120),(R Z6876 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z758,Z4320,Z758,Z758⟩,⟨Z1560,Z5298,Z1560,Z1560⟩,⟨Z2228,Z5766,Z2228,Z2228⟩,⟨Z3211,Z7003,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,Z7340,(R u65 Z64 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4485,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1755,Z5459,Z1755,Z1755⟩,⟨Z2439,Z6314,Z2439,Z2439⟩⟩,⟨⟨(R u71 Z328 71),Z3754,(R Z7588 u28 28),(R u71 Z328 71)⟩,⟨Z1184,Z4621,Z1184,Z1184⟩,⟨(R Z1894 u53 53),Z5575,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2657,Z6770,Z2657,Z2657⟩⟩,⟨⟨(R u12 Z557 12),Z4225,(R (R Z7761 u28 28) u116 116),(R u12 Z557 12)⟩,⟨Z1386,Z5236,Z1386,Z1386⟩,⟨(R u120 Z2064 120),Z5681,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2951 121),(R Z6899 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z830 1),Z4351,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1600 u79 79),Z5350,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u44 Z2247 44),Z5795,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3260 u125 125),Z7076,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z7414,Z141⟩,⟨(R u117 Z1067 117),Z4520,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1788,Z5482,Z1788,Z1788⟩,⟨Z2488,Z6450,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z362 71),Z3822,(R Z7630 u116 116),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4665,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u54 Z1940 54),Z5601,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u117 Z2757 117),Z6815,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u78 Z679 78),Z4256,Z7818,(R u78 Z679 78)⟩,⟨(R Z1443 u76 76),Z5256,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u57 Z2099 57),Z5710,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),(R Z6930 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z887 u20 20),Z4387,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1644,Z5376,Z1644,Z1644⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨Z3322,Z7182,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,(R Z7251 u28 28),(R u65 Z19 65)⟩,⟨Z935,Z4431,Z935,Z935⟩,⟨(R u65 Z1698 65),Z5417,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2382 126),Z6002,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R Z272 u14 14),Z3644,Z7492,(R Z272 u14 14)⟩,⟨Z1119,Z4562,Z1119,Z1119⟩,⟨Z1822,Z5523,Z1822,Z1822⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6622 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3875,(R Z7688 u28 28),(R u65 Z431 65)⟩,⟨Z1296,Z4731,Z1296,Z1296⟩,⟨(R u7 Z1990 7),Z5633,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6860,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u78 Z703 78),Z4292,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u126 Z1533 126),Z5280,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2187,Z5742,Z2187,Z2187⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6976,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,Z7308,(R u1 Z36 1)⟩,⟨(R u84 Z998 84),Z4464,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1739,Z5441,Z1739,Z1739⟩,⟨Z2418,Z6114,Z2418,Z2418⟩⟩,⟨⟨(R u7 Z309 7),Z3710,(R Z7526 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),Z4596,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z1838 44),Z5549,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2620,Z6743,Z2620,Z2620⟩⟩,⟨⟨Z519,Z4205,(R Z7742 u28 28),Z519⟩,⟨(R Z1365 u28 28),Z5217,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2030,Z5662,Z2030,Z2030⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6886,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z778,Z4327,Z778,Z778⟩,⟨Z1574,Z5306,Z1574,Z1574⟩,⟨Z2234,Z5772,Z2234,Z2234⟩,⟨(R (R Z3234 u61 61) u64 64),Z7016,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R Z7355 u28 28),(R u65 Z68 65)⟩,⟨Z1044,Z4490,Z1044,Z1044⟩,⟨Z1759,Z5466,Z1759,Z1759⟩,⟨(R Z2450 u79 79),(R Z6342 u116 116),(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨Z334,Z3763,(R Z7592 u28 28),Z334⟩,⟨(R (R Z1207 u20 20) u56 56),Z4631,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u117 Z1900 117),Z5586,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2661 u116 116),Z6784,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4229,Z7770,(R (R u12 Z567 12) u28 28)⟩,⟨Z1391,Z5240,Z1391,Z1391⟩,⟨(R u120 Z2070 120),Z5687,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2956 121),Z6911,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z847 65),Z4364,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1605 u79 79),Z5356,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5801,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7108 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3596,Z7438,(R u84 Z186 84)⟩,⟨Z1079,Z4527,Z1079,Z1079⟩,⟨Z1793,Z5493,Z1793,Z1793⟩,⟨Z2500,Z6498,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z366 71),Z3830,Z7637,(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),Z4670,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1952,Z5607,Z1952,Z1952⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6820,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z683 78),Z4266,Z7831,(R u78 Z683 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5260,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2117 121),Z5716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3030 57),Z6940,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z895,Z4394,Z895,Z895⟩,⟨Z1651,Z5384,Z1651,Z1651⟩,⟨(R (R Z2318 u46 46) u61 61),Z5845,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,Z7199,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,(R Z7217 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),Z4404,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1656,Z5391,Z1656,Z1656⟩,⟨Z2332,Z5862,Z2332,Z2332⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3613,Z7455,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1089 54),Z4535,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1805,Z5508,Z1805,Z1805⟩,⟨(R Z2505 u108 108),(R Z6538 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z387,Z3841,(R Z7647 u28 28),Z387⟩,⟨(R u121 Z1265 121),Z4685,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1965,Z5616,Z1965,Z1965⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6841 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u78 Z689 78),Z4278,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1481,Z5267,Z1481,Z1481⟩,⟨(R u121 Z2126 121),Z5724,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z6956,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3428,Z7262,(R u65 Z24 65)⟩,⟨Z943,Z4442,Z943,Z943⟩,⟨Z1706,Z5424,Z1706,Z1706⟩,⟨(R u126 Z2391 126),Z6030,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u78 Z290 78),Z3661,Z7505,(R u78 Z290 78)⟩,⟨(R Z1128 u118 118),Z4571,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u44 Z1827 44),Z5531,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2584 u58 58),(R Z6682 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u78 Z472 78),Z3885,(R Z7703 u116 116),(R u78 Z472 78)⟩,⟨Z1328,Z5201,Z1328,Z1328⟩,⟨(R u7 Z1997 7),Z5642,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2858 120),(R Z6867 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z714 7),Z4308,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5287,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u44 Z2194 44),Z5754,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3200 126),Z6986,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z7323,(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),Z4474,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1746,Z5448,Z1746,Z1746⟩,⟨Z2428,(R Z6194 u28 28),Z2428,Z2428⟩⟩,⟨⟨(R u7 Z317 7),Z3735,Z7556,(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z4604,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5558,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2634,Z6757,Z2634,Z2634⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4215,(R Z7751 u28 28),(R (R Z544 u76 76) u79 79)⟩,⟨Z1373,Z5224,Z1373,Z1373⟩,⟨(R Z2053 u56 56),Z5670,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2939 57),(R Z6891 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z804,Z4339,Z804,Z804⟩,⟨Z1584,Z5333,Z1584,Z1584⟩,⟨(R Z2239 u108 108),Z5781,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3246,(R Z7025 u116 116),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3568,Z7364,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z4506,Z1051,Z1051⟩,⟨Z1764,Z5473,Z1764,Z1764⟩,⟨(R u44 Z2459 44),Z6406,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u7 Z339 7),Z3789,Z7599,(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),Z4648,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u117 Z1914 117),Z5592,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2668,Z6794,Z2668,Z2668⟩⟩,⟨⟨(R Z623 u14 14),Z4246,Z7788,(R Z623 u14 14)⟩,⟨Z1424,Z5247,Z1424,Z1424⟩,⟨(R u120 Z2076 120),Z5696,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6920,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z859,Z4372,Z859,Z859⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5363,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2256 44),Z5816,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 Z3303 126),Z7152,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3375,Z7224,(R u1 Z11 1)⟩,⟨Z907,Z4418,Z907,Z907⟩,⟨(R u1 Z1663 1),Z5398,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2342 u125 125),Z5962,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3619,Z7462,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z4548,Z1103,Z1103⟩,⟨Z1815,Z5512,Z1815,Z1815⟩,⟨(R u121 Z2535 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3860,(R Z7658 u116 116),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z4691,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1975 u118 118),Z5620,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2842,Z6848,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z693 78),Z4284,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1490,Z5271,Z1490,Z1490⟩,⟨(R u44 Z2151 44),Z5731,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z3056 121),Z6962,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3446,Z7273,(R u65 Z29 65)⟩,⟨(R u84 Z948 84),Z4447,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1724,Z5431,Z1724,Z1724⟩,⟨Z2402,Z6058,Z2402,Z2402⟩⟩,⟨⟨Z296,Z3689,Z7511,Z296⟩,⟨(R u7 Z1137 7),Z4584,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1831,Z5535,Z1831,Z1831⟩,⟨(R Z2611 u118 118),(R Z6721 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u78 Z484 78),Z4195,(R Z7721 u116 116),(R u78 Z484 78)⟩,⟨Z1339,Z5210,Z1339,Z1339⟩,⟨(R u71 Z2013 71),Z5653,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2863 117),(R Z6872 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z722 7),Z4315,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z5293,Z1553,Z1553⟩,⟨Z2207,Z5760,Z2207,Z2207⟩,⟨(R u126 Z3206 126),(R Z6998 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,Z7336,(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),Z4479,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1752,Z5454,Z1752,Z1752⟩,⟨Z2433,Z6270,Z2433,Z2433⟩⟩,⟨⟨(R u71 Z322 71),Z3741,Z7572,(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z4618,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5567,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2652,(R Z6762 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u12 Z551 12),Z4220,(R Z7756 u28 28),(R u12 Z551 12)⟩,⟨Z1379,Z5233,Z1379,Z1379⟩,⟨(R u120 Z2059 120),Z5675,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4346,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1592,Z5344,Z1592,Z1592⟩,⟨(R u44 Z2244 44),Z5790,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3257,Z7047,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3575,(R Z7386 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1058 117),Z4515,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1773,Z5479,Z1773,Z1773⟩,⟨(R (R Z2478 u46 46) u64 64),Z6426,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3800,Z7615,(R u7 Z343 7)⟩,⟨(R u120 Z1223 120),Z4654,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1928,Z5598,Z1928,Z1928⟩,⟨(R (R Z2689 u20 20) u56 56),Z6809,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u78 Z635 78),Z4252,(R Z7801 u116 116),(R u78 Z635 78)⟩,⟨(R u84 Z1431 84),Z5251,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2089 57),Z5707,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6925,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z881,Z4382,Z881,Z881⟩,⟨Z1640,Z5371,Z1640,Z1640⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5823,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3318,Z7160,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,Z7242,(R u1 Z15 1)⟩,⟨Z915,Z4424,Z915,Z915⟩,⟨(R u65 Z1692 65),Z5406,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),(R Z5990 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z269 u14 14),Z3635,(R Z7477 u116 116),(R Z269 u14 14)⟩,⟨Z1108,Z4556,Z1108,Z1108⟩,⟨Z1819,Z5519,Z1819,Z1819⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6602,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3864,Z7675,(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z4707,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1984 7),Z5626,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2850 u56 56),(R Z6854 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u78 Z700 78),Z4288,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1498 u125 125),Z5277,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2183 u108 108),Z5737,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z3060 121),(R Z6972 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,Z7295,(R u65 Z33 65)⟩,⟨Z961,Z4452,Z961,Z961⟩,⟨Z1735,Z5436,Z1735,Z1735⟩,⟨Z2411,Z6078,Z2411,Z2411⟩⟩,⟨⟨(R u7 Z305 7),Z3694,(R Z7520 u116 116),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z4591,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z1835 44),Z5543,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2616,(R Z6738 u28 28),Z2616,Z2616⟩⟩,⟨⟨Z493,Z4202,(R Z7736 u28 28),Z493⟩,⟨(R Z1362 u28 28),Z5214,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u71 Z2021 71),Z5657,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2913 120),(R Z6883 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u12 Z764 12),Z4322,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1563,Z5301,Z1563,Z1563⟩,⟨Z2230,Z5767,Z2230,Z2230⟩,⟨Z3231,Z7006,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R Z7341 u116 116),(R u65 Z65 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4486,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨Z2441,Z6318,Z2441,Z2441⟩⟩,⟨⟨(R u71 Z329 71),Z3756,(R Z7589 u28 28),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),Z4623,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1895 u53 53),Z5576,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2658,Z6772,Z2658,Z2658⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z4226,(R (R Z7766 u28 28) u116 116),(R u44 (R u12 Z559 12) 44)⟩,⟨Z1388,Z5237,Z1388,Z1388⟩,⟨Z2067,Z5682,Z2067,Z2067⟩,⟨(R u121 Z2952 121),Z6900,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4352,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1602 u79 79),Z5352,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u44 Z2248 44),Z5796,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3261 u125 125),Z7089,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3591,Z7417,(R u12 Z159 12)⟩,⟨Z1070,Z4523,Z1070,Z1070⟩,⟨Z1789,Z5488,Z1789,Z1789⟩,⟨Z2489,Z6462,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z363 71),Z3823,Z7631,(R u71 Z363 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z4666,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u54 Z1943 54),Z5602,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u117 Z2758 117),(R Z6816 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4259,Z7824,(R u78 Z680 78)⟩,⟨Z1447,Z5257,Z1447,Z1447⟩,⟨(R u57 Z2100 57),Z5711,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3021 57),Z6931,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u84 Z891 84),Z4388,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1646,Z5380,Z1646,Z1646⟩,⟨Z2310,Z5838,Z2310,Z2310⟩,⟨Z3326,(R Z7192 u28 28),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,(R Z7254 u28 28),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),Z4434,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1700 65),Z5419,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6006,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨Z286,Z3645,Z7495,Z286⟩,⟨(R Z1124 u118 118),Z4563,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u44 Z1823 44),Z5525,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6634,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z436,Z3880,(R Z7691 u28 28),Z436⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4732,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1992 7),Z5636,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6861 u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u78 Z704 78),Z4295,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u126 Z1535 126),Z5283,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2188 u108 108),Z5745,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6979,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,Z7309,(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z4466,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1740,Z5443,Z1740,Z1740⟩,⟨Z2420,Z6126,Z2420,Z2420⟩⟩,⟨⟨(R u7 Z310 7),Z3713,Z7533,(R u7 Z310 7)⟩,⟨(R u71 Z1161 71),Z4598,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1845,Z5550,Z1845,Z1845⟩,⟨Z2621,(R Z6746 u116 116),Z2621,Z2621⟩⟩,⟨⟨Z535,Z4206,(R Z7743 u28 28),Z535⟩,⟨(R Z1366 u28 28),Z5220,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2031,Z5663,Z2031,Z2031⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6887,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z782 u14 14),Z4328,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1579,Z5312,Z1579,Z1579⟩,⟨Z2235,Z5773,Z2235,Z2235⟩,⟨(R (R Z3235 u61 61) u64 64),Z7019,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3551,(R Z7356 u28 28),(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),Z4491,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1760,Z5467,Z1760,Z1760⟩,⟨(R Z2451 u79 79),Z6354,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u7 Z335 7),Z3776,(R Z7594 u28 28),(R u7 Z335 7)⟩,⟨(R u120 Z1212 120),Z4643,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u117 Z1903 117),Z5587,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2662 u116 116),Z6786,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z599,Z4230,Z7776,Z599⟩,⟨Z1392,Z5241,Z1392,Z1392⟩,⟨(R u120 Z2072 120),Z5688,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2957 121),Z6916,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4366,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1606,Z5357,Z1606,Z1606⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5802,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u126 Z3293 126),Z7112,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3608,(R Z7444 u28 28),(R Z189 u76 76)⟩,⟨(R u54 Z1080 54),Z4530,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1794,Z5497,Z1794,Z1794⟩,⟨(R Z2501 u108 108),Z6502,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 Z367 71),Z3833,(R Z7641 u116 116),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),Z4671,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1954,Z5608,Z1954,Z1954⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6823,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z684 78),Z4270,(R Z7835 u116 116),(R u78 Z684 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5261,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2119 121),Z5717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),Z6947,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z897,Z4396,Z897,Z897⟩,⟨Z1652,Z5385,Z1652,Z1652⟩,⟨(R (R Z2319 u46 46) u61 61),Z5846,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3341,(R Z7200 u116 116),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,Z7218,(R u1 Z6 1)⟩,⟨(R u84 Z904 84),Z4414,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1657,Z5395,Z1657,Z1657⟩,⟨Z2334,Z5868,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3614,Z7456,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1092 54),Z4545,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1808,Z5509,Z1808,Z1808⟩,⟨(R Z2506 u108 108),(R Z6542 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R Z7649 u28 28),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z4686,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1971 u118 118),Z5617,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6842 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u78 Z690 78),Z4279,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1484,Z5268,Z1484,Z1484⟩,⟨(R u121 Z2128 121),Z5725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3047 121),(R Z6957 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3434,(R Z7263 u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z944 84),Z4443,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1712,Z5425,Z1712,Z1712⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6038,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u78 Z291 78),Z3663,Z7506,(R u78 Z291 78)⟩,⟨Z1129,Z4572,Z1129,Z1129⟩,⟨Z1828,Z5532,Z1828,Z1828⟩,⟨Z2596,(R Z6702 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u78 Z473 78),Z3886,Z7706,(R u78 Z473 78)⟩,⟨Z1331,Z5206,Z1331,Z1331⟩,⟨(R u71 Z2007 71),Z5645,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2859 120),Z6868,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z716 7),Z4311,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),Z5290,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u44 Z2196 44),Z5755,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3202 126),(R Z6990 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,Z7326,(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),Z4476,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1749,Z5449,Z1749,Z1749⟩,⟨Z2429,Z6202,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z318 71),Z3737,Z7567,(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z4614,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1867 u116 116),Z5560,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2635,Z6758,Z2635,Z2635⟩⟩,⟨⟨(R u12 Z547 12),Z4216,(R (R Z7752 u28 28) u116 116),(R u12 Z547 12)⟩,⟨Z1374,Z5225,Z1374,Z1374⟩,⟨(R Z2055 u56 56),Z5671,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2940 57),Z6892,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4340,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1586,Z5338,Z1586,Z1586⟩,⟨(R Z2240 u108 108),Z5782,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3254,Z7026,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3570,Z7377,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1053 117),Z4508,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1765,Z5474,Z1765,Z1765⟩,⟨(R u44 Z2461 44),(R Z6410 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u7 Z340 7),Z3792,(R Z7603 u116 116),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),Z4650,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1919,Z5593,Z1919,Z1919⟩,⟨Z2669,Z6800,Z2669,Z2669⟩⟩,⟨⟨Z625,Z4247,(R Z7794 u116 116),Z625⟩,⟨(R u84 Z1425 84),Z5248,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2078,Z5697,Z2078,Z2078⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6921,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z864,Z4374,Z864,Z864⟩,⟨Z1637,Z5364,Z1637,Z1637⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5817,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7153,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z7227,(R u1 Z12 1)⟩,⟨Z908,Z4419,Z908,Z908⟩,⟨(R u1 Z1666 1),Z5401,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2344 u125 125),Z5970,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3620,Z7468,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,Z4551,Z1104,Z1104⟩,⟨Z1816,Z5514,Z1816,Z1816⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6570,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3861,Z7661,(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z4702,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z1976 u118 118),Z5623,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2843,Z6849,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z695 78),Z4285,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1495 u125 125),Z5272,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5732,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),Z6965,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3447,(R Z7276 u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),Z4448,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1726,Z5432,Z1726,Z1726⟩,⟨Z2404,(R Z6062 u28 28),Z2404,Z2404⟩⟩,⟨⟨(R u7 Z302 7),Z3690,Z7513,(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),Z4586,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z1832 44),Z5540,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6722,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u78 Z485 78),Z4196,Z7722,(R u78 Z485 78)⟩,⟨Z1340,Z5211,Z1340,Z1340⟩,⟨(R u71 Z2016 71),Z5654,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2865 117),Z6873,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z723 7),Z4316,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,Z5296,Z1554,Z1554⟩,⟨Z2215,Z5761,Z2215,Z2215⟩,⟨(R u126 Z3209 126),(R (R Z6999 u28 28) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,Z7337,(R u65 Z62 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4480,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1753,Z5457,Z1753,Z1753⟩,⟨Z2435,Z6306,Z2435,Z2435⟩⟩,⟨⟨(R u71 Z325 71),Z3750,(R Z7578 u28 28),(R u71 Z325 71)⟩,⟨Z1177,Z4619,Z1177,Z1177⟩,⟨Z1871,Z5570,Z1871,Z1871⟩,⟨Z2655,Z6766,Z2655,Z2655⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z4221,(R (R Z7757 u28 28) u116 116),(R u44 (R u12 Z553 12) 44)⟩,⟨Z1384,Z5234,Z1384,Z1384⟩,⟨Z2061,Z5678,Z2061,Z2061⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6896,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z823 1),Z4347,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1594,Z5345,Z1594,Z1594⟩,⟨(R u44 Z2245 44),Z5791,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3258 u125 125),Z7056,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3577,Z7405,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1062 117),Z4518,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1777,Z5480,Z1777,Z1777⟩,⟨Z2482,(R Z6442 u116 116),Z2482,Z2482⟩⟩,⟨⟨(R u7 Z344 7),Z3818,Z7618,(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),Z4655,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1931,Z5599,Z1931,Z1931⟩,⟨(R Z2690 u20 20),Z6811,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z644,Z4254,(R Z7810 u116 116),Z644⟩,⟨(R u84 Z1435 84),Z5252,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2095 57),Z5708,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z6926,Z3018,Z3018⟩⟩,⟨⟨Z882,Z4383,Z882,Z882⟩,⟨Z1642,Z5373,Z1642,Z1642⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5826,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3319,Z7162,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R Z7248 u28 28),(R u1 Z17 1)⟩,⟨Z917,Z4426,Z917,Z917⟩,⟨(R u65 Z1694 65),Z5410,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2377 126),Z5994,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z270,Z3641,Z7489,Z270⟩,⟨Z1110,Z4559,Z1110,Z1110⟩,⟨(R u44 Z1820 44),Z5521,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u121 Z2547 121),Z6610,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R Z7676 u116 116),(R u65 Z428 65)⟩,⟨Z1282,Z4708,Z1282,Z1282⟩,⟨(R u7 Z1986 7),Z5630,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2851 u53 53),Z6856,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u78 Z701 78),Z4290,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1499 u125 125),Z5278,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2185 u108 108),Z5738,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3069,Z6973,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,Z7298,(R u65 Z34 65)⟩,⟨Z969,Z4462,Z969,Z969⟩,⟨Z1736,Z5437,Z1736,Z1736⟩,⟨Z2413,Z6082,Z2413,Z2413⟩⟩,⟨⟨(R u7 Z306 7),Z3696,(R Z7524 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z4594,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z1836 44),Z5544,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2617,Z6741,Z2617,Z2617⟩⟩,⟨⟨(R u12 Z499 12),Z4203,(R Z7738 u28 28),(R u12 Z499 12)⟩,⟨(R Z1363 u28 28),Z5215,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u71 Z2022 71),Z5658,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2914 120),Z6884,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u12 Z775 12),Z4323,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1564,Z5302,Z1564,Z1564⟩,⟨Z2232,Z5768,Z2232,Z2232⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7007 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,Z7342,(R u65 Z66 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4488,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1757,Z5463,Z1757,Z1757⟩,⟨Z2444,Z6326,Z2444,Z2444⟩⟩,⟨⟨(R u71 Z332 71),Z3757,(R Z7590 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4624,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z1897 u53 53),Z5579,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2659,Z6773,Z2659,Z2659⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z4227,(R (R Z7768 u28 28) u116 116),(R u44 (R u12 Z561 12) 44)⟩,⟨Z1389,Z5238,Z1389,Z1389⟩,⟨(R u120 Z2068 120),Z5685,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2953 121),Z6905,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4362,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1603 u79 79),Z5353,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5797,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R Z3263 u125 125),(R Z7097 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3593,(R Z7424 u28 28),(R Z164 u20 20)⟩,⟨Z1076,Z4525,Z1076,Z1076⟩,⟨Z1790,Z5489,Z1790,Z1790⟩,⟨Z2490,Z6470,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z364 71),Z3824,Z7634,(R u71 Z364 71)⟩,⟨(R u120 Z1228 120),Z4667,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z1946 u46 46),Z5603,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2761 117),Z6817,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u78 Z681 78),Z4263,(R Z7825 u116 116),(R u78 Z681 78)⟩,⟨Z1461,Z5258,Z1461,Z1461⟩,⟨(R u121 Z2112 121),Z5712,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3022 57),Z6934,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u84 Z892 84),Z4391,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1649,Z5382,Z1649,Z1649⟩,⟨Z2313,Z5841,Z2313,Z2313⟩,⟨Z3327,Z7193,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R (R Z7255 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z4435,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1701 65),Z5420,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2386 126),Z6010,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u78 Z287 78),Z3647,Z7501,(R u78 Z287 78)⟩,⟨(R Z1125 u118 118),Z4564,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1824,Z5526,Z1824,Z1824⟩,⟨Z2560,Z6642,Z2560,Z2560⟩⟩,⟨⟨Z440,Z3881,(R Z7694 u28 28),Z440⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5196,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1993 7),Z5637,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6863,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z707 7),Z4296,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5284,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2189,Z5746,Z2189,Z2189⟩,⟨(R Z3119 u116 116),(R Z6980 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7314,(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),Z4467,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1741,Z5444,Z1741,Z1741⟩,⟨Z2423,(R Z6130 u28 28),Z2423,Z2423⟩⟩,⟨⟨(R u7 Z314 7),Z3715,Z7536,(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z4599,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1848,Z5552,Z1848,Z1848⟩,⟨Z2623,(R Z6754 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4210,(R (R Z7746 u28 28) u116 116),(R (R Z540 u76 76) u79 79)⟩,⟨Z1368,Z5221,Z1368,Z1368⟩,⟨Z2041,Z5665,Z2041,Z2041⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6888,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u78 Z798 78),Z4331,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1580,Z5315,Z1580,Z1580⟩,⟨(R Z2236 u108 108),Z5774,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3243,Z7021,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R Z7357 u28 28),(R u65 Z70 65)⟩,⟨(R Z1047 u53 53),Z4492,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1761,Z5468,Z1761,Z1761⟩,⟨(R Z2452 u79 79),Z6358,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u7 Z336 7),Z3784,(R (R Z7595 u28 28) u116 116),(R u7 Z336 7)⟩,⟨(R u84 Z1213 84),Z4644,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u117 Z1905 117),Z5588,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2663 u116 116),Z6787,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z615,Z4231,(R Z7780 u116 116),Z615⟩,⟨Z1393,Z5242,Z1393,Z1393⟩,⟨(R u120 Z2073 120),Z5691,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2961 121),Z6917,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z853 65),Z4367,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1614,Z5358,Z1614,Z1614⟩,⟨(R u44 Z2253 44),Z5805,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3294 126),Z7122,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z194,Z3609,(R Z7447 u28 28),Z194⟩,⟨Z1082,Z4531,Z1082,Z1082⟩,⟨Z1796,Z5498,Z1796,Z1796⟩,⟨(R Z2502 u108 108),Z6522,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u71 Z368 71),Z3835,Z7642,(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),Z4672,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1957,Z5610,Z1957,Z1957⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6833,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z685 78),Z4271,Z7836,(R u78 Z685 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5262,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2121 121),Z5718,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),(R Z6949 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z899,Z4399,Z899,Z899⟩,⟨Z1653,Z5388,Z1653,Z1653⟩,⟨(R (R Z2320 u46 46) u61 61),Z5852,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z7203,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38760 ok38760)
