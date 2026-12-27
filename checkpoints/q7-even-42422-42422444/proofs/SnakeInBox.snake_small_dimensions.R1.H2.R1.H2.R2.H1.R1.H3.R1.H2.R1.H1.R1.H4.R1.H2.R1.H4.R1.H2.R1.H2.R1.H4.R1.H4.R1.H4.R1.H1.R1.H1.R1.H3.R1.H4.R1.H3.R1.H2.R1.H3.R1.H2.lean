import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s25564 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 9150638986443679940632) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595480224) (lf 6125012661583527231496) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8121016421)) (node (node (lf 221195) (lf 85771236130844) (lf 221195) (lf 221195)) (node (lf 101166211170440) (lf 9150611975841031946284) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436416069) (lf 6272559594774731063308) (lf 5436416069) (lf 5436416069)) (lf 141303419363537)) (node (node (lf 10403094675) (lf 1035933476740448320) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 8855464076158700388406) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027448521) (lf 828747003898052630) (lf 14027448521) (lf 14027448521)) (lf 3260675)) (node (node (lf 6789122479188201341064) (lf 126453166358630) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622839) (lf 8855464093750886432854) (lf 16711622839) (lf 16711622839)) (node (lf 122060489179290) (lf 891802892078989348) (lf 122060489179290) (lf 122060489179290)) (lf 3277107))) (node (node (node (lf 1335431) (lf 702645113813434392) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 9150449837458353291292) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 8191093033839028895752) (lf 1613893) (lf 1613893)) (lf 1630361895557480490)) (node (node (lf 10537246853) (lf 1116987273641295883) (lf 10537246853) (lf 10537246853)) (node (lf 1417261) (lf 8412616116499787612212) (lf 1417261) (lf 1417261)) (node (lf 114362699792520) (lf 7010483400919983849484) (lf 114362699792520) (lf 114362699792520)) (lf 2023603)) (node (node (lf 10537312403) (lf 1117002667811340360) (lf 10537312403) (lf 10537312403)) (node (lf 11289650596080848748562) (lf 900825487046672448) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1761491) (lf 936849887629803542) (lf 1761491) (lf 1761491)) (lf 3293453)) (node (node (lf 8043492070650799079562) (lf 9150287705672744402968) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466222563498) (lf 9150639022727563657306) (lf 104466222563498) (lf 104466222563498)) (node (lf 1004422578034032798) (lf 7674737340853250474026) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 1026904286984699928) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 8855473069064303984668) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 792708307113869320) (lf 15369543813) (lf 15369543813)) (lf 1974509)) (node (node (lf 1695883) (lf 1035926879670681652) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486540) (lf 981883683269722164) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906463941) (lf 891789697939456012) (lf 15906463941) (lf 15906463941)) (lf 16712130791)) (node (node (lf 47830836387863) (lf 117656804900950) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447573) (lf 1080969472141819968) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775721031) (lf 7305631313796454940698) (lf 52232775721031) (lf 52232775721031)) (lf 3326231)) (node (node (lf 103914654638229) (lf 810731504266543128) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823350956087) (lf 9150666053121420951658) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789635) (lf 122058139484248) (lf 15369789635) (lf 15369789635)) (lf 3473755))) (node (node (node (lf 1237127) (lf 864776894657298443) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 9150449846254446313516) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 882780299661443080) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507192090855)) (node (node (lf 5436219409) (lf 1026920779659116598) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 8486367065097252634678) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 6125039689778361270292) (lf 6375989323) (lf 6375989323)) (lf 1941693)) (node (node (lf 13745439023113) (lf 1080989262411497483) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 1026930674659786824) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882121) (lf 7305766425083811184672) (lf 66526426882121) (lf 66526426882121)) (lf 3227943)) (node (node (lf 14966595743) (lf 900803496814116888) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 7305577260705321746440) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 1071965570348023878) (lf 1892455) (lf 1892455)) (lf 3457387)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 10805780625) (lf 7379472334386467536924) (lf 10805780625) (lf 10805780625)) (node (lf 5033746499) (lf 7305604282303086018568) (lf 5033746499) (lf 5033746499)) (lf 8121016393)) (node (node (lf 1269899) (lf 819749699509993516) (lf 1269899) (lf 1269899)) (node (lf 58826892337187) (lf 9150666019036560490540) (lf 58826892337187) (lf 58826892337187)) (node (lf 4899512329) (lf 7453151215494289850380) (lf 4899512329) (lf 4899512329)) (lf 1153054011731837136)) (node (node (lf 12013723795) (lf 963880280480464968) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 9150620988537844842550) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948559) (lf 7010483406417541988374) (lf 16174948559) (lf 16174948559)) (lf 3416479)) (node (node (lf 828750302635262088) (lf 1117024658043895920) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622837) (lf 9150621006130030886998) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 101166210547750) (lf 1826911) (lf 1826911)) (lf 3473717))) (node (node (node (lf 1597579) (lf 810731505138958360) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 9150485866255372320796) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 7453232278088559411208) (lf 125907571876035) (lf 125907571876035)) (lf 131407411765419)) (node (node (lf 253969) (lf 819754091852234763) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 9150485879449511854132) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 7010501415318493364236) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 135255098540210)) (node (node (lf 10537345173) (lf 109960491941960) (lf 10537345173) (lf 10537345173)) (node (lf 12148170899) (lf 8855401031261475225664) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 7305766419586253045782) (lf 14698602707) (lf 14698602707)) (lf 3260687)) (node (node (lf 15944730714125) (lf 7895981166252251250712) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465551409306) (lf 8855473108646722584676) (lf 104465551409306) (lf 104465551409306)) (node (lf 17248690337) (lf 7305766433879904206896) (lf 17248690337) (lf 17248690337)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 1080947482513244184) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 9150666010240467468316) (lf 12148056197) (lf 12148056197)) (node (lf 47834058006599) (lf 891813890416492552) (lf 47834058006599) (lf 47834058006599)) (lf 1941677)) (node (node (lf 1433759) (lf 1080962875676033076) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 9150611980239078457396) (lf 3288719399) (lf 3288719399)) (node (lf 14027366541) (lf 6051207677487115059220) (lf 14027366541) (lf 14027366541)) (lf 16577781943)) (node (node (lf 84023517546408279848181766) (lf 1035947770391609434) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 828761849185206420) (lf 8855401035659521736776) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232641372183) (lf 8781442897289941483546) (lf 52232641372183) (lf 52232641372183)) (lf 3244315)) (node (node (lf 846764701413228692) (lf 9150404799263056248856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11732696719070564040734) (lf 5903588682303826657288) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504007331) (lf 8781541996272953114686) (lf 15504007331) (lf 15504007331)) (lf 3342687))) (node (node (node (lf 40133852209157) (lf 963856091224653852) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879637157) (lf 8633977040986658373676) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 8191246156226359771144) (lf 1646665) (lf 1646665)) (lf 131407411994831)) (node (node (lf 14026940557) (lf 1035927976698888203) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 8486403093894271664182) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 7010483405318030360596) (lf 14027448523) (lf 14027448523)) (lf 1720444884563509310)) (node (node (lf 48929945346057) (lf 1117018061242564708) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 1035937873914544200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 891800693055733792) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 12819095703) (lf 8486484142194890063896) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 5682272789415183171592) (lf 106115691389105) (lf 106115691389105)) (lf 61029808136231) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8412526031313100505116) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8191047997842755108872) (lf 14161584323) (lf 14161584323)) (lf 8121098313)) (node (node (lf 80999653353768227677749252) (lf 900814492802809900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 8633895980591412068404) (lf 11611234467) (lf 11611234467)) (node (lf 5973286921) (lf 6125012663782550487052) (lf 5973286921) (lf 5973286921)) (lf 1153054011731607728)) (node (node (lf 7748434236364146507923) (lf 1026930675532202056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 1080963974583681078) (lf 132504104607889) (lf 132504104607889)) (node (lf 1974481) (lf 7010510428015306260502) (lf 1974481) (lf 1974481)) (lf 3547567)) (node (node (lf 10404368998033136959498) (lf 131949851967499) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622809) (lf 1080981566769725526) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418639) (lf 7674737338654227218470) (lf 69825364418639) (lf 69825364418639)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 864774695634010123) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 8412697168098940895260) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646789) (lf 6494019600652427411464) (lf 1646789) (lf 1646789)) (lf 1071986469458493610)) (node (node (lf 81605370723245044590002182) (lf 900818886352863243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 8634040095779488186420) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15772246211) (lf 7010555458514021908492) (lf 15772246211) (lf 15772246211)) (lf 8121147479)) (node (node (lf 99516339626117) (lf 1035945568885194759) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466531) (lf 9150566950839874437184) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 7305793441184017317910) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 2214830093) (lf 9150359763266782461976) (lf 2214830093) (lf 2214830093)) (node (lf 1548445) (lf 9150639028225121796196) (lf 1548445) (lf 1548445)) (node (lf 140752388227232) (lf 8781560002974881234992) (lf 140752388227232) (lf 140752388227232)) (lf 3342673))) (node (node (node (lf 13221666949) (lf 1116976279800709144) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 8412526040109193527340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 999900281473581064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826572574823)) (node (node (lf 1140957193) (lf 1116991671687872523) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 8855491096656953032756) (lf 4228243499) (lf 4228243499)) (node (lf 114362766885004) (lf 675621313871790100) (lf 114362766885004) (lf 114362766885004)) (lf 206716307161176)) (node (node (lf 118209782161559) (lf 119855828156506) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579116744491030) (lf 8486484168583169130568) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122609976631495) (lf 8781505947684724785178) (lf 122609976631495) (lf 122609976631495)) (lf 3440925)) (node (node (lf 2214846487) (lf 8486367048604578218008) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 7305541231908302716936) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 891820484265033796) (lf 1876069) (lf 1876069)) (lf 3424613))) (node (node (node (lf 9740205143287027277830) (lf 1035913685262712860) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637129) (lf 8043744281021662281772) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 8191264170624869285896) (lf 40136939708425) (lf 40136939708425)) (lf 8855513644349823500462)) (node (node (lf 14027071633) (lf 1080963975456096310) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446957) (lf 8412679167994082541622) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893198023) (lf 747678907909849108) (lf 13893198023) (lf 13893198023)) (lf 17249018049)) (node (node (lf 10330573015638421454868) (lf 1053968765970890854) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653868811560468630) (lf 9150666034429723279432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107521051) (lf 7010528450110397169700) (lf 6107521051) (lf 6107521051)) (lf 3375405)) (node (node (lf 35736342749213) (lf 981868290106933272) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557171361) (lf 6493929528659879837704) (lf 106115557171361) (lf 106115557171361)) (lf 135805189808295) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 8412535038512355262492) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 720650713075810312) (lf 15235342531) (lf 15235342531)) (lf 61030076604459)) (node (node (lf 95118293082253) (lf 1035922479140667403) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361715875) (lf 8412580087702768582708) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362699792580) (lf 7305604284502109274124) (lf 114362699792580) (lf 114362699792580)) (lf 679987)) (node (node (lf 10182728842672787832836) (lf 1053952273028038728) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3557187619) (lf 8486403099391829803072) (lf 3557187619) (lf 3557187619)) (node (lf 14027399313) (lf 855785094336987158) (lf 14027399313) (lf 14027399313)) (lf 3227913)) (node (node (lf 14698127515) (lf 7379400274593406222360) (lf 14698127515) (lf 14698127515)) (node (lf 12685041835) (lf 1026940570264436826) (lf 12685041835) (lf 12685041835)) (node (lf 14967070927) (lf 7305703380186586021930) (lf 14967070927) (lf 14967070927)) (lf 3375425))) (node (node (node (lf 1409392645) (lf 900803493189845003) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 8486529180390187106332) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495621) (lf 8191120055436793167880) (lf 13490495621) (lf 13490495621)) (lf 15906726117)) (node (node (lf 1433745) (lf 1026919680147488820) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 8486484157588052852788) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 7305766414088694906892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8523800631)) (node (node (lf 6641530511650192507012) (lf 1080981567373705302) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328347856916) (lf 8855473088855513284672) (lf 169328347856916) (lf 169328347856916)) (node (lf 14094467220) (lf 8781541974282720559126) (lf 14094467220) (lf 14094467220)) (lf 3211543)) (node (node (lf 88521223397517) (lf 8486313005409049673752) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058221) (lf 9150639029324633423974) (lf 12685058221) (lf 12685058221)) (node (lf 6778806307) (lf 108863999901766) (lf 6778806307) (lf 6778806307)) (lf 3490135))) (node (node (node (lf 188423) (lf 774704900767711243) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 8043600165833586163756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 855758701897170952) (lf 127007486189767) (lf 127007486189767)) (lf 69826438324271)) (node (node (lf 3288473609) (lf 864791188308672523) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 1116991672091082804) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 7010456383720266088468) (lf 1695823) (lf 1695823)) (lf 16712122552)) (node (node (lf 7896026202252887867526) (lf 1035953267949748324) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503480342) (lf 8486529204579442917448) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568553951382) (lf 7305676353091263610912) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195173)) (node (node (lf 4228112407) (lf 8486403077401597247512) (lf 4228112407) (lf 4228112407)) (node (lf 864796144030826654) (lf 5682263782215928414216) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 129757741858980) (lf 8781560015069509140550) (lf 129757741858980) (lf 129757741858980)) (lf 3342697))) (node (node (node (lf 13490135177) (lf 1116978478555529244) (lf 13490135177) (lf 13490135177)) (node (lf 12416491657) (lf 8855419034664868462636) (lf 12416491657) (lf 12416491657)) (node (lf 5973286983) (lf 1071931485487562760) (lf 5973286983) (lf 5973286983)) (lf 1974385)) (node (node (lf 1543675923) (lf 900825487650652224) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 8855419040162426601526) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 855765298966937620) (lf 16040714439) (lf 16040714439)) (lf 3187075)) (node (node (lf 101715094462613) (lf 1117019159478976523) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 8855419057754612645974) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 891813892295540772) (lf 122610245066907) (lf 122610245066907)) (lf 3522861)) (node (node (lf 10625473221738958618640) (lf 1026904286380720152) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 141300197630113) (lf 7453160220494521352200) (lf 141300197630113) (lf 141300197630113)) (lf 1108012517094375590) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 10805813401) (lf 9150666008041444212760) (lf 10805813401) (lf 10805813401)) (node (lf 9445602264933327044768) (lf 6272586614173472079880) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 6913040457)) (node (node (lf 352267) (lf 810742494416699403) (lf 352267) (lf 352267)) (node (lf 101166882275464) (lf 8855473077860397006892) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120437257) (lf 828743704692031500) (lf 44535120437257) (lf 44535120437257)) (lf 132507191877809)) (node (node (lf 12013707411) (lf 1116998268757737483) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 9150611981338590085174) (lf 12953460909) (lf 12953460909)) (node (lf 1712335) (lf 7010456384819777716246) (lf 1712335) (lf 1712335)) (lf 3318163)) (node (node (lf 720660063086346376) (lf 1117021358502264843) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136901614297241) (lf 9150611998930776129622) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410617757850) (lf 8781442903887011250214) (lf 120410617757850) (lf 120410617757850)) (lf 3375413))) (node (node (node (lf 1597575) (lf 702645114081869848) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 8412616103305648078876) (lf 12013887651) (lf 12013887651)) (node (lf 1459205866317692932) (lf 6272640657369000624136) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 131407546245347)) (node (node (lf 11610988677) (lf 1116987274916986924) (lf 11610988677) (lf 11610988677)) (node (lf 26941055131685) (lf 8486403092794760036404) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362699776136) (lf 7305631306099873546252) (lf 114362699776136) (lf 114362699776136)) (lf 1859795)) (node (node (lf 12147925139) (lf 1117002666804314123) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 8043744292016778559552) (lf 12282405043) (lf 12282405043)) (node (lf 1794259) (lf 101165136805910) (lf 1794259) (lf 1794259)) (lf 3162383)) (node (node (lf 1286173) (lf 6715389545532692463640) (lf 1286173) (lf 1286173)) (node (lf 104466222563482) (lf 9150666044325327929434) (lf 104466222563482) (lf 104466222563482)) (node (lf 17248805073) (lf 891806190613872682) (lf 17248805073) (lf 17248805073)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 1026904284635267083) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 9150620974244193681436) (lf 12148121765) (lf 12148121765)) (node (lf 15369543813) (lf 8781442887394336833544) (lf 15369543813) (lf 15369543813)) (lf 16175177901)) (node (node (lf 1302663) (lf 1053941277911760948) (lf 1302663) (lf 1302663)) (node (lf 8707709974640019669132) (lf 8486529193584326639668) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624713357) (lf 8191246158425383026700) (lf 13624713357) (lf 13624713357)) (lf 16712130775)) (node (node (lf 47832447000599) (lf 1026940568519524363) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 8412679177889687191624) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 7453205266386399789082) (lf 52232775720983) (lf 52232775720983)) (lf 3408153)) (node (node (lf 103914654638221) (lf 7379517368183718068248) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956079) (lf 1117021358905032810) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789603) (lf 130854232637528) (lf 15369789603) (lf 15369789603)) (lf 3490139))) (node (node (node (lf 1368199) (lf 864776899690758172) (lf 1368199) (lf 1368199)) (node (lf 15503646887) (lf 7896107278036934131756) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 7453376393276635529224) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507192090831)) (node (node (lf 9731940489) (lf 1026920777309929483) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 7896107283534492270646) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 6272613642368306118676) (lf 6375989319) (lf 6375989319)) (lf 17181802684)) (node (node (lf 48929945346069) (lf 1080989264223535204) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841255) (lf 8634112164368642523208) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106505241) (lf 855771896036704288) (lf 48934106505241) (lf 48934106505241)) (lf 3260711)) (node (node (lf 10671579287) (lf 8412679151501408124952) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 7674512142180183867400) (lf 175926222913568) (lf 175926222913568)) (lf 7449927751) (lf 3506539)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 12953329817) (lf 8412490002516081475612) (lf 12953329817) (lf 12953329817)) (node (lf 5570650179) (lf 7453178234893030866952) (lf 5570650179) (lf 5570650179)) (lf 8121098341)) (node (node (lf 1400971) (lf 864785690750451723) (lf 1400971) (lf 1400971)) (node (lf 10994466657705893576714) (lf 1116987274044571692) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5973352521) (lf 666609716570521612) (lf 5973352521) (lf 5973352521)) (lf 1153054011731837104)) (node (node (lf 14161207443) (lf 963880277192015883) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 1035927978309894198) (lf 12953460881) (lf 12953460881)) (node (lf 1712329) (lf 7305631311597431685142) (lf 1712329) (lf 1712329)) (lf 3449251)) (node (node (lf 1269787) (lf 1117024657037197323) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 1035945570495938646) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451415) (lf 855775194571587622) (lf 69825364451415) (lf 69825364451415)) (lf 3522869))) (node (node (node (lf 1335443) (lf 819738704125280280) (lf 1335443) (lf 1335443)) (node (lf 29140078338083) (lf 900805695837372444) (lf 29140078338083) (lf 29140078338083)) (node (lf 1614019) (lf 747672310840082440) (lf 1614019) (lf 1614019)) (lf 129207851638955)) (node (node (lf 253963) (lf 864790088797028363) (lf 253963) (lf 253963)) (node (lf 1351106279510458404) (lf 900818889976905780) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698537163) (lf 7305658327697637818380) (lf 14698537163) (lf 14698537163)) (lf 2023543)) (node (node (lf 99516071190661) (lf 981902375571374166) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499315) (lf 8412697187890150195264) (lf 1499315) (lf 1499315)) (node (lf 14430134467) (lf 855766398478565398) (lf 14430134467) (lf 14430134467)) (lf 3293455)) (node (node (lf 1946378253) (lf 8043555118842196099096) (lf 1946378253) (lf 1946378253)) (node (lf 1581245) (lf 9150621013826612281444) (lf 1581245) (lf 1581245)) (node (lf 17181688016) (lf 7674737344151785357360) (lf 17181688016) (lf 17181688016)) (lf 3227975))) (node (node (node (lf 11074117765) (lf 1080947480969019403) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 1080949680932519964) (lf 15369412773) (lf 15369412773)) (node (lf 56630687899719) (lf 909828288926007304) (lf 56630687899719) (lf 56630687899719)) (lf 1957999)) (node (node (lf 1695903) (lf 1080962874132037643) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 8634112153373526245428) (lf 4228259887) (lf 4228259887)) (node (lf 15906513037) (lf 6272568606372032331796) (lf 15906513037) (lf 15906513037)) (lf 16577650871)) (node (node (lf 84023517546408279781031942) (lf 1080983764853276679) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846776247694688404) (lf 9150548940839411433544) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038939215151174) (lf 891813891624452122) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277083)) (node (node (lf 846764701413228684) (lf 7379562404179991855128) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575607) (lf 6493884492663606050824) (lf 12953575607) (lf 12953575607)) (node (lf 15772442819) (lf 8781560010671462629438) (lf 15772442819) (lf 15772442819)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 963856087935844363) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416508069) (lf 8855337969871575646252) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453701) (lf 8781541966586139164680) (lf 44535120453701) (lf 44535120453701)) (lf 131407411994799)) (node (node (lf 10805715081) (lf 1035927979182309430) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622125) (lf 8855337975369133785142) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448519) (lf 7305631310497920057364) (lf 14027448519) (lf 14027448519)) (lf 1720444884026638398)) (node (node (lf 18143619751945) (lf 125353386295396) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 8855491107652069310536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087635) (lf 936836689329520672) (lf 6376087635) (lf 6376087635)) (lf 3195179)) (node (node (lf 14966579351) (lf 8634058094784834912280) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 5903633718300100444168) (lf 106115691389089) (lf 106115691389089)) (lf 131407143526599) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 8633886960198017777692) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 6493974564656153624584) (lf 15235326147) (lf 15235326147)) (lf 1621357445350457416)) (node (node (lf 9887580933094851559428) (lf 963864887586111532) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129204227498147) (lf 9150404814656219037748) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455614661) (lf 6272586616372495335436) (lf 114912455614661) (lf 114912455614661)) (lf 1153054011597390000)) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 7896107289032050409536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1712273) (lf 7305658333195195957270) (lf 1712273) (lf 1712273)) (lf 3383707)) (node (node (lf 10671595675) (lf 136348502573176) (lf 10671595675) (lf 10671595675)) (node (lf 9150449853405433594008) (lf 8486529214475047567450) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364418591) (lf 891803991590617126) (lf 69825364418591) (lf 69825364418591)) (lf 3522871))) (node (node (node (lf 872488965) (lf 864774700667502616) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 8486484144393913319452) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 7010528434717234380808) (lf 15369576645) (lf 15369576645)) (lf 1062978719843958954)) (node (node (lf 1187979) (lf 963869285364187188) (lf 1187979) (lf 1187979)) (node (lf 103915728511147) (lf 9150548929844295155764) (lf 103915728511147) (lf 103915728511147)) (node (lf 15772377291) (lf 8781442889593360089100) (lf 15772377291) (lf 15772377291)) (lf 8121147447)) (node (node (lf 10537312389) (lf 1035945571099918422) (lf 10537312389) (lf 10537312389)) (node (lf 1466515) (lf 8486529200181396406336) (lf 1466515) (lf 1466515)) (node (lf 14161584277) (lf 882787996242837526) (lf 14161584277) (lf 14161584277)) (lf 3227925)) (node (node (lf 1946329101) (lf 774702707247513624) (lf 1946329101) (lf 1946329101)) (node (lf 12953559221) (lf 9150666049822886068324) (lf 12953559221) (lf 12953559221)) (node (lf 17181573280) (lf 891817192172601406) (lf 17181573280) (lf 17181573280)) (lf 3342675))) (node (node (node (lf 13221798021) (lf 83571944439832) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 8633886968994110799916) (lf 1368103) (lf 1368103)) (node (lf 113812943986883) (lf 1071957875511640072) (lf 113812943986883) (lf 113812943986883)) (lf 69826572574767)) (node (node (lf 2214731789) (lf 1116991672963498036) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 9150639001836842729524) (lf 4228243495) (lf 4228243495)) (node (lf 129756332376204) (lf 5903651739295679725588) (lf 129756332376204) (lf 129756332376204)) (lf 17181909238)) (node (node (lf 118209782145171) (lf 119856096591962) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578662) (lf 8855419050058031251528) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118211661586583) (lf 7674737332057157451802) (lf 118211661586583) (lf 118211661586583)) (lf 3178785)) (node (node (lf 4228128799) (lf 8855301930079440338968) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 7674476113383164837896) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778806309) (lf 8191246189211708604484) (lf 6778806309) (lf 6778806309)) (lf 3457381))) (node (node (node (lf 13490004101) (lf 1035913683047514123) (lf 13490004101) (lf 13490004101)) (node (lf 12416508041) (lf 8486466138791496826924) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852103) (lf 936823495189987336) (lf 48933703852103) (lf 48933703852103)) (lf 1080995317913600174)) (node (node (lf 14027202705) (lf 1116992772206690358) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672337) (lf 8486466144289054965814) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966972619) (lf 891813891221798932) (lf 14966972619) (lf 14966972619)) (lf 2105585)) (node (node (lf 10330573015638421454856) (lf 1080990363466727526) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115288719541) (lf 1080973870188331080) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 828759099465662500) (lf 52232909840411) (lf 52232909840411)) (lf 3391789)) (node (node (lf 35736342732825) (lf 8486529178191163850776) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557105825) (lf 828744803935240200) (lf 106115557105825) (lf 106115557105825)) (lf 1108016365720846534) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 8855256896282189807644) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 6493992579054663139336) (lf 14161633475) (lf 14161633475)) (lf 1630363545429098570)) (node (node (lf 10537279629) (lf 1035922481624170540) (lf 10537279629) (lf 10537279629)) (node (lf 15772016811) (lf 8633941016587685855284) (lf 15772016811) (lf 15772016811)) (node (lf 936859236700815496) (lf 7453178237092054122508) (lf 936859236700815496) (lf 936859236700815496)) (lf 1666396739890462770)) (node (node (lf 86321931657363) (lf 1080973870792310856) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187603) (lf 8633977051981774651456) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 882806692101259286) (lf 1728595) (lf 1728595)) (lf 3293449)) (node (node (lf 10671579283) (lf 8043483061248158040088) (lf 10671579283) (lf 10671579283)) (node (lf 12684976283) (lf 8855473103149164445786) (lf 12684976283) (lf 12684976283)) (node (lf 14967070879) (lf 8781442906086034505770) (lf 14967070879) (lf 14967070879)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 963853892201398296) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 8855464061865049227292) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 7010555456314998652936) (lf 125907571875973) (lf 125907571875973)) (lf 1941739)) (node (node (lf 1695889) (lf 1026919677798285323) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 8634058110177997701172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027415749) (lf 855760900920426508) (lf 14027415749) (lf 14027415749)) (lf 7986798679)) (node (node (lf 1237015) (lf 1117010364392734806) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 9150620994035402981440) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14094467220) (lf 936831191771381782) (lf 14094467220) (lf 14094467220)) (lf 3227927)) (node (node (lf 103914654638235) (lf 8633886957998994522136) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685058205) (lf 9150666050922397696102) (lf 12685058205) (lf 12685058205)) (node (lf 7181492323) (lf 999907981276201030) (lf 7181492323) (lf 7181492323)) (lf 3359067))) (node (node (node (lf 319495) (lf 810733698323546123) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 8412535047308448284716) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 8781505937789120135176) (lf 127008023060679) (lf 127008023060679)) (lf 69826438291535)) (node (node (lf 5435957257) (lf 900819990092513334) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 7379562420672666271798) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 7305604288900155785236) (lf 5436465223) (lf 5436465223)) (lf 17181909176)) (node (node (lf 7896026205551422750854) (lf 1053967664244621323) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 8634103157169387765832) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108003719927611542) (lf 7305703374689027883040) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227941)) (node (node (lf 6375596055) (lf 8633977029991542095896) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 5903624711100845686792) (lf 1581121) (lf 1581121)) (node (lf 125909249589412) (lf 936857580050448454) (lf 125909249589412) (lf 125909249589412)) (lf 3359083))) (node (node (node (lf 7379382255801213173892) (lf 1116978477548142603) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416589961) (lf 9150566939844758159404) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964745) (lf 5534689831825006821388) (lf 48933166964745) (lf 48933166964745)) (lf 7584210993)) (node (node (lf 5570207763) (lf 1026926274868150283) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 9150566945342316298294) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 891794095985967124) (lf 16040845519) (lf 16040845519)) (lf 3195139)) (node (node (lf 88520954912905) (lf 1117019160754192486) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719513) (lf 9150566962934502342742) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245001371) (lf 101166076330020) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 10805829789) (lf 8855473066865280729112) (lf 10805829789) (lf 10805829789)) (node (lf 7121298999747529801888) (lf 675614716802023432) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1108016365720617126) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 10805813393) (lf 1080947481909264408) (lf 10805813393) (lf 10805813393)) (node (lf 9445602263833815416992) (lf 6493947543058389352456) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8121098343)) (node (node (lf 614411) (lf 810742500255236140) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 9150620983040286703660) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 7010429357724455305228) (lf 5973286981) (lf 5973286981)) (lf 132507057660081)) (node (node (lf 14161191059) (lf 1116998270033264704) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 1026920779055136822) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 7453178242589612261398) (lf 16174948559) (lf 16174948559)) (lf 3326211)) (node (node (lf 828746454143238280) (lf 1117021359777448042) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 8634112172065223917654) (lf 12953526453) (lf 12953526453)) (node (lf 999919527894007962) (lf 855785095410728998) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391797))) (node (node (node (lf 1204363) (lf 774702701744422923) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 8486403079600620503068) (lf 15235113123) (lf 15235113123)) (node (lf 13490495683) (lf 6494001586253917896712) (lf 13490495683) (lf 13490495683)) (lf 130307900137643)) (node (node (lf 11611119757) (lf 94566456066059) (lf 11611119757) (lf 11611119757)) (node (lf 26941055131661) (lf 8633977045384704884788) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 7453205258689818394636) (lf 1663051) (lf 1663051)) (lf 1859763)) (node (node (lf 86321931657349) (lf 1117002668079775816) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482931) (lf 8412679173491640680512) (lf 1482931) (lf 1482931)) (node (lf 1728707) (lf 999900282413105174) (lf 1728707) (lf 1728707)) (lf 3211535)) (node (node (lf 18143888236565) (lf 7084324427007554584600) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466222497946) (lf 1080983765792981082) (lf 104466222497946) (lf 104466222497946)) (node (lf 14966988961) (lf 891813893100847152) (lf 14966988961) (lf 14966988961)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 1035911486239457304) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 8855491083462813499420) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 855785093397463048) (lf 1630279) (lf 1630279)) (lf 1941733)) (node (node (lf 1433735) (lf 1053941275965161483) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488437388) (lf 8634103146174271488052) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906463885) (lf 5682272796012252938260) (lf 15906463885) (lf 15906463885)) (lf 16712130743)) (node (node (lf 84022336846697872777953286) (lf 1026940571136852058) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846777897163571364) (lf 8486466154184659615816) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48934106488855) (lf 7453250302382673575962) (lf 48934106488855) (lf 48934106488855)) (lf 3490073)) (node (node (lf 103914386137229) (lf 8043600154838469885976) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956063) (lf 1117024657439916144) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772475619) (lf 7674737351848366751806) (lf 15772475619) (lf 15772475619)) (lf 3277151))) (node (node (node (lf 1630343) (lf 900805696441352220) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 8043681230626878980140) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489772093574) (lf 7674737322161552801800) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 132507192090799)) (node (node (lf 10805715085) (lf 1026920779927552054) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 8043681236124437119030) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 6493974571253223391252) (lf 7449731143) (lf 7449731143)) (lf 1720444884563640414)) (node (node (lf 18143619768329) (lf 1117018060974129252) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 8855473093253559795784) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882073) (lf 7305793446681575456800) (lf 66526426882073) (lf 66526426882073)) (lf 3309863)) (node (node (lf 12819095707) (lf 9150548914451132366872) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421881) (lf 666607517547266056) (lf 106115691421881) (lf 106115691421881)) (lf 7449927719) (lf 3539307)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 12953329809) (lf 8855211860285916020764) (lf 12953329809) (lf 12953329809)) (node (lf 13356277955) (lf 7674539163777948139528) (lf 13356277955) (lf 13356277955)) (lf 7584129097)) (node (node (lf 1663115) (lf 900814488306286599) (lf 1663115) (lf 1663115)) (node (lf 96218878664867) (lf 7379517383576880857140) (lf 96218878664867) (lf 96218878664867)) (node (lf 48933703852041) (lf 828744804203675660) (lf 48933703852041) (lf 48933703852041)) (lf 1085498367919390896)) (node (node (lf 12013756563) (lf 963880280748900424) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 9150639002936354357302) (lf 16174817457) (lf 16174817457)) (node (lf 16174948553) (lf 720658409657204758) (lf 16174948553) (lf 16174948553)) (lf 3482023)) (node (node (lf 10404098780955983101962) (lf 1117024658312331376) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711688377) (lf 9150639020528540401750) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451407) (lf 8781505954281794551846) (lf 69825364451407) (lf 69825364451407)) (lf 3359031))) (node (node (node (lf 1597587) (lf 819738698689216523) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 8412679153700431380508) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369543875) (lf 8191102041038283653128) (lf 15369543875) (lf 15369543875)) (lf 1071986469458690250)) (node (node (lf 385035) (lf 864790093830291508) (lf 385035) (lf 385035)) (node (lf 1351106279510458380) (lf 8412679166894570913844) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15772278987) (lf 7010528436916257636364) (lf 15772278987) (lf 15772278987)) (lf 8523817079)) (node (node (lf 10268876933) (lf 1026938371845161046) (lf 10268876933) (lf 10268876933)) (node (lf 12282388643) (lf 8486484164185122619456) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 8191210135125922136086) (lf 14430134419) (lf 14430134419)) (lf 3326223)) (node (node (lf 18143888187405) (lf 8486276976612030644248) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548469) (lf 1035953267077333092) (lf 1548469) (lf 1548469)) (node (lf 14899871904) (lf 891809489148756016) (lf 14899871904) (lf 14899871904)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 1116976278524854279) (lf 13221601413) (lf 13221601413)) (node (lf 15369281669) (lf 7379508371979579588652) (lf 15369281669) (lf 15369281669)) (node (lf 98530627489893313900199942) (lf 936849886690279432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856929895)) (node (node (lf 1695919) (lf 1116991671687872519) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 8855473082258443518004) (lf 7449485359) (lf 7449485359)) (node (lf 15906414733) (lf 828744804740546580) (lf 15906414733) (lf 15906414733)) (lf 1117028512710705334)) (node (node (lf 100615582834835) (lf 1117012562409111563) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 963880279876485192) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 909828290133966874) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293467)) (node (node (lf 846763051944411276) (lf 8043645190834743672856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 828739306377019400) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 1071961172301512766) (lf 15772442787) (lf 15772442787)) (lf 3375461))) (node (node (node (lf 9739988966106397196292) (lf 981870486713761803) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 9150485875051465343020) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964805) (lf 7674755336560062316552) (lf 48933166964805) (lf 48933166964805)) (lf 1080995317913796814)) (node (node (lf 14026940553) (lf 1080963975187660854) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446959) (lf 9150485880549023481910) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966989007) (lf 7453205263087864905748) (lf 14966989007) (lf 14966989007)) (lf 17249018097)) (node (node (lf 48929945329673) (lf 125352782102539) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 9150639012831959007304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087627) (lf 828753601907441700) (lf 6376087627) (lf 6376087627)) (lf 3244331)) (node (node (lf 14966841503) (lf 8855419023669752184856) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 6124994647185017716744) (lf 106115691323553) (lf 106115691323553)) (lf 127008828350631) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 8855247889082935050268) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 828750301493461000) (lf 13624729795) (lf 13624729795)) (lf 1621361844068073544)) (node (node (lf 9887652990688889487364) (lf 981879282806915083) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15772000427) (lf 7379562419573154644020) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 828747003226963980) (lf 114912455614601) (lf 114912455614601)) (lf 974899)) (node (node (lf 29139004465171) (lf 1035937872303685643) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 8043681241621995257920) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 747680007421476886) (lf 16174948497) (lf 16174948497)) (lf 3178761)) (node (node (lf 10537361555) (lf 136347898544139) (lf 10537361555) (lf 10537361555)) (node (lf 12819341483) (lf 8855464095949909688410) (lf 12819341483) (lf 12819341483)) (node (lf 12913148743045081579550) (lf 8781559997477323096102) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309887))) (node (node (node (lf 1409359877) (lf 900803493189844999) (lf 1409359877) (lf 1409359877)) (node (lf 55528357404677) (lf 8855419025868775440412) (lf 55528357404677) (lf 55528357404677)) (node (lf 13490495621) (lf 7305676339897124077576) (lf 13490495621) (lf 13490495621)) (lf 1071985919098699946)) (node (node (lf 1187975) (lf 963869282075574283) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 963869284760207412) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314800843) (lf 891813890684928012) (lf 129207314800843) (lf 129207314800843)) (lf 8523800679)) (node (node (lf 12147990677) (lf 1035945568885194763) (lf 12147990677) (lf 12147990677)) (node (lf 1482805) (lf 8855464081656258527296) (lf 1482805) (lf 1482805)) (node (lf 1720516) (lf 7674737329858134196246) (lf 1720516) (lf 1720516)) (lf 3277077)) (node (node (lf 10477894764999764770828) (lf 7379508360984463310872) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559213) (lf 1080989263351119972) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 104465953390654) (lf 6913040483) (lf 6913040483)) (lf 3359063))) (node (node (node (lf 1105927) (lf 83571339624459) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 9150395803058917769260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118210990497987) (lf 7305766411889671651336) (lf 118210990497987) (lf 118210990497987)) (lf 69826438324327)) (node (node (lf 3288473613) (lf 98965107228724) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 1053941277307781172) (lf 7449468967) (lf 7449468967)) (node (lf 129755929673868) (lf 6125012668180596998164) (lf 129755929673868) (lf 129755929673868)) (lf 140754200477880)) (node (node (lf 6715326495144419672198) (lf 1035953267681312868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512784544503578646) (lf 9150566955237920948296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553951430) (lf 7305649331493499338784) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244321)) (node (node (lf 6375612447) (lf 9150449835259330035736) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 630578720528236552) (lf 12819292335) (lf 12819292335)) (node (lf 1603336999258325028) (lf 936856480538820676) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301))) (node (node (node (lf 10268844169) (lf 1053928081825431563) (lf 10268844169) (lf 10268844169)) (node (lf 12416589989) (lf 9150548925446248644652) (lf 12416589989) (lf 12416589989)) (node (lf 5436416071) (lf 8191291192222633558024) (lf 5436416071) (lf 5436416071)) (lf 1080995317645164718)) (node (node (lf 7674638256168252833928) (lf 1116992772475125814) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446929) (lf 8412697182392592056374) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714443) (lf 909828289731313684) (lf 16040714443) (lf 16040714443)) (lf 17248952513)) (node (node (lf 10330573015638421438472) (lf 1080990363735162982) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12416639157) (lf 1117002667207360584) (lf 12416639157) (lf 12416639157)) (node (lf 12765570287405265141786) (lf 7010555471708161441828) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3440941)) (node (node (lf 35736342732817) (lf 8855464059666025971736) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115288670369) (lf 7010438362724686807048) (lf 106115288670369) (lf 106115288670369)) (lf 1108016365720846502) (lf 3391859)))) (node (node (node (node (lf 1138823) (lf 83571943604235) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 8412580074508629049372) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 7010501413119470108680) (lf 15235375299) (lf 15235375299)) (lf 1630363545429098538)) (node (node (lf 11611021453) (lf 1080958476085461003) (lf 11611021453) (lf 11611021453)) (node (lf 15771984035) (lf 9150449850652492824628) (lf 15771984035) (lf 15771984035)) (node (lf 936859236700815496) (lf 8781343810401557757964) (lf 936859236700815496) (lf 936859236700815496)) (lf 2023651)) (node (node (lf 10268876947) (lf 1080973869248479243) (lf 10268876947) (lf 10268876947)) (node (lf 3691405347) (lf 8855337980866691924032) (lf 3691405347) (lf 3691405347)) (node (lf 6107619411) (lf 891813891356016662) (lf 6107619411) (lf 6107619411)) (lf 3195149)) (node (node (lf 14698143899) (lf 8412417942723020161048) (lf 14698143899) (lf 14698143899)) (node (lf 12819194011) (lf 9150621008329054142554) (lf 12819194011) (lf 12819194011)) (node (lf 14967038159) (lf 891813892698193962) (lf 14967038159) (lf 14967038159)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 981868290710913048) (lf 2483200005) (lf 2483200005)) (node (lf 12148056227) (lf 9150611967044938924060) (lf 12148056227) (lf 12148056227)) (node (lf 1876165) (lf 7305703361494888349704) (lf 1876165) (lf 1876165)) (lf 15906726061)) (node (node (lf 1302667) (lf 1035926879402246196) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486564) (lf 8855419039062914973748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906513099) (lf 7305793435686459179020) (lf 15906513099) (lf 15906513099)) (lf 7986798647)) (node (node (lf 30238247673875) (lf 1117010363385823243) (lf 30238247673875) (lf 30238247673875)) (node (lf 169328347742228) (lf 9150639008433912496192) (lf 169328347742228) (lf 169328347742228)) (node (lf 1605780) (lf 6272613645666841002010) (lf 1605780) (lf 1605780)) (lf 3277079)) (node (node (lf 86322065875085) (lf 8855247886883911794712) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 1080990362862747750) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 111063023157322) (lf 15504023779) (lf 15504023779)) (lf 3391835))) (node (node (node (lf 581639) (lf 819740897712504843) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 9150404810258172526636) (lf 12282290339) (lf 12282290339)) (node (lf 127008023044291) (lf 7305793433487435923464) (lf 127008023044291) (lf 127008023044291)) (lf 69826438291503)) (node (node (lf 3288604689) (lf 900819985864507403) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 8043645207327418089526) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 7453178241490100633620) (lf 6376005711) (lf 6376005711)) (lf 2105581)) (node (node (lf 1253401) (lf 1080989262411497479) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 8855464086054305038408) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553853078) (lf 891813892027105312) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162407)) (node (node (lf 10805829783) (lf 8855337958876459368472) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 828743704423596040) (lf 175926223028272) (lf 175926223028272)) (node (lf 1062975421309026468) (lf 8191291226307494019142) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391851))) (node (node (node (lf 1138699) (lf 1116978478823964700) (lf 1138699) (lf 1138699)) (node (lf 101166882275492) (lf 981879285223211052) (lf 101166882275492) (lf 101166882275492)) (node (lf 4899528713) (lf 5682263784414951669772) (lf 4899528713) (lf 4899528713)) (lf 62129856716849)) (node (node (lf 1812127763) (lf 1026926277485690944) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 981884782781349942) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 999880487445659668) (lf 1712209) (lf 1712209)) (lf 3227907)) (node (node (lf 101715631349909) (lf 126452897923174) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184567) (lf 981902374967394390) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489244874) (lf 1071957877390688292) (lf 122060489244874) (lf 122060489244874)) (lf 3211569)) (node (node (lf 10805829785) (lf 9150620972045170425880) (lf 10805829785) (lf 10805829785)) (node (lf 9445602264933595545776) (lf 8191029983444245594120) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9076870067985174806694) (lf 3375481))))) (node (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 12953329821) (lf 1116976278928293912) (lf 12953329821) (lf 12953329821)) (node (lf 4765294659) (lf 7010456377123196321800) (lf 4765294659) (lf 4765294659)) (lf 7584145481)) (node (node (lf 1155211) (lf 819749693805658123) (lf 1155211) (lf 1155211)) (node (lf 58827026571307) (lf 9150638997438796218412) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933166948361) (lf 7305577262904345001996) (lf 48933166948361) (lf 48933166948361)) (lf 141303419117745)) (node (node (lf 10403111059) (lf 963880277192015879) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 8855473083357955145782) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 828750302432985110) (lf 14027448521) (lf 14027448521)) (lf 3350935)) (node (node (lf 828750302635278472) (lf 1117024657037197319) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 8855473100950141190230) (lf 12416622745) (lf 12416622745)) (node (lf 745501) (lf 891813892429758502) (lf 745501) (lf 745501)) (lf 3424565))) (node (node (node (lf 1335435) (lf 774702708119928856) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 8855337961075482624028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495683) (lf 7305658325498614562824) (lf 13490495683) (lf 13490495683)) (lf 131407411962027)) (node (node (lf 6346382602072256233604) (lf 819754097288069172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 8855337974269622157364) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979607107) (lf 828752500785184780) (lf 58829979607107) (lf 58829979607107)) (lf 1728691)) (node (node (lf 99516339658901) (lf 109960223506504) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170915) (lf 8486466149786613104704) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 1071957876451164182) (lf 1728659) (lf 1728659)) (lf 3244303)) (node (node (lf 18143888236557) (lf 7379472332187444281368) (lf 18143888236557) (lf 18143888236557)) (node (lf 103366039781530) (lf 1117012562812010586) (lf 103366039781530) (lf 103366039781530)) (node (lf 17248805025) (lf 101166881636400) (lf 17248805025) (lf 17248805025)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 1035911484024225803) (lf 13221568645) (lf 13221568645)) (node (lf 15369347237) (lf 9150638988642703196188) (lf 15369347237) (lf 15369347237)) (node (lf 47833655337027) (lf 882806691161735176) (lf 47833655337027) (lf 47833655337027)) (lf 15906676909)) (node (node (lf 1695879) (lf 1053941278180196404) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 8855464075059188760628) (lf 3288719403) (lf 3288719403)) (node (lf 15906513093) (lf 5903633724897170210836) (lf 15906513093) (lf 15906513093)) (lf 16577781975)) (node (node (lf 84023517438318590189256710) (lf 1035947767908483083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163571348) (lf 8634040106774604464200) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232641470487) (lf 7453277323980437848090) (lf 52232641470487) (lf 52232641470487)) (lf 3195163)) (node (node (lf 720662262378037388) (lf 8486322012608304431128) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216672799) (lf 5682227753418909384712) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007363) (lf 891817185730150462) (lf 15504007363) (lf 15504007363)) (lf 3318163))) (node (node (node (lf 1122313) (lf 900805692213133323) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 8412616112101741101100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 891787498916200456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192058031)) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 8412616117599299239990) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 828750302298767380) (lf 7449862223) (lf 7449862223)) (lf 1720444884563640382)) (node (node (lf 48930482233367) (lf 1117018059967332363) (lf 48930482233367) (lf 48930482233367)) (node (lf 7010591510958326464662) (lf 9150620998433449492552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 7674737335355692335136) (lf 66526426767385) (lf 66526426767385)) (lf 3326247)) (node (node (lf 14966579355) (lf 8412697165899917639704) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421873) (lf 8191020976244990836744) (lf 106115691421873) (lf 106115691421873)) (lf 6912794663) (lf 3244399)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 7084274890716363292816) (lf 7379508363183486566428) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13624713411) (lf 693629115311538184) (lf 13624713411) (lf 13624713411)) (lf 8121000009)) (node (node (lf 1155085) (lf 900814492534374444) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 8043600170231632674868) (lf 11745468587) (lf 11745468587)) (node (lf 5436416009) (lf 7305586270103599759372) (lf 5436416009) (lf 5436416009)) (lf 9445818464107209818288)) (node (node (lf 14161240211) (lf 1026930675263766600) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 9150666024534118629430) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 828753600967917590) (lf 14027399313) (lf 14027399313)) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 131950456062064) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184537) (lf 9150666042126304673878) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825364451359) (lf 7453376409769309945894) (lf 69825364451359) (lf 69825364451359)) (lf 3408183))) (node (node (node (lf 1597603) (lf 819738704393715736) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 8855401011470265925660) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543875) (lf 8781397851398063046664) (lf 15369543875) (lf 15369543875)) (lf 1071986469458690218)) (node (node (lf 647179) (lf 900818890580885556) (lf 647179) (lf 647179)) (node (lf 1351104630041640972) (lf 8486466143189543338036) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698504387) (lf 7305676342096147333132) (lf 14698504387) (lf 14698504387)) (lf 8121147495)) (node (node (lf 12147957909) (lf 1026938369496236043) (lf 12147957909) (lf 12147957909)) (node (lf 12282388627) (lf 8855419045659984740416) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 8781505945485701529622) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 2214830101) (lf 8855211858086892765208) (lf 2214830101) (lf 2214830101)) (node (lf 1548461) (lf 8855491123045232099428) (lf 1548461) (lf 1548461)) (node (lf 17181687968) (lf 8781541988576371720240) (lf 17181687968) (lf 17181687968)) (lf 3244363))) (node (node (node (lf 11074183301) (lf 1116976279532273688) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 8043591158634331406380) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 101164197281800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826572574827)) (node (node (lf 7600842271574581133446) (lf 1116991672695062580) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 9150620987438333214772) (lf 3154468903) (lf 3154468903)) (node (lf 129756332376260) (lf 7010438369321756573716) (lf 129756332376260) (lf 129756332376260)) (lf 2039929)) (node (node (lf 100615985504407) (lf 1117012563684425818) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 8412697192288196706376) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511405016791359471638) (lf 101165405241370) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3391773)) (node (node (lf 846764701413179532) (lf 8412580072309605793816) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575583) (lf 7010393326728413020168) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 7674737355146901635140) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391845))) (node (node (node (lf 9740205138888510980100) (lf 1026906483658555403) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 900814491930394668) (lf 12416589991) (lf 12416589991)) (node (lf 4899528773) (lf 909801897425715208) (lf 4899528773) (lf 4899528773)) (lf 1080995317913796782)) (node (node (lf 11879587985) (lf 1080963973643681803) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 900819989488533558) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730831) (lf 720657310145576980) (lf 16040730831) (lf 16040730831)) (lf 2105593)) (node (node (lf 48930482233353) (lf 1053968763756265483) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651826838) (lf 1053952272424058952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107586635) (lf 828755800930730020) (lf 6107586635) (lf 6107586635)) (lf 3309867)) (node (node (lf 1318945) (lf 9150566928849641881624) (lf 1318945) (lf 1318945)) (node (lf 106115557171377) (lf 6272568599774962565128) (lf 106115557171377) (lf 106115557171377)) (lf 135805726941383) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 7379517370382741323804) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 7305631303900850290696) (lf 14161600707) (lf 14161600707)) (lf 1925227)) (node (node (lf 9731940485) (lf 1026915279751708683) (lf 9731940485) (lf 9731940485)) (node (lf 11745452195) (lf 8043645206227906461748) (lf 11745452195) (lf 11745452195)) (node (lf 114912455598217) (lf 7010456379322219577356) (lf 114912455598217) (lf 114912455598217)) (lf 811059)) (node (node (lf 29139004497941) (lf 1035937874786959432) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 8412616123096857378880) (lf 3691421747) (lf 3691421747)) (node (lf 16174948553) (lf 8781442895090918227990) (lf 16174948553) (lf 16174948553)) (lf 3211529)) (node (node (lf 120407060603027) (lf 136348771008632) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819341467) (lf 9150612001129799385178) (lf 12819341467) (lf 12819341467)) (node (lf 14967070935) (lf 7010555475006696325162) (lf 14967070935) (lf 14967070935)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 900803497418096664) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 9150566931048665137180) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369576645) (lf 7453250292487068925960) (lf 15369576645) (lf 15369576645)) (lf 16175177963)) (node (node (lf 1302673) (lf 981883680853491723) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 8412697181293080428596) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314768067) (lf 101164465717260) (lf 129207314768067) (lf 129207314768067)) (lf 8523800663)) (node (node (lf 12147925125) (lf 1035945571368353878) (lf 12147925125) (lf 12147925125)) (node (lf 169328347856932) (lf 9150611986836148224064) (lf 169328347856932) (lf 169328347856932)) (node (lf 1720468) (lf 891795195497594902) (lf 1720468) (lf 1720468)) (lf 3162391)) (node (node (lf 88521223397525) (lf 8412526029114077249560) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559197) (lf 1117018060370149476) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 936857586492899398) (lf 7181475939) (lf 7181475939)) (lf 3424599))) (node (node (node (lf 73735) (lf 83572212875288) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 7379517379178834346028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520195) (lf 7453340364479616499720) (lf 127007083520195) (lf 127007083520195)) (lf 69826438324303)) (node (node (lf 2214731785) (lf 98964502642699) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 9150666023434607001652) (lf 7449600047) (lf 7449600047)) (node (lf 129756332327052) (lf 6272586620770541846548) (lf 129756332327052) (lf 129756332327052)) (lf 140754200477880)) (node (node (lf 7895918115861830975622) (lf 1035953265466703883) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512780695877238806) (lf 981894678385999944) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999917328870719638) (lf 7305658338692754096160) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277089)) (node (node (lf 2080595991) (lf 8412616101106624823320) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 5534689829625983565832) (lf 12819292319) (lf 12819292319)) (node (lf 129757741859012) (lf 909835982286176326) (lf 129757741859012) (lf 129757741859012)) (lf 3228009))) (node (node (node (lf 13490069641) (lf 1080949679992307723) (lf 13490069641) (lf 13490069641)) (node (lf 11879620745) (lf 8412697176895033917484) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 999873890375893000) (lf 44535120453641) (lf 44535120453641)) (lf 1076488969238724782)) (node (node (lf 1204243) (lf 100064618856502) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 8486484158687564480566) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972615) (lf 101165002588180) (lf 14966972615) (lf 14966972615)) (lf 2105537)) (node (node (lf 88520954929301) (lf 1117019160485757030) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107974297) (lf 8412697199984778100822) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245066955) (lf 8781442902787499622436) (lf 122610245066955) (lf 122610245066955)) (lf 3457325)) (node (node (lf 35736342700049) (lf 9150611964845915668504) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197695665) (lf 7305586267904576503816) (lf 141300197695665) (lf 141300197695665)) (lf 1071983720075411622) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 126452897726475) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 8855301932278463594524) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 7305649318299359805448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1630363545428901930)) (node (node (lf 95118293049477) (lf 1116987274648551468) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 7896107282434980642868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514207752328) (lf 6272613637970259607564) (lf 110514207752328) (lf 110514207752328)) (lf 2023635)) (node (node (lf 99516339626131) (lf 1080973871060746312) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405331) (lf 9150485886046581620800) (lf 3691405331) (lf 3691405331)) (node (lf 12470404365078690807826) (lf 909828289865531414) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3244301)) (node (node (lf 14698111123) (lf 8855139800492854706200) (lf 14698111123) (lf 14698111123)) (node (lf 12013887643) (lf 1035947769519194202) (lf 12013887643) (lf 12013887643)) (node (lf 14967038111) (lf 101166478983210) (lf 14967038111) (lf 14967038111)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 981868290979348504) (lf 4630683653) (lf 4630683653)) (node (lf 15369281699) (lf 1026906485403975708) (lf 15369281699) (lf 15369281699)) (node (lf 1613957) (lf 7453277314084833198088) (lf 1613957) (lf 1613957)) (lf 16175177957)) (node (node (lf 1433739) (lf 1035926877187244043) (lf 1433739) (lf 1433739)) (node (lf 8707655931444491223180) (lf 9150566944242804670516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027415693) (lf 7674737324360576057356) (lf 14027415693) (lf 14027415693)) (lf 7986667575)) (node (node (lf 47830433718291) (lf 1117010364661170262) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973740181) (lf 9150666030031676768320) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 7010483408616565243930) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 88521223348365) (lf 9150395792063801491480) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 1117019159881777254) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 114361558040656) (lf 15772459235) (lf 15772459235)) (lf 3440987))) (node (node (node (lf 1122439) (lf 819740903416971292) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 7379562415175108132908) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 7674728314962298044424) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 110620845065368920025317422)) (node (node (lf 5436088337) (lf 963870384875814966) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 8412580088802280210486) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 693635712381304852) (lf 5302214727) (lf 5302214727)) (lf 2105533)) (node (node (lf 18143619768341) (lf 1080989263955099748) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505339063) (lf 9150611991234194735176) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 101165807894560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211559)) (node (node (lf 12819112095) (lf 9150485864056349065240) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 7010429355525432049672) (lf 175926223028256) (lf 175926223028256)) (node (lf 129757741613220) (lf 999907975236354118) (lf 129757741613220) (lf 129757741613220)) (lf 3441003))) (node (node (node (lf 106507) (lf 85770362912779) (lf 106507) (lf 106507)) (node (lf 96768164659336) (lf 8855464070661142249516) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852101) (lf 6124985642184786214924) (lf 48933703852101) (lf 48933703852101)) (lf 1657386792661942320)) (node (node (lf 10134659219) (lf 1035933474257109003) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 8486529194683838267446) (lf 16174686383) (lf 16174686383)) (node (lf 1513271052884099088) (lf 5903651740395191353366) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3252619)) (node (node (lf 101715094446217) (lf 126452293746699) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 8486529212276024311894) (lf 12416639129) (lf 12416639129)) (node (lf 122060489244826) (lf 7674737337554715590692) (lf 122060489244826) (lf 122060489244826)) (lf 3244337)) (node (node (lf 12953329823) (lf 1035911485635477528) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933595545760) (lf 5903651732698609958920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7584145509) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p25564 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dce40687728e9f20343a746fd8ff61bf23e5c7fb0fad1d6e3fd875a8e671fec39947a590123a123d1c7a50f451e2e3d2878a8ef31e943bc47c38f961f0a3ecc7f10fc11f4e3f887d28e0b2044382479790221f6a28fc7970a3d1f263cb87ec8f8f1e5c3ec47c58f2e1f223d9c7c70fd50c863f483208f4f1fa43e247578fd21d5a37dc80b0df51e0640587a68eb3202c3ac469b8ff21a6a382c7f30d35147e3d9851e86431e0419040118e0a0042380c70100211bf637e80108df71bec0084e8380b63a0a76ac6c10da53b4e36186d69c8b0eb47224e37811638da16fc08b05bd099e0318266853f022c14f446180ca11820aac06102a9056e030815a80f7017c03d40a7810e029a0acc06102b1055e0308156821f022408741a181120682231c06508c51196032846488bf019422f4ed18d823972709c4151c253b3e32286e28ec7077403081770ec53b362e580308f5700d406c87ab0e631c5c405873102313b2e15787890eef1fc43bb4ec981b21eaa763c6f30d25387e37b8e1e9d8b0ee432482bc9d87042c29b4ced8dde329636186d2991332940d381a51911329665281a919d93b0637b83b51be53afe32484ce88cf019423347958a52160a201c7c70f290fee20186df07f53af628684ce9d7705340884497808e125a394caf715f217fc57a425780b6095a058c72901613ae607984eb019d13b607984ed019d3ade17f80ce8e6b1fa439a47a98f521c5275ac37f06d13ace043808d09a53a0e1678e829d63022c16c80ce9d3302c474c81468973023425c4eaf89da1682748c34f00011db638c876c8dff036426f86fe8e5b1cb4058472381621c8c404871500dd1bfe23e80570dfd3a1639180b08feb3a1412b477f901a1fd434d473f80ae1cfa3b2c7190efd01c602b80708e7f00dc036471b82ca035c164800180ae00043e3876504aa002c0018e908003015c38d873f00013ab639d87488e4b004405887250df53aae16e86888edf1ec41f1476b8e321c7a145c08305151c863b787c70e410ae604380e705721daa754c20b0b651ec6400879c8df31be43d847bd901a1ef2400c80310011cae39580b08f731ee43e588189d4f057c19c4e6f9cde0cda752c5110d1d3a060728e80901f20444078e728e0f038c383476990121da23b0c7fb0ec11c663fd87188f57016c3d54ea3881e135a750c07f055202520bdc04302f51eae01a806c8e3b202c38e477b8ef60be23bec4210a691dae02580a68ebb202c3b5472780b61df2383c0870082029a381c64f15051be605887070e5900163ae87650df21c0c38a87ad00091bfe05887230e4e1be437f87150f560016002806e9d3f02c422787271d3b1fec3d5477d842e095a000c06d0002051217bc09105ee1c74405877c9d373a640584e979d2e02c239dc7fb0e753a6639d87fb0e4d3a5e3948e1b02890016002844e9d2b10b42eb4e81810e06fc740473790121cda3a5c7e90e953a4e404875c8e8f202c3a347a990121ea2392c80b0e491d4e3a981f88ec703fc0aa473d8e7a1fa43b14e91828a01b4747c73710121c52746c80b0e6138460468e109d171c0c3b24e89840e16c2743c8130fbb20343ee4e858eca02c4381872a9d07085c12a477b81621dec40487229d03012405347ef87021b52386c70d0fdd39fe21b85349cfb092c7144e7b89ee168273cc4f70b551e4e28586888e231c443c947138e26203a73bc15106d939d604d84d69ce71ab43744e718da20ce4737c7ff0f0b20343c24e6d8a46398a389c7130ffa1b42735c2e907b939a635d844b0a95399e19183469ccb148c29b4e63886214d2384c7090f0a0ce4730c1130a6d0df636286f106fa1b5a72fc6ed0da9397637686d29cb71ab43684e599c2a00c272ac5211ca9395e35c86e89cab04d429b4e538f321e36408878c9ca31484727c1290a6d392e09d81828f0f0eb4725470b8f0e0f7c385879c9c9b203c40887829c970e1c7224e49862e0ce2723c07909413916192812f068d390e0a183548fef1bc41c686d68e8b1fdc34d470f8e1e1d123ddc8110f75390610385b29c7f1c2c3c883548f6b20443da4e3d87460e94198829e8623200c3c3430186220c040674e3b805600b42e74e39813608140e54e37844a0b8c14f42f5828615320fbc2f503ee0f8a16fc2df053d38d6322843d099d38ce37786d29c6318ec25984ce9c5f1ae41e083528437086c10c83a69c5b0e8c1d3808b04320b8414f4e2b811a13c420a84b89c530e141d983449c4f05dc07f81389ad7389c6b484751ad5389e24584791acd388e7118c7308ea319a712c6ef0db5388e245847918c938861d783a69c3f0ed43714e1d80ca1184363845e82f7017c075817b00f5386e3f4873c9c330eb419283449c2f030406380309c2b086c10e86a88aaf1b1c2ab806509e21182709c06509e2117a708c4f30971383e1d78a889c1b13ec0674e0b8d3a1a8c2ac4e098de21b6a703c6c10db138161f980ef062515762ae869f0aad380e2d486e29c03168c3714dff8dee1b8a6fec5590aae1b1c6fdc4eb00ca124c2068460892f017c076849700f537e63248df7877a1b8a6fac3b70dc51f3e40687ce9be7192437145078a0e14640674df18dce37be3fe8ded9022203a6f5c6b10aca1b426f4c69f07071bbc1c186d6821f043c0d04de78d661b426f2c5250a4e00c26f1c2f10555) (q (ReplayFast.packedGroup 6 0x22464bcc97190b321467481a9194134fe71f8814992f325c69f4795811a02243ca4201876e08040e54fb5810e022410181ca9f67021c04481ca9f631d1440a4faf886e3c027d6c6c31f571bc436b4c9799b206b464b4c85834a069c6424223844608943544e998d5208941d347a581fa3a62270c08509c21e927d4c6b50dcd03be0778fa783be033a7d2c0ef03c2033a022c04500f53e8e307860b16c93e8630286090c022d727cfc65116e1203e40787fc9a2701846894f9d8a523d1a7cdc5b70ba93e667c980cf01120e9a79acf351bcd34e6290855a9a2701942ae43599a721794689435186a21a541ac4721854a1c82699c48d090634ca390c0910e420a2a7cbc40d0a693bb60eb8eec9f2b19142eb4f9381160b840674f918c7618ba7c7c6a70a6d3e3637d87169d33016474c4ead81f206360d481d7031a3ab40a3476d8eda0a2a7c5c2a51f13085c1454215842a0a9c1454f878b8e1b243544f85817602e43394e9b83c6041c0ad495789e2255a0a4c1d11d3605227c1c32307760d1a7c0c3bf050a0e827bfc3110f393dce1e5832b0741195e2c686570dc93dc605281ce89db13b4202489984162262276c4ed0b653c761c68e0892f3090c1a249478de21b8a439c5290afd207e32786e68f7f1efc43985871ee6251a3dfc81f0f7e1f8c78e47bf8f7e1f0c7b88e62903f207c4bc8f7d8dde3caa7bdc5351ef31a8c2eb4f739cda1efa7a7c2e107b13b9e29185349bd31bb4773497f8c6e1b8a4abc41508c11efe40f89790dde1efa44cc5b30b5e101427683fe8f7f1efc44c881f0da625e244cc69f0a691efe40f89790f7e226449ac649117f1bbc79447bf917e1efa48ac6ed0dc522fe2108113103e25e421e8957122a22fc377881f12f20e2436d491580fe020c11982af0eea0c443e8833b0d2e175247fc63f0d251efe3df89148ef31f943bc8de291d31b4c34e85d8908f1e2c19b481983de16ba3dfce65128e25fc29b851b0a423dc449a87bf0f861adc2c587b7103223fc2a686e90d3e207c4bc86ef0dae207c4bc8de9108e050c1c088e89bd3207c4bc897f1bd20e3c7a788e891ff25fc35b869f103e25e42b188470dde37a436b88e9071e23fc1e086e8903f207c7b985371ef2148448a856112693de640f8f77886214f27b9c97f1ee61ffc72d4f75864a0e9a7b9c7bd103e14dc7b8c97f0102021428d85230a42251c49a8f6f8b1615d27b6c5230a753dae052819903993da6291843d0a753d9e37a830d0d153d9629085389ec71bcc3714f618de6145c2d94f5f862e0f041aa4f5d8a4214da7adc43d0a793d661d986e29eaf1e5c3b84f5583323d062598582903f207c4a385230a6a398c21e89150c1e255a4b7c43d0bb9207e089897f103e01f404080850106161c4398121026604a409a8847117e3d543ff87850f7a1f747a083390d2e1a6418b86210aea23a44b7858b126a148436585350d521fac2e680309eab25fc35686d11bd6159c49a8ee112293d4e14a8e208c3f193c30f4f518b7e18b27a7c3c111fd3d3610383fe9e830c541928f409e9712cc2be4f498d9605442ac4f47833215fa7a2c07909453d0e37a830d08093cee79d83389e830ce445f4f3f826614ea79ec5c30b8200c279dc6950da13ce6291857c9e6f1b4479ac7b107bd3cce10281fb019d3cc609a834a9e5f0bc41564f2d8c763cae1d886e29e530ebc3714f278ef20aba792c43d0a693c8e1df83de9e430a543174f1f852a0e8278ec63b0c8a25bc4ab8f1b810a020c78b4f1986060ff278bc5b70c413a8e75184b89e2b102423e8f13889e1ea63d4806e9e2317143164f0f8c9213522bcc579021d3c362e286729e1707641a781449e1314a42cb857c9dbb18e476e4f07814a072a766c5cd1d993c162f585ef0d513c0e29185829d07173c354441985b60c4a20bc419082e1aa21fcc34f01f23a0c39e814487e70fe41f986e29e03148429a4687837e1a1a77fc32306893bf627b84669df701840f480ce9df305e409c4ef783d6055277ac63b0c653bce72983dc9de316fc2eb4ee987b20ec4774468782ee083a342c6870d0a1b8a777c5b50ba93bb607e818c9dd70f64774c32b074d0f3e1e780ce89db0b6c0f684ec9dcf19043714e0d83da3832772c6750ce63b8e2e286329dc314847314edf8cc6033a404c4fb101138361738e0c9dbb16fc3194edb8b8a17e276cc6370c653b5e275845e9d8f0cdc3c2879b07b9386e0a38e1b0e011d4e3d287529d7307b43f4473582321cd43804e85881a119a408c4070e49203670a825090171c143c1480985ce19d2401c4eb08cd1fee2858ec6857f03fc0aa42bb857e1b8415d47f98386029a3fac63b0dc504260158109068e094238cc71900d91fce3b6806c8e6300d4398806c8fe318f416047ed8f460f7a3f5c41308221aa23f4c2e707b11f863c6878286df1c7c04942558ec209521b3c3670d420dba17bc07f05ed1f6e02d87f48dff021437f400580ba00122abc5570ab11f5e0328eb88e37074438d406f80ae01ba036c05700d90636040818c84ab016c12a409580fe02520c7c081031d06460408190889f0174227409180fe0242226c05d0899114602e845084b3016c12c414b80b2052a0a3c059028d052602c8148828b01640a244a9810a12a2049c07f01251d1640187448f6f200c3db479190061e423e8c8030fa1) (ReplayFast.packedGroup 6 0x25406c814903b61a042c480011d220d34248806519f6371c0be871b0dc61d6626385fa8e37031406186f707b11a06819809580ca017c609814900ca017c04a8c6700c22fec2a48063185616243ac817d1a2611bc2f38c611266131c2fb86e30d021bbc38d4095829216243ac817d1a261e94263847900ca018402f8bf70dc6150c37786f3012905f636f817c8eb3019402f876a87e31bdc37183f10b5d00de032805f006e1d643b5cbe108f22f923acd035006f052401b80650eb240c436f858902f91d6636f85890eb205f60be85ae8eb3019402f8c128d0b0ebc702403782921624689806500c2017c01b83f7206631245f98c4f08da311c2638e03030e411c60a43f780ca30941fb847b08ee36fa1fbcdb9091a36da01bc03707dd0f96032805f08fa388a01bc14907ca0fdc06280b50d0a09d418986ef0b520a8401b847d0e3705242c48d1300c2017c23c8bfb0a92025201bc5891a260194030805f006e319c5fb8543012b24e4308893a806f019403085fb099212446c08d691a6e330406b8165006e1cfc3b580948bf712242488dd087cb16241f285ae87df0fbc23e8c3a87df019402f8e2287cb1b8c06280b507ea16ac34282b38c920c4a0a4c14908fa0aca10ac2cf04290ace0a4806517c617ec0a48c3f1862030c032806300c216946268db91a6e364c6b480d702ca07442448dd1098e1b8c1598dad05921c6c748834d1b8e0f943f4868b0bee37842f2867b12e50ace03283ef04ea360401b806500c6364c06280b500da1c5438b8e930eb20acc18986831bc2179407142b384260a8415982391b46180c393c2cf0e4d31362488148987f30c40328ddf1b76121c2468dd31bba16bc0be904c987701945f14c3188fa01942488ddf0b462f8a0a4c06500be0524711417d82fa007c0098341038204e2612c06500be3124627847318990526032805f0292304e6248479189d2f2e32186e28293019402f8149179630166338bf188de31825e5c1490f4b019402f839588f241220a4c5fb209e004c01084c71c020d040a4843d075e09420a4c5fb209e12ec26484c7072a38041a085110b4a1e9406280b5003e004c1d883af02720c4c0ae81488f4b018c02f9002872b168c7f1414980ca018c030805f00aa30f46128c4118262fc461f8bcb03a2151404284df01a6052461d8397072a301461882cf0f49413e032805f18ee11e4634504d898e1b8a825c19906560e8a824c48518b933f63ff87851c912f8e24784911bb517ee5f1805f00ca17ec5f04be397c611ec7ae8cfd208b031c0618e650b412f9e26481ce97c73d7402f8be7208a017c0308bd717c62f6c5f2904782ce151441d504580be2f9c8228bdb17c72f9423985a517c5411602f806103de060a821c46f18bd41062de85d8a07f1a8c34e855aa07b0b4c748503b8d8e407281cc6f51fc540d623e9034a06f1e1419e503580ca17ee2488cfa8bef17ec34e85f6a0670194818c49108fa36e26a0d0311a8206a46515031835a069464c46998d321a542a54cd182ca3342817c06500c2342c0b08ceaa05b1ab4372502b896618b20a4c34f05a60522814c649014a135a813c2131ff52ffe0eb87a49793030c00f8f2b0341227e44f88cf046625925e3cbc7179206a45ff4bc7835a06945e3500f8702403a789c00f00063c4a812c3b506121012809c06100be404a763c3171d8d408e361901ca043202c19b476580ca017c63c85e918cd0be63b282f8a03f0efc1b8501d80ca018469c501b80ca017c80cc431093d3c362fc8f0d0bf5405e627816717e5404e808901317ba018402f901582be2fca809c0612022017c60a5011a02205940b58ccca023339c0b08d06a01f018c03086c506560db2806c3c11cae402e1ee90098f46206a803c0130042191432482509ee30ef47b85005876206640e4500385d209fa800c3ad0dc53ffe031806106460db27fec5bd0bf13fee16487da800b001412b4ff98d461a9c1134ff786563fd61d783a281c7084c16a825680830104071807a8047006c0118029005e14e66f285389fe715cc0c84721858e1c827f8c05903b61caa7f7c52b0d231074354417782ee055a12cc2cf04b11a3634686dd0d213fb6221804f0bb93fae1bc83fe9fd3055c1b84f7387563dca7f3c4a50c353f9637985110b653f8e1d586e29fc3148436586a89007127c40184a28fdf1b143f74fdf8d9615627c1c3771f053f760ef8f929fb7186c74386e49fb312cc26a4fd78b7a175a7eac6cb0aa93f4e194812306953f461e083de9dc702340458ee29f571b047d54847908e1f527e7c437093d3f3606080bf011a022c34e86c11f893f2e66b858710f93f2604680890b013f1e31f86e28403021c04482009f8b18cc31a86370ce93f0e330868a993f190464f4fc18fa61e227dfc247057534f61da808701160c2469e4d75862e045c19c4cf987160e1409c4cf1810e02240e64cd7876e021c0448cf099630a9c1518cb0995332a41528d74993f0234043851109a532060458cd71902069c0d48ce29903335c043808b1902069464f4cf1840e072a5efcbdf02d20d3c6784c7b998a31ec0d38cc697bf2f7c0b48cf89c871afc7214fbd929e3eee04680891e053ee643e8fb78b0e253a71fc3b91c7d34f632182c099af021c0458089192634f40d68cd69e2b00cc26f8f149c7f090c1614ca1810e))) (q (ReplayFast.packedGroup 6 0x142c45d88c50a3616ac78d85890fc61f0c2ba44e18d3e1b4a26dc3ad074113361d183a9075e38da23dc0ff1eb911ce07287f888df1a942fc446d8b7e18e42ec44498d4e0db212cc325075a0e8a002cf130009085e10b825887f3404462743f78d761ac435b8bbe87e31834303861117550fbe1f28b690c9a2dba1f2c6510c9e2d8a1cbce2308fa2f8a1b7c5ff0c1a182c5b342df96be3e845ac42d38aa239ea167c5230afd0ace35487eb0473172401841c7881a3b5a0ddc3d907560e9a0d6c21f05bd06a60ee80e50d0d060631d85cb096218b20bec3bd0de62f2a0a4c66d019a19ba06fc2950579035e02680a6806b020407e81d70e49000601a800108fa018402f847917f5024e38f875b0471024638986e480ab15ec0d04037818a02d41c583128003024401a803708da11cc02f805518be00040b18545022639947ae8113018602d4030805f003e004c41d892b0306080c0d08c0d1d5a2f4c26180a718da0ebc2b98df30b4e31d202ac001006e058c01a85450226015404985a50406344c4348e650b0e24aa049c06500c220ec2d2855c80ab058c2a2811300ca018402f8183107615742d1859700aa13242638bc90226017c5e381c71041015641d81131ec900de00080f9006a017c0a480371832074402a84db0892137c639814718de1ce425d871d18c200fc04984bf17a901560a4805f0002044c0308037030630640318c2b01ae00d402a834d069e316406f846f18c213245ea81ad1042073c1cb81c681bf1c6c2d94055903a074402f80f900aa20ac0c08e9701be034c639817d17a90606031805f18560b2416a8c4118f20fbc3418849070218444274037806a0f940a48035006e00020bec4c917e100de07c80c300be007c2d28d1318ee076c2718549006e20ec3a082030f8a21a42ca85690342303c0d4857317aa12fc63741498002044c29e803500be000406b815d02be30641f2805f018602d425d84c718de16947018d1318ee0fc42a4820f03761a0460740d78002017c06b814902c2058c6274149806a018402f8bf308f6348a06bc3f700be024401a80d702fa313a06bc00100be02442648bcd007201845f980f90292305406b81d1012614fc38f873b028d052604880350002044c030805f0b4a313c0c28d1318a2150441d40d780be01840488bf3006a00040898181182a411c627409188fa00d201bc1db0a92051a01ac09100ca40c401a809100ca035c0a482b3006a0004048803700ca2f8c25d849102c20364032806300aa364c6eb82c91d921c542d28ddf03b6138201bc06500c200da159c18d0001070e2c3883c834b0bc41f140d781ae0fd406280b50c820aca0c7c2750bb1035e03280c517c6380c288868480db070c371403581220004032806d1aba035c6ad818f00ca00d465180d1034a0dbc0328ca301a2044c81783f8834b019465180d100c2342c0318d57022640bc01a8d41034a3584145c1d920790696032839d1ab2069415382751aa9069603180651aae085c16780d10fe60a2a06bc00100ca01840368d0b01f2018c6ab8113012240bc76482c90e2a1da439b8f0b1ac2035c0d28ca31a820e747c58d58834b0244036818f80ca123c2448d670992359206bc06500c2342c07c8113205e018c3d58d5680db0b4c0c7806d0122000403080651a6a03e40b580d70e61063e0368091000205ac06b80b500ca018c0308013034606b40d282d31b2234d465f8d5303a2029c150818f05720ad46bf8da10e7e084c167876c831f01840328d3500c636446d5818f1d923a4438a8dc50ed20e747c48da085a7123c048418f80ca0b2416982cf1b520e746cc406d831e0744048800100c201940b580d7006a1224698806d09921c5c647871d01250fe601a8718831f0244000816b01ae00d40c787190ea9063e048800102d6035c032806300c207e40d6818f1956350464784cd072e0e6c65c83f9195d133603280010122063c0d6816b022613342638cbd090e3302266c06100ca323c02f8e011986060c6608d130a8620ea0c7c4c9031b044c29e409180ca017c0008c49187602446334093835a024a08cc083042e1bea049c0d3012502a632085d88123017c032806117ee058c08980c3003e39940488bd1015230240d081b9031902a602f806500c22fdc0b181131cca02445e880f9016a004c0eb81470e721d1c05480a70c92046429e84c318c60ebc7f986e30b4e31a208cc05f00ca01845fb81630226305c0c181a5104102a602f806500c22fdc0b180f903ae051c39c8e8d0e8e02445e88113034604640c7803f18ba130c631857318d202a40c6c1831eba20ea054c4cd0386169c371409180be01940308bf701f202440c68c08812300e402f806500c22fdc07c8063184e030c00f81a10346046439787330e6e1c7c785814718aa02a41ce80910df230d261dc00100be01940308bf70a7e319c2a18c6902264112618c649014d309634f853698271a8c29d4be18dba135a37cc2a5054e30f413a8c1e88eb11d482144ff8df213fa3d2c65107823ea23b5c3b103411d660b28cea8d0316042b9892a82fb11ec2368c46812b1ac4368400187de025423e809500ca018c00084911b25000604a806500c2000401bc4911a6d000601b809500ca00040a4c4911b5900060a480950d021624032800102d2059467d8d6902fa1d6470140018592) (q (ReplayFast.packedGroup 6 0x434621085d489fb023c21084a509f9433e38f8e4d1b21428611990a0a19b10ac29a47e38fc6432a34ac695219716dc30e46958fbe1f6418888170d2a0ce2864c2f120191c0e32a8702978f08cc5e382ae9d333a6481850c7895e41ea862c38d1da5430e63a842b20f513f627e84d08e871e143a150c18862414a7e0cfc10ba942fe0cc8f029be337c436850bd86ea0d1a844c3b1064a42340189089018a0f6426d50bb809a073285cc64f182d1b661c086d89e9f0e9c7a783a2a16f1ad45a250b58d3e160a859c2ef05d602c216cc2d9074142c632786b90dc942be2949068a15b097c2fc50ab86fe39da698c45b1a6142a618b8354a14b1b2485250a78c7e4102852c45b0bf1428e12685dea1433b2c19b509f862e1acc1a9509d8ec637f234ac6950dcd425e1ad90969c7b02f471e509b800220da84cc089003a420a84bc063035a425683d83a0a12700841138297019d4226844907ea123117c2fb508f811202f405f83d92105423604480272061422e2fc85f304c219ca7bcc5350dba3de2844c0c5053d421e0ef81c8a10b2b443088aa4a1070e8c1d2808b20f54206044808b074941fe1d8907b006241f60ca9030a0f70cc41998030a0f3170c1134ca99952135283bc2f107b941d616c829e8e330e8438c86a8a0e709ac36a50718722381a837c6c904c616f42fa4da38d92368a836d00b0dcd15d62c58574a0d7146c29a502d8b1640b2834c5f90bea419e27c845e9c7b03240f68e3c981b191460650658c8a3caa831c1131ce141862908f24855b0ec43ba879d07ba0f8c1df81ef0742073c142808f05593f5e322843d1fad2f1e5e3877487c30bc41d887750f3a378c1588285011e0e840e783bf03de0f8282fc3bf1ab5417601883310565416e82d860b0c222d6a82dcbaf0c1e2daa82bc2f104663b1a82ac43d20aa415a82cc049014d415e21e8f94a0ab1a8c29a5053825214f2828c64b0d15413e3218f28a093170c2eb5047822e07cc6aa5045846639ba821cafb16620f045d3503d8d92172435450378092039c0535035835a0e827f9c6a30d3e3fca819c0a1087e135a818c3a707460b8414f502f862e39c2812c11316c5400e1958fe09fe709942fe4fef9bca14d27eac6a507413eb632090389ed70c443e8833b1ed617527d1c1131c913e862918f249f17170c11f85d89f1318fc7eb4f838842044c7374f7f8d8e1aa2737ce6f1f353dbe12f85c9044d3dae21081130a753d9619583d507413d4606e90269e6b044c7324f278d920aca791c52300a6013c29d4d658caa35947438fa89e270cac36286a89e171a842fc4eeb87b20e82764c32b07513aee1198eb787823b1a756c6550d6a1b926adc2631ab53aae71b8cfc9987068466183a49d430f5c7c94d7f8dba35fa74bc1ef1e453a4e18b86bd0e093a462888c3a9cd70efc7354e8d856206c41f14e7b861a0ff2737cfc1067938de75586929c47402c60b418f831e1b52702c32b1bc31b241b64ddf8d8639726eec5bd1aaf1b246ab4dd7846632f665e8de69ba71bb43f74dc583de0f8a6d6c2e3074136ae35383a89b531444344430f861e3ada6d1c2631d6936863258c169b33082c2d74d938466364618b83368db70ec436d469188361a426c0d0410bee09a43464d7f8a2e16aa6b4c3ab128d359e119833c9acb16ec32a861a9ac31b54137868a9abb0eac19583cb0745356e364866e9ab33f0419d4d5784c617e26aac3c117a9107620e85ce9aa714c40cf857e9a6b07bc0b84d318d8e17ca685c32b1f0d011e24c8047094133f627a86768fdb1fb440d4cc383423baa660c32b07ae0e8265fc6ad0d6a2eaa65ec3171cdd13a625d84e90a6a149429184b88ad315a42ae4cb98d8217f2658c0bb097120f61da883c96c72d8c3684caf8c16183c5534cab8c16183c5134ca9897213a426b4ca3823a3aea647c0cb07b131e60f98c4698ef182c3068b6c98eb10fc79f4c6f86f20d9a636c101027131460008926989b000449048f9800223e2623c3c11e69310637786e2987f14ac018476f8ede1b4261dc6f30b55305e35c83c10dcd303e351869d0aa930362198fd697e30dac5f1c1e3020e06825eac70b1c912f4e27a8672979b3fbc25c4bcb8b7a2f2636085f2978f0c4419e4b658c9e19545b24b63a06e1ffa495c0310666231629686a8915f39247bf83e2901f203c368483d86060b121f2c3e516d5207621a84d68ff333f46f347f38c3e193c3f1c7d9102e1b9a127c441049e17723e2c6511f511f0e00088ae8f57091c2ef476d9452182c5134769848e17623adc2e30d151d5618282c48e8f0b8c339410981fe042217bc0d505ed1c8606a87208e8332c465444cd8d4a133206fc63d01bd1cde01d8ea08233016c08c447588fa11d22fdc47d0bf51cce10185ae8e6318047d140ef85b603ba397c51d1edd1c961d88f6a80ab079c02a41dd8dea40920bbc1dd02ed1c7e1e08e5689b70c9426d471d8c723d42093c1271f051c6e1c78fac8af3079c2bc47198c4e38da38ac07f010621d442c868110dd1c4e13d868c800b17a400246f98332160236dc1990afe1a9c1d346bb84660aba343c60d0c16248a342c199059d1a0678d82331e4e1f92337c32b06d119b61c886da8aa3154445886411196191430688ba8aa339b42a845758d6e1b922b4cfd50ec5154645b86dd01020214322863b1cc6) (ReplayFast.packedGroup 6 0x1a8c292843f086213240c9809b1fd2425c89685ad1c1a0b4c2fe9122827f43bc88782d7069a0cac27f8127027e044c09981b9032606f4108822d0a6a398c210912d1cde43cc1198a850bfe2a22116c5250a6632a2108c6dd220644520dcc3b107460e9c0e583bf050a023c5e38a8b1512193c34a4039a1de443c16b822d065641f40fd8157040a0ec484681a31a4608d40db81b90a6e14f467b8cb70d3e149421f843100723fa489683d5073a41fc1898d9f04221c846d3423586560d341d881a3074640c41d38d4f07aa08440d68eed062636243a48da705920952116c1fb040a0cac27f83b1211a08b429b853d0d3e1a8c292843f08623fa43db9097225a01ec1ea831321fa08d40e684d30dba445416985f9224508d61d881b91c5a09fa116c1fb040a0cac1d881bf036e38b41d19031074e44241af82230a0614cc26b84d10dba13cc2d5413f8b6e2a7456b8a55119a23445598ad9224e1adc28e858b0c9e430487d86e50ef23f6c4df8235045a204c253813f06421dfa27fc3b103321a141d19031074e38e43dc859900423e4a16bd0ef221e0b5a26cc1fb036e3d3a16bcb0d0762423c846907d05ae3d742908e511dc2044c099853507263134893842121ea39bc0a482331b861c0c54542d7a11e3a1c83e90d9152615b43dc85a102b6033405d84d90a0613ec27983d9062636d46d38d231abe36f46df8dc305ae076406e8059010a19f427f456d961a423c7438127152643642d684e91b8215b46de4e878762066434287b91e9d2a4e86c83b1211e423458685b7072604a486085370a7a39940e481cf189a10fc5498e9b011e13246f28183223616b41398ff90b120a148508a8b15123a1c52e50d9a11e080c1c990d8a11f0ec435385351cc631d42158c4d211e41ea86cc3b10406436469181fb040a3d3c0db853d19ee10fc218807b189e058489ac9df0c1a280a887c6ef221e1a84369510f8dde1fbc1d88c410dde443c8998f5d1e0206dc26385b2a2671bbc1d88c41221e44540cc81930b42140c2d981b709c214da88cc6b517112c365868b3d17860f0488c50a1a1420c5c885cb0f0c1a2bb2549ca9d15ae29545598a93157e442c56c4621894a1882898c0b9016e0f62897ca8504662b3a863c6a71f76431c2c150f387624234879512d931218344905119950e2b4c5868bc120ae2cf2887c3b11e9e38f40fd910e97a70dbc3e6854d171d1ede1ea8bd31c5612941df87b706b617f488c91168f6f2a1c5d08ad3167a2f0c5c68a010466162c3db512b840616ca88ad115036e16ba894c40d08c5449e56b860d155144962db861a808b0a0c022827ca1df0ec419290eea2470dbc5b891218c062eea2a6c6b70a99447e28b84a0a23b142c24d511b840609e40c151199aca2eec3068b66a22f0dbc5e24127824e2e9a844c3252111445629e84c70b550bd62c582f49fd71bdc10383b107963faa889cf8121950d168728344a2230f041ee42f58a3a0bd2887d10f0395388e3798e228e8b193c3a287df102a186c2b690b0a21f1b8c26585b0a21b2cc453d8afb1746410c82b510b8b16432275dc2f11d753e762cb8f9c979b2a241198ad68b3b16b42d9859d0dba2f34269469b84661ae46c990cf062e1e2c2b5869aa21342341d19031074e0d6c11290928f730ec40c98e3c8ef31adc3dc86e4824f0ec45988a7b16f62e8c17886b70c9e049c55f823309fa1b9c1df83a1050a1de4865412796f61adc53d8b3120fa0ec488483bf20860e8c1d08127032606b40ab837506cd442632782f120d93a8e2798ea2a20f0f043f68c16a20b1b0471951038b42440628185b28e0302ec2d0432186421c0287fc3b1211a06648188e390042033c25585990df143f62898503019d430e35390c2a17b04d485e4d59846635647cd48118a6e0ab6351852520d100fe2c5851d04661ab42db86d116c61ffc3fe880102261f3c3bf8ded0f6a0ab47cd83190636195c739854b05d60bbc01f83c500ba204286fc6c70d5208e62e382389d7b19042188ebc9fd341f41d883a1074606b40c98fe88f6f1adc28e83bf06b60d7c374854d102a1e0c3cc87b7067a437c1ef50fb8c9e0bc427e86e4a15b1724856454d8f6a37b428e858b0a9a1ba409d901ea1f306641d1506b884241aa87bc6b702861c7c3dcc7b90a9943d636382b2901f1ab440750458842411273dc3790dea39ea879cf87207a41fa810c2332042146c1198317066e1e243e9877d0ba9211e4238f9aa1a31f44188833d066e044c34b90d10a753dae40988151ed61dfa878c317214143be09a8347070a42261d88135069638b40c9834720fa08f41248375211243b62928536a1d710843e885d4a1d33794873c42b0a75439611e82490061438e36482630b8e115c2fc42e587b20b9c17285f68e8b0c5c35c87449e870e2c7a150ab8d9642aa870c7730f353a1e32790b11d0e187281ac6f51c47190479547b187be1ec46f547a78782193c711459581621e9c2ca466f865640d43375021862e408286fc15f0a99402e178900aa0fb0ec4015907c8db31b1436c44fd8b6e204c40b87cf0ee61f743868f9b0562186c27e867e901708cc18b851d0d7e202c6c850dd8142073a86dc64f0fc5431637890c49ed7146c7b550d99d360564015833320613eae1c68faaa1af19643bd50d5822605c27c1cf011f063d72869c1491af9)))) (q (q (ReplayFast.packedGroup 6 0x22e278ac06300c21a9434e836c98df0f2c6374ef79f1a01ba776c6430dea0c243454ead80ca018c03086c91a1a1a941b84ea3875e3c7a750c6c91ffd295631e8f2082bf057c52a4be58c6e2f92744c0a51e1d25be37b8e88849f192412747378c8a25ba06fc3af01bd035606a873697bf18ec7ec47338dde1cca120c647048122661d6834682ef03fc0bb43838d8a0e0a3d4c16117bd113637b88988007000c00784df08fa1ea42264a5583a2295274dc04300f525e61dc89789d2b045c7384cf785ba3e92627ccf7189e05846914e878192032c3394e37887a33f631f86f30a2238dc3448f890bae133c2df8cfc9cef021c04684d49cd302240468582980b17ec6024e3d82a640fa6f8c1530ab622142ac4dc18dbe1a4a6dcc15306d90dae1b5826b06e11d166e085491b711a363908744829b05341b642ff85fe19943464dc38762022404580bd017e3ba484c4dbf8d92098c8344dbd8b823a526d3cc4f196e36f46dc8d9f81a23c526cbc63f1af7110c85148c58d5a23126b8c3b7040e073a6a7c5890b5d343636485f88483170c12085d899a304140e64cad8062065484143f7865619f212ac3f704a921ce2cb887298ef404460a901517b931461d88f62983304a47324bff885e008a5f2c6610c5d2f4e044808b074d1d063a08d97195a0aa46b84a9d811a2a725c6c1ed07452c4636f868a961b1a7c8574ad98bee0fe47094acd87f242420f1c1e302ad2ad602985d6868f0c941a34ab383c6041c0aa4a9d881e00c2549c9c119de33445f24a5581f2051a4e0c9c117f605ac68649c182be058460c491d86da0da40f481568e171c2c19b48cd8d46160a380c0b70e0123161fb911891230b9c33b488589ee1182408c6b91ebd202e2a48bfe8fc336443f08f5e8f9b1b2439086a88dff0b1c37f47b786da042c35447458d962312194c11f00610c9e193832900611c86196832f00611c0e3568df081231ab404846eb8a3a162c73446959bca00c409085368cfb1b2c73b459d814a134a2bac791102915b608181050d510f3e1978368879b37b437542558d5e2e2a108c63d052a0ef4052813f848e0b0a01fc3cd079d00e601f8e2305ae00e482d821100720b5c36c812798ee2f0201cc039042204fc16b856d04220b5c09386d914da1834544413f84aa0ec4195908d1eba14843658fe1026614d474c901d21e604fa2b6c60b0c1e1cc45a486c904c615944ee8129102113f6889881e824f15b416b8211024e3d7429086d9022614d48229126824f15b401c82d7042209541d8832b211a13f436c8127225a449c5e28b71171e08cc2b1858b140604a410185370a7a073c0e48525084210fc264819320fe3e6c2d687cd0b420b4c6f684fb1d5a3fcc5dd44fd8b3a15b416b821104aa0cac17886d9024e449c119867d0c1a193c5a584fd0ae919f63068b748b3b08442ce86d9167d167610882d70db2183458f456d842215ae1d8832b217913fe6f6881e864313dc250425586560ec40cc82551c720e9c81883a30a0600847504255876206641d390310ada0a5c87f42119c46084211acea309a5084610882d7046a00e4108908905ae416c16b85b704aa1ab465790210c1e182c575425585ae314419084ff04663e0c12a44ff955615842b38ab51ca22702190c3211d0d104e3599020842342242098b0d0b6e08445458a611512295452e83c1062e1ae440f88130f0a1dfc19c851b1cc1084658685b7211e0b5c27f912704664434108910b062e1ae434d8f6b167e42c42b587448adb0ec471e81fb0b59104e37783b11882104c67691330d4e0cc41998c750a6a10ac2638e170b561ee42d044138a4606e4260853485af39b416b43f98d8e17d201cc03f007108465ba860d178900fe1d886f70dc6081c2d985af098e132c3dc85350396148c2908210807343bc01c86cf007e1a9c198832b0a6e14d40948133072609441fc8d7b046610c4209822d2185104e307889087f343bc01f83310d4e14dc099825100721b3c1958129072614d46bd83f90825129e2ad8ef70aa9104e21887c321850fe60458087110a367c1538cb686431a9c63a8199218d00fe711803e827f104c09f42c98d5a1ac45c8403f8072182c307832109fe0b5c82d823505922dcc119803f0d5a40947ae43e18d5a1acc5884321807243bc190435f8c02182c566432189fe32bc16bc4310a16398c29e852505ae1b7426b84cf037e38442d642d78b6616ac0df8e1109a100fe307860b046a2d245a9891d007e2dca164c60f0c162c7212ac5b70c1e182c11a8b4916a6202c57542358c1e182c535422d8002223a01cce23007106e60cc858280730ec416b832b211a41f401c8f5d0a423e743658fe1026614d474c901d0fd6417409fc5cf032606dc0de822307420f5487e859c80730b5c195910f21de0ec427f8039150e2e845698bc1167a2f0c5c682330d6e162c09f8233067a0cdc08986970a7a43ac1f0413f8f121e0c3bb8ded1bc63e04374403985ae0cac27f83b1211a443c09380390252430410185370a7a07240e7912d0d3e1494210843f0992064c04d907f0b5a168416984fb019a3fcc189825d06fe09f41148f9b17a6445a01cc2d70656443c83e83b1007206e409f853d0392073c21881930082055c1fc9134827f00e409f41b980720b5c19584ff07624234887813f0a6e14f40e481cf0d3e) (q (ReplayFast.packedGroup 6 0x2fc05e808b0112114435186a50abe06ec6e9808d0112253c49f854918e215c4608445186ba056c10b813b01a6085405e8015004e17e422886a706c6157c1728d3d08f30a8c7d5809304a224fc2a48c2088a3022c2fc80d3017e02f4227c08904b10d7606980bf017a023404580890b061a7c35186a70bf2096613181ba842f085c7dd815b82b6030405e85a10d8e34e20adc0d302b61e543f08969193e263430690191249056e06080bd011a0094044815b0b420d944668d0c842f034c046808b0112085c6018c3717de30e42b9844e842f096406980bf017a00940458089042e11e4046835d1895113e05f80bd011a00940458089089e0b940dd815502b61c6c3538585129d113e06080bf011a0224364835d06ca17dc6868c8b0d46161472f894e842f085406985e1089e034c2f08215017e02f4012808b011211443d68e8b042e11e60dd815b0d4e1a842aa44518812137c2f080c1017e02f401284510a7e056c36483650bee327c6454217869a0d9410b8c010ae630b2227c40909be02f401284a90f5e3a743b08451089e14fc23c815b069a0d9410b8c2a84b3178410a808d01122fa45fe8bf90ae6138c20484a90f5e3a74228854117f5034e12c80d28fc3030405e8ced0b410966360808b01120e9436f86d281a7022c0448ec917a2265c10a88f50d720234043807d011602241ad890507822f3c62b8c071866137c12c88d307260c5c0ae8bf704521c2c76390cf0fc2034c163880a97ef096460e882701250966044825897a3265c5e886c911112f4647a88f106b62412478c3c11889224e1da8f189113098c2fc86a506d1209e0458089075e0e923aec905131a02fc0598015004e0c4c451825101260bc460d435b811602241d583a48547022c04483ad1ee90856478821518921d741ad8e69018202f42d086c7010e022c15186a5064a17e4135826f183e0aec04942a38116022435483a70b8a1b84151898486b702fc05e808b01121a7c35186a70bf20d6c044808b07510d6e1ad81ba8ebb0224604808d18d10a8e0458c35011a318c30c8c6b018202fc64f8ee4842b1b0489a86c1011630d4043839107120854137826b111230f415d8c1f0546209a10ac5e10112022c61a8015004e309c2fc87270d4a1d7c3ae8215183e38841284215811630d4043821517a1222605e802507020e440aa8bf7011630d4043826f04d630f415d8c1f054622240a18ced112523c68969137193e3f3405f80bd004a009c478838d07220e040aa826718aa2392478cfcd017e02f401280270bfe0e341c8838102aa099c4788c5597ee309c1a785e518aa1fa4635513792d2180c2ff8925131a0234043850d0c82134a634c58118d2253a7e6cfcd226b1bbc36a4fcd818202fc0138fcd0d8a19dc133913398d61794613512d92f638944c080bf017a0e341c0890107b223ac1e08c54a247190c48a4c13887a304c39b42b5875e0ad416d83a703ca033a88dce63086214946545119875e44541489094a22f148c86651158062067c8415113895616642be510f8116023476e41158636045419c510d895a133a885c60113f544261af8ac30c0a2b1a28fc2070b5d004628f80109e87082c7a15103937e08cc4fb4cf799ee1a22333c6670d1543fe3648370a1f718f438cc5c50c5d0e7e1cf85790e3143d61c68f18a1e70bc46b94577883615dc25c50ef85223882875c2470c8e1762346c68d006133de27d8cf6a1b309f413f807907252e360f38b8ca18f00bc013802100320ec484a4ca38a460cac0cf8ca2a013148c7a04f498c1628e277fc5210d9605442ad4edb8a423d226eccf5d0c3b014429a410d8c9e187202ac63d052a0e941d086a5021a01543194be58b8a2f926cac6450bbd363e08081050afd36161ba8efe99df14442674ceb8cc23c42670cdb30bce361266fc6c7215a40fc018400589ca0012037c0d100dd33562758464990f40247e84c7f98fe363c2f18d9498ff179c2f28dd885530aa464340d581aa31fa645c6731db619d20d3cc8b19be069c67742a999d6069c66d40d599aa069c670409392d2228c11988d2807700ec154809301a90bde01982f6a1870b9c3395017a02e05bc0b28d22a17b00ac09c50af8dee3f8a826c5b3076e4132851c56d02710a6633582990c5d428682685b2a1330edc0e54c6998d215cc6314ef98926071a662c0ff1df107ae35986b115c5060e7ae86f7031216bc0c1853706f607ac085815a97b333140b28bd8a12f020c0408c92a1230eac1ff44f19b0e0d3c6d942b98dde16ca0f1c2b9056a089a083c10703c51056278841508cd038e2f280e30ece1f1c309508f8c7e3d9a7f4c6391fd1423602c805b06ad05e60bc908981fe056226dc3ab007e136c75883fc85f3036417c806ea0ff014c128507d875a0d2a831c5171875411637085d8a07f171c22e85f89f633ec437450258d4e1a842ac49478c76251a810c5c50be93ffe1d98ffea03b0ecc1258ffea02b0e141218e189ccf14b42ad437386e6399a7ffc3731dfd3fe60298a9c9fe71ae43f04d3f8d7234fc72b472380ae1c8a3b4c63d0b7e1da27f4c5bf0c5d3f6e6c4834f1b693f66128827e9d5b0efc7564fa584520a027c6c5c514a93e0e18b90629f030ec41d14f6b877e203a7afc69f1cc53c86300892c9e3f18044204d2f80ca018c0308d2f1a2217a469448b98c02) (ReplayFast.packedGroup 6 0x336466d8cd301a200cc16881d308fa137c39143e7817a009404982a7072205540d3827100ce09dc41988ad017a02cc0128015011204e41078863022e0d765ec8cd2854f09c415340938702024a0d3c1a704e20e44153c0bf017a022c044809307b20ea41d286a10dbe1b520d3c1a704ef09dc1d88fb284ef030405e8ced0dde1b4c34f835d0b4216ac29b85350382131c70141a784e202f4059820f034d09c605f80bd011602241be87f706b61a840dd41a7802a009409c80bd034e09c436c815484e3019c153816d1381069e00a8025027202fc05e82a704ee069c44088630db2055442f83d9078209c20d3c0bd010e009404481a702d205bc63d8ce707020552153c0bf017a021c044882310ae1b6478e882f07b220cc1e08c9684fb1af41a983550bce1d6213bc0bd004a0df41c681552021063e0458c8119c6063c6654271810e32146748ccf031f059441140938d8a1b5436f813e803b007436c809282b710cc73b413f86562f4a049c093027e0354451815b120a09dc0c7897b0126443c4c2813f003a030404580891d920cac44883a7132e1b8432a827101a60bc44c6427782b62414049813f01aa228c0c7897b221e261406080bf010e022c13b8671131a19341788d9b1966310c153826d1aed09de049813f221e063c00e863f04e3030404580891d920cac4488b11074d056e00e80891ab904fe00e80891aba09c4049801d027e063c4bd910f130a0304046808b011209a413b8ec91122265c63f865502b6179c6354271812600740c782590c7e10f42ef4259827e25ec05f80b30626263432382470c0e177c2198924827f02fc059808701161fbc6e986dd0dbe04fc1894215811602241958e20831f00746ee8092803b024c88780c1017e00740c7821504ee09c48538258842b16f4875827d017e02cc1898215214e09a4227427d8b7a443c06080bf017a022c044835b03761a84186908a84b319cc2fb4215817e02cc18990a704ea09f447a890511e2265a0c7c093016602fc23c801d04b20c4c31f808b01120f9c10a83a90dda1a84352818e87cf02fc254825981260074237808b01120d6c1f38259074d11e6049808b011211e2237c08b011211bc23cd0eb0d4a3882237c277017e02cc23783130c7e176435280bf017a022c04483d9075111be045808906b60f9c1d386a50e6d0076049910f018202fc05e808b011200741df846f099a06ec44886a7062a1a8484787f7131a23d44c2899712f61f1435e85bb1aca204c3bf856f08f1133605f84a9817a0f62154cd410551096612c86a10fee25ea237c01d0126443c06080bf017a022c04485bd07b206ec350908b08a318fc81c444f817e02f4045808908de06ea00ec01d042b022c04483a9074a1a9c10a401d812600741ad844f04fa0964480444f8126007488780c1017e09f433b8259089e1bb431f868a84b302fc049910f018219dc013826704b244ca227c0bf018219dc4ba898111d625c432783c118b509f688780c1017e2f2c339863f0dda09f212cc5e704b109f62de86c10bf241cc82042178c8a410200ec01d011602241d483a50d421a9437086df0daa09e42ec401d817e00740148015004e022410b826704da41043709082842f443c47a821708a225ea10bc08b0112085c1d483a50d4a411210bd10f130a16ec04580890452092c4698d910f063a4c28d83a5042b0ec47348fb881ab021c0458fbe81a7360c2f38dae812702fc0598015004e034c10a821712d2113c03d84a912f6099c2ff809301aa0d6c151882709c503564c68087002a022c01382a301aa094432183af0581035615188d308d22144012801504fa43641f583ab1f6621f409c811701a9024e10b8969095225ec2ff898d017e009c1338277060e09ec15180931af2179c6b644a9842e022c044853f095209c423783a88953085c227853f0952263441388a3002a009c151835b07260944266453f817e02f4043808b011206ec23782a304e609c413682bb1146024c6b78d73054a329a271c25121b1133604990f31209113e10b8969089e25ec03c89250c1a263425480bf017a0f641d58f428953022c5f288f5010e0d6c482899707821144138826d05761d0445144799cd2253a237c6a108dd11462fb808b01120ea42668f0a889f180c03c892486c7050c66440d5810e022464080d50552179c39386150f8e1d9a1aec08d011242d210bce331c4a0e4400a80b31ebe01ea10ac6d912d2327c4c685ff12f61b2413184a881a7034c045808905463dcc1958bd31c421b7c06987ef193e1d72069c0d3042a02fc05e836304b2179c4ac897b11d6260410b844f12e216dc1ae86a708a21fdc1ec445185462304413835b11362404734869b1291113e046808b089d085e05f80c1017a022c044821684b302fc06080bd0116022422882178cee085c352825888a302fc0138267011a30a4045815b185e178c4b8844f8c7618c21b1c6a106bb02fc05e808b011209660dd83a8842f030405f808d01163f120adcc230c3230ba069c0bf017a022c04480d302b61a8436481ba82b7034c05f80bd0116022422884a902b617cc352825882b71144254835d02b6085c09d80d3042a030405f80bd011a005404580271dca430c31e844f0d4e0d8c2af847905c9113e05f80bd0116113a254c0c1017e3c32228c35d02b6085c09d80d3042a))) (q (q (ReplayFast.packedGroup 6 0xcac793895690c716ac84e85ae90bf16f47bf48578ab603fc253483384a638ba417c29d044d208e2c38a6486cb394c1a941738c720d9202cc4dd0d463d0202bc05900ae05ca405c421022635623f0c4a51e7111c623885f48f8f3b3476c47af8c1a182c5ba4405861610120fcc1d103f1173e2ce85cf1c76006409c40d38dda034a3d6c4331b291e5620b845e8ed704c408f82388ecf193c865475d839601240e4467d84ba19f23acc105187d1cc61bf873083770e1c09785370d4e149429381ba8e8704040d04741822e05c43a18e488e7f0e1444c473d8de625fa398c26307ed0fc631984c305850b7e16f83f10e36183c3048ba88e370fc438d8bb28e4718ec815471b8ba20fc489046ff8b9a1372336c6ed0cd91b5631e82950d5f0ebc161468d8c823d8a341c5210a4a36fa33bcd911c9a305a338c6611f190c2637a864306121a4a2efc6651dbd0dde2ed85df0d4a1b841a54373887e14ea1a4c3b31ffe013c1b9412b86460ddc09583488c2b116c13185f6808f1ac435786b30d5a1aac4a88b7d15fa2e7c4a98615008e16f48538f8900a6098c11f903f0d19011e3568b990d5a254c3578b9f0d662bf43588b7d12a21aac131903f0c1e2d5c22d8517215a17e40238e3d0061186628886928c2b1ab45d286af173e1acc57e82630d5a1abc5cf86b116fa1aac305861117322d5c22d8ffc8be30ee41218d848bdb08242d645bb8ed60e822cec02d003604e22c2c50b09ad15de21884d682db313c2bb8ccd02da2fca2bbc16902c62f72241c6f7076e3d321fec30907f90b1e163848318cd15ce565860515a10a9680b82a48ae30c5c74a455f87763cc22aac0dd0ef515261aa85431cad14fe31e82950c6513ce5ef842b09c700c42e6829d09b9137e09b8f2307d113762598ef4899b43a401844a9899e135407480a688f3028421f84d488ef19242ce44718d4a1a741b4446f8c8e091c820446b85ce3e9a200c3b70801119e16e868306250dbe1d9837285bf0b7c398836f16e1113e0a4867509ea18ca1f5c4ad06b50fa6192907c828b0514747873e87cf103422f43658b7e1772038c071028d0d762f685f10d510d6e31d8f108047103401142f7803601ea038ce8f00e1003e24780db09ba1c8a006c00d001e051c39e825685a313cc2bb40e181c20b5423b8004858f0b1c63084771ba90b1e235847118e50aa603984a2854f28fc2c38b98854b357c60a81691a0d0a266f38b04850f05a40b6816f198d09c61d7827084fb1b0413bc661204109c671081e50741099e0fe85ac84b33a9c1ef42018b8a32e2076c0ed1d35075e0f9910683a71adc85b41bba1ca0d220d5c5211efd069e1318282831f02340458ed882d70234045808907521a9c2c141558c8a05520b0c087011638fa0adc4371ef5055621e8e76827b08a482040038006327c0aa815b027a247c3048fd712e9056e64f81550006258c307891f011a021c0ad415580060234043860b0c2218140aa891102b710c428584d082ab04f47eb8916827b19140ad40fd877604d467840c1990e1c7a00ec08701161fc2001c003018200a400e8ced220a119a06ac3ab17a5007664f801c81a70c1c34540358c7a3b8a00ec01d01163dcc01a401d806a263400e80c1017e02f405980870116022448280d3130a03544cb86731dd2193c10a887d11460c4c1788cb30356352206ac035011602247644035803a00d4069c63b1dc500d601a80d31f96253a069c0bf017a022c0448e690d4e06ec1ad4035930a263406080bf017a022c04489970ce60f643278035129e36ac73440938c923ca200ec003018202fc014808908ce25ec439894f003a327c4c685ff12d2443c4c286710c9a3f2c01ac99711ea02fc05e808d011224141ec83c11b9615c46a8401d81123574069400385460074049808b000600d47b9890481a700a400a8dc301f900d664f83db00060074049805700ce030405f80b3011a021c0458089131a0354451831305e204f44bd85ff12d2443c4c286710c9a36c46d78d9b1a9232cc06984df08120a1c14480d1006600d468b83651d9104f600a80270d92098c7fe8fd881ab0074049898d07b6000c06a89690bfe18344bd892504c634343518e6281ab191c12380d520820962001c01d012604f400183b110fa02fc05e83d9011602241d486a71cd23eda09ec08b000602fc05e808907b20e92001c003003a024c10080fd90fa161c7de4003803a024c46988f5062e015c03380bd011a021c03e8025002a21440aa816b10fa04e408b8e490f061e340c7835b02c20fac09e8ccd19e6320c67a80fd000505861df808d010e022480881610552320463d827d07d232240eb81650dfe33920c7c015004a04e405e815501660e4c1078c7682d705ac26683b1210105ae0d1801d017a00940aa8067017e021c045802707b60d6c1db8fb307d60fb414182670bc205ac6ce8da5196a0b1c15282f682d70074049808d010e05ac68f8d9f191905ae4288067011a021c0b48da6827b015c046808700fa02246808d4d192a352c09e800382861024068803308fa000c77b409384e2069c04982a707220f9c13b80bd017e02cc10783d902d50586033816106b905ae00a8025027202f40aa8089031e074c168816182c205ac67f42d190ae0f0441741d38112340c65081611045063e046808700fa02240c78c7d19ba) (ReplayFast.packedGroup 6 0x355447941b78892398a0b4c4f102ba038471288f9018602d4030805f02d2264c152816d202e083c0e081b711ee23cc7a788f1183624ea47bc8cf00c601841b384491c0a0efc29a897707be10dc604879d12ca262486886f3209e227a478c8f9018a030c1a683c107b231a20b4c06100be0a9406280c300c6018447b834d07b205a47ed8d2282d3031406188f7069a0f6405a815d041e018402f816d036e070447c80650aca05a469c86a11e9d05a6030805f128223c41e081691a3123de06180b502ba083c030805f02da06dc0e0811309e2019448c88a711ee1ab47a786a7062a1a84738855b0aca237a48cc06101c207bc031836708923c541df85352006381421b825512321594790893292333cdc47c48af864a43e2278c15d018602d4030805f09e2083c09a816c89e3018402f82a481c323e4031806101c20d9c22483bf030a13c40f7806300be14dc089812f0f861ec61ef879b0f0a3e9419e44f191f23894070818503de313406180b52136083c030806306ce0efc000806509e2044c09a87c3158a159448486cb1a7113c6030806306ce0efc0008f5d0f6224220c2c06100be061c030805f054a426a070c0011232242446d88f900c2017c27883bf01c2050c84d8e45030a061c3e1811303de2f52070c00111b623e47128c4d00ca018c030805f1a3a2fcc6878d230aca150484d8d251c8a06140c385a51d721f0c08981ef1a42349c07088ae89e3000448488f918d20f04493434f98d2019403184f1069e15146c44c6980c231a468c85451b69246600088db11f20314061806500c60f6449383c120763384489420180ca018c32586510c9e244c100891898d30194031806109e234a2633c0c7018a019403186c11e190fde03183f698cb10dc5294c638e461a8c7a54ad5897616b247cc8f900be142c56a4c5d875a1a3262dc5651cb5315e3538c2f18ab0a741d34c4f80a242ea625c2951ea60e94352832b03da1fa452a410f8a46043a622c6b10d66237a621c05f00c2061261fce130e3930f621b8f790da530e63258676986f050c7f94c358d3e39fa093d05b024e2ec2619c07f010a326a2ddc32b0b75139632187fa80bb01742728e9e98631aa4617c5310a5e00c2616c6490b092c362a28db283c316cc0f085aa85c72c341714c298a2e126203ac075041203d2613c63d0b9a0a4c317407182d201c23f8c3af052a1fc22ddc5bb075104460cf85310221034670583f8800b03440024c239bce37bc60b44b5896a3072610cbbf178a17fc5db4c1fa0f63d3a60ec5990b01220636e912a8c9b22043264c1b8d421a9c032855a982b1bcc288869309a6039c06b4c11852a3fa2606c6a70a4a149c872855e98131fb43e24c078a82150c69440d789a6035c2674c038526089a600c7950bf92ff629a853d1e8a2fe62938138954b149c5524bf79e4a1a8c39b436586ca0f7a5f7c58715792fa629085351dfe3b6c5eec40d11092f662908f5d1dfe3e5c5484bd78e4200c42e68fe097a31b7c2d585b30b1207bc0604bcf82ce2f5a5e1c6df09d639e25dcc9ef1623161c4d04b0d8cd63c4256ac065094223e2569c23b048a00c2568c5211bfa14d2565c1ef1a9d2b161ef879b0f3a1e144008f3a8a5314a42ac4abb995e449a558c3811da52a960518138953732ac51d454b8a3a162c2a54a91823a04b4018446b89a230c426740f181e211aa02ac3af00a90ed61da90f48307082c0c149818d4626023d5c6f71b31147e37b851e8bdb19243d545198a3217b2233c0f308cd29963208cee8533172414c406f806601ba4bfc6c7207d00a6014897e84ab1b3c12a4a538c723bc2509c63719d5270603f9096937714846ec49978662424a3dbc3b119591ea619787b680cf019c3d449818a5e2c3217ac6b705e9042600b810892ff00546e142558d5a095224ac32d2079123631f8d80838f384c0e384d2890f013c72c447f82720144773417f892a03b60bf80ec88eb15ec70844498d3e1122163c475058e1234243847f18c912366e7848d18b90b1e1638dd092eb1bbc2d549718266048411c49638702381a4acc43d20a525463c88352919b128c74284a0915b0ef48914573919a2b4c2b98589115a2b444a8869d0d8a1b045488ad5159617fc56290eb1e3a294c8648a9a92a323347198ad29293055c07f8ec289db1bdc1db84ed090524fe2138534920b04a40c449018a16133a466c8ad12022b42463c4fb0ce5230e7098ebe8ae7230c3778ad3115a421428588c30dde2b4c45688cd118e284c01c8ac5181a15ca01cc5d100712336218902911991eae21987aa9187230c54d851f1426161c49f48c3920a26ec56a88ad15a220644618ad30da61b143608a911596194488348c395a21ab42b9860b158a11bc52982f111861dba49fcabb11d616aa482c8ad15a223d45698901a10a15cc3058c0d158923d61c88e2491d73b9c25d8f3888d713bc23548d39eba14844318534915b22b474848cd9426231e2c38e6d1575230e2b38565154a3ebc55848c18a4a167487348ad8a221bcc46388c30c82155c2d9489b887a3e22163c2c71bb50ff61da86f507f922064408bbb0caa2f02440c64f0ca22ee2326cbbf178a19345e1462d875e0b12171c6330c5a0b8c33a47638dee3d622abccf70d25103e2918fbb1eba165c4398f091bb20404689840f0976155c2d687630ad2)) (q (ReplayFast.packedGroup 6 0x6dc4b2403381c2004c0028385016a008418180a700ca018402f800100c6213c49d88f3189a050c68e8bf3191a00cc03787170f0210c468d84070845018e070800500420c340318545069e2124143c2870c1621021a7c0e10a8a0084002830d0aca24e4143860b1259018e62280010da2201438780632036236a031c0e1002600141c280b500420c0c0538063104220ec00280611a4632dc1a783ed0362357a031c113000a0e14010806100be0a94002806303de0fb47ed817087ff0014030805f02da0fd4549416f8496001418683ff02de11241ffc6010c1625ca100c6f704160ffa0b7c005061a092c4af40e189e205ba010c021000a018c02f838b05050086070840100be018c13f8065093e401c0108433040241fa070c40101c20014031805f003e004c13f828304520de40008c4d0f86236c65e85451a263d747808139098e0edc70044f1871600120c1c63b0ec50386070818288030014031805f070a0a0a100ce1f0009060e2788c4d1eba017c00281830bce1514002806300c2000484d87c31212080463788da840302543fe878d0d62000400286f7062e15c40a18e4310ca08041df84008bcf1cfc00244f1800a1bdc031805f0b66081c27882828a8b15142b385611075151641b8565121113c6002801f002633e21a3c3b3068d0fde09a8f8f0abd0d667c7834a850f019402f8fce840300140f782070e8221920b7c00500c2017c105818681b70a1c5e7882a818f309471940c58762412a061c08501023412033c645121d00de3238df6800b0d64002806300ca17dc01b800111f2031c06280c300c2017c6458c670d921b1c1ec80671242213c4c988f3127612841e081431a562fd4603816f1a5a16946844067806e036c63380c500ca018c2fb80c719161b241c986c70ce608044c788491272159403342018d8e0194000805f04020fdc484849f0c1610dc49643f7806e019402f85652032426a100c0670c1625ac125846c80cf019402f90190a8900161ac820107ee08041ac897300ca017c06d80011226127c278897d018a031c33a8037108a23e4061806300c20e2480788bd07b2239c82383c110e237346c58d2b1b8e3164329816500ce00146b181bf197513c64be88f9006e211406d800112260314061806500c210dc4aa860b12ee0e248079023117a0f644738933062e0f040a18c071a7d0fde02f80650002244c24f897308660fdc4aa4359840200041ac84f1040200dc0008745189a426c48985450aca40ec484454580c601942fb864b000223e461187031d5a236a1acc0011da21d144894201800208041ac84f18e8a249a1acc0c50186151410086ed0da61b141ec86c3006e000447c806500c601843a2909b11b624241e081431a22179c69442018a8a08042f0803711f2031c06280c30cea0d64420896b12be403c47083d9078230242788d2e86b315141ac838101b50d661ac854501b60e2406280c307b21784063867511f201942ff898f119223b435a831707820d942f2876486b303142f080c70cea0194031806100be214c27887b106b205bc2f38bec90a700dc2ff884889e3059c0b284f08a8b08042a28965000224842ff8745131120ae030805f050e2fac0b18bda8403019402f8fcf04011ec6032806300c234542f38d368403151401b80db000223e406280c3189a426c1c4900f124e1f0c46d83d90782080448d86ed1bbe18fc4748909045230da100c9270bc2031c062806500c619e410086751b1a1d962f38dc88a8b18043b286050a891d9630080010eca150467e890e8ecb18043a28001087a243a3a2c06500be447a2a2c00100ca017c48d8fcf12bd1506032805f093d13c6031805f0eca30aa01bc0db06fe00da24dc3bd057900de06d8001203600dc1c88920806f036c80d84f12036000446d831711f21acc031805f006e09fc1148d91197a1e0c6f6878d124e0f0438f85490b12344c484403781b6406c00088db11f20ba413a80370f3644444934037a036000446d80370a821e1424d8e488a830004487800111f20194031805f0c02244c2fb89270c9619dc114823304fe0c1c44744f1870e1f0a01bc0012036246c01b860b121d00de80d80db0002246c46d88f9070e1f0c01b8229048e08b41788eb7124d00de06d901b006d126e0898c12806f000448d806300be181413f803712251126302895487ef182c0dbc5ff12ed00de237803682d30ef4052864905890386032805f0862126a06dc0e100ca017c88e8e2502d2036c42780e1086e2104300884502d2036c0708e25109e06dc41d806300c2214c4788e05105506de81d8faf1e3e211206dc0e100c601840db83f701b6112402f806101c2061c62181ef022623e427888df1aaa2502278c06500c2017c145855c88930384621812f11663ebc81d84f081b7036c03080e118860fdc031812f11aa23c445384490a6a381421b84f1917222f206dc3f700be0184070818703de310c089806509e215142a080db0e89150603280611a3a348c2a08d248a8b019402f828b8b4a128206dc8f903de1ec4031816900ca017c2a285431892361c6dd85a51b6e036c14547b180ca01845628b0d1a3113c647c806300be0efc3d843f79c4a018402f8c43030e04bc0f783f71276389407088f9132623c447b88f287ef017c03081871886389409788cf03de044c47c83f71326) (ReplayFast.packedGroup 6 0x16c40a181131a6913fe06087af09fe396c10386f709da42bc2d9838b109e20262638f008e7f0e2c27644ff95ce2d743ff87fd0f0a37b40ef8aa1062e0ce4089832916b642c48578d710b12132c4b743f58716106a194c6f71e59077e09a873e81830d1435981df01821ebc00182df07ea1db43058abb0652411c18b83c113ba161c5a98e651dce044c096811d08563924738823909e21e0c0d58ded0f1a15245a443f580061acc5ae8a23162e2a8482383c113ae161c5a785231cca3b9c089812d0856392406c878309fe2d6a060c0c106522c5a060c7af05460c940ef834507ea0b7c3b6860b037627740f98c47018215942c4858716922d4c29089bb1aa61e4a2e9c82314110fd61e086b316ba288c1fa8a6705e2403488885870b121e645a78ded0a463d2c40f8b5a87eb0b7c151832507ea090c46a83e91166213a0efc34500521ebc473880905be182c55d8329062e0f042e98b530d0a148c0ef85891cb634fc06081671c9e27722e9c3c1062e182c2e98b490a4239447ae89bb0d8e048429a885708ba11ca0efc7fd1bda1ffc3ee8785033200a41d8871f0b123d1c36d86f90d4e0a1425290f91e9e3c5c0ef88410eba044c0008e490ae5239e3d78345162e0f044048aa1062e239c5a786850a4616244078d3f0182059c72789d691cf0d143d78b1710122a845ae82df11ce299c178900d2222162c3cd8b430f0a3e8c7ae48e787821acc05288e716b6193c40f8677103608a43d1816905d24442473cf8d0daa238632582290ced2026014880891bf14445e848db8cc23d9a30cc6410c31018610580608a53165c29448d594462c5c63c89d6919f0ef478345d38d72162c28e85d29193050c2c58d3e8ba73ec42e990ce825f04bc73240fd81fa202609a8808917b171426e44ed840e335c276851e868b0d1457347af96c21ebc5b948b98cd219ac067439f873e3c42072c0e50d1920264048536916704dc09188a78a421e4a44fc3ff0a6d223e2c38b5290f3363c23f487185e2024c5334869942e161c572486585f60c1406748538b0e2d3a107c0bb0196083a427cb5f13ae15945a14347877a0d1a424c25f20d11a0e3518682908b1a8c3538c009083079484340018002315a29cc0010a7120ee0008c30906f0004617482b80022f62410c00117ad121e00084869013000460647cd80022b4a3e3c00115211f0e0008c1e8f6f00044b840f1800203c2276c00109d9155e0008556861f000418747b180021f1a0ddc00103751d6600087588473000411c47938002437a3b5c0010ed5177e00085de8f0300047fc44cd8002133215ac00105691d9600091188ec700043e64745800244523a0c0011e791c86000892a8e2f00047f746958002337a2fec0012129136e00084da8bdf00043db45e780022a7201fc001007d15160008694864f00041934541800243f2283c0010e4113ce00090e489e3000483d44e38002420a239c00120b90ace00082b2889b00047ee444980023ac2211c0011f25107e0008f9881df0004077441b80021132208c0011e65101e0008e0c8603000418040cf8002033a200c0010a0d00c6000803087ff00046f243f5864a0e1c4bc43f381263cb401c43ed9ba62b8a1cfce130bf9039628886411d2216cc11a80e508e6035c00d8e1086c7161c511434f84063dc21a3c649014a0b0a1a2caeb0c162bb2194cb1d0c162c7a152c0a50399034e32180d2845b00042df84b31dea0a741168c2f0882294a116c001096616fc77a829d1e82070c116839b088210b488a428b875e312a143c42b087e0362116c4b314c9070e0008f41033e3d2c2598637073a1f1c3188e0d0a2a025e04b84d2836f0a547ea853e830b000429186390b7e06140db80551dba1c742c1829d05360e6c1cf84fb033e00c433a85ef085e107a0dbc0010762066485f84b7210506162218fed0a7505be00084f3087e2f7a0b6c6a7037105160a2839d1e81051631d84b309ba18c42e2880881b73d2c35180da81c3148c7aa40db896613741ce858081b300047a0819f09c502d603786a881330ccc192813880df0004766406780020d12032c0990fe1018e31d8fe280c30e2c1fd405f8522029402f841108363c3a02fc00107621edc018839d19a100ce000808700623794866402181b2051200fc00102620ca2002c6f30f2500060028001071a00147048001803e1504000401f88620002009c6f71c81000600f8001000a004c1038184803f001400982070dee31341db80e10a8a42847804001800a0e143e1800106f2236c6268021060608b400983b70dee1b8c6eb80668027038401980131042344c2cb81c2802700cc00980050a42007c010830d00ca01842ad86a10d8e39f416f401f800a004c1c2803300ca018402f8d1305160a92009c013003e038409c8f5d0067038401980b50026007c09c806f00c603840108005061a2124143909a816b004c00f80e1006604e405a8f77213502d6031800506f2311401083f50026007c07080330272036c05a88de81b7018402f80b510d222cc2b8811701b502d62b283fe80c7004c00f80e1006604e401080050606018442788791276233c08b8063016a0de462687ad11e6227c1b140b581c2213c037c06100be05b2031c021000a09d480383f3202500ce0028385068e00141c28021006640747ff8ea102de0084002830d1312))))) (q (q (q (ReplayFast.packedGroup 6 0x316c2b28176841b0174305811b024a08342b281b99cda06e2106c05d0c16046c0928e6d041a09562c38b2e841b046c02e860b0592183c04a8805100e1c3c3d181b9029f045c0f9814e8373161c4f64177900a201c08b81f30e1e1e8c0a7cb630ede0f7c0ba823704660b2c17c412584c61b24001837f029a024434185370a6a04b411c8dbf081a343208dc41304c61b2402e860b0c1e000c0bb8a2f1692046c459814f0c96182c594860f16920b240018b91024a10041df81ef0fda1b9a0bbc05d0c160f440bb8a9b133e37ac3fe860b133e159413186c91cda28d4195854d149505de13186c900ba182c30786cf02ee1ebc4ee8c5b0aca1ff4341832b024a0f542a6820d03722d4a0bbc2630d92182c00190e302ee15942d8814f13a627b43258255205a281212ac00310361e8c0928e97080105de87182630d92182c00188b3029e0bf40bb8b2f0c1602543fe854d168105de00188b30d621b2404a87fd100e1ed43d1840103de0f7c1df825521fe05dc29b4401824a0f541eb84010b5a1c0420343d187a2046c33443d180ba182c0488a9a878b15ac1af437b86560f2c5f88d5c85fb1a9c28384391e7d053e13186c9000617d435187b70a6d017602e86cf079e0bf402e86cb0006053c5ae826312fe0dec51d873113ea159c5da8413166a07cc29089bb1e02396c28388070f4611cc1ef8153203d0dee13182dd00b9060e091818285fb0dec02e814f0c220bf4780840f10a50bf617e837b89fe017217ec05d0c22053c511826305bb25fc00185211eba26ec3db8762829f0174083c45b0d96000c13190e30506185485685c51c7a303c01888c700e60b7424f805304fd017602e81071476061c0a786cf1cda0b7a0a7c413020e053c4fa8b3500ba28ec0f98b811bd6201c3d183df077e201438785650d920cac1318d5b06e20dd409d8ac7022e05c20c4c1230061053e0a786f706f6082c0c4420d9c2617dc27a8c8a829f041c02e8a3b029e061e2c38b94829f02441e241078c0a041c02e820d147101861bc8003041601e40c3814f00c210047a28e470b5a3bf42298e8480c30f4417e8060841b1b3c16f8605034f161c7368b9283130f2c84841078826041a0abc6c904c60de40a6820b0006438c10680790d460a042438188820f184402e8107145a2d0c736858716ed024604881a6820f1b24308805d0d62055c5118263020e0f1442941078c222c5c02e8a230d9e1ebc4eb884f03e60cac26d876f077e0bc41b88a67020e3fd21e2c2631302000c73284951a161f1a0abc05d1cda055c0fbca1d0b0e2caa0abc05d1cda069c08481570aca26742c389e682af438c13186b10d92000c04a87fd100e1ed43d181f7077e055c12a85370a6a10e42838cc506e10956364851b0d461a9c6868371088a04ec2a741f789b60f7c51f81f313f1069e87182630d92000c1bf8079029a069c14087cd03ee0c4c380851883ef1b240fb410986ea0422048d0e304c61b24001837f00f2024414041f785b60b74238414d865e0532048c5231cca0474243405d883e1b3c16f825500ba2e045d48bb503ee2e542c5888913ea15946f580910ffa178c3da854a83ef30644fa8565176a148c473405d84aa18145bf8bad1fd618143df84691666208c5c9858b111227cc2b28deb101e02443ff87fd100e0efc1e183c50f7a1ed43d1832b1f02152c0c5872f03ee102402e488984060dfc03c8904904718145998c1913e615942f884da883f104c20f8263176a2e04364882313ea15946f587fd11122e5446a898111cf3d1c06285891ed523565ca80031167438c2d84823883e098c5c086c906fe046c5ae8561012a1ff44448823172922265da832b0a99208e13180031302444c1d880c51c0a06641ea8e391df5107e7f586111046098c36486cf083e1ebc4278b1709b60efc092441f9046098c364800306560ec409283d707aa100421884a3093201dc22c841e90470dfc33484ed0235049619587a91f01046e1bf820304c61b2400190e300f206240c381a70502049408d814f0a0e08e40188eb51a1a17d410c82e708b21f5c77480cf0b5a066438047a9820e0dc2132c2651a191c0e7288b808cd304a434185368be30efc06245b18862148c24a853b18ea048401843459e462032106c37b00f2069c17e8263041a0d1227fc6cf079f3b8416f4367890e14ea0abc26306ce1b241b483cf1112000c871845b0a0e055c03980c9016e069c14087cd0625136e72d88070f461c0c20bc67b07b9104e1e583791ab5042670c82490be20eb419580030d92098c1b6810900ce08e420b8d0c868b1b242fa83451a190f4e68684171b7d0d1622c867286171ea448e428384c64292106c0030d92098c0d385f505fa0c2c334820d07a6033a106c00305060d9c185814f019d04ae124812a830713cc7ff4099868a026406081831576182c1068a6b082616dc25e8126841b3b040604183864a38a411e82490c164054001818300720ffc5138587041a2d4a25ec63b215d1016291820da2261bdc1518325075638a41c28e2d033a136c106840485670ffc866409985be2d743d780c11d8213fc25e8e5b12220eac85783f5109e14847ae89bb1e021b1c04c82b30056040431d9030897b288c57387fd100a37b438785870dee42bc5a7863b0a462d6c85885890f563ce446989d7098212f45a1884f0a76) (q (ReplayFast.packedGroup 6 0x56c0bb81b90c3105de0c380fd0a16398c73684310552178c2518e2b00ee11aa0adc18702b605dc17a82d70c0a182c0d3865682b7056c0c344438dba1b7c15e4177830e05dc22190c10c31110e3c3817686ef2ed43008bbc82ef05dc0dcc2d7030d05de0bb8619030e10dc1bb417785ea061c02e867302ee267c50d8a1f148a28ec32b86b30b6e18042218a2f1bd6050c2b287ff0ffa201c3e78ded0f1a1ed43d181b9146a147428584310a9e111424c41b990ee3b9c2108a4b0baa0f04623871f2222164c2c88f5106a105de17a818700ba05dc736869482ef061c17a867302ee19a40dc81f30f5e1a246f581430aca2014387876c8f5f3b840c341b9966a180459c4177830e0bd4339805d088606e42c381771bd6050c2b288050e1e39b459781f30edb43547bb473182b2422429385368373061c17a81b88d2b161c57c4689970218045c346738006061c30c83851c3208f412483ff1cc519a688589f4864f0c9c03346578cae18147a44619830e1864154843117f9198e14882268cb31bdc75446579482180451d447f820211fa30cc50b030d185634f86a32115178e001869f215a0ffa2edc4ef0ce5157e0f287e88aab0ffc2aa81390062109c29c45558a6e24fc3e3445b88b61a52295c1950f99066e1d7802d002e17f4271828f0336033a088c3330221143672884438d8e116c29088571eb91016050881c86cf14ac25342f983da07a42ae41ff83fe3d8217ac1870a1a10c475e8e6d088507c62cb88d2830f061c0f8805d0d9e415404c41f5887a0d9a0c3c1870c1218440f8860f20aa2ea20f8ce2308a6061c20f41df8006191c1208d7b1b7a15120c3c18700ba1b3c0a68fd7013106ee0d585c905f1061e3078611029a061c0ef85610ace11bc150805d07c2000c5d78b0112c225745c089f5075e3d747808e51037610145da81131536103c5638b35078239246aa8b950f061e140f881f51bda1e6c60b865721ae0f720efc18708de061c0a686110c1e01745d78ec1166a2c044ae8961054215545da4187829a184430781871fae077c02e8611029a0f84307800316022cd46f387fd0f6a178c51d83b10bb627d430a8b810c320c942af8e2d03320bd230cc05d160227d40a18b351bce1ff43c68ac710222ed230acf5d1caa044c3fc8ac68bb7000c72881830406393c09481cf0a4a176c026853c8bc7161c5ca85e313ea07cc6238bb48bc706ec7328f83158d061e2b085671fae2e044fa8f011ca22a6c20781868bb7000c34f884907fd077e0a686110c1e000c0ef856707563f5c202c3f513e9077e0a686110c1e01740018fd716020eac1fa840503be2b1c10389f50d6640bc36881130ffa3d7480287b517020bd65ca82f5176910160a686110c1e01747eb8b0100060eac1fa89f50d662a6c2b88587158e10145ca45d78a4243343e38f5c8b9f1ab437345c78dc2080c5f388808b631e0c3c68e2e8aab0f04611880f0cb2379c40387a31846139c623911103aa155209dc4f307d1034618b82331b2619dc8678ff30f06192c2c4813b0f1a20cc068456b847217d22a5c5c10a95153605d83128a9710b47ca45198a5a0c22125c24b17ed0dde125837680bb415402e4515887a294a0adc64502b50d9e3228f5b1b2a04841b34505886e14d46ca852509ff149c24e44f58d0636fc272c42f0a69136e37b8df4893f20dc2be449d849a08fc018415787fe055a221ce2b09310dde00185db06ee17042e1818887fb13ec2d543679b7a000c2eb86a30d3a0d9a184c6cb1be10776221874081e307740018eed061203c41fe44718a2a14140674409823619042048c1488a71bcc827441f8de6046c32085111d563052204c64b1fcd101e18380de8803105424e43d7884e15121e8c3ab079639ea180c66306010f163048bac86df161c5a8436d8b9e428a1b4c6370cc21a221afc5230d510d263708dc0868b0ffc3b142a988720aa2191c04905890bf61ea83d7019d0be635185c7031214da16ec6411829062609b81888593083429b853508561f1a106c52507fe1f1c21f853c8307172435185c702af1f1c29b414f8c3a14da02ec05d029b000c095c6f30c82144474885571fc9049640c83de82371bcc3208da882131bcc30c4107860e1392048c5890fc10186291834480bb017427f806080bb1b3c030805d0c1e182c131810705ba3c043b6840f111d018602e860b0c021b3c00182c901220b7c5c3810900c2046c1af8fff06920dbc11e83ff127e060a08dc6010c1627ec2b286f71fd6290408b837916c608cc1e588931505042602e86010c16024436782df0212046c5204109812201741e2805d0c1602443008b39170e04244fd8deb100e1e8c402870f0aca0b243078125029e2902092c05d0c16024430082c9170e1b3c16f810913f615946f587fd0f6a04945cd8bbd0a96111428584310931049634280c50b123dac5de410980ba182c04886010d9e0b7c1bf807902122904300860b023739b42c38b9a8213080c4824091824a0174367809102122aea048c091024a046c13186c900ba182c095832306ea0da41b681e9129104ae7368bee8123049402e86cf000602440ab81bb157502461bf82630d920534001809115760c8c095823907a50496209811b00ba0494305860f1692161c0bbce6d16f1049608d805d0c160b2430786cf024a08343d78b1d13ba) (ReplayFast.packedGroup 6 0xe1c19280b90182214c1f440c1864a0eb41518123026e06840378b8d01e60a741ff81890d52115436640b995663d3c0f483a28087010c121832501720fa415181b9006902e62e4818680870acc021834302c1010e05c80350086079203bc15b0cea078c5d98a8116062edc59b900b182d010e03383ad064a0fa426c81bb0566010c03b80c10bee03342ed88c70b59030615183e90ed60c941d6845708b205fc00f85ad171a15c2021c067075a0c941f484d9023e0a8c098845b04fe0304021884f094216b42f184590b41079601a80b900ce0eb419281bb05460fa409181371ebe08e41af88e70ad506ee13081ad026905be1dd82a307d208f412486270cd102e605c81619eee00d209ac3a107b203ce1d081e5074d02e609a82b3067e0d0c01a80b9086218ec28584cf09ae3b8c258870701e6062205cc0b90a1600d205cc0350862128c01a40b3884e0622021d131083100d6159838905be0acc01a827907ee0acc01a827907d2019c1598387006a09e4139816100860cfc1a0807b016602e405d91311f0a11142fb83a1053e06ec380416187d20104021833f068201ec05b8f4f0e8604040b7403581fa00d209dc4fb0b4103ce2e2825f18050306079841905b20c4a01ac03504860fa409b82b3067e00d412183b91fa60a8c11c8187108900d60608227006a04ec0b08537044e030401a813b1df20acc033834304de06b41598341067e1c8c1d0413b85660e1c3638f5d0a4226ec42b8343067e048c09d4227818200d478081610a69078e59b8b0307822eda0b0c69f0d46149476b861509de17ca060c06705660e241c380c1006a0b0c113824307720b1c1ac824307723f4c19f81370a660e5c206864902c206ec11c818906ba071c0f1827e858f089c78088c3058d089e01a80c105660e1c1c4806705860c9c113834b0565089e1598343067e04dc0918533072e04ee2068067054611cc09d835d0472387411382970a9a09fa193c06705660e241c380c1006a1204161c83316e228a458f8b7515da2db432781d6806b0c9c27584c9072a090c1dc863d006a0b0c149884506b10e5615982a3072a0acc19283ad05460d0c39183a1053a2112391c2b306860eb415180672262106447644eb864e171406082b3070e0e24033872306960cfc24784ea8e4720cc5148b1f16ea2bb40f991070b0e192c3918b5489d714cc2758396864f171415982a3064a14f4193882704be20ba1a5cf5d0a6e0ab41cb869f0d4e09ac3ca8bc30695030606082b305460e5619383e884df23cc13f40c1872a0acc1c480670182056c19f848f0a6613ac1cb84c906861b54478826f11e7119c2fb48f185660d0c151834111db09fc12f884489d7384c782835a872b0acc19f806702b6123c1c480c109020e5429a84eb0d3e1e52474c587147919d633a8bb291cf3a1c0d048d5a1b62db2459ca011406193c5034845908a0eca156c5371eba1a7c156413b8546062409d41b9826e06e2248c5cd0921209e09b8716892301bc248808b104d033606690c31b59189e212863b0962240222ac4550ab9188e0668c8e8923052403786270c4602fc24848af8d721b9c4a8881491332da45ba860116c1122e14d848a91273e6c093488f9e96056a444c37718412206285863b09ad214e11e8249054606e61ff81b8906f214c41b42b391320a8c1598e1890a7184430789f4856708f412482b30311213e06480b7062506860d08f4e9093161c53c4675976e193c5d8437786ee18143058bac8bf7172c24544918b96209c70b8674891712c477a44618c76113a15fc88508c20afc2ac4485881a3872240c481092212142458c5e872b30142fd83948d2718dc349448f8b8a06aa15fc0cb057d122669d8d3317f512062478481091231ca422c6a70a4a06241a548418c76135241bca030c1a27da1f7c9e513de162c50343e587de0f9231ace1320ce18d2419c09913bd113e227862e904f18bc318808d00dd123e6ea848f18c11c06017845e87df0fbc38048238bb617da40ecb83172e162c5db470196ca2dca29cc6b70b161ba21f2c3e516dd14a636581510a51141e18788fe82ab1d042838fe08097012c60940e98e0216b2025c155087a19145ff8ca9009614e412080a7017603a425c8e3485a714d4379851720c630a40f082d29033159c2b089e28ff3142c7a247ed88221d723f0c5110f9f08d474847af9f0e08e43b147878116021c161440f9dc2103c78040e58de60392334c5ef0cd200c21a7c129069d1db65f78a148d1304a41d78bd30d121f1a106c1550482083479247658c8a055421e8f25209208323aac3af0d111d1683587048d130cc414883a704e21d0a339c13302421d02334c19510821f0a331d0290bce11da32bc3c11c8518660d781a48bfb39b488d419b804a066a04cc6cf0131178e1d888ae836f0ebc0db43b58de20ed22c9c0811865152635b8548856b021c15a4571804e265a2a7c6b30ae105be7dd816e893305ac3a2446b904e1d9222ed0810bf90e161d7838488931a7c42244458c9202743aa43b3a19a06221c2c2711dd50d9e2ab8e90837306e429a4327847a09241a1889e80cf0ecc1c282a300ce14d40a78537024610ac19342f59432161c57a42a9805a11741b34067870a0ecc35385270a4a019a0dcc439084e062444f41a788920e820c3c25f0cc505de2ba881e82b7))) (q (ReplayFast.packedGroup 6 0x4a41d88203039d0bde28585768177119423180bb05ed0f66324862c85430b1c039c37908520f641bc842909da0a840398260854310a4131837909da0a842ce843110050a8629b853d0d3e149c21c82a10aa90f661ec8e628877440c4d843d98d3e0f62214c37d08260f4416f442785ce1a2a20cc58907d11006351824f07fd0fae36583ea87f7055c1ff84e481af142c2d5838503c2035c2d043f78d8a44d21f8c5871cda2e5a1ebc63f1f16365c2a5803087ab071441043058b7a13d2163c2d917ee13fc79241dd83ba092204fc5170de60f5c7b040238b3a008a032c32b1d463d4c1ea809f058e0c14032409f8b96065403787cd013e1b521f5c32f1b710fa646286e887c304cc627853a81af18ec05d84ad0a06035a1ecc6a30d4e0c2a1ebc55720c50a660a78298878b0b642a2843f026614f21ddc32f01fe0e521dccad70bfe2b3a1d9c32b1d4509de364826304ed071e70981c709a9066e17e819a872b098c6f04389865a19f2125c32b049501d6289809d060a01d217fc0a3086a30b2171c5fb085612c415b84d4819f39a488980ce854300ac196825d12390a661eb871684c3398c5fc8f768383007c2188e631eee30b43fc8aa48137026c28881c0840b0ec431d9033038a047a0e0c0d10586056c0e2863b2066026c17f81c0838b18ec21584b1099d07061d8802909e2082409a409b82b618ec06886cf0136071477182050a06144c14c81fb0b4a380c2d48411117207044698261089214da14cc2d90586056c31d86cf01a2026c0e28ee307620a842a284f105320a7409a420585b2056c36780d1013607142e2863b1dc640cc2a2802b05320b8c0fd8205082222e41f542e38586056c06885b30b5a1b7c08f8eb904a907162e882de8137056c31d80d10a1607142598e3109a610d4043809b0df10716285815b0c76034477084311cc63ddc2c284cf0d4e06fc0e284ad0b5a065e5c685a0813718ec25985990b36134c04d80cf05c61a8c03781971e810d6625880308653143c73a42c382b60ca406842a18266437212ac1811f220a74018400183323d1c3ae8000823f0e542f740d1803e174416183870c161804001815b0d9e0f8412a83b9023e0eec18b80d1075e0a5407385fb045236443c1878d211a0a8444487cd06660d62150c2a1062e0f0475b8ff30cee433c38581d10c960b3427380dd1f1a1efc3bd40d18c160e2406883b314950346300860b078a21241e083171b26375c3c18587069603445bc43c587820c5c43b8a35141a364c119869b0f063adc7f98677219e1c2c2dc878d05de07442738ffb06a50eee1dc860b05861db208fc3b90586182c08f43b98c1e17441618e6d0131095630785d1058602643058387143e39b412a42c382b60b0c1b7c66102350b0e16186010c1e000c0ad8a2506de12cc0a282dc8767161c5d243ada1da148c1b980d881cf0ebc14a80df0daa17ec04380a309e2117431180e686831b541a080a309e102ce60b80b30e3d0e7e14a8134872b0a7422e42878a460a1c71843898c1618045cd858714810e1e25e815a870b142c21885ab0a6a14f42d982d11d0213421bac28f019d0b0e21882c286bf192c7c64145896614fc0db86a30289018e37a806286b30a547c6866b02690ace379833f0566284c33085c504d22b62189c33106250d2e6f6878d0a910d26294859705a50d067518e6b01bd0a0e2e28282867f18dc7e1411180ba0442193c63711b50c962b2854e86431b3c44c860f078908b6887822c8627173441741878b92061a184c02d0a310c062e5848a85b314948664185986a30f20b5c16b03090ad600f90d88387007c4064033809200ca0c3c331030d017e045805e828b070c06dc14501b5039e07382b485a721e473242c78c7a0a5452a82711172113a159c51706d107fe0ff82b285873b9c16942b38a2e1bdc001815b0c6e1a4c18080048547179c24f427386561ea41d1426f97d208f2125c25d105d092635186730a75090e29b814f18d907a628481e8847b3d744dd85210b3a0c2409c4227887610a42f74209853a15120fec1131c9507a637b85af07f607b42d041e583fa08242ef41e388da056a0ebc6370cc200120ddc29307e106263f5818883731d0441d41a188e20d220c7c5c5073d062670a8e8280973da4025417f94a6056a0b7c32111990586018875901fe1562098c131031d04de01884b70f61007e151801f049208f41ff83b30a6d007e00f8e1882631a8c73441238802133a08fc69514350446580860515fd007e1ba801e819b0ba482840c991be1a32060c16707bd01de2e28d308087010c1128035a06200d43a14043874e03cc3a1401f98ba007a01ac0c9053e03ca00fc24b00ce0acc1c48387006a010c00f807701820a4412183e9054606e2060c243064a019c1c282fb1d8901de0ad864d00ee03045018b3f161e2f1488381f300722922060c0771112056c32680c101fa17fc4fe8b0903ae290a060c15b018203f451040c18b0e39b459840b38b12192c631401f80ce00d400f816f0165007e0598325075a0a8c01a806705660d0c098811f00de0334313801e8167010c01a80c100ce0acc1c383ad064a02e415180b307d23db4088842709e502ce29184df064a0eb415182b30712019c1a1812300de1aa43668f0101660336417829d04b604d2060c3ad05660e2403380350086) (q (ReplayFast.packedGroup 6 0x41b2136c199052a09b2182c5f50bf213e43a342f38b8a355a176c22903c50aae114826b85e23ada0d0c30f0341077615581dc848309042008f2483bb09ac22981dd03820b7a15fd0d10a4a149c3e642878a460b640a7846a84d70774521826b0a22161c5ce897b050e107a135c1dd1486161c5ce8523150a09ac59d8bbb05e2007c56782ab175644bc86887750f3a3a32155c1dd1486161c7d08b9c84db0a2c36d41dd876209ac59d897b04da0efc5df83c116120cac1d183a1032a07745d58277878a09ce148829d007107764bd81dd0e6e08641e2426d87621a341368a85177e09ac59d8bbb05e20f743cc8ded04e62e7413b82a1a0c20f3a13bcb890b160fa2139cf9d08321a12136c649014a077c17b82de84d73b041354137833e04da135c4bd02b21bdc1c28fad05bd096e7ae880b1e01056637b83ab1d9d02ee23480bb2252118c66a802d02b21222110c5ff137904d612d822102690806321849a83d70ee456441d1803242f206ac32b07560f2c06a801f06f20744241820105421b2c784837a83a31bdc7b986251fc5063e7c68b6c825f0a1414a88d481ef07b4211405381ee2dc402e809902b618e46de846d14a6014c0978a27123e08fc2a2412f825e2d7421e85871dce2d4a097c0f716e2068c08cc05d01a1042e1a38291078903de07b8b1d02160e3c712410b831e289c07b8b1d00ce2a9c36c8aeb062e04644ee8d750f061e3472190c5002103de37780f70fde2baa07bc18f144e042c4ee8b73208e03da085c10b062e03da085c18f144e1bbc0858b5d123e024c535858716a6148c73282d91dce04bc0a7811301b210845538d5916d5063e377810b07e62d72092c1431c8634fc3c885890f3a049208cc10b16ba2dcc36c8aeb07822c7437883f3031e2dac0858b5d16e61b6457583c1163a019c553811914d60c5c1d586b9123e289c0e8811713ba074e1c7841a83a316dc119833b1ab21d143c1418f96e61b6457583c1163a0eac4a3411996e61b6457583c10231052635c83530aea395a085ce250702042c1c889dc82170524008815d0216057e29086c31e0214dc21782bf10ad05260858b7315d6007c553839113ba050c1c68b1d10223fcc3888229103611b41f28c1682330efc1da8b1c8217085c3778ca5003e2a9c57582291b221e0c3c6831716e600441c88fab13ba195c58e40f7803e2a9a038cf9f16cd00460e8810b162600445a1845100e22d145a480f70c0a2d2a07bc0f702172d340388b45021619545a380110a2a2d0a085c07103a600445a181190cee2b8c0af8b4900ba2d2c08583bf20da0bc453187690702091c869410b823219dc571805d16961b141958011168605242df8f13121a11b4529836b049a08fc3f5810b0061052608c867715c6057c02e8b4b0d8a00445a1807102921fbc1c086df0cde091c6be415f823219dc571815f023219dc1f6415f80ba2d2a08cc22900222fdc5a140f1871a03c2008c119168e01c45a28b4d0caa0044531823302b62d2c0c78ae30cee03de78e8b12802304640088b1302b62d2c1c68071168a17fc0788b48802304645a38071168a2d3432a81d30b6a242c48380f715c60f0418b8677182e3594117823710261e143bf8e490ade03ec205801081ef01c45a2815f00e203dc5a2418f80e22d140ad8b4b01ef374c07b411980e22d1408c815f8c022d2a08ccb4d02322c4c0af86371ba61bb457183c1031e298c1198677019a3b1a0c7c40711c2034a0afc07101ee2d1208cc071168a018c07bc5ff169101c60c780711f562c4a038c18f00e2258c571407182322d2407b8b4d168601c432585e11216241c0af81d1803e2a7a0afcc1710361e8c40a879110261e141e08677062e392440883dd07be08bc11b8e2f1d4e07440af80f905da1ce400686fa831f03dc08c8b491686182c5a541779b4609ca08cc45301ee2d345a180710c96298c00f8a9f04660464571867716260b0c7d58b4a823301744b18b4a81ef0c142378a6311362d2407b8b4b1f562c4c57185bd0e6e0bc400f8a9f04523adc5a640f795c601c4325801f042e2a7c114815b0c722d3433b90af162501c608c80711692284c70980f7091a12ec7c440f782ee2d2c5a1809b00e22d2413b811880e305dc5a580710c162d0a038d06f003e2a7c571831700e21ffc3c283370452085a038c1191fd217140bb8b4b031e007c54f8a630e3a2b8c5a6829d062e07ac1428e5b03c6294c56c822904d609b43c08253066e03dc3c487830eee1e34155835306ae0bcc33d83c700e2314a0c7c1190c7a11bc33c81771696046404c86c904c6063a0bbc11908b22d0c5a686c10b8a007c54f8fab179217d45898e1304c63c445098ae30c7a2d2475d8a62823304640ad8b4a82332d1c00f8a9f0bc23eac5898b4d08ca2d0c2db8ed11692193c245823712c62b8c18b86b9078242e40bb87e310261c9c3c287dd0efe1d7c7249125081603ec08c448b969a3eac589801f153e19dc36c8ae288cb2d347d58b130d822d1c00f8a9f0b7a11bc83785f514c62b8c1298317078238bc0bb878f16921e146c882290466429c5a141778d7205dc1a94459987e2f2a22bc69f1c65115627883a8889f017404d44498432007c128439f885610fc2a242e79ea61a9429f424f875e16fc6088295049e17ec22e84f105ce0e7a21cc2331ddd10a637b8ece839f) (ReplayFast.packedGroup 6 0x4b60ae81430896158c05d8d37211233ea081c01f155d008e011845e814f1bdc1c2404b841a256416c804b087a19140968ee7014d00d60158121020600d21bfc60b03b90df6290885686f700ac01282c88687043c29b42f3832a17ec037863b08ba157c317404180920102027c43d0096013c5fb42ed8ff6145c712910504f605bc61d42ab803e0e4a0e9c31105da36420d9c93501a6042430689ae8213034c22981090c0626b2084c45319da26a436089b30d6e042408d82e90c961fdc6e989a5071e268a069c0d313b606cc28a8012836706cc4e580d313b6074c03180528367007c155844f13be278406989db03a6014c41c8835020a0d0c4d381b313b216d41c682f28687074c029844f13be1bb406989db0c6e3ca2179cdd313850aae0e9805301a6276c114801f020a08cc20389a683a7074c4ef80f10c16004a100c2290e6d074e0e98fab13b2034c4ed85ff002618e46b441d39396074c4f0801f020a080400982ab0bfe2762155c9cb003e04140e989e1078208040099057134e0aac17480d313b60b8e7c688e101bd0aae06989db0d720cec1c7835f13b1080606989db0ed2269c155846c83a7270c19580d313b602641c085ff13b2171417983951e26154c0e940d381a603c62e8809881a70b8c009834301a63eac078836313b1034e17188351072007c08289e1002616dc4e5837d046e08bc069805306f603ee32783c121720c5c35c881310361e143ee877f0f46392430d840b01f60f7c0d7873481a70df411489e11396007c082834300260b8c6e9830701a6270c32583c10d72305c3f1881310360a143c287a3040239241ef81af13310df64e5834313c2007c08282e306fa014c6e980d31872270a1bec2e31396007c08289e10c9e19dc1bd4343802616dc4f0801f020a0b8c41c8835134e08cc1a189cb071a0dee36c89c286c717fc02943439e3a0b8e17189de812f0d0c04b41b38cc206ca187c6b321510b8e30b815a85a31924171424b8b9a092a06dc01b01b509962e48264859f0dfc1c441878476061a163c25115ad08260458208858b1744449416b82d63ce20ddc63d0375010e352804285473f2415142b18b8a124214fc6410fc10a6e27783fc84fb0ec41f98ecf002509363b98fe9050a378a10cc2ed1d6d074e364826307a5026682a80138026006c5a7864118a20d8a009c09916be004c02e8ae68133004c573824d06fa2c5a009c24d162e2d841a6809916be1bc4009858903a6086451180130b121a1210cc0130b12093458b8067034609f416787ab043109f60098589049a2c5c1a6809916be1bc45b081d3969e162c46980108027093458b8013069a02645af8b6100a60eac0e987831bda42c44a38b5a83a7093458b83ab00ce2a84511834d01322d7c4888d7503a6275a009c24d162e147c0098207076e42bc1da819903262024757424d849a02645af827d220a2d6213ec24d01322d7c3778b6115ce014c438833a849b1b6402e8b5e840b081414d8540845b443c12741b38d821bb413e86371ac106c6325838e81d303a411982f1056206c40d9833c83631e143cd81b1034903a611987750eee0c443cf86190679035e2188ee10a1614d406b8be10a46416474080e8834f0bf40d342218982160a10cc47f1cc9068655f8a371aea2bea091c43702fd04160918219020a26d44de860d136d048e41482c6820b048c4df8105034226da091cced220a142c4dc8221136e19143d68433024609e471242218442086632088291c6e1bcc28889b7020a26fc4ba855705710416367810483732f7c2918f6d004e3d02082c44f137d035606a82c2809f013c08241a19052141209bc587145104c600f8aa881532ad42ec4097809e04e2030c6b520d9016614b8f6480371bcc3208f2b012e114c00d8059045a3c8c224401b9d2204c404b84530c824004054801b08ea12ac09b86e3073601820cfc2fd1d9104de10c829e8263114c16e40a981523f246a983d6815319042298097047e0a7c291854b012e09347e386411cd213c41eb819f0b060ea425581ed061e109c0d0409788a6190404b822d015236546cb86a30d4a1a742e1829f1cd206e40cf8d530b060ea425584bb03da141a04bc2c505a2016632084b30262016437f8631026e067433285df08e2025a168c2d108a6190462882dc85a30b14320808d095612bc748857b0dc60e6c168801906623dbc22a837b03da0c3c752439b9d22023432086a1075207b418783cb06f60e6a168c6411d221b8c255808d05a2166c1e5c64103420c3c33342d1883a3a4416884af011a1aa4278843f1dcd0e6e274868e858b0b14255808b1d22166c1878108853f0a7c83a875a858b1904371839b1e05028e1d782c50886028c148803082db06643278767224a0a14252816d074d0f1e45c8f8c81af39b406b43b58996072a128c25107690ee621e817e814f32a40538cb109510ed63b685231cda3c946578ac684a301740fa809b158d009e0248101037a04e200ac0270116005404682510c7a18ca00dc02f003609420f5d10903d50e3e1e0906c871b364c35c83170f061c143c6869b0cee3adc7f990cf1c5e0b5417781db0a8e139c2ca437b89f622421bcc01f02710d5e2b485ac837f0c5c2d88e48820b04e408285348083098402041a9809206fc0d480671c4d033675b80cd0ced0cee35e83c10ca2)))) (q (q (ReplayFast.packedGroup 6 0xaba05dc08b00ba036446c808b02b601fc04180bb1116054447d85bf03a61dd410082ae8177022c0ad807d016a093c47d40b58136022a04ec05d011502360ad808b813a023405d8831003e02f444588ab010601fc0458117178e415447d409d817a02d404e8133803e220a04ec0b5011602f404e808100fe02ec41281f3022e06d43a883111aea1b6444340bb91ea027205ac09d016a23d405d86d9105902ee04e807f0266020c05a80bb1e5e23d488287bf0ee237b43d28854817704e40a888f50175054603f808321e104e609c88ef0cda20b209ccdd30706212a05ac13301160274040807f010607cc08b80b5178e06d43a883111aea04e46e98e3711c504e636c88ee8267007c2a8808b013a23d408281f3016a232c71b8ced11760bb44588ed10265036e178807f01063cbc3bb879f07c61dd418881af067902fe7658d908117022c06d808b017a04e443b8e37017e18dc38a4139811621fc04e808b027221b403f808d10c202f442c80831e5e1dc43dd8081010a1cbc676886a8273022c03f808d10c202f442c80831e5e1dc43cb87750622027404285231cca044c43f8e490c3e217443a8f13178e16fc43740bf8116027403e8e37017e3b4443788670267180c3df40f5916e161c42d40ef803e235a06dc01f10b502f61d7809d0c92310204ec085010602f44c5809d081e265449e86b701b6228407789830fe60efc14340ef81b6228404e807d0289036e04e89950a46023448180bd1316021403f80831e5e1dc43cb861f1306036c73684b3124605ac3068966813b022c04e887a817b02f400d894c817b022c2c3887a811702f404587710f2e0ec4077898b1c6e1cf44b38f1b130503be05e80850102022c3b887bb01ea253407780bd20c23b84343896681eb022c3b88797017a021404189950036262c30f80e11305022e05e80f511420234481807f01063cbc4c58e3712ce1aec04540f5817a0ebc03e808100fe020c05281df12ce04cc4a680f50f821f6478d8983052a1b5464985fb0a5504ce052807d033238e44678593138207ec255837481eb02f40468081010a0094077c93d0e5e2652075c5e9193102d603f80830169036600f88aa817b1bbc6fc808d017902fe3778f610a2e0d9a05ec6ef07623b3c1d88c410c820ec437787f507e6021403f8083112e23ec4b0896d12b63cbc7ab861e8177210c71b884a816b3cbc87081a4811b3c7404690ae813b161c4a6408d897a260c37b86e1003e23446f98ecf1142259c03f80830d01022e00f88d0810f0a5431e81b705ce157c31840418c76133c26b80a1008101ee39880bb1a6d01c63208ea480a3014406c4025881e19247ae8f010a4201c426184bb004a08d47158356804b01c404682d913763c041d7852100f61b1c2e280250e4101ee780807109763b84021840f1eba14844ab83570b3e1d0c1454071802a010c2078f5d00f601c42cf8743075e26ec16c80870f8501c678084c905b2010c2078f5d1dc214842d681a900e24094344820e80f719241d784d31c0219242698043081e26ec1d78ad108f62f8c03d808b017a02fc661407b85b20072038c55d090a1562021c3af00860a94290853502420ebc02183e11ca2005403882d919ae0072038c3af0052007420684a70d423e0417c8f4e8087394400a852101122acc7ae8133024206f402186c31e02156c20680930062121c36e807a8087010c0448f5d0266048411c80150356022409986c71ca20aa4278404382fa0a82016c07116e9009670a85cd0375007601884f121dd0056770802d004a0074021832b002a1b2c2908fe11c2a062420e8e88805b009400f826e804b0074122832b013a00947ae802d1e0102761d78df30c920cac04e88a71d663d742d48fb306f102761958ee117d23bfc290835d2155007600e81510a423b843248f010a6e10fc04e401d9dc23d7432489bb003a3c0404ec3af0f0e0cac36585210ab63f7c2068885005b14847f087af0f6e00b200ec3af0f0e0cac365852102a63c0402887eb0062088c1a3801f003901ee11186ae808717b44dd832b0a42217c7f085c1075e191c12387870612055200ec02d0271005600f801d0d4a0cb41978015137618f40208633011600c42eb859d08563a22020c08d06b100562908373003a0cb419783af0c7a00543c384cc802b0074352801f0082443c00a4041803a0cb419782d1006100767ae86cb003e3f842e685cb0086007431e83070562148430e401d875e148400e87c7016a04cc02040438a4204840168534808318f400e859d090e0c8c09c402d8862005e02081530d96399c184801704ea0e3200bc6cb005a009400b802b02c20104184807b0a5a0cbc02185a710be024c0e1407b82a60cbc365836a808701040a986cb1cce0c2400b801f004a00b4296802b02c213dc080832f0086217c0e1809d056e067a021c04106121b2c0168025002e00ac0b081ed02a6399c27b843d20fe0eec1d78df30c920b0413c84230b4603d2020c389020214b4197802d002e009400f823d091e0eec3b180ef092e09ec020807b01d60f642d988730dbe010a077c32f003e08f40a986cb1cce14b40168025002e00ac0b084f704c60dc40f6848f020209fc07782db0fae219474c86df0b650e4e41b80d2871b14b4197835d07d50e260158025005a1f1a121c57904850e161cb91290901) (q (ReplayFast.packedGroup 6 0x2b2c7e840bd862e0cdc19c8d930452044c6098b7e81770ec408f4035865614847ae89bb002a103c01a8792816b1a443f584d4800f001c07d40b1800e386a057c0070ea502b60038594801f001c00740ab800e42ca053c007204d027e0038ff0813b001c3964091800e02c2046c0070e55022e00386fc8107001c3ed40058c6e001203fcef3213d00860248ba700422d5c0c28b99003e2b0403f8afd220a2e7c71980c70d3e044c29a8e4908421e243e985ff08722e940838a7c80ff012436c8ba6809300845ab844f02462e62010c049174e01fc3368ba50c0e0082024c01f15820124308805d02b618243078ba515fa18dc5cf8b99027a32f203fc07f174e020c5cc8e370c222e92041c07f0c1e2e9a03fc07f220a1b645be8b9f089627c40248afd028601ea03fd06117321b0c72e860d1749012602489f10ace158c5d38ced16f9012602488f5174d01260248b9912a615845be8bf7137608fc1fd404988d201244f885670ac62e9c5be86ef220a1b0c7ae85211e022ac41be8bdd10c5012603f80490722381c3368b9f0bfe2e9203fc07f07062e9a03fc9530ac22df4167882a8093026c5d34021a0e22e7a004c0090c9201fa004c021140600247d689d48043012401086790726002405389d480ff002485789d4809300240ac89d48043002425e89d48013020c010807f1406190c02480090a2202943e7408380fe280c0418e3713ed020e024800913de00e4588407f80fe19e4024800913de161c4d082d7072501fe00489ef0b0e07d44d040498c7600841d880491ec6280a024c021009207d44fb4049809226c4178801f0ba210ec33c8021020a2144503826b139209dc19580210c760ec4503800910a233047b283a1074e15041df819520660f541ee82b104aa0fbc3cc864b0799012601086790012007c082885100860a541a38229140e0fbc8678065139100865dc8009940e006c01088b31402007c0828fa113ee280c00489a101d226c420789e50d6e01243ef8815224a01f604886e48093001c29183af2226007c4fb85b714060414428884d21a208a411b822f088a03ec4e482fd050d008600f81051f4227dc00d8a030012268407489b110a20512004cfa113ee006c5018f9d13ca1adc00480e1140100261d8816d0fb2205c85c881f0be22722003c08b00ba001c03e8049011a1da44524007811602ec004802100fa078c1148049000e204c04683c1182e192c33d8c111d8e04ca03ec049000e022c05d8009004218143df860b1026023444b8f8d1b4225b2024c007011602ec00480210c161e6c178911112da022c05d8009000e007c03f80831e5e1dd4308808d03a631944584009800e00843cd808d011602ec03e801f115202d447186390ed2221c17883dd077e078c0bf86111f1608a446e80db044e2172003c00702d6001c71b88ee800f0084409879b011a022c05d80490782305c38f864b0b12001c04e817f0e3a3f440f78ad4800f00843ff80bb0116379c3cd878f011a185c0048007015e02ac056865f0fce1cec3b0825706a2150c0608146813b022c010878f0c02179484f81528093022c02487bf0c0225b405d808d07b608b407788a50116078c11480be809326440468671114a03bc0a88e3712d9008600f808b00ba01241148021011a02ec1ed80e68093012404e80210f0a023405d83db011601f412780d10271012604e808d00421e1410880488043007c05e80210ee6022c04f80c3113a182c44b40c3817601fc0418f2f119608cc4b0409f8ee6027a05ec773011a16fc39b8229003e027e05e87850116220c6c8805d110d00860618021011a18dc0458f631c6e036404f87bf17ca075c1cc8013091e24bc2b08094813f38dc0468637011601f4304809f0025036608c808a81870234042c63718a10126045809b0271008600f804900421dcc05d807f010615444418f2f1196314400d80f4809300843fe8ded003e0ebc04682950c7a02ec1ed808b0d9e00947b188b5058e235c35880d9077e0f041d988a88043022c3c2802104523644024843d031101263c280210452063419e4021811a043c03e8021003210fc0b9804909660f143b9807f01060212024c43f011a18ec3b9807f010611e442080491eda021604286bb112a161c42c40859286161c437402185b21e140878161004201f4046819f01030a7444f402180fa02340cf829d00620c5c00380ab010202140898121020203fc19e80eb1d021c1c81b81a91a86030c6058d4702ca00820d4c08d011618ac39b818881d701f4046829d006204043e380bb07b6022c367808100fe164c64a86290c560aac64e83450ada400c3df8361082a03ac648419f862e023403e819f037606dc4e0810100de1cdc0d441bb811a01f404080850106351477a810100dd06de04684c302e606a604e816b82d6022a0cfc3170116304c0c4c09d02d7026c47141618ffa37b43c2808d00fa0ce40898c130e121a8c29383ff04aa192c12580bb0116026c4718c1712d9055635383150672044c876837309e1043e05d88070f461e14046807d052a17ec1a0808d075e02ec045829507b608a419e833702260c547a98ea301e60efc1ef83dd03de0ba47b887f1021e14ec261805d010d054e00f88ba8177022c1c380ba817f01fc04180be8273238c6c888ba81b31b9c3e2864b21f61efa05ec07f0106) (ReplayFast.packedGroup 6 0x39243d181af07bd01e602a8003069a034400f80050782056c30b86b30d9e25745d482c714fe171418b82eb05de005412980790c960fe45c085610696038c05f4079869a034400f815b0c2e1acc1e0895d05d6001436782c7062e0bbc00a82531476411c4fa867704520c4c164405585d2007c002834d02b60344367805517520b8c1634055869a056c1748003003e0f0435986cf00a619ec2e7881b0f460f7c0f787f101be021c25f82290b5a3644145805503d6079c89883c680b71f243d9809d013e016c1a840058bc20f040ad86b30d9e007c03c838f2222192c3ce87910c121794003909f000a07aa03cc0790c12001a03cc2e9003e18141a680d10d9e033451d82c7062e0f0435980790bca06fc0d7836480f3182400383c10c0a1acc7d4906d1026205440d82e90f0a1e443d183df03de07cc00f86cf019a0b1c4fa8e49061e01e40fe40cd8c6e1fea061c1e30d9e11a405ac14d05bd028e0ad900905e901de0ad83b10146022403b83bf07620e8c35388e50c220a64003407795be296c17886ad00ee41b2051c611000e18ec17b81bd1eed0236073815a80ef1844003815b0cf2044456f864b0cf601dc1ee8af10f3237b473985890b162bd4291888e80a71e0c3c28ded0f36105c3734015915e0d940a484e70cbe07543d9808c8027181c30881dc802317fc1bf4007803e005478e8007220a0052003c0111632014c00980150dde0044003869f0d561b1429b8ae902260f0472487830f0a37b43cd86e901332b2c1ef4007802a001c7be80150dde1b5c0088917144a161c5a88e650a463b9c16c814f1e4a01441c8836c80a70054882801116d1004e00a8011220a2a8a008c0a30022001c45f80148023004c00f8011000e00545558b2114de374c04c805301d23df4515401380222bbc5378011003e2aac04c83170026001c2ff8c5100a5004e4948a2b0b0e008416c8e650a463b9c82a811300a210840098d5916dd004600880b5000e0054376904f122a0ec400d85d28023004405ac0530bfe0262008c011000e00546e989150762006c43440118022415400983630b6a007c35a8fad152a364c18b87890f061c143e9851b0efa10e2008d0550026007c00380150bfe014c33680d30022305c883881303e61e146c980b48023005482a80130bfe014c33680d30dda0f04003864b0bca1a2c17483dd0f3a1e441a8814319da004205acc51141d001e00a800700a61b846f44007803e001c36e80cc800f001c05a8007151a028c0038a9515561e9c1788649149902d631d8572800f02d4324800714de028c59086dd0186014c074827d1455030e3708de90029001e05186dd000e030c0668ada8187028c003864100a618ec58d864f0b6e192452f83170d72364c3c487830fb237b4382861b2162146c2b784a50b1215f458a4007802a1b840038de900a5001e32480d9111a18ec53485b70c9e030c52b8317000d030e00a83810185036636e823301d209ac066827d142d03363f7801481870fdc00a4007a1720f0433b80c31026206c11b822f0f0a1e8c12c8006818742e42ba881081830f0409240b58c8a004a051cf1d002901f629183ad118200b602881b8802b415400980150136017400ac131002a28a41d8807d163e03040298b75005a004c05180b5033209b439288cf16da044c0f7816d0fbe1f9418887a31c920f7c2f88aec816b028c00a8a2916ea01f458f8b55069e010c0698011016a2bb418b83c1119102d600a8a290146010c060802d05be029432481c7124a0cac36480b500ca32a421f90ad0a89028e0168013002a28a401c8a6d00fa2c7c5ba80c100a6004c119826b15da0cac16f86c90b8a1a0c354402d802a07d45144015819a29b4060805316ea0054325864f031e00b200ac0f100262dd40668a6d075e030c576832b0182014c492858716aa00542919113028a19246f9801116da445c35b80d921a208a4222819b05fa028c7fb819d034d03663ef881509f9033603e8b1f0182014c07480988187030403e8b1f00a6030c53680cd045209ac5ba40cd818201f40298b1f01d22fdc00940c380fa2c7c49283af0186004c5ba83c1208e1ae400480d90c92033411d82c881b303040978052819b1ae403e8b1f0182014c15e82e906760e3c3d381dd0c961c645b640c380fa2c7c5ba9047041a002203ec0c100a63b0453680671552030c51483ab0b0e2d5429186f708521fd42078b7500262db400882330c9e16dc35b90d10fbe205403e861a81871bdc13e40c180362d54711813680e3192c038408986623152037c089032a01bc1d886390bba0bcc216829d073a17ba05fc7831b2102f66a982a2815b02f45bf80ad126e090205ec0bd017e01740ee40bf8db202f60568649013622fc0ee40a7982e1c7c27383c1062e1e8c3c5871107ba0f7c6c88e2f01ba075405340ad820602b45c380bd16fe182c0ee80bf0db22bca05fc0ad170e02f45bf8a7301b22c9c119826b171502b65c580bd16fe02fc00f8aaf14e608cc6e98af301822e142db80d9164e364c3c2879b0f0637b434d80ac81831bb406c8b270c6e03345c540bf817a03045bf40bd818603645938a73003e2abc36c8af3017a1e0c3c28ded0f3602fa06ccf1d01822dfc061c3b903b9030622781dc815b24c45c5871f07823f4460b84e707ba03740ea82cd015902fe3778b8b0e3e))) (q (q (ReplayFast.packedGroup 6 0x56c14e80bb17ca0c4c1df8b95045232f46c886110f06001c1a5845b16ed00ee009803b02b6004201dc011001603545c98605206a2e52009c6f720ca002a008c00b0022388c5d1401180222e5c21e800b00222e5c4a7824900223e545cb40118122004400986dd00160ec401d8773129e10c41948055007e016c53d8881011e02840318b311e5e189c14284f1017603cc17e87e880c7004c36e84db001500fe0058431007e29ec02dc0a5185900fe00881810016004c36e843100aa253c01f80bb0142220202ac501221900fe00986dd001610c4194801100761dcc4a7803f166217fc2c281dd011e1c641428f2e8023004c36e800b076200ec3ee80210cf22e8401c85b70c9e043405280110c1a186c1428007094a0b041a384771d120bec1348493104500ee01d8a7b0c1a001c3cd800b002600e436e84db00261b744a7800b16620bc41ee850b0c4e0efc20280ba8077007c55f80110f36008400583bd014a192401d82c1068e0ba4181827504522cc475b83dd20be2bea01dc64900160294306800700221e6c0108285052a061c5d085b7021a1f7c3e885850c92002c052894f084210d421285d5006208a40ca8169107a233c1748dc51661004e00583f320ca2e5a005c079002600ec0058765172d002e03c801300c62e8c51b806b00aa03a453d80790026016c57d800b004a2dec35f808b0c7a00ec4a7806b00aa0b2461385cd05260084821864b1dea41b433b82e904520af415d84bf17a1022e03580790026018c5d1894f146e015401d808b172e03a453d82c90eaa3ddc048c60d000d022e025803a80b7018c00980791746253c51b806b00aa00ec1648765065a2e5c074805b14f501e647a803a80e30f043c187851bda1e6c04c871e80d7007c01d801311ea2afa031c013007619b44a7812a807b00f41644055801600ec00988f5166100ee01d805513ce004c00486ef1e4a2fdc21e869f0a4e14f404b86d680ab004c01d80090dde002c4e6801f020a008403189c500aa27b403582331d6e19dc174807080d700ec02a89ed002600244d581070211015600f800b007604144e680130012266c07480550365018e01d80130db2002202dc2c90056006416c8689052200741388342807b114c0728fe503ca00f201dc01f02ba00ec0038055801a0bfc1304047a0aa2bd201dc03b00aa011c5cb805b0c1a2e8a02dc45300aa00ec0238b9700b6002c59881f300c6045c00f815d14f608cc19e87850f36180c0d281dd1746015e46085110de6046c16e8369053612e2023c05b00aa002c01d8b3103e6018c08b8e3717462fdc114833d0f0a1e6c0d2824714f500ee02d8063022e011c2b3860f00f207cc5b18ac50ede1b442a78e9505961ffc3fe880506320c6c3a787b50e1e015c0ba8171007601a403581d9036a06443a4874d0e961cec04584030122052c22383c90b221a6203cc00b165638dc3088b2e80c7015400f8abf0ace002c54b805b03e60084623805d151d016e02d8055146e183c308815b146228d4159846c80b7015451b86091465015602a805b20aa28c202dc055220a180c519405580b6015488286d90042411c57b86070c062be471b8af480b7015408b800b220a2cb467686d9164604b456e4055803e015471b8ed1156e180c55c4055803e2af400f86ef0da61b043038ab880270ee402e800b000a034457a400b9e3a004c02e800a80273b04005801307a22e8a009c00d0016104c009800680170154005800d000d015600581c1000d002e02a800b1e3a05643068b9680170154760800d0015015678e805b00aa2e8c0688b9480ab015402d80d102b607fc19380070c122e4a02ac05b00aa3c745cb84531e3a29ec57d8317003e018c5d085b704b601e400481a10f121f642044079861a1964105838b03d1016e78e83b91c6e2e8a02ac01f1e3a2af455f80d11c6e2ada024d05516ed003606b8f76800b007c002834d01a2056c47e8a1d001a2c9454c8325139e0b242e6829d09ba07da01ec5cd0056006412a400d829a0d340688005166a3b84005c611000d00161a680d1000a28fc00585870091002e002800b0bc2006c1bb400b800a0d34068815b00160dbc5da8611000e39b4153400b869a03445d64005869a007c002815b0d9e003431b800b05d200f402d825300aa192c33086770452030c15a800680ab18dc02a405b862e0ba41e088af0c960156379868a807b0d340ad80d1000a007c006800b05d22b0c379833e801719e41e08617069a0344359900d071e44443ce88010f22379c00582d506a60d4484f83150a862b0c2478aac8017139c1e086b30cbe1f9c39d87610f96184c2b38561007a076c0a3800b063e095c717403d86a20d5418e8256801b0d34068801f000a0f040ad86b300aa40341c791110f361e743cc878510021e446f68de700b6194c01e830f03b6003201eca110b0e02cc55b400d87821acc18b8eb71c92427c187908d0696084c0b1803d01f2003202dc34d01a2007c02a91110f3a20046f387910f361e143cc86b3071e192c80680050782056c3678a3b12ba2ea41638f8d062e411c75b8115213e0c3c53f834b046208ac16a81db001b00340584055800a0f040ad861700aa379c611880f188e1ff433d82cd03aa139c06e878d00b6197a02ac34d01a2007c1e086b300aa01e4029867b05e2173c5058a511036) (ReplayFast.packedGroup 6 0x8c732804101260032016c523000e0cac651814f0f5e1c6a000cf9d176e2e0c0078b370d6e00041df83c1018a2c0a000c3b1033225a401685890db63d1c35383a305c200dc25a8411000100de37c84a50db60a145d88e910fe62eca016c969076206640078b37003e2b24374881310361e143ee87a307be07bc0e481131c920ce45818697062a03141d38285005a0bf425a8c1d0c422ec2016c3b1033238e2007c3b70dee1fd401b400d9502003429181d10b3a28f45db800902262b240078b03062e39248238783166e1e3437b81f11706390c1df83ab029e1262007c007147a2edc004811312d20d245c180730ac61adc59b81f3009205d40b880690282148c2ce896900362ecc007802d1761003e0d287991bda1e7c38682f10c9e207c33f86e50786003a024c70f0f42069400d8bb2808f19240098007147a00944b483350b0e002c29191130dc6445c22f804106f61f1c03a87cd008e166c4758266808f444c43280cf051a110a020ca3d166e27dc16981f30b46169c6b5403b92d20f14148823b068d00de39f8bb1206a2ecc5db864f215e081c4fb80370332426426290be806f0f6c01b8b030dee081c009800700764134780403b80162edc5c1881d028614742b18778806f3fac59b402b976e2cdc0ca896905e2007c564802b07ba1e6c3cc87851bda14844dd81550f8a1e4c0ee402b976e06640c9819512d20efc1e08b03040a16ea00cc3b112d2006400ec0890789006659b83b112d22ec434683c505b22ecc00c802b0662138c327801d074e0efc54081ad044a0bc4030906d03ba1aac1824033874e38e407b4027803e2b22010c01b00150016009805d0009004e00983b10862414c16b8f770a1603f444081210082009c04440139cda10c47bb800d0a6a30b43aa85270065001682a8004802304a472781cf20a60ec47da85c70d46130c02680810c65001604d83870022001c56f815b000a0ec439e8611166900461c3815b000e004c002801107621cf43088bb48023004c1c38005003e00440ad8085000e00843088a7e8043068c36780070c2209444ae80211bce159c2b087030725008618b83c10ffe1ff440387851bda1e343d180a7182e1c7c187911107be196c32e8ea703b60bbc0574013870e00440038b05002600843088b008043006c17a401382b60ec403b873d160100461c3800700220014009802515e1004e0028b0511ca056c2b080950ffe1ef404380a3094a062c0a2872f001500461c3815b000e010c01080110ffa37b43da8013160a2bc4136800b0dd640b41af8afe8027008400f815b000e18443048013064219c45da40218086001c1a78818802700443fe88071bda029c0be82508023396c144400b807600dc0108047165e0044336800b1bbe0042005c013004200dc56e89cd1646050c00580070ac60044882807b08962cb2023c03700422cac0058090806f3c74008400b80221b6400880371e3a008402a8b2b1bbe2cbc005850d0bfe2cb201bc011030a004471280111e3a441437780370092145c0f080471afe0bb2023c04702dd01260108b2d0bfe2cba01bc02100223c745954021803e00dc010804880ab06140084049a0aa2ada010c01f006e00840098a8e804301540058039003e00dc0248abd0042015452782f10d7206c401b8049157a00442ff8ab90c76002c0c087190412115c63a404981920082023c13b0e2500de01b800b0022393c3538e510dde0ec410187332202065a01bc0370026011c01b802100b6004418b83c10dde01c40928e4902263d74024403780221bbc01b8233004201ac0328dd300223b4472e8af70d3e16d429b8535022610847e0833c80cb008401b80110dde01ac009910500c901ae0388d9280cb17443944037806e015453b80110dde0fcc0054063862e030201bc01100161bbc01b805b0026008452c831714b20f0400886ef030a049476a815f14e1016e010805b0016018c30b803900c9018e03189ea80cb41544f3406380c614544f3406380b626ac119801100160ec46f489ed04d617fc30689c513d2001c362832b0702098c2e282830615016e41f80110016008405288ad00b627ac3f886d505d208a475b80651389016e008800b115a27b432481df13ce029430b860d0bfa001a02ac935002100fe3038006807707d400540138db200460058013002202140ad402f84c61b241958176802700440ad8011005e004c2278b9480270044017801f00260174305860516562bd455b802117261acc18b83c10b8a00ec53b82f120ee01fc1c7879d0f32094c32588010f2237b41fc86d10a922dda01dc01100ba004c046802f003e004c00882290c162cac01080110d5a01743058af5156e0f040298d90805f004c008802f00762cba017c011005e00fc02e8af8807f004401dc61118ca001a017c021069a004431c85bf0152002c0ef801f0026068c1e0802f12962af453c81d304321e7440a82ef07be305c38f81ef03aa192c27380ab0e3a1d5c1d8803b045205cc03784c3039500ee7f98cbd02ce07e2017c3c100221acc00581df003e18140178219149e2ae483b838f042e1e6c3258229049900be008800b03be007c1788a4f03a6205433d8c168027004c00583b7002200bc4a2813f013500be01783c5001500be009801f002200840058019005600bc01d841304be0b0c57a8ab7062e)) (q (ReplayFast.packedGroup 6 0x3c0028037076200740ca80270c76008c0008009137600a4018827305e500261d88005006e003c00e8195004e009431d802300260044004800100761cf4021802b0a3a162c03590f7001a00ba011c5bf093a1774220803109e2008c14e9078805326ec4104027803a064c0028037060215040e2401d8762001401b801c804b001c00cc6dd000a18ec013400f89b618ec00286f7004d001e02580070017136c0144007876200640058089000e003c353804107460e9c01882e10fd9003e02b8066801700141d8800b0d461a9434e8e98801700641d8800f0016019c35380330745003e00c83b10dc60014012800f0f72169c3ae803d074e0144278403d876238e4028842309c5009600c800507621a9c1d38e2d20620a5c13984110002072c26185dc8033013400c4007809201540334005803e001c1df817d1d82006c00240079d8200a41d880070742431c353839f0a69001e7608007032600a4148828f0c9202942a0839f09ad001e1d88007074a0e8c14883330c92233c70190330cc5001e76080290762001c1f083b10c920294467810b1c06073410d81210cc5001e3538025016e032c00340259d8200a43538e21051e0ec432480a500be150462784d680330194005c04b0015001e0c98271089a233a002c2c703be00040308035000e0094002805b102a14e2003cdf9014a0ef4324804b039a233c2d38e03001e14cc8144005821608a415f4003800644140034003887e10f425d8001009e004c288801f058e00040038003084210ac2638019008e01a401e803f07fe434440a80450b8a00147308e6e808b0d140168317108e00141ad864b006a42bc60b8058807f144c28180030b92097c56690af09e2119c0d580451b7e0aaa01ec01f058e10ac001842102ae060c12f82ad022614cc3b1802d062e3564002829d1de900662648019039e005a00cc4c9098e10ac00384970032172412f823b050220f415580251b7d006624b8009098e144c281842b0a22000c01890af09e200f41d78025005a02e477c803f00b5001e009806d11ea14440368f1d1c4a33b400f80c71c661b140bc80ed0d5637ec00c80ad00c6001c585803f13fd001e0898007020a271c4fd8e490782014a003c0ad1bf601ac0038143160e024421e8afe80c72744570803f80d6050c003cd37000e2fea00cc06d1e3a33b400f8e330d8a1bbc01f8019087a27d45c08bb5158e2cd40318b0080db10f405a400788fa001a035c563000d002e2c0800a80cf160c00540658956002a02bc4b30015015625b800a80a312bc005404d8b32002a025c19900150126297800a808314c40054023843e008a01ec2150335008e12e81348037004c00381f50081005e00f80170c7601247718013000e006c7eb8001007a01f4011403d80923f5c000801b002e18ec7718013000e0b2414e88bd0047002c2c3804a8037005c1b78048802f012400b801b193e114c62e803d00ad005e00f8049002e3f5c0004017809a161c0058523000a013c16380170faa1e2c7308d671c92011c011802c802f01342c3800b009e005c0248ee7058e148c8898fbb0026108421f842b07ce0b14114823300d2019c7608445030e11ac05e82fd0b360b92027c0130121008e2918049092a3eec0119113075e3b9c210843f1cde00c411484450335013602a8013000e4154020401780923d744dd85211e021b1c83080010026103c16c80070016161c03284f108e606ac08e801710ae17ac08d804b8c1a0152024d055002602d2011c52f1a1500861c28006800b00842918f2500090086002802103be008c00540418c1a0002002c0050026049a011c58700a10086002802100a2004c0fa81268043007c0d1800500920104011804d0ae603a4000804b009d001600280510b0e0082002c01b0c821bcc14f806d1fc900060028000801300140044069800a2f32033c0051c1d0196002887c80c300144c6405d800a261a02dc005171d01660028b3e80ab00145244051800a291a026c005167901260028bc0808f00145444043800a2982020c005150d00ee0028a8a806f00144514035800a2f12017c00514b900b60028b0e8057001453a40239d82007c00286f70046291c013c005007241940004023800a0eac4c281a30b0e42bc00583f5004500663018006801f15fc005400d80260ec41e282d904e6092c02c821d0c6a09942304001801a0004005400d91d200340078b36801b003400588e9004e010c5db80271c462ecc1d8896915020bc400c8bb10c9e1e9c581802b20da00d465f402b976e009c7118bb315020bc400c8bb10f4e2c0c19586cb076225a41df83a10a42088c1e24019804e2a045db8e2317660f6c0158018804f0ec40068bb71706207435b803b1502009c01686e910361e8c1ee82f10e7a2eca016c02707622edc4b483bf07822c0c1958f810742064c102402780762a040068b83176e1adc40e83b117621a345d982f10c9e40348368b03077e00bc00982de8003003459b83ab1bfe000432c84c71dcd00060068b3700ce0eac6ff80010047148c77382d304860882006cbb7000228f400681f313ee008c5408001147a25a42918e651dce006c5d982f107e20b64028802d17621e9c5814023803e2b241ed8001075e011c732400d804e000451e8bb712d23cd46aa8b0300360fc4003833507b6148c1a49113005a) (ReplayFast.packedGroup 3 0x40028007000614d2000c0070a6a14dc0098000800f002400640018002001c0bd800e800f001c004800a801f000c010400585720012006c4e10009002e369800480131bbc00240078d8200160028016800333b400b8ced20c20002002d055000300646288001003600d2000c01f18a2001400780010072185c003800900160034119801b00ba00b418b86b9219e1a6c75b83c10b1a163c2dc85b505de0bac0418014801b006c163400b800a00040098c510072002c00682de801f314426d801b00b100362e28c5120060032004c005001200e482a80008013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25564 : (runProg 6 (evenMask 217) (s25564,get4 s25564 0) p25564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h64 h84 h93 h102 h106 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25564 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z796,Z4899,Z796,Z796⟩,⟨Z1656,Z6766,Z1656,Z1656⟩,(R u52 Z2668 52)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4120 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5301,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u52 Z1830 52),Z6889,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2912⟩,⟨⟨(R u65 Z418 65),Z4452,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1217,Z5496,Z1217,Z1217⟩,⟨(R u102 Z2057 102),(R Z7178 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3323⟩,⟨⟨Z593,(R Z4708 u127 127),Z593,Z593⟩,⟨(R u84 Z1429 84),Z5804,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7548 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4989,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6803,Z1712,Z1712⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u102 Z291 102),Z4247,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1076,Z5357,Z1076,Z1076⟩,⟨(R (R Z1869 u108 108) u116 116),Z6937,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u106 Z473 106),Z4506,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1256 u29 29),(R Z5597 u127 127),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7252 u28 28),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3378⟩,⟨⟨Z647,Z4749,Z647,Z647⟩,⟨(R (R u93 Z1495 93) u125 125),Z5833,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2453 u127 127),Z7668,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4026,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,Z5048,Z897,Z897⟩,⟨(R u102 Z1757 102),(R Z6835 u108 108),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R u71 Z326 71),Z4296,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1126,(R Z5396 u127 127),Z1126,Z1126⟩,⟨(R u102 Z1956 102),(R Z7018 u108 108),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u121 Z3046 121)⟩,⟨⟨Z500,(R Z4618 u127 127),Z500,Z500⟩,⟨Z1326,(R Z5651 u127 127),Z1326,Z1326⟩,⟨Z2194,Z7300,Z2194,Z2194⟩,Z3430⟩,⟨⟨Z690,(R Z4798 u127 127),Z690,Z690⟩,⟨Z1560,Z5869,Z1560,Z1560⟩,⟨(R u121 Z2541 121),(R (R Z7763 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),Z5245,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1814,(R Z6859 u108 108),Z1814,Z1814⟩,Z2852⟩,⟨⟨(R u7 Z344 7),Z4346,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5438,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z7069,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3208 126)⟩,⟨⟨Z548,Z4683,Z548,Z548⟩,⟨Z1376,(R Z5697 u127 127),Z1376,Z1376⟩,⟨Z2250,Z7454,Z2250,Z2250⟩,Z3501⟩,⟨⟨(R u71 Z740 71),(R Z4848 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6741,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2613,(R Z7829 u108 108),Z2613,Z2613⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 Z802 112),Z4925,(R u112 Z802 112),(R u112 Z802 112)⟩,⟨(R u1 Z1672 1),Z6772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 Z2674 52)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4196,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,Z5310,Z1030,Z1030⟩,⟨(R u52 Z1834 52),Z6895,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u65 Z427 65),Z4478,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,Z5501,Z1223,Z1223⟩,⟨(R u112 Z2064 112),Z7193,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3331⟩,⟨⟨(R Z598 u108 108),Z4722,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1435 84),Z5809,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2401,(R (R Z7593 u28 28) u108 108),Z2401,Z2401⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3988,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,Z5000,Z864,Z864⟩,⟨Z1741,Z6812,Z1741,Z1741⟩,Z2761⟩,⟨⟨(R u7 Z304 7),Z4255,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5361,Z1088,Z1088⟩,⟨(R Z1893 u38 38),Z6950,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u106 Z479 106),(R Z4512 u127 127),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u121 Z1271 121),Z5622,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z7258,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3386⟩,⟨⟨Z657,Z4775,Z657,Z657⟩,⟨(R (R u93 Z1499 93) u125 125),Z5854,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u112 Z2500 112),Z7698,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4038,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),Z5054,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1770,(R Z6841 u28 28),Z1770,Z1770⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u71 Z330 71),Z4302,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z5406,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1963 102),Z7039,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z3059 121)⟩,⟨⟨Z518,Z4632,Z518,Z518⟩,⟨(R Z1338 u122 122),Z5677,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2207,Z7352,Z2207,Z2207⟩,Z3445⟩,⟨⟨(R Z701 u110 110),Z4811,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1579 u29 29),Z6716,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2548 121),Z7781,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩⟩,⟨⟨⟨Z156,Z4086,Z156,Z156⟩,⟨(R u84 Z997 84),Z5254,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1818,Z6866,Z1818,Z1818⟩,Z2863⟩,⟨⟨(R u71 Z364 71),Z4351,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z5449,Z1182,Z1182⟩,⟨(R u71 Z2007 71),Z7073,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z555,Z4688,Z555,Z555⟩,⟨Z1389,(R Z5701 u127 127),Z1389,Z1389⟩,⟨Z2295,(R Z7470 u108 108),Z2295,Z2295⟩,Z3517⟩,⟨⟨(R u71 Z748 71),Z4878,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,Z6748,Z1637,Z1637⟩,Z2632,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z4946,Z811,Z811⟩,⟨(R u65 Z1694 65),Z6776,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 Z2683 52)⟩,⟨⟨Z268,Z4208,Z268,Z268⟩,⟨(R u93 Z1054 93),Z5323,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u52 Z1838 52),Z6919,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R Z2929 u116 116)⟩,⟨⟨Z436,Z4492,Z436,Z436⟩,⟨Z1228,(R Z5507 u127 127),Z1228,Z1228⟩,⟨(R u112 (R u102 Z2070 102) 112),Z7218,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,Z3339⟩,⟨⟨(R Z625 u29 29),(R Z4727 u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1440 84),(R Z5815 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2418,Z7613,Z2418,Z2418⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3999,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z881,Z5030,Z881,Z881⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6818,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z317 7),Z4267,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5386,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1903 102),Z6983,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z3021 57)⟩,⟨⟨Z483,Z4601,Z483,Z483⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5630,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2128 121),Z7265,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨(R u46 Z667 46),Z4782,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5858,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z7722,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z915,Z5202,Z915,Z915⟩,⟨Z1791,(R Z6845 u28 28),Z1791,Z1791⟩,Z2830⟩,⟨⟨(R u7 Z335 7),Z4307,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5412,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z7049 u108 108),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z529,(R Z4646 u127 127),Z529,Z529⟩,⟨(R Z1362 u28 28),Z5682,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2226,Z7369,Z2226,Z2226⟩,Z3454⟩,⟨⟨(R u7 Z710 7),Z4833,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,Z6724,Z1584,Z1584⟩,⟨Z2560,(R Z7799 u108 108),Z2560,Z2560⟩,Z3778⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4102,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1002 84),Z5277,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,Z6871,Z1822,Z1822⟩,Z2874⟩,⟨⟨(R u71 Z369 71),Z4360,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1197,Z5475,Z1197,Z1197⟩,⟨(R u71 Z2016 71),(R Z7103 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z569 u28 28),Z4696,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1393,Z5705,Z1393,Z1393⟩,⟨(R u46 Z2304 46),Z7503,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3527⟩,⟨⟨Z761,(R Z4882 u127 127),Z761,Z761⟩,⟨Z1644,Z6753,Z1644,Z1644⟩,Z2659,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z4960,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z6789 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2735⟩,⟨⟨Z287,Z4235,Z287,Z287⟩,⟨Z1062,Z5346,Z1062,Z1062⟩,⟨(R (R Z1865 u108 108) u116 116),Z6925,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z462 u42 42),Z4498,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1244 57),Z5593,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2074 112),(R Z7248 u28 28),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3353⟩,⟨⟨(R u93 Z635 93),Z4739,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1478 93),(R Z5827 u127 127),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u112 Z2429 112),Z7636,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4003,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),Z5042,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1753 106),Z6826,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z321 71),Z4290,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z5392,Z1114,Z1114⟩,⟨Z1923,Z7002,Z1923,Z1923⟩,(R u57 Z3031 57)⟩,⟨⟨Z487,Z4610,Z487,Z487⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5644,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z7277,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3424⟩,⟨⟨Z680,Z4794,Z680,Z680⟩,⟨(R u126 Z1544 126),Z5864,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2516 57),(R (R Z7750 u28 28) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4055,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z5214,Z943,Z943⟩,⟨Z1797,(R Z6852 u108 108),Z1797,Z1797⟩,Z2840⟩,⟨⟨(R u7 Z340 7),Z4319,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5417 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z7059,Z1977,Z1977⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨Z543,Z4676,Z543,Z543⟩,⟨(R Z1366 u28 28),Z5693,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2238 u108 108),Z7427,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3489⟩,⟨⟨(R u7 Z722 7),Z4844,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1604 u127 127),Z6732,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7822,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3800⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4114,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1010 84),Z5289,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u52 Z1826 52),(R Z6880 u108 108),(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2878⟩,⟨⟨(R u1 Z389 1),Z4422,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),Z5485,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),(R Z7141 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3318⟩,⟨⟨Z575,Z4703,Z575,Z575⟩,⟨(R u84 Z1425 84),Z5793,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2334,(R Z7524 u28 28),Z2334,Z2334⟩,Z3534⟩,⟨⟨(R Z780 u48 48),(R Z4893 u127 127),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1652,Z6758,Z1652,Z1652⟩,(R Z2663 u116 116),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 Z797 112),Z4901,(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1657,Z6767,Z1657,Z1657⟩,(R u52 Z2669 52)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4191,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5304,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1831,(R Z6891 u28 28),Z1831,Z1831⟩,Z2914⟩,⟨⟨(R u65 Z421 65),Z4463,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),Z5497,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u112 (R u102 Z2058 102) 112),Z7179,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,Z3326⟩,⟨⟨(R Z594 u108 108),Z4715,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1430,Z5805,Z1430,Z1430⟩,⟨(R (R Z2346 u110 110) u125 125),Z7587,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z4996,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6806,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2746⟩,⟨⟨(R u102 Z292 102),Z4248,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1077,Z5358,Z1077,Z1077⟩,⟨(R (R Z1870 u108 108) u116 116),Z6939,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u106 Z476 106),Z4507,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1265 121),Z5617,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z7253 u28 28) u108 108),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3382⟩,⟨⟨Z652,Z4769,Z652,Z652⟩,⟨(R (R u93 Z1496 93) u125 125),Z5835,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u112 Z2488 112),(R Z7669 u108 108),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4027,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),Z5049,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 Z1758 106),Z6838,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z327 71),Z4298,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1127,Z5403,Z1127,Z1127⟩,⟨(R u102 Z1957 102),Z7019,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z3047 121)⟩,⟨⟨Z503,Z4627,Z503,Z503⟩,⟨Z1328,Z5674,Z1328,Z1328⟩,⟨Z2196,Z7301,Z2196,Z2196⟩,Z3433⟩,⟨⟨Z692,Z4801,Z692,Z692⟩,⟨Z1562,(R Z5871 u127 127),Z1562,Z1562⟩,⟨(R u121 Z2542 121),(R (R Z7765 u28 28) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4072,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),Z5249,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1815,Z6863,Z1815,Z1815⟩,Z2854⟩,⟨⟨(R u71 Z361 71),Z4347,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5445,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z7070,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z550,Z4684,Z550,Z550⟩,⟨Z1378,Z5698,Z1378,Z1378⟩,⟨Z2251,(R Z7457 u108 108),Z2251,Z2251⟩,Z3503⟩,⟨⟨(R u71 Z742 71),Z4870,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6743,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u52 Z2619 52),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 Z803 112),Z4931,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u1 Z1677 1),Z6773,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u52 Z2677 52)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4203,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5312 u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u52 Z1835 52),(R Z6897 u108 108),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u65 Z428 65),Z4479,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),(R Z5502 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u112 (R u102 Z2067 102) 112),Z7195,(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,Z3333⟩,⟨⟨Z599,Z4723,Z599,Z599⟩,⟨(R u84 Z1437 84),(R Z5810 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2413,(R Z7601 u108 108),Z2413,Z2413⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z869,(R Z5001 u127 127),Z869,Z869⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z6814 u108 108),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,Z2764⟩,⟨⟨(R u7 Z308 7),Z4263,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5362 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1899 102),Z6964,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3018⟩,⟨⟨Z480,Z4590,Z480,Z480⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5626,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2123 121),(R Z7261 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3388⟩,⟨⟨(R u46 Z661 46),Z4776,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5855,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u112 (R (R Z2501 u108 108) u110 110) 112),Z7713,(R u112 (R (R Z2501 u108 108) u110 110) 112),(R u112 (R (R Z2501 u108 108) u110 110) 112)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),(R Z5055 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1773,(R Z6842 u28 28),Z1773,Z1773⟩,Z2825⟩,⟨⟨(R u71 Z331 71),Z4303,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z5408,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1966 102),Z7041,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u121 Z3060 121)⟩,⟨⟨Z519,Z4637,Z519,Z519⟩,⟨(R Z1339 u122 122),Z5678,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2210,(R Z7355 u28 28),Z2210,Z2210⟩,Z3446⟩,⟨⟨(R Z702 u110 110),Z4826,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u93 Z1580 93),Z6720,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2550 121),Z7786,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩⟩,⟨⟨⟨Z159,Z4087,Z159,Z159⟩,⟨(R u84 Z998 84),Z5255,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1819,Z6868,Z1819,Z1819⟩,Z2864⟩,⟨⟨(R u71 Z365 71),Z4352,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1184,Z5451,Z1184,Z1184⟩,⟨(R u71 Z2010 71),Z7075,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z557,(R Z4690 u127 127),Z557,Z557⟩,⟨Z1390,Z5702,Z1390,Z1390⟩,⟨(R u46 Z2296 46),(R Z7479 u108 108),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3519⟩,⟨⟨(R u71 Z749 71),Z4879,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,Z6749,Z1638,Z1638⟩,Z2651,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4948,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z6782,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 (R Z2689 u20 20) 52)⟩,⟨⟨(R Z269 u38 38),Z4220,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1056,Z5325,Z1056,Z1056⟩,⟨Z1845,Z6920,Z1845,Z1845⟩,(R Z2930 u116 116)⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨Z1232,Z5589,Z1232,Z1232⟩,⟨(R u112 (R u102 Z2071 102) 112),Z7220,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,Z3341⟩,⟨⟨(R u93 Z628 93),(R Z4730 u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1443,Z5823,Z1443,Z1443⟩,⟨Z2420,(R Z7614 u108 108),Z2420,Z2420⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4000,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,Z5031,Z882,Z882⟩,⟨(R u102 Z1750 102),Z6820,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z318 71),Z4278,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1104,Z5388,Z1104,Z1104⟩,⟨(R u102 Z1905 102),Z6991,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u106 Z484 106),Z4602,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5638,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u106 Z2171 106),(R Z7268 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3415⟩,⟨⟨(R u46 Z670 46),(R Z4783 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u126 Z1539 126),Z5860,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),(R Z7734 u28 28),(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4046 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z5204,Z917,Z917⟩,⟨Z1792,(R Z6847 u28 28),Z1792,Z1792⟩,Z2834⟩,⟨⟨(R u7 Z336 7),Z4308,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z5413,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u102 Z1974 102) u110 110),Z7053,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,⟨⟨Z535,(R Z4648 u127 127),Z535,Z535⟩,⟨(R Z1363 u28 28),Z5684,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2230,Z7378,Z2230,Z2230⟩,Z3469⟩,⟨⟨(R u7 Z713 7),Z4835,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,Z6726,Z1585,Z1585⟩,⟨(R u52 Z2564 52),Z7800,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4103,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1004 84),Z5280,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1823,(R Z6874 u108 108),Z1823,Z1823⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z370 71),Z4362,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1198,Z5476,Z1198,Z1198⟩,⟨(R u71 Z2018 71),(R Z7130 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨(R Z571 u28 28),Z4698,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1421,(R Z5706 u127 127),Z1421,Z1421⟩,⟨Z2310,(R Z7512 u28 28),Z2310,Z2310⟩,Z3528⟩,⟨⟨Z770,Z4889,Z770,Z770⟩,⟨Z1646,(R Z6754 u28 28),Z1646,Z1646⟩,(R Z2660 u116 116),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4963,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z6795,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u102 Z288 102),Z4236,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1064 93),Z5348,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1866 u108 108),Z6926,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z467,Z4502,Z467,Z467⟩,⟨(R u57 Z1245 57),Z5594,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,(R Z7249 u28 28),Z2083,Z2083⟩,Z3357⟩,⟨⟨(R u93 Z637 93),Z4743,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1481 93),Z5829,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u112 Z2431 112),Z7642,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4014,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),Z5044,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1754,Z6830,Z1754,Z1754⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u71 Z322 71),Z4291,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,Z5393,Z1123,Z1123⟩,⟨(R u102 Z1951 102),(R Z7005 u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u57 Z3032 57)⟩,⟨⟨Z493,Z4614,Z493,Z493⟩,⟨(R (R Z1312 u28 28) u58 58),Z5645,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7283 u108 108),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3425⟩,⟨⟨Z681,Z4795,Z681,Z681⟩,⟨(R u126 Z1545 126),Z5866,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2518 57),(R Z7751 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4059,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),Z5216,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1799,Z6855,Z1799,Z1799⟩,Z2842⟩,⟨⟨(R u7 Z341 7),Z4322,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z5431,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),Z7061,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,⟨⟨Z545,Z4679,Z545,Z545⟩,⟨Z1372,Z5694,Z1372,Z1372⟩,⟨(R Z2239 u108 108),Z7437,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3491⟩,⟨⟨(R u7 Z723 7),Z4845,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z6733,Z1606,Z1606⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7823 u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3801⟩⟩,⟨⟨⟨Z189,Z4115,Z189,Z189⟩,⟨(R u84 Z1013 84),Z5290,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1827,Z6884,Z1827,Z1827⟩,(R u52 Z2885 52)⟩,⟨⟨(R u1 Z396 1),Z4447,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1209 84),Z5486,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2023 71),(R Z7154 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3319⟩,⟨⟨Z583,Z4704,Z583,Z583⟩,⟨Z1426,Z5794,Z1426,Z1426⟩,⟨Z2336,(R (R Z7527 u28 28) u108 108),Z2336,Z2336⟩,Z3545⟩,⟨⟨(R u112 Z788 112),Z4895,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1653,(R Z6760 u108 108),Z1653,Z1653⟩,(R Z2664 u116 116),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 Z799 112),(R Z4902 u127 127),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1658,Z6768,Z1658,Z1658⟩,(R u52 Z2671 52)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4192,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z5305,Z1023,Z1023⟩,⟨(R u52 Z1832 52),Z6892,(R u52 Z1832 52),(R u52 Z1832 52)⟩,Z2920⟩,⟨⟨(R u65 Z422 65),Z4464,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R Z5498 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z2059 102),Z7182,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3327⟩,⟨⟨(R Z596 u108 108),Z4716,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1431 84),Z5807,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2347 u125 125),(R Z7588 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3983,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4997,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1739 102),Z6807,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2755⟩,⟨⟨(R u102 Z293 102),(R Z4251 u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1079,Z5359,Z1079,Z1079⟩,⟨Z1871,Z6940,Z1871,Z1871⟩,(R u121 Z2962 121)⟩,⟨⟨Z477,Z4508,Z477,Z477⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5619,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7254 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3384⟩,⟨⟨Z653,Z4771,Z653,Z653⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5836 u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u112 Z2489 112),(R Z7690 u28 28),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4030,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),Z5051,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,(R Z6839 u28 28),Z1765,Z1765⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R u71 Z328 71),Z4299,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1128,Z5404,Z1128,Z1128⟩,⟨(R u102 Z1960 102),Z7037,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u121 Z3048 121)⟩,⟨⟨Z514,Z4628,Z514,Z514⟩,⟨(R Z1336 u122 122),Z5675,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2198,Z7337,Z2198,Z2198⟩,Z3437⟩,⟨⟨Z695,Z4805,Z695,Z695⟩,⟨Z1563,(R Z5872 u127 127),Z1563,Z1563⟩,⟨(R u121 Z2544 121),Z7777,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4074,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z5250,Z958,Z958⟩,⟨Z1816,Z6864,Z1816,Z1816⟩,Z2855⟩,⟨⟨(R u71 Z362 71),Z4348,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5446,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z7071,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z551,Z4686,Z551,Z551⟩,⟨Z1384,Z5699,Z1384,Z1384⟩,⟨Z2252,Z7461,Z2252,Z2252⟩,Z3505⟩,⟨⟨(R u71 Z745 71),Z4874,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1633,(R Z6744 u108 108),Z1633,Z1633⟩,(R u52 Z2620 52),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u112 Z804 112),Z4934,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1689 65),Z6774,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 Z2678 52)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4205,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1050,Z5315,Z1050,Z1050⟩,⟨Z1836,(R Z6907 u28 28),Z1836,Z1836⟩,(R Z2927 u116 116)⟩,⟨⟨(R u65 Z430 65),Z4480,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),Z5504,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u102 Z2068 102),(R Z7198 u108 108),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3335⟩,⟨⟨(R Z620 u29 29),Z4724,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1438 84),Z5812,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2415,Z7604,Z2415,Z2415⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z871,Z5023,Z871,Z871⟩,⟨(R u102 Z1744 102),Z6815,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z309 7),Z4264,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5384,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1900 102),Z6973,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u106 Z481 106),Z4598,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u121 Z1276 121),Z5627,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z7262,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3390⟩,⟨⟨Z663,Z4779,Z663,Z663⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5856 u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),(R Z7714 u108 108),(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4041,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),Z5196,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1787,(R Z6843 u28 28),Z1787,Z1787⟩,Z2826⟩,⟨⟨(R u71 Z332 71),Z4305,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z5409,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1969 102),(R Z7043 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z3069 u127 127)⟩,⟨⟨Z522,Z4643,Z522,Z522⟩,⟨Z1341,(R Z5679 u127 127),Z1341,Z1341⟩,⟨Z2212,(R Z7356 u28 28),Z2212,Z2212⟩,Z3447⟩,⟨⟨(R Z703 u110 110),Z4830,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u93 Z1581 93),(R Z6721 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2551 121),(R Z7793 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4091,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),Z5256,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1820,Z6869,Z1820,Z1820⟩,(R Z2872 u127 127)⟩,⟨⟨(R u71 Z367 71),Z4358,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1191,Z5452,Z1191,Z1191⟩,⟨(R u71 Z2012 71),Z7076,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3301 126)⟩,⟨⟨Z561,(R Z4691 u127 127),Z561,Z561⟩,⟨Z1391,Z5703,Z1391,Z1391⟩,⟨(R u46 Z2297 46),(R Z7491 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3521⟩,⟨⟨(R u71 Z751 71),Z4880,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,Z6751,Z1640,Z1640⟩,Z2655,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z4949,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R Z6783 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 (R Z2691 u20 20) 52)⟩,⟨⟨(R Z270 u38 38),Z4223,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1058 93),Z5340,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1851,(R Z6922 u28 28),Z1851,Z1851⟩,(R u57 Z2941 57)⟩,⟨⟨Z446,Z4495,Z446,Z446⟩,⟨Z1235,Z5590,Z1235,Z1235⟩,⟨(R u102 Z2072 102),(R Z7223 u108 108),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3351⟩,⟨⟨(R u93 Z631 93),(R Z4731 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1475 93),Z5825,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2423 u48 48),Z7622,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4001,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,Z5033,Z883,Z883⟩,⟨(R u102 Z1751 102),Z6822,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z319 71),Z4279,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z5389 u127 127),Z1105,Z1105⟩,⟨Z1911,(R Z6994 u28 28),Z1911,Z1911⟩,(R u57 Z3029 57)⟩,⟨⟨(R u106 Z485 106),Z4603,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1288,Z5640,Z1288,Z1288⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z7273,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3417⟩,⟨⟨(R Z673 u30 30),Z4787,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1541 126),(R Z5861 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),(R (R Z7737 u28 28) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩⟩,⟨⟨⟨Z88,(R Z4047 u127 127),Z88,Z88⟩,⟨(R Z938 u20 20),Z5206,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1793,Z6849,Z1793,Z1793⟩,Z2836⟩,⟨⟨(R u7 Z337 7),(R Z4310 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z5414 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u102 Z1975 102) u110 110),Z7055,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z540,Z4674,Z540,Z540⟩,⟨(R Z1364 u28 28),Z5685,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2236 u108 108),Z7404,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3471⟩,⟨⟨(R u7 Z714 7),Z4836,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1590 93),(R Z6727 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7808 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3783⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4107,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1007 84),Z5283,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u52 Z1824 52),Z6875,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R Z2876 u127 127)⟩,⟨⟨Z386,Z4364,Z386,Z386⟩,⟨Z1202,Z5482,Z1202,Z1202⟩,⟨(R u71 Z2019 71),(R Z7131 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z572 u28 28),Z4700,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1422 84),(R Z5707 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2321 u61 61),Z7513,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3530⟩,⟨⟨Z772,Z4891,Z772,Z772⟩,⟨Z1649,Z6755,Z1649,Z1649⟩,(R Z2661 u116 116),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3895,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),Z4985,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z6797,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u102 Z289 102),Z4243,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1067 93),Z5350,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1867 u116 116),Z6931,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u106 Z470 106),Z4503,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1250 57),Z5595,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2095 57),(R Z7250 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373⟩,⟨⟨(R u93 Z641 93),Z4745,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1487 93),Z5830,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u112 Z2432 112),(R Z7645 u28 28),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),Z5045,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6832,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z324 71),Z4294,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1124,Z5394,Z1124,Z1124⟩,⟨(R u102 Z1953 102),Z7009,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u57 Z3033 57)⟩,⟨⟨Z496,Z4615,Z496,Z496⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5648,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z7295,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3427⟩,⟨⟨Z683,Z4796,Z683,Z683⟩,⟨(R u126 Z1546 126),(R Z5867 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),(R (R Z7755 u28 28) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4063,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z5220,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1805,Z6856,Z1805,Z1805⟩,Z2843⟩,⟨⟨(R u7 Z342 7),Z4323,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5435,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z7062,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z546,Z4681,Z546,Z546⟩,⟨Z1373,Z5695,Z1373,Z1373⟩,⟨(R Z2240 u108 108),(R Z7446 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3498⟩,⟨⟨(R u71 Z736 71),Z4846,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6738 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u122 122),Z7824,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3803⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5291 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u52 Z1828 52),Z6885,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2888⟩,⟨⟨(R u1 Z398 1),Z4448,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),(R Z5487 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2030,(R Z7167 u108 108),Z2030,Z2030⟩,Z3321⟩,⟨⟨Z584,(R Z4706 u127 127),Z584,Z584⟩,⟨Z1427,(R Z5795 u127 127),Z1427,Z1427⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7530 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3546⟩,⟨⟨(R u112 Z791 112),Z4896,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1654,Z6761,Z1654,Z1654⟩,Z2665,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 Z800 112),(R Z4903 u127 127),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u1 Z1663 1),Z6770,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u52 Z2672 52)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4195,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1027,Z5308,Z1027,Z1027⟩,⟨Z1833,Z6894,Z1833,Z1833⟩,Z2924⟩,⟨⟨(R u65 Z424 65),Z4477,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),Z5500,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u112 Z2061 112),(R Z7192 u28 28),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3328⟩,⟨⟨(R Z597 u108 108),Z4721,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1434 84),Z5808,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7590 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3984,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,Z4999,Z859,Z859⟩,⟨(R u106 Z1740 106),Z6811,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2758⟩,⟨⟨Z294,Z4254,Z294,Z294⟩,⟨Z1082,Z5360,Z1082,Z1082⟩,⟨Z1888,(R Z6949 u28 28),Z1888,Z1888⟩,(R u121 Z2963 121)⟩,⟨⟨Z478,(R Z4510 u127 127),Z478,Z478⟩,⟨(R u121 Z1270 121),Z5620,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7256 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3385⟩,⟨⟨Z654,Z4772,Z654,Z654⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5837 u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u112 Z2490 112),(R (R Z7693 u28 28) u108 108),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4031,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),Z5052,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1767,(R Z6840 u28 28),Z1767,Z1767⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z329 71),Z4300,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5405,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1962 102),Z7038,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u121 Z3058 121)⟩,⟨⟨Z515,Z4631,Z515,Z515⟩,⟨(R Z1337 u122 122),Z5676,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2202,Z7347,Z2202,Z2202⟩,Z3443⟩,⟨⟨(R Z700 u110 110),Z4808,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1572,Z6715,Z1572,Z1572⟩,⟨(R u121 Z2547 121),(R Z7778 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4075,Z141,Z141⟩,⟨Z969,Z5252,Z969,Z969⟩,⟨Z1817,(R Z6865 u108 108),Z1817,Z1817⟩,Z2858⟩,⟨⟨(R u71 Z363 71),Z4350,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5448,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),(R Z7072 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z553,Z4687,Z553,Z553⟩,⟨Z1388,Z5700,Z1388,Z1388⟩,⟨Z2262,Z7469,Z2262,Z2262⟩,Z3506⟩,⟨⟨(R u71 Z746 71),Z4877,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1634,Z6745,Z1634,Z1634⟩,(R u52 Z2623 52),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z805,Z4940,Z805,Z805⟩,⟨(R u65 Z1692 65),(R Z6775 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u52 Z2680 52)⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨(R u93 Z1051 93),Z5319,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u52 Z1837 52),Z6910,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2928⟩,⟨⟨(R u65 Z431 65),Z4490,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),Z5506,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u102 Z2069 102),(R Z7217 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3337⟩,⟨⟨Z621,(R Z4726 u127 127),Z621,Z621⟩,⟨Z1439,Z5814,Z1439,Z1439⟩,⟨Z2417,Z7612,Z2417,Z2417⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3992,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z5026,Z873,Z873⟩,⟨(R u106 Z1746 106),Z6817,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z310 7),Z4266,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5385,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1902 102),Z6975,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u106 Z482 106),Z4599,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1277 121),Z5629,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z7264,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨(R u46 Z665 46),Z4781,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5857,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u112 (R (R Z2503 u108 108) u110 110) 112),Z7717,(R u112 (R (R Z2503 u108 108) u110 110) 112),(R u112 (R (R Z2503 u108 108) u110 110) 112)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4042,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,Z5200,Z909,Z909⟩,⟨Z1788,(R (R Z6844 u28 28) u108 108),Z1788,Z1788⟩,Z2827⟩,⟨⟨(R u71 Z333 71),Z4306,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),Z5410,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u102 Z1971 102) u110 110),Z7044,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z3071⟩,⟨⟨Z525,Z4644,Z525,Z525⟩,⟨Z1358,Z5681,Z1358,Z1358⟩,⟨Z2213,(R (R Z7358 u28 28) u108 108),Z2213,Z2213⟩,Z3452⟩,⟨⟨(R Z704 u110 110),Z4832,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u93 Z1582 93),Z6722,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2556,Z7798,Z2556,Z2556⟩,Z3776⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4099,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5257 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1821 52),(R Z6870 u108 108),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u71 Z368 71),Z4359,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,(R Z5453 u127 127),Z1196,Z1196⟩,⟨(R u71 Z2013 71),(R Z7078 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨Z564,Z4695,Z564,Z564⟩,⟨Z1392,(R Z5704 u127 127),Z1392,Z1392⟩,⟨(R u46 Z2300 46),(R Z7502 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3524⟩,⟨⟨Z758,Z4881,Z758,Z758⟩,⟨Z1643,Z6752,Z1643,Z1643⟩,Z2656,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4954,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z6786,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2719⟩,⟨⟨(R u102 Z286 102),Z4231,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1060 93),Z5344,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1857,Z6923,Z1857,Z1857⟩,(R u57 Z2946 57)⟩,⟨⟨Z452,Z4496,Z452,Z452⟩,⟨(R u57 Z1239 57),Z5592,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2073 112),Z7247,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3352⟩,⟨⟨Z632,(R Z4732 u127 127),Z632,Z632⟩,⟨(R u93 Z1476 93),Z5826,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u112 Z2428 112),Z7634,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z884,Z5034,Z884,Z884⟩,⟨(R u106 Z1752 106),Z6823,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z320 71),Z4283,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z5391,Z1108,Z1108⟩,⟨Z1914,(R (R Z6997 u28 28) u108 108),Z1914,Z1914⟩,(R u57 Z3030 57)⟩,⟨⟨(R u106 Z486 106),Z4604,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5641,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z7274 u108 108),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3422⟩,⟨⟨Z679,Z4793,Z679,Z679⟩,⟨(R u126 Z1542 126),(R Z5862 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),(R Z7749 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4048 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z5210,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1794,Z6850,Z1794,Z1794⟩,Z2839⟩,⟨⟨(R u7 Z339 7),(R Z4311 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5415,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u102 Z1976 102) u110 110),Z7056,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨Z541,Z4675,Z541,Z541⟩,⟨(R Z1365 u28 28),(R Z5686 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2237 u108 108),Z7416,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3472⟩,⟨⟨(R u7 Z716 7),Z4843,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1591 93),Z6731,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7819 u108 108),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3795⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4111,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1008 84),Z5286,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1825,(R Z6878 u108 108),Z1825,Z1825⟩,(R Z2877 u127 127)⟩,⟨⟨Z387,(R Z4366 u127 127),Z387,Z387⟩,⟨(R Z1203 u20 20),Z5483,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2021 71),(R (R Z7133 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨Z573,Z4702,Z573,Z573⟩,⟨Z1423,Z5790,Z1423,Z1423⟩,⟨Z2332,Z7521,Z2332,Z2332⟩,Z3531⟩,⟨⟨Z775,Z4892,Z775,Z775⟩,⟨Z1650,Z6757,Z1650,Z1650⟩,(R Z2662 u116 116),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4988,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z6799,Z1706,Z1706⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z290,Z4246,Z290,Z290⟩,⟨Z1072,Z5354,Z1072,Z1072⟩,⟨(R (R Z1868 u108 108) u116 116),Z6934,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u121 Z2956 121)⟩,⟨⟨Z472,Z4504,Z472,Z472⟩,⟨(R u57 Z1251 57),Z5596,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2105 u42 42),(R Z7251 u28 28),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3375⟩,⟨⟨(R u93 Z644 93),Z4748,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1490 93),(R Z5831 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u112 Z2434 112),(R (R Z7648 u28 28) u108 108),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z894 84),(R Z5046 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6833,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z325 71),Z4295,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1125,Z5395,Z1125,Z1125⟩,⟨(R u102 Z1954 102),Z7017,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z3034 57)⟩,⟨⟨Z497,Z4616,Z497,Z497⟩,⟨Z1317,Z5650,Z1317,Z1317⟩,⟨Z2189,Z7298,Z2189,Z2189⟩,Z3428⟩,⟨⟨Z689,Z4797,Z689,Z689⟩,⟨Z1553,(R Z5868 u127 127),Z1553,Z1553⟩,⟨(R u121 Z2538 121),(R (R Z7759 u28 28) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4064,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),Z5235,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1813,Z6858,Z1813,Z1813⟩,Z2848⟩,⟨⟨(R u7 Z343 7),Z4334,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5437,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),(R Z7064 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3203 126)⟩,⟨⟨Z547,Z4682,Z547,Z547⟩,⟨Z1374,Z5696,Z1374,Z1374⟩,⟨Z2241,(R (R Z7449 u28 28) u108 108),Z2241,Z2241⟩,Z3500⟩,⟨⟨(R u71 Z739 71),Z4847,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6739,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7827 u108 108),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4119 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5300,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1829,Z6888,Z1829,Z1829⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4451,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),Z5494,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2054 u38 38) u48 48),Z7173,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3322⟩,⟨⟨Z586,(R Z4707 u127 127),Z586,Z586⟩,⟨(R u84 Z1428 84),Z5802,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7547,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3547⟩,⟨⟨(R u112 Z794 112),(R Z4897 u127 127),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1655,Z6764,Z1655,Z1655⟩,(R u52 Z2667 52),Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25564 ok25564)
