import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s23582 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080992562758418538) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1008905280631341108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 972859989193064470) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140203773485231)) (node (node (lf 1269899) (lf 954865381221548056) (lf 1269899) (lf 1269899)) (node (lf 11879686285) (lf 8043744298613848326220) (lf 11879686285) (lf 11879686285)) (node (lf 14698569923) (lf 7969885257028256448574) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 12013756563) (lf 8634031075386093895708) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 1080992561483350122) (lf 105015642841239) (lf 105015642841239)) (lf 14698561690) (lf 3342667)) (node (node (lf 1279039888305635340) (lf 918828887084433452) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161584323) (lf 7231790286609372577804) (lf 14161584323) (lf 14161584323)) (lf 131407143526599) (lf 116557292929048))) (node (node (node (lf 1204363) (lf 810740295393411096) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 8412670160794827784246) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 6125057710773940551712) (lf 1695823) (lf 1695823)) (lf 974899)) (node (node (lf 385035) (lf 1008922871206674456) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 1008922872817385556) (lf 12819243183) (lf 12819243183)) (lf 52232641372183) (lf 3227927)) (node (node (lf 954848892909928580) (lf 7895981175048344272936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120623129) (lf 7010438362724686807048) (lf 8120623129) (lf 8120623129)) (lf 1843297) (lf 3162463)) (node (node (lf 6375858207) (lf 8855392013067104190508) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 7231844329804901122060) (lf 125908377247941) (lf 125908377247941)) (lf 16108011688) (lf 1053928084040663068))) (node (node (node (lf 10000375941) (lf 954857684640038936) (lf 10000375941) (lf 10000375941)) (node (lf 11342766217) (lf 981886981401952314) (lf 11342766217) (lf 11342766217)) (node (lf 16040714439) (lf 972865486751203360) (lf 16040714439) (lf 16040714439)) (lf 8523800663)) (node (node (lf 1187857) (lf 1035951066443415576) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 1035945570093285462) (lf 797232803100295312) (lf 797232803100295312)) (lf 1777753) (lf 3162407)) (node (node (lf 117659959222406) (lf 954855488033030184) (lf 117659959222406) (lf 117659959222406)) (node (lf 105015911211163) (lf 7969732104954111623176) (lf 105015911211163) (lf 105015911211163)) (lf 15369789635) (lf 3342703)) (node (node (lf 1335331) (lf 1035922480349102124) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 5903651739295679725588) (lf 127008023044291) (lf 127008023044291)) (lf 1071985919098699946) (lf 918833289358835764))) (node (node (node (lf 79790579942186610048679940) (lf 1008905279020367896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633913990596238000266) (lf 1008923970718318664) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898670284) (lf 972868785286086694) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1720444884026638398)) (node (node (lf 11879587985) (lf 774704905868115996) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 8855464099248444571744) (lf 12550824099) (lf 12550824099)) (lf 66526426865689) (lf 3277119)) (node (node (lf 50031738740763) (lf 1144006672785539112) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015844192430) (lf 7305793433487435923464) (lf 105015844192430) (lf 105015844192430)) (lf 1892455) (lf 3408255)) (node (node (lf 88253503491431971867082756) (lf 98964100153396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852041) (lf 7969849205141493235732) (lf 48933703852041) (lf 48933703852041)) (lf 69826438324303) (lf 102263910105146)))) (node (node (node (node (lf 155659) (lf 756690501989793816) (lf 155659) (lf 155659)) (node (lf 96218610196643) (lf 1053941276905127988) (lf 96218610196643) (lf 96218610196643)) (node (lf 42336231399437) (lf 6493974574551758274586) (lf 42336231399437) (lf 42336231399437)) (lf 8855513644349823500462)) (node (node (lf 42334217805837) (lf 116553870278680) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 8634103159368411021388) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 8781587032269226901566) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326217)) (node (node (lf 46731190509587) (lf 8486511165991677591580) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322647) (lf 5682227753418909384712) (lf 135802505322647) (lf 135802505322647)) (lf 53332690034775) (lf 3342673)) (node (node (lf 10537361549) (lf 1080958476085690412) (lf 10537361549) (lf 10537361549)) (node (lf 15235342531) (lf 7969660049559096819724) (lf 15235342531) (lf 15235342531)) (lf 135805726941351) (lf 125353654517784))) (node (node (node (lf 1597587) (lf 954855485616750616) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 1026920778652483638) (lf 3288670247) (lf 3288670247)) (node (lf 7449747535) (lf 7969759139746015428640) (lf 7449747535) (lf 7449747535)) (lf 2023635)) (node (node (lf 647215) (lf 116556286296088) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 8855491114249139077204) (lf 16040452267) (lf 16040452267)) (lf 119311441748119) (lf 3195163)) (node (node (lf 30238650343447) (lf 9371720700947792756776) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120606745) (lf 7969669054559328321544) (lf 8120606745) (lf 8120606745)) (lf 1585320401457250336) (lf 3408225)) (node (node (lf 53328528777241) (lf 8634040091381441675308) (lf 53328528777241) (lf 53328528777241)) (node (lf 1026937276964839618) (lf 7453250294686092181516) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7449960491) (lf 1035920282600914984))) (node (node (node (lf 13221666949) (lf 1026915279751708696) (lf 13221666949) (lf 13221666949)) (node (lf 11879653513) (lf 1026922977675739194) (lf 11879653513) (lf 11879653513)) (node (lf 62128917192781) (lf 7231979450987862016036) (lf 62128917192781) (lf 62128917192781)) (lf 17114783959)) (node (node (lf 3288473609) (lf 1144037459110920216) (lf 3288473609) (lf 3288473609)) (node (lf 1080961229026295952) (lf 8412724223781565628506) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 48934106603545) (lf 3309863)) (node (node (lf 1677910025) (lf 9371909852132142661672) (lf 1677910025) (lf 1677910025)) (node (lf 1482925) (lf 7674593206973476683784) (lf 1482925) (lf 1482925)) (lf 15504007331) (lf 3539315)) (node (node (lf 11208532131) (lf 9372026947921477763116) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 7305604288900155785236) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 876589) (lf 1008905279020367879))) (node (node (node (lf 79791760605869320014209030) (lf 1080962874132037656) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 119854821228616) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898653840) (lf 7969885246033140170794) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 17114775742)) (node (node (lf 1204243) (lf 8486313007608072929308) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 1080987063925211232) (lf 3557072917) (lf 3557072917)) (lf 66526426767385) (lf 3547567)) (node (node (lf 120409073868947) (lf 819749695013699628) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019321196298414) (lf 7969885227341442498568) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 13208400242012121219142) (lf 85770966892568)) (node (node (lf 125905424130211) (lf 8486457135990288580660) (lf 125905424130211) (lf 125905424130211)) (node (lf 99740291179273090748661770) (lf 5903651740395191353366) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 110621361574202983892762670) (lf 102263910498362)))) (node (node (node (node (lf 548883) (lf 963856087935844376) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 8412553067204515938358) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082829) (lf 7453205266386399789082) (lf 114912724082829) (lf 114912724082829)) (lf 1974385)) (node (node (lf 112711552868493) (lf 8053653528) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 8855491109851092566092) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 7969930296323065118788) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 46731190509573) (lf 8855464061865049227292) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974220161174) (lf 6493884492663606050824) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 53332690001951) (lf 3473749)) (node (node (lf 2214846487) (lf 8265060173910305767468) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692867) (lf 7010456379322219577356) (lf 46734143692867) (lf 46734143692867)) (lf 16175128805) (lf 139647305891864))) (node (node (node (lf 872488965) (lf 1053934678895296536) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 9372026953419035902006) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 7969849211738563002400) (lf 6375989319) (lf 6375989319)) (lf 1728691)) (node (node (lf 1433745) (lf 1053959967663112216) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 9371927891819419615318) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211661586583) (lf 3375389)) (node (node (lf 84023517438318590189256710) (lf 810740299956912168) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 7231844327605877866504) (lf 1531963) (lf 1531963)) (lf 15101264032) (lf 3391845)) (node (node (lf 6509830169) (lf 981879284820557868) (lf 6509830169) (lf 6509830169)) (node (lf 8412670172895966150788) (lf 7674701295563557027852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407411962059) (lf 94567328710700))) (node (node (node (lf 188423) (lf 1144008871808172056) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1144016568390189114) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298487312) (lf 7305703377987562766374) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16577650871)) (node (node (lf 5436219409) (lf 126451891093528) (lf 5436219409) (lf 5436219409)) (node (lf 3959840803) (lf 1026940569861783642) (lf 3959840803) (lf 3959840803)) (lf 66526426882121) (lf 3260715)) (node (node (lf 1677893641) (lf 1008898683561574440) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 7305703361494888349704) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 3449251)) (node (node (lf 11476983971) (lf 8855256909476329340980) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 7010483405318030360596) (lf 48933166964805) (lf 48933166964805)) (lf 827469) (lf 98965107179572))) (node (node (node (lf 756683911430455428) (lf 100060390408216) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055082509) (lf 1080989262411497544) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 7674728336952530599984) (lf 6107619411) (lf 6107619411)) (lf 3187075)) (node (node (lf 82814444134824463330082835) (lf 8412535038512355262492) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12148056213) (lf 8855491123045232099428) (lf 12148056213) (lf 12148056213)) (lf 14564376788) (lf 3227975)) (node (node (lf 8043618171440365453450) (lf 8633895976193365557292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 401441) (lf 5534689831825006821388) (lf 401441) (lf 401441)) (lf 15504007367) (lf 94567328481304)) (node (node (lf 99517145063557) (lf 8486466143189543338036) (lf 99517145063557) (lf 99517145063557)) (node (lf 129206509478091) (lf 7231979443291280621590) (lf 129206509478091) (lf 129206509478091)) (lf 132507192090799) (lf 128652189450312)))) (node (node (node (node (lf 1204357) (lf 1080949679992307736) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 1026920777310076982) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 936861435992506508) (lf 7231979445490303877146) (lf 936861435992506508) (lf 936861435992506508)) (lf 16175194289)) (node (node (lf 7527046286980775231620) (lf 1080976068271767576) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 8412679184486756958292) (lf 7449468967) (lf 7449468967)) (lf 118761551593620) (lf 3522835)) (node (node (lf 117110136283283) (lf 6715389554328785485864) (lf 117110136283283) (lf 117110136283283)) (node (lf 450613) (lf 5903624711100845686792) (lf 450613) (lf 450613)) (lf 105784551419033653416149022) (lf 3424599)) (node (node (lf 4228112411) (lf 918828890037256236) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 7969687071156861091852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16108011748) (lf 810733704162213916))) (node (node (node (lf 9463472261) (lf 819749693805658136) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 8412634134196832010298) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448519) (lf 7674737335355692335136) (lf 14027448519) (lf 14027448519)) (lf 8121147495)) (node (node (lf 1433735) (lf 1026940568519524376) (lf 1433735) (lf 1433735)) (node (lf 132503030849705) (lf 8486529212276024311894) (lf 132503030849705) (lf 132503030849705)) (lf 1108004270019068054) (lf 3522845)) (node (node (lf 118209782145171) (lf 92367030386728) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814563866) (lf 720650713478463496) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 6913040483) (lf 3457383)) (node (node (lf 123156108116112) (lf 8634103141776224976940) (lf 123156108116112) (lf 123156108116112)) (node (lf 98530627489893313900199942) (lf 972854491634925580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 130857656139978) (lf 1080958477897957420))) (node (node (node (lf 1237127) (lf 918833285130780696) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 112158239719496) (lf 129204361715875) (lf 129204361715875)) (node (lf 132506252353741) (lf 7674701309857208188966) (lf 132506252353741) (lf 132506252353741)) (lf 69826438225983)) (node (node (lf 14026940557) (lf 8264898035527627112476) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1080983765390327898) (lf 12148170899) (lf 12148170899)) (lf 66526963769429) (lf 3522869)) (node (node (lf 5972959257) (lf 9371981909726180720680) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705591) (lf 7305766411889671651336) (lf 69823216705591) (lf 69823216705591)) (lf 15369789605) (lf 3219847)) (node (node (lf 15235113123) (lf 954862082686779444) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 7969714097152671875092) (lf 48933166964745) (lf 48933166964745)) (lf 62129856929895) (lf 1053942377691824182))) (node (node (node (lf 221195) (lf 1080963973643681816) (lf 221195) (lf 221195)) (node (lf 11879686315) (lf 1144042956669141064) (lf 11879686315) (lf 11879686315)) (node (lf 14295916691) (lf 7305793463174249873470) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 14161191059) (lf 85769960620060) (lf 14161191059) (lf 14161191059)) (node (lf 4228309015) (lf 1144039658134372452) (lf 4228309015) (lf 4228309015)) (lf 52232909840411) (lf 3162443)) (node (node (lf 18143888236557) (lf 8412553061706957799468) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 6124985642184786214924) (lf 5033730115) (lf 5033730115)) (lf 16040911015) (lf 100064886702104)) (node (node (lf 6641602578041397330052) (lf 981883682867068980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 129207314768067) (lf 7305793441184017317910) (lf 129207314768067) (lf 129207314768067)) (lf 140203773485287) (lf 1144031961552699403))))) (node (node (node (node (node (lf 155653) (lf 128652189565034) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 9371954894725486215220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 6051252716781923729434) (lf 1679437) (lf 1679437)) (lf 140203773452495)) (node (node (lf 1400971) (lf 1026922976333217816) (lf 1400971) (lf 1400971)) (node (lf 11611185293) (lf 8412697194487219961932) (lf 11611185293) (lf 11611185293)) (node (lf 14698569875) (lf 891817186132803646) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 14161240211) (lf 954848890963263516) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 1144042956669255786) (lf 100617327796375) (lf 100617327796375)) (lf 14698496154) (lf 3178833)) (node (node (lf 1279039888305586188) (lf 954857684640268332) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235326147) (lf 7305577262904345001996) (lf 15235326147) (lf 15235326147)) (lf 131407143526567) (lf 116557561364504))) (node (node (node (lf 1335435) (lf 819747494782369816) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 9371900852629469298742) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 8781388857392947822624) (lf 5436465227) (lf 5436465227)) (lf 679987)) (node (node (lf 385031) (lf 1026937269984591896) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 8634103163766457532500) (lf 16040468655) (lf 16040468655)) (lf 103367511432038939215151174) (lf 3277079)) (node (node (lf 954862087519248530) (lf 8043555127638289121320) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 434217) (lf 7231799291609604079624) (lf 434217) (lf 434217)) (lf 53332690018385) (lf 3277151)) (node (node (lf 1318945) (lf 954857687056285740) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 7305631306099873546252) (lf 117111747289221) (lf 117111747289221)) (lf 16107995304) (lf 85771236081692))) (node (node (node (lf 11074117765) (lf 963864884028997656) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 8486529196882861523002) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 8781623044573571514400) (lf 1712209) (lf 1712209)) (lf 8523800631)) (node (node (lf 1140957193) (lf 1053965465221333016) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328744) (lf 9371981935014948159574) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 53332287348821) (lf 3211559)) (node (node (lf 1677910037) (lf 9371900844932887904296) (lf 1677910037) (lf 1677910037)) (node (lf 855786745484361882) (lf 6494001586253917896712) (lf 855786745484361882) (lf 855786745484361882)) (lf 15369789603) (lf 3482023)) (node (node (lf 2617548835) (lf 8855491092258906521644) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 6125012668180596998164) (lf 127008023109831) (lf 127008023109831)) (lf 925803) (lf 954862086109429812))) (node (node (node (lf 79791760533807327459983364) (lf 1026919677798285336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633913991695749628042) (lf 117655797940296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1008921229322190992) (lf 7305703380186586021930) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 140204310388927)) (node (node (lf 14027071633) (lf 8043591149838238384156) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1026943868396666976) (lf 12550824083) (lf 12550824083)) (lf 66526963769417) (lf 3350935)) (node (node (lf 85232590831888008332066826) (lf 810742495758942252) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139650796044470) (lf 7674728314962298044424) (lf 139650796044470) (lf 139650796044470)) (lf 56631493189671) (lf 3441023)) (node (node (lf 88255274378863047984037892) (lf 918833288083767348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 7674755343157132083220) (lf 1663051) (lf 1663051)) (lf 110620845065368920025317422) (lf 981886982677020730)))) (node (node (node (node (lf 286731) (lf 774704900767711256) (lf 286731) (lf 286731)) (node (lf 100616656707747) (lf 1080962874669400116) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535388872717) (lf 7010483408616565243930) (lf 44535388872717) (lf 44535388872717)) (lf 9372026984762365821102)) (node (node (lf 80999653353768227677749252) (lf 117653516124184) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 8855464088253328293964) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 972881979425620030) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3244301)) (node (node (lf 29139004497941) (lf 8634085118581622439964) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 5903588682303826657288) (lf 135801968320663) (lf 135801968320663)) (lf 69825498701915) (lf 3375445)) (node (node (lf 88521223348365) (lf 94566053642284) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 666609716973174796) (lf 14161633475) (lf 14161633475)) (lf 131407143297191) (lf 128652189450264))) (node (node (node (lf 1597603) (lf 963862685005709336) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 9371972910223507357750) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 7969786161343779700768) (lf 5302214727) (lf 5302214727)) (lf 2023603)) (node (node (lf 81605370723245044590002182) (lf 981902372551442456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8412697199984778100822) (lf 12819226791) (lf 12819226791)) (lf 135804250415303) (lf 3244315)) (node (node (lf 47830836387863) (lf 6715425583125804515368) (lf 47830836387863) (lf 47830836387863)) (node (lf 335897) (lf 675614717204676616) (lf 335897) (lf 335897)) (lf 1585320401054597152) (lf 3440993)) (node (node (lf 2214830097) (lf 963864886311043116) (lf 2214830097) (lf 2214830097)) (node (lf 954875284410613892) (lf 7305703363693911605260) (lf 954875284410613892) (lf 954875284410613892)) (lf 7181262891) (lf 1053934681110429736))) (node (node (node (lf 13221798021) (lf 1035922479140667416) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 9371972912422530613306) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192777) (lf 7969849213937586257956) (lf 62128917192777) (lf 62128917192777)) (lf 17114783927)) (node (node (lf 5435957257) (lf 1080989262411497496) (lf 5435957257) (lf 5435957257)) (node (lf 1080961228892078224) (lf 8855446081551400173658) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 53332287348809) (lf 3326247)) (node (node (lf 48929945346057) (lf 8634058103580927934504) (lf 48929945346057) (lf 48929945346057)) (node (lf 1482909) (lf 7969741112153366380552) (lf 1482909) (lf 1482909)) (lf 15772442819) (lf 3252619)) (node (node (lf 11476967587) (lf 1144008871808794668) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865442438) (lf 7453178241490100633620) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 925797) (lf 1008905279020367883))) (node (node (node (lf 92918464454789) (lf 98964099989528) (lf 92918464454789) (lf 92918464454789)) (node (lf 24741897609229) (lf 1144034160575987784) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 7231979457584931782704) (lf 1728595) (lf 1728595)) (lf 17114710206)) (node (node (lf 1543675923) (lf 810733702887145500) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 9372026976508780085344) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 123709622509781) (lf 3227973)) (node (node (lf 837755303000948874) (lf 7822239236948668891180) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 516145) (lf 7969930263337716285448) (lf 516145) (lf 516145)) (lf 13208400242012121219110) (lf 85771235328024)) (node (node (lf 125905692565667) (lf 954862085102796852) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 7010483406417541988374) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 132507192090855) (lf 1144016569262653498)))) (node (node (node (node (lf 548899) (lf 1026906483658555416) (lf 548899) (lf 548899)) (node (lf 127005875314855) (lf 8486340043499488362550) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713566560397) (lf 7969714100451206758426) (lf 112713566560397) (lf 112713566560397)) (lf 62129856716849)) (node (node (lf 6346382602072256233604) (lf 954875276826345496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 1053954471044661324) (lf 4228243499) (lf 4228243499)) (node (lf 118761551708356) (lf 7969930297422576746566) (lf 118761551708356) (lf 118761551708356)) (lf 3260687)) (node (node (lf 46732801187861) (lf 1026906485001322524) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 7969624018563054534664) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 69825364451415) (lf 3490133)) (node (node (lf 4228128799) (lf 8412634126500250615852) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 7231817308207136849932) (lf 46734412161093) (lf 46734412161093)) (lf 15504023721) (lf 756690508633669660))) (node (node (node (lf 2483101701) (lf 92367030124568) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 1144014369366933558) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 7305793446681575456800) (lf 7449731143) (lf 7449731143)) (lf 135255098540210)) (node (node (lf 1695889) (lf 117655797940248) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8412724221582542372950) (lf 1450033) (lf 1450033)) (lf 135804116066455) (lf 3391773)) (node (node (lf 84023517546404981246148614) (lf 819747499211669544) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638576115755) (lf 7305631303900850290696) (lf 34638576115755) (lf 34638576115755)) (lf 15101198496) (lf 3424613)) (node (node (lf 87046200935750735069642768) (lf 8412724198492798189612) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026937276964839556) (lf 7969849200743446724620) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131407411962027) (lf 918828891312324652))) (node (node (node (lf 319495) (lf 819754091852234776) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1026932871938015304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298454544) (lf 7969786164642314584102) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1144050110474928310)) (node (node (lf 9731940489) (lf 128650914381848) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 1035947769116541018) (lf 12282405043) (lf 12282405043)) (lf 48934106505241) (lf 3309867)) (node (node (lf 5972893717) (lf 8855464068462118993960) (lf 5972893717) (lf 5972893717)) (node (lf 4228341815) (lf 7674638242969750470664) (lf 4228341815) (lf 4228341815)) (lf 6778560549) (lf 3473785)) (node (node (lf 12013854883) (lf 819754096281436212) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 7231844334202947633172) (lf 40136939708425) (lf 40136939708425)) (lf 827437) (lf 98965375615028))) (node (node (node (lf 92368171745412) (lf 954863182198259736) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288703013) (lf 125352379449416) (lf 3288703013) (lf 3288703013)) (node (lf 14430150867) (lf 7674737344151785357360) (lf 14430150867) (lf 14430150867)) (lf 3227907)) (node (node (lf 10134659219) (lf 819740902141902876) (lf 10134659219) (lf 10134659219)) (node (lf 99517749035156) (lf 1053967665184194660) (lf 99517749035156) (lf 99517749035156)) (lf 15034163414) (lf 3260743)) (node (node (lf 981886983751221386) (lf 8855256905078282829868) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175926021586976) (lf 5682263784414951669772) (lf 175926021586976) (lf 175926021586976)) (lf 15504007335) (lf 98965106622488)) (node (node (lf 125906229469349) (lf 963869284357554228) (lf 125906229469349) (lf 125906229469349)) (node (lf 120410282221763) (lf 7305766419586253045782) (lf 120410282221763) (lf 120410282221763)) (lf 140203907735783) (lf 1026932874555457612)))) (node (node (node (node (lf 1335429) (lf 85769960259608) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 100063611781174) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362968260748) (lf 7674701303260138422298) (lf 114362968260748) (lf 114362968260748)) (lf 132507191877809)) (node (node (lf 385041) (lf 112158239719448) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 8634040113371674230868) (lf 7449600047) (lf 7449600047)) (lf 1761367) (lf 3227925)) (node (node (lf 117108525670533) (lf 6862963506918730334248) (lf 117108525670533) (lf 117108525670533)) (node (lf 450601) (lf 7010429355525432049672) (lf 450601) (lf 450601)) (lf 105785658228184424664121374) (lf 3359067)) (node (node (lf 6375596059) (lf 9371864818334892130348) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 6125039685380314759180) (lf 117111747289283) (lf 117111747289283)) (lf 131956832239784) (lf 85771235688476))) (node (node (node (lf 10000343173) (lf 837764092583575576) (lf 10000343173) (lf 10000343173)) (node (lf 11342766245) (lf 918836586618650682) (lf 11342766245) (lf 11342766245)) (node (lf 16040730831) (lf 7969885240535582031904) (lf 16040730831) (lf 16040730831)) (lf 8121147479)) (node (node (lf 1695879) (lf 119854821228568) (lf 1695879) (lf 1695879)) (node (lf 97318390276241) (lf 8634103164865969160278) (lf 97318390276241) (lf 97318390276241)) (lf 9076770979996205891734) (lf 3244321)) (node (node (lf 100065692762246) (lf 1144006672785145896) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819325099) (lf 6125057697579801018376) (lf 12819325099) (lf 12819325099)) (lf 7181492323) (lf 3260783)) (node (node (lf 15033704604) (lf 8855464070661142249516) (lf 15033704604) (lf 15033704604)) (node (lf 98531217785703672605851654) (lf 5903633724897170210836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857656139946) (lf 94567329103916))) (node (node (node (lf 1368199) (lf 954862082686615576) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 963886874261880904) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085556881) (lf 7305793449980110340134) (lf 123709085556881) (lf 123709085556881)) (lf 1720444884563640414)) (node (node (lf 10805715081) (lf 756690507358601244) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 9372026973210245202010) (lf 12550856883) (lf 12550856883)) (lf 53332287332377) (lf 3359035)) (node (node (lf 5972893705) (lf 1053934679835361320) (lf 5972893705) (lf 5972893705)) (node (lf 96114251522628260181950494) (lf 7674701293364533772296) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 125909316706469) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 1008905279020531764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 7231979442191768993812) (lf 48933703852101) (lf 48933703852101)) (lf 69826572574827) (lf 100064618807350))) (node (node (node (lf 352267) (lf 100063611633688) (lf 352267) (lf 352267)) (node (lf 11611234469) (lf 131949449314376) (lf 11611234469) (lf 11611234469)) (node (lf 14698602707) (lf 7674728344649111994430) (lf 14698602707) (lf 14698602707)) (lf 3350935)) (node (node (lf 10403111059) (lf 8412634117704157593628) (lf 10403111059) (lf 10403111059)) (node (lf 3691307031) (lf 1053968764695822438) (lf 3691307031) (lf 3691307031)) (lf 1558297154224275482) (lf 3195211)) (node (node (lf 15944730714125) (lf 8855274919476792344620) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 6272559594774731063308) (lf 5033746499) (lf 5033746499)) (lf 16577781959) (lf 102263909990424)) (node (node (lf 8412490009117514285188) (lf 9371927873127721943092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8043708269824413548682) (lf 7674728322658879438870) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 131407411994831) (lf 119856096542810))))) (node (node (node (node (node (lf 286725) (lf 131950724448368) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 1026919679140855860) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 6125039693076896153626) (lf 44535388921925) (lf 44535388921925)) (lf 9372026984762366017742)) (node (node (lf 1663115) (lf 102262634922008) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 981896877006602316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043744303020015894674) (lf 7969930293024530235454) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 963856090218020892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1144046255204139120) (lf 105015642742935) (lf 105015642742935)) (lf 120410617757850) (lf 3211601)) (node (node (lf 88521223397525) (lf 1026915279751938092) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 7453151215494289850380) (lf 13624729795) (lf 13624729795)) (lf 127008828350631) (lf 119856096296984))) (node (node (node (lf 1597579) (lf 92363808899096) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 8486466144289054965814) (lf 2751782949) (lf 2751782949)) (node (lf 5436465223) (lf 6272640670563140157472) (lf 5436465223) (lf 5436465223)) (lf 1666396739890462770)) (node (node (lf 385055) (lf 1035944469373550616) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 8855464092651374805076) (lf 11745452199) (lf 11745452199)) (lf 103367511405016791359471638) (lf 3293463)) (node (node (lf 954862087519248516) (lf 8412490009113151242280) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 434201) (lf 7305586267904576503816) (lf 434201) (lf 434201)) (lf 53332689952801) (lf 3318163)) (node (node (lf 2214846493) (lf 8043744281021662281772) (lf 2214846493) (lf 2214846493)) (node (lf 125907840311429) (lf 7453205258689818394636) (lf 125907840311429) (lf 125907840311429)) (lf 1925227) (lf 837761898996252712))) (node (node (node (lf 13221601413) (lf 981879282806915096) (lf 13221601413) (lf 13221601413)) (node (lf 11879653541) (lf 8634103149472806371386) (lf 11879653541) (lf 11879653541)) (node (lf 53331750395977) (lf 6494001601647080685604) (lf 53331750395977) (lf 53331750395977)) (lf 7986798679)) (node (node (lf 3288473613) (lf 1080987063388209176) (lf 3288473613) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 9372026971011221946454) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 48934106603593) (lf 3227943)) (node (node (lf 18143619768329) (lf 8634040089182418419752) (lf 18143619768329) (lf 18143619768329)) (node (lf 1532085) (lf 7231871349203642138632) (lf 1532085) (lf 1532085)) (lf 15772475619) (lf 3473779)) (node (node (lf 2885984291) (lf 1053936878858616876) (lf 2885984291) (lf 2885984291)) (node (lf 963883583311200390) (lf 7010456383720266088468) (lf 963883583311200390) (lf 963883583311200390)) (lf 876645) (lf 954862086377865268))) (node (node (node (lf 79791760605864921497911300) (lf 1035926877187244056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 1035947767908483144) (lf 1417261) (lf 1417261)) (node (lf 1080978823360118928) (lf 7231979454286396899370) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 17114775790)) (node (node (lf 14027202705) (lf 8264952078723155656732) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 9371972933313251541088) (lf 1482805) (lf 1482805)) (lf 53332287234073) (lf 3408193)) (node (node (lf 85232590957989897410068490) (lf 810742498980167724) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139650796044462) (lf 7969876220142187741192) (lf 139650796044462) (lf 139650796044462)) (lf 61029808136231) (lf 3506559)) (node (node (lf 88255274414891845003001860) (lf 8043735278220454035508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829979623499) (lf 972858889681436692) (lf 58829979623499) (lf 58829979623499)) (lf 110621361578709332567638062) (lf 1008908580441292858)))) (node (node (node (node (lf 548875) (lf 810733698323546136) (lf 548875) (lf 548875)) (node (lf 127004935774371) (lf 1144013269855305780) (lf 127004935774371) (lf 127004935774371)) (node (lf 5167947789) (lf 7231844337501482516506) (lf 5167947789) (lf 5167947789)) (lf 9372026984762097385646)) (node (node (lf 112709673787525) (lf 123151745351704) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259887) (lf 1026932873280389196) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 7674737355146901635140) (lf 119311307530389) (lf 119311307530389)) (lf 3162383)) (node (node (lf 46731190542357) (lf 1008892086491807772) (lf 46731190542357) (lf 46731190542357)) (node (lf 855784546461073558) (lf 6051162634893771505672) (lf 855784546461073558) (lf 855784546461073558)) (lf 53332690034719) (lf 3391829)) (node (node (lf 10805813389) (lf 7822338316140471222316) (lf 10805813389) (lf 10805813389)) (node (lf 15235375299) (lf 8781316788803793485836) (lf 15235375299) (lf 15235375299)) (lf 135805189808295) (lf 9060679704))) (node (node (node (lf 7158066364012550996100) (lf 1008898681950502936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 9371981917422762115126) (lf 2751782921) (lf 2751782921)) (node (lf 6375989323) (lf 7231979448788838760480) (lf 6375989323) (lf 6375989323)) (lf 1859795)) (node (node (lf 1187979) (lf 1008923970718318616) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 8855419057754612645974) (lf 16040452263) (lf 16040452263)) (lf 119311441649815) (lf 3277083)) (node (node (lf 47832447000599) (lf 810740296735686696) (lf 47832447000599) (lf 47832447000599)) (node (lf 991273) (lf 5903651732698609958920) (lf 991273) (lf 991273)) (lf 123709622460577) (lf 3490145)) (node (node (lf 53328528777233) (lf 8412697176895033917484) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026932878448541828) (lf 7231979437793722482700) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 61030076604459) (lf 1144006672784883723))) (node (node (node (lf 7231862348606289805445) (lf 1080958476085461016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 9371981919621785370682) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 7969885242734605287460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577781975)) (node (node (lf 3288604689) (lf 125352379449368) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 1008926171352268890) (lf 3959857203) (lf 3959857203)) (lf 66526963769431) (lf 3162411)) (node (node (lf 5972893719) (lf 981877085797302312) (lf 5972893719) (lf 5972893719)) (node (lf 1417373) (lf 6494019600652427411464) (lf 1417373) (lf 1417373)) (lf 15772442787) (lf 3375481)) (node (node (lf 12013838499) (lf 819754093060210740) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 7969687075554907602964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 925773) (lf 1026919680415924276))) (node (node (node (lf 756683911430455428) (lf 1144013269854748696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3020251173) (lf 123153356161096) (lf 3020251173) (lf 3020251173)) (node (lf 5839167571) (lf 7969849220534656024624) (lf 5839167571) (lf 5839167571)) (lf 140204243271870)) (node (node (lf 1812111379) (lf 9371756723147742019612) (lf 1812111379) (lf 1812111379)) (node (lf 12148170917) (lf 1144037459111116896) (lf 12148170917) (lf 12148170917)) (lf 123159866687700) (lf 3162439)) (node (node (lf 981870491076804746) (lf 8043600165833586163756) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 516129) (lf 972852292611670024) (lf 516129) (lf 516129)) (lf 13208400238163494748198) (lf 92368036757528)) (node (node (lf 125906229436579) (lf 8043744285419708792884) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385788735498) (lf 7969714098252183502870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203907735787) (lf 112159514787912)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035913683047514136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 8633913996089433210934) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 7010528444612839030810) (lf 114912724033677) (lf 114912724033677)) (lf 7583965233)) (node (node (lf 7526974222789667537028) (lf 1008918473160097816) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 1080976068808933452) (lf 7449468971) (lf 7449468971)) (node (lf 118761551708308) (lf 972886377472131142) (lf 118761551708308) (lf 118761551708308)) (lf 3293455)) (node (node (lf 83417800140907063963435012) (lf 1080949680529866780) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974220062870) (lf 5534689829625983565832) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 69825364451407) (lf 3539285)) (node (node (lf 6375612447) (lf 8633995055385167888428) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 7305604284502109274124) (lf 55530505183301) (lf 55530505183301)) (lf 16175128745) (lf 774704907143184412))) (node (node (node (lf 4630585349) (lf 1144006672784883736) (lf 4630585349) (lf 4630585349)) (node (lf 3288670217) (lf 1026922976333332538) (lf 3288670217) (lf 3288670217)) (node (lf 7449862223) (lf 7674728328156437577760) (lf 7449862223) (lf 7449862223)) (lf 2023543)) (node (node (lf 1433739) (lf 1144031961552699416) (lf 1433739) (lf 1433739)) (node (lf 3288703017) (lf 8855446079352376918102) (lf 3288703017) (lf 3288703017)) (lf 1108004270019068102) (lf 3440925)) (node (node (lf 84023517546408279848181766) (lf 7527109343968265453608) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 7674566185375712411656) (lf 34638576050203) (lf 34638576050203)) (lf 123709555343520) (lf 3457381)) (node (node (lf 123705863938193) (lf 8855446056262632734764) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 7969885229540465754124) (lf 1630279) (lf 1630279)) (lf 131407411765419) (lf 1026915282369413164))) (node (node (node (lf 581639) (lf 837768490630152216) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 1035940071326974024) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573325) (lf 7231979452087373643814) (lf 123709085573325) (lf 123709085573325)) (lf 206716307161176)) (node (node (lf 10805715085) (lf 131949449314328) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 9371981937213971415130) (lf 12550840499) (lf 12550840499)) (lf 66526426882073) (lf 3178801)) (node (node (lf 2214797321) (lf 1026913082071089192) (lf 2214797321) (lf 2214797321)) (node (lf 8523341883) (lf 7969786148149640167432) (lf 8523341883) (lf 8523341883)) (lf 1603336999258325028) (lf 3506553)) (node (node (lf 15235080355) (lf 837768494790950964) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 7305631310497920057364) (lf 48933703852103) (lf 48933703852103)) (lf 630829) (lf 837769595577647158))) (node (node (node (lf 92368641532038) (lf 1026920777309929496) (lf 92368641532038) (lf 92368641532038)) (node (lf 3020201997) (lf 1053968763756265544) (lf 3020201997) (lf 3020201997)) (node (lf 14698586323) (lf 7969885249331675054128) (lf 14698586323) (lf 14698586323)) (lf 3252619)) (node (node (lf 10403094675) (lf 9371765730346996776988) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9371999957110039068772) (lf 1499191) (lf 1499191)) (lf 15034163412) (lf 3293511)) (node (node (lf 1286173) (lf 819749698234925100) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 5903624713299868942348) (lf 1597507) (lf 1597507)) (lf 16577847527) (lf 98965375057944)) (node (node (lf 125905424130181) (lf 9371909858729212428340) (lf 125905424130181) (lf 125905424130181)) (node (lf 129206375243971) (lf 7674701301061115166742) (lf 129206375243971) (lf 129206375243971)) (lf 140203907735759) (lf 1053954472319729740)))) (node (node (node (node (lf 1597573) (lf 1144000075715018776) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447494) (lf 7822338321638029361206) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 112713499443340) (lf 7969849208440028119066) (lf 112713499443340) (lf 112713499443340)) (lf 16174948529)) (node (node (lf 647185) (lf 963886874261880856) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 963886876543598676) (lf 11879702699) (lf 11879702699)) (lf 52232641470535) (lf 3162391)) (node (node (lf 117110136283269) (lf 774711499716657192) (lf 117110136283269) (lf 117110136283269)) (node (lf 450585) (lf 7969660047360073564168) (lf 450585) (lf 450585)) (lf 105785658228184424395685918) (lf 3391835)) (node (node (lf 4228112407) (lf 8412670155297269645356) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 6493974566855176880140) (lf 125907840311491) (lf 125907840311491)) (lf 131956832239784) (lf 954848891969896476))) (node (node (node (lf 11074084997) (lf 94562832187416) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 9371900854828492554298) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893198023) (lf 7969903254934091546656) (lf 13893198023) (lf 13893198023)) (lf 8121147447)) (node (node (lf 1695919) (lf 1144034160575987736) (lf 1695919) (lf 1695919)) (node (lf 132503030833321) (lf 1026938370838528086) (lf 132503030833321) (lf 132503030833321)) (lf 1108004270018969750) (lf 3195173)) (node (node (lf 117657878806662) (lf 918826691014000680) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819325083) (lf 6272631650169745866760) (lf 12819325083) (lf 12819325083)) (lf 15504023779) (lf 3285391)) (node (node (lf 123156108116112) (lf 1026915281094344748) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217821735768226848774) (lf 7010438369321756573716) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 130857655943338) (lf 819754097556504628))) (node (node (node (lf 1630343) (lf 963869282075574296) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 1008922871206674504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178579089) (lf 7674728331454972461094) (lf 132505178579089) (lf 132505178579089)) (lf 1720444884563640382)) (node (node (lf 11879456905) (lf 8412490002516081475612) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 1144034160576233562) (lf 12282388643) (lf 12282388643)) (lf 66526426865737) (lf 3391803)) (node (node (lf 1269787) (lf 9371999924124690235432) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 7969849198544423469064) (lf 140200551866551) (lf 140200551866551)) (lf 15369543845) (lf 3359103)) (node (node (lf 1351717) (lf 1026919677798449204) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 7305766418486741418004) (lf 44535120437257) (lf 44535120437257)) (lf 69826572574823) (lf 100064887242806))) (node (node (node (lf 614411) (lf 1144014369366392856) (lf 614411) (lf 614411)) (node (lf 11879686309) (lf 8412670172889455689804) (lf 11879686309) (lf 11879686309)) (node (lf 14430134467) (lf 7969876249829001691198) (lf 14430134467) (lf 14430134467)) (lf 3514795)) (node (node (lf 12013723795) (lf 8043735265026314502172) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1080990362460094566) (lf 34638307581975) (lf 34638307581975)) (lf 1558295504352788506) (lf 3244363)) (node (node (lf 18143888187405) (lf 837764096744439852) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 6493920523659648335884) (lf 13356277955) (lf 13356277955)) (lf 16577781927) (lf 9060286488)) (node (node (lf 1368103) (lf 8412724202890844700724) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 7674737329858134196246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407411994799) (lf 125353654681700))))) (node (node (node (node (node (lf 548869) (lf 139647305891960) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1035926878395613236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 6272613645666841002010) (lf 44535388921869) (lf 44535388921869)) (lf 9372026984762366017710)) (node (node (lf 1155085) (lf 1144016568389681176) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1008918474770874444) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 936853182406590526) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293449)) (node (node (lf 1220629) (lf 8412724189696705167388) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 5460866824533992112136) (lf 135802505322663) (lf 135802505322663)) (lf 120410617757850) (lf 3244369)) (node (node (lf 10805813403) (lf 1053936877918814252) (lf 10805813403) (lf 10805813403)) (node (lf 14161600707) (lf 7674512144379207122956) (lf 14161600707) (lf 14161600707)) (lf 135805726941383) (lf 123154631229464))) (node (node (node (lf 1335443) (lf 918826688060915736) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 8634103147273783115830) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 7969741125347505913888) (lf 6376005711) (lf 6376005711)) (lf 2023651)) (node (node (lf 647199) (lf 1053958868151468056) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 1026937271326900308) (lf 12819226795) (lf 12819226795)) (lf 119311441748167) (lf 3326231)) (node (node (lf 1237015) (lf 774711502937882664) (lf 1237015) (lf 1237015)) (node (lf 991285) (lf 7674521149379438624776) (lf 991285) (lf 991285)) (lf 1585320401457315872) (lf 3342687)) (node (node (lf 2214830105) (lf 8412679162496524402732) (lf 2214830105) (lf 2214830105)) (node (lf 125908377182341) (lf 7969714092754625363980) (lf 125908377182341) (lf 125908377182341)) (lf 7449960523) (lf 1026913083346157608))) (node (node (node (lf 11074183301) (lf 1008900880973791256) (lf 11074183301) (lf 11074183301)) (node (lf 11342749833) (lf 8855464078357723643962) (lf 11342749833) (lf 11342749833)) (node (lf 62127843418185) (lf 7305703376888051138596) (lf 62127843418185) (lf 62127843418185)) (lf 17114783975)) (node (node (lf 2214731785) (lf 123153356161048) (lf 2214731785) (lf 2214731785)) (node (lf 1080961229026328720) (lf 1144031961552978006) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 66526426882133) (lf 3260711)) (node (node (lf 2214797335) (lf 963862687287787560) (lf 2214797335) (lf 2214797335)) (node (lf 1532077) (lf 7305658325498614562824) (lf 1532077) (lf 1532077)) (lf 15504007363) (lf 3506547)) (node (node (lf 2886000675) (lf 1080958476622889004) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 7231817312605183361044) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 876621) (lf 981883684142137396))) (node (node (node (lf 79791760605869319544422404) (lf 1053941275965161496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131685) (lf 1053962166686400584) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 8781505956480817807402) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 140204243271870)) (node (node (lf 7674638256168252833928) (lf 8412526031313100505116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187621) (lf 1035951067651424352) (lf 3557187621) (lf 3557187621)) (lf 66526963769369) (lf 3506497)) (node (node (lf 102814874558611) (lf 6863008545114027376684) (lf 102814874558611) (lf 102814874558611)) (node (lf 139650796011694) (lf 7674737322161552801800) (lf 139650796011694) (lf 139650796011694)) (lf 65427854647335) (lf 9060286475)) (node (node (lf 99517145063587) (lf 8265096207105371308084) (lf 99517145063587) (lf 99517145063587)) (node (lf 99739700883462732043010058) (lf 8781623037976501747732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 110621361578709332299202606) (lf 1053944576715079738)))) (node (node (node (node (lf 286739) (lf 819740897712504856) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 7822257256844736544822) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082885) (lf 7305631313796454940698) (lf 114912724082885) (lf 114912724082885)) (lf 9372022478413690945710)) (node (node (lf 112710479126669) (lf 125351037042712) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 9371972922318135263308) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 7969885260326791331908) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 46732801155093) (lf 9371954881531346681884) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161190) (lf 6272523563778688778248) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 69825498701911) (lf 3424597)) (node (node (lf 2214846491) (lf 8043699245025388494892) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 6272586616372495335436) (lf 1613893) (lf 1613893)) (lf 9076870067985174806694) (lf 9329115160))) (node (node (node (lf 1089541) (lf 1026913080728420376) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 1080963974181027894) (lf 3288670245) (lf 3288670245)) (node (lf 7449731147) (lf 7674701306558673305632) (lf 7449731147) (lf 7449731147)) (lf 1859763)) (node (node (lf 1187975) (lf 1026938369496236056) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 981902374564741206) (lf 16040583343) (lf 16040583343)) (lf 135804250415255) (lf 3326235)) (node (node (lf 84022336846697872777953286) (lf 8264952085320225423400) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 991257) (lf 7010483398720960593928) (lf 991257) (lf 991257)) (lf 15101264080) (lf 3514795)) (node (node (lf 6509830173) (lf 8855419034664868462636) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276495052932) (lf 7305766414088694906892) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 58830516477995) (lf 819749699509993516))) (node (node (node (lf 73735) (lf 94566053412888) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 1080966173204283450) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901283135817486237712) (lf 7969930278730879074340) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16577781943)) (node (node (lf 5436088337) (lf 1144039658134208536) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 8855464095949909688410) (lf 3959873587) (lf 3959873587)) (lf 53332287348761) (lf 3195179)) (node (node (lf 2214797333) (lf 9371927866530652176424) (lf 2214797333) (lf 2214797333)) (node (lf 102266662387868) (lf 7231916385199915925512) (lf 102266662387868) (lf 102266662387868)) (lf 8634112179769926238370) (lf 3408249)) (node (node (lf 15235063971) (lf 8412535051706494795828) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 6493974571253223391252) (lf 44535120453701) (lf 44535120453701)) (lf 925741) (lf 1053941278180196404))) (node (node (node (lf 79174032212100) (lf 837769590141796376) (lf 79174032212100) (lf 79174032212100)) (node (lf 3020251149) (lf 1053967664244621384) (lf 3020251149) (lf 3020251149)) (node (lf 6107603027) (lf 7305793455477668479024) (lf 6107603027) (lf 6107603027)) (lf 3162371)) (node (node (lf 1812127763) (lf 6863008536317934354460) (lf 1812127763) (lf 1812127763)) (node (lf 12148170901) (lf 8634112179761805312100) (lf 12148170901) (lf 12148170901)) (lf 123159866687700) (lf 3211591)) (node (node (lf 981886983818403978) (lf 8412535047308448284716) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228259873) (lf 8781623031379431981064) (lf 4228259873) (lf 4228259873)) (lf 16040911075) (lf 92361661284363)) (node (node (lf 125905692598437) (lf 8265105214304626065460) (lf 125905692598437) (lf 125905692598437)) (node (lf 120410416455883) (lf 720658410059857942) (lf 120410416455883) (lf 120410416455883)) (lf 132507192090831) (lf 119856096297032)))) (node (node (node (node (lf 1138821) (lf 1053928081825431576) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 837769594302578742) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260804) (lf 7453250302382673575962) (lf 114362968260804) (lf 114362968260804)) (lf 16175194321)) (node (node (lf 7527046286980976582794) (lf 1026932871938015256) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 8265105231896812109908) (lf 4228243495) (lf 4228243495)) (lf 117112082825364) (lf 3326223)) (node (node (lf 117108525670547) (lf 1144000075715772444) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 5682263782215928414216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 69825364451359) (lf 3359063)) (node (node (lf 2080595991) (lf 8855355984270085161004) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 7453178237092054122508) (lf 55531042054213) (lf 55531042054213)) (lf 16175112361) (lf 810733703893778460))) (node (node (node (lf 1409392645) (lf 810742494416699416) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824421) (lf 102262635036730) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448523) (lf 7969876233336327274528) (lf 14027448523) (lf 14027448523)) (lf 8523817079)) (node (node (lf 1695883) (lf 1008926169741606936) (lf 1695883) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 1008923972329013334) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 972895731106496662) (lf 3490077)) (node (node (lf 84023517546408279781031942) (lf 837761897721184296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 7969714090555602108424) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 123709555343520) (lf 3424615)) (node (node (lf 10805805200) (lf 8486529189186280128556) (lf 10805805200) (lf 10805805200)) (node (lf 56630687899719) (lf 7969930265536739541004) (lf 56630687899719) (lf 56630687899719)) (lf 129207851638955) (lf 1053936880133685292))) (node (node (node (lf 1122439) (lf 98960878764056) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 1053954470104891464) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178595533) (lf 7305766428382346068006) (lf 132505178595533) (lf 132505178595533)) (lf 2089087)) (node (node (lf 11879456909) (lf 139646433427480) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 1053962167626055770) (lf 12148170915) (lf 12148170915)) (lf 53332287332425) (lf 3309873)) (node (node (lf 48930482233353) (lf 1035920281325846568) (lf 48930482233353) (lf 48930482233353)) (node (lf 8523341879) (lf 7231979435594699227144) (lf 8523341879) (lf 8523341879)) (lf 15369789637) (lf 3187075)) (node (node (lf 12013887651) (lf 918833285130944564) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 7453205263087864905748) (lf 44535120453641) (lf 44535120453641)) (lf 1957999) (lf 1026920779927552054))) (node (node (node (lf 106507) (lf 1053942375476805656) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 1144040757645852744) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 7969930285327948841008) (lf 14295916739) (lf 14295916739)) (lf 3260675)) (node (node (lf 12013707411) (lf 9371783744745506291740) (lf 12013707411) (lf 12013707411)) (node (lf 4228309031) (lf 1080989262948466788) (lf 4228309031) (lf 4228309031)) (lf 1794139) (lf 3342663)) (node (node (lf 18143888236565) (lf 9371765739143089799212) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 6051198665889813790732) (lf 4765294659) (lf 4765294659)) (lf 16040911047) (lf 100064618266648)) (node (node (lf 125906229436549) (lf 8265123228703135580212) (lf 125906229436549) (lf 125906229436549)) (node (lf 129207314784459) (lf 7969849206241004863510) (lf 129207314784459) (lf 129207314784459)) (lf 140203907735727) (lf 117657073287254)))) (node (node (node (node (lf 1204359) (lf 774711497837576216) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 8412634131997808754742) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968211596) (lf 972862188216320026) (lf 114362968211596) (lf 114362968211596)) (lf 132507124760752)) (node (node (lf 253963) (lf 981901273039798296) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 8412724220483030745172) (lf 11879702695) (lf 11879702695)) (lf 65427317907527) (lf 3211543)) (node (node (lf 810733704834072708) (lf 7822194198753371848744) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 991287) (lf 5903633718300100444168) (lf 991287) (lf 991287)) (lf 105785658223678075989245982) (lf 3440987)) (node (node (lf 6375596055) (lf 8634031084182186917932) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 7010483400919983849484) (lf 125908377182403) (lf 125908377182403)) (lf 15436906664) (lf 954848892238331932))) (node (node (node (lf 13221568645) (lf 918828887084204056) (lf 13221568645) (lf 13221568645)) (node (lf 11879653543) (lf 8412679170193105797178) (lf 11879653543) (lf 11879653543)) (node (lf 16040714443) (lf 7969930276531855818784) (lf 16040714443) (lf 16040714443)) (lf 8523800679)) (node (node (lf 927837190414745734) (lf 1026943867054456856) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 132503030800529) (lf 8634112172065223917654) (lf 132503030800529) (lf 132503030800529)) (lf 1108003719927611542) (lf 3309861)) (node (node (lf 963870385950048390) (lf 8634031081983163662376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911276699) (lf 6493992579054663139336) (lf 105015911276699) (lf 105015911276699)) (lf 15772459235) (lf 3309935)) (node (node (lf 15033704592) (lf 9371972904725949218860) (lf 15033704592) (lf 15033704592)) (node (lf 98531217821735768159698950) (lf 7969669061156398088212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 129207784521898) (lf 98965375221812))) (node (node (node (lf 40133852209157) (lf 981883680853491736) (lf 40133852209157) (lf 40133852209157)) (node (lf 8633913991695816810634) (lf 116556286296136) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132506252353681) (lf 7674737338654227218470) (lf 132506252353681) (lf 132506252353681)) (lf 1720444884563509310)) (node (node (lf 14026940553) (lf 8855211860285916020764) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 8634103170363527299168) (lf 12282388627) (lf 12282388627)) (lf 48933972287513) (lf 3440955)) (node (node (lf 50031738724379) (lf 1080956277599633448) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551833775) (lf 855758702299824136) (lf 140200551833775) (lf 140200551833775)) (lf 125909249589412) (lf 3383707)) (node (node (lf 55528357437477) (lf 1080962874132201524) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166948361) (lf 7674701299961603538964) (lf 48933166948361) (lf 48933166948361)) (lf 69826438324327) (lf 1144014370239397942))) (node (node (node (lf 1155211) (lf 918836583665713176) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 954875279242330188) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 7674737351848366751806) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 14161207443) (lf 8486457122796149047324) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 1144040757646000230) (lf 105015642841255) (lf 105015642841255)) (lf 14698561738) (lf 3260747)) (node (node (lf 1279039888305635348) (lf 9371783753541599313964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624713411) (lf 7010429357724455305228) (lf 13624713411) (lf 13624713411)) (lf 15503777959) (lf 112159514787864)) (node (node (lf 88858040197222780681601030) (lf 8486511179185817124916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478226456714) (lf 7969930271034297679894) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 140203773485263) (lf 126453166309478))))))
set_option maxRecDepth 524288 in
private def p23582 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ada39cc7430e711cd63a187348dc71b8c3a047278dc61c9a384c6e30e111c96392873e8d7f1c9435f47238e7a1c8a35ec7590d7918963a486248d331d1c31246778e8a1892078c69901e1005633b80148ce719cc00a466f8cde005267dc05319f5345e07780511a2d352e02d8d4a99ab020c66a4cd181063342669c08319a533260418cc8994f017465343fb810a0fea04cc07f0131327e02d8c9e8433016c10c43fd810a0ff210fc05b043d086e02d821a843b016c10e42638106098a12dc08304b50976041825c84bf020c12f4ca181063282130c08304c10f1e02e83c6828301640a0407580ae01d204ac07f0129024e03f8092812f01fc04b413f80b204fa09ec059027905b6040816c82d702040b54171810205c21e4c05d07910f2e02e83ca878b01741e24cbb870a32ea6c7c0df1969363601f87209933016c64c4d8b855e3502687c0591a1d36262a5802c97af03540db428381aa01fc14180928277016409d4ba5974a05e40bb8b84974b2e940bd8bd69b0f007c01483c6879b01741e64d5b8456356a6c2c47b0a09360e2f6866a9ab703246ad4d8185f61a924d2c50f13491c0637187009aff00a41d84071807a01c2367c6cf04a9328e0418ca29ae300fc655469380a635c2055c693015535f60728439017d23be1ab88ee9af7184c227491b92360d544944d798dda19fa6bbc6a90ddd35d61bd8d5e9a3b34740554cfb852233ea56ac0e51ae529ae56a83b714d51bee3ac86fa9ae7020c14e80be87ff02141ff4d7185ee081a346c04f01561a343ab867f00ca00146804d238cb2147a098c0ab1a4604c26b7c4eb0755100604284009adb016c14f80be9ad70bf43524d698bb229e26b3c5210a39358e211804f06f6358a6b2c04f1ac70f5c1dd46918d2202aa381c703089d341e68380aa8d231a4434180648d2f1a5c0554d61809e05140984d5f8b5a0fb233ac04f0ce9357634680aa9a0334041004d5b82921a926acc61d059134ae027822700660182686c52508a51b2630882c88d4b013c35287250d9207fc00780051a191a9602786870d4a34aa68ecd1d04091b8639e86e09aaf18741624d5584ca0b02369c7250da51bae3a586ea8def1b8c37b4d538c320b22347c68f0155354606b82c084a30cd41284cf380b633ca6a7c2a106c9353603d82509a731d8436ec75b0db909fe03f80d704fe34e233cc6790e1124066a6810b021e24026a6c8a70226205a6a5c29f043119f633e871299e70a7c6794d498ec21c763ad871c8d2b1a54055470d8eb61c326a3c20f061d3516320850f0cbd33de06a8cf69a8726c428989aa9a8310ec05f4d3f807601ca33dc0d30cf5344612986cf8156344436746cd8eae1b32663c03d198d34f60e38565040d1b163a586c48d771aec341c74b0d051d7e02880ab1a4604da36dc75f0db534ee071852d037d1b5636a82b69a73010c0494d3380f6014c0e38d3304a61b0c690c7590d9d347669086c48d83014c699467b80fe00e40494679815619ec34b46718d821b2433886790cfe1bd468e46f18d2202aa33ac0ab0d1a1a4433886750cfe1bc468ecd1d00c934de3a586f09a6b1b2439286f49a67071c1004d3186f612841df4d2f829233e2696c03b0e411a8602880c9046a0524055868d0d2219c433a867f0d4234ae0308003025d32d601e8cb49a530214693c437017d347e68f80aa9a4b1d2c3504d238d4234863a586909a3f1a4c65f812e8daf19e436b4d1d800e0eea68dc4f9129533de03f818b19ed1a763ab869c9a33014401980c7028a33e603080ab19f219fa356c73d0d59342668486c09a2f065c0974d158eae1b02036c05700d91aa63ac86a88ddb1d5c3764d1381561aa4688c7590d1d341e683869482df02040b74d0f81e604ea351c6a30e7a1b1a686c12f00c2342e34e8d098eae19fa67fc08319fd341e0ff8d058cf21b22681c2ab0625340636480ab0cf21a5267fc2a704bd33f6197892699f7071c0ff46d581561b5467cc7570d1933de020809299eb016c1558cf383920862039c05700e533c602d82ab0392086a677c6370cba327664e8654995b00fc6564173810205ca676c5f30ccd33ae0e981d50c6519f633e875499d318e432a4ce782be05fa672c6370cbd338e1978848894719141db84a28e57149c236872b0e1e1222321c6430cbd3386386875b0e51337e35a870f8ea21c3a66ec70b0e371d7c38d4cdb89461c2c38bc75f0e2d33663198cd7804e00a42a74cd583b20aa412e4cd3854e096a668c2a504b911a61d0841688c311840598468999f1314666c46d090d332e00c8029075533260e5827b04b5331e02b824700e53316042843d070a10020dcc0b30371330e02e83c70c9a0f12660c6f3197f1cf43514cbd878e15c42bd8632817702dc05d802c839b07340e78632896f193425b805d087a0f1a65dc05d087a0f12527c9c7068e293a65cc0db036d32de07c848488a3108c228472181b601be02b806e84871d5c390407180ae03741218070996b015c12380709967038416344bd897a18a425b4ca9810a0dfc6544cb1887232be02e837d078d32b602b80df00e132ae02b80df00dd32a6207843707f5329e21c83c4994b07dc0f6802c99470aa412f4ca183a2096a398c75b0e61327e2c58c98993b1d343aec75f0eb9326e23b8479005932660e882a5043d325e223844b150d) (q (ReplayFast.packedGroup 6 0x35fe1fb841c99db194425a4c15803235fa605c04501312f1604280831b2d2e7e3238cec8e5f1cbc36f4b9188e61f1632484b88f6f17543e247b5810a020c2e885c70f6a04543db47f589d638123f9c08500fe116420d47d5810a020428147c5810a020c2e485d30fe51ebe23784888f3f021404087ae8f071e7c3e2877502261e0a3e2c10d02161f123cfc76b0f32043c3cf46d98db21c523d7c4750a0909be3fa87af1cc61f54010813f016a0d8413787dc8adf15bc319426f8f4639943fd815f04de0c643dd83490fa509be03f80811722020c1378c148feb1ebc3ea83530fb91f7e1a983550fbd1fce3fa81150fe5200604280831b411ee63dc88010b9e1eda3dcc5c30b921ee23ebc07f01021ef63eb87bc8fb32f840bd8bb28faf397c5e8817b173d1ef65e28c0a8f5f0c7c3eb87af06921ef23ebc085010617242e987d70fb139ae233841a9cd3142c27d4e67983a30c40bc8bb29ccb02140408d849cc7399473147d7822a1f5a732c34b0f7b0c7c19387bc9cc70d2c3ee83190fa539862f6861e978b2f140be8b909cbf05dc0bc8b7e974f05ec5d347d58faa1fa23f1c50b0fc51f5618f87d49cbb0a940e8821a9cb7342c0974e59853e072411b821a83af075c0ec86329caf01ec14486949cab072411d821a8cdf014c0e1866e9ca710bc1bd8565077d394607781309c9f38742004e4d80fa10b437c4e4b852e06843784e49818a033458541e1844e070c0f04e478a461472722c34102d5390e31f865c9c83038405f4e3f88820f2a71ec61d0872119271dc29d04ee38e60e5825a9c6f00a47158c9b0241101e20384051701375e6eb83b882972e240a58b709a93352427d4e3581c603545c34d79884a0f5c6bc83bc87130e243328581078d38ce2c5821e9c63020c15380be9c5f16ec66240eb81d603bc5b9413180a204c2716c04b005938ae2a38e298c9e18ca713c289038a099c1294e25817a02cc10d801b00d9388e07d813e876710f41d942cb86820a9c1b042c3859602c41614c67849e176c6334e1f88da387a710c50f1a8a1d96293872d0ec9387e2618d4509121c3c3b14e1d88f61402092c0f502d5048e09280190245386e35987289c330aa466443b3870a0f1a1d4c3a9003a0eca70bc50b0a4d385623a84949c2711d424b4e1186aa0ce2707c6170b71383623a8e0b8742125a704c651097d381e32883109c0b11cc24a4e0385a60bca700c3f70a0937fe1d0855e9bfb116429b4dfb8a7e16e26fcc3f709fd37de31b86549beb0a9c1b24df38a86150401641b58bee17d405f81b508be14ca6f8c5f7017d06d60da80be9bdf0abc3044ded8db61ac20c0c1af030137ae21f86089bd311bc27e4de7854e0d041b44de580a61bd469b8d050de2002c1004de380fa10bc37c46778ad61ce433b4de1808a02521adc33506b50ffe1ff840106fe107a6efc08b1af335e40324ddd80a212843a08cc1026d376e2a285b89bb300d41e9808b1baf35e4031461b8546186c21d86089bab03ec09d4dd381f605aa6e8c6490ccd355e1228d569b9f0be40974dcd8c320b1a6e5c10105aa05aa6cfc0dd007e367a6e4c47b09fd061607a818502d5371e0b5816f020613fa6e2c67f00c9341e03c8053052e06646834d898a9a36222c3c5810b0e18ca6e1c54f0c6537063258664870f0e241c386329b7f1bdc1dc4dbd86960482367c07b05260cd43674dbb8e4614726dcc22d19f536de21c83c69b6b11cc2494db38bea19926d8c1c31a5634240ff4daf88820f1a6acc0e51ab134f61488d3c9b5b19243344dab8d121c242294da98bfe19926d3c6110bc5369600b806c9b470d341604da18bda16f268ec291038e01ec02986f10d2a1b143698d1c9b3f09240364d9d85ee33ea6cdc059017d366627b81649b2f15142df4d958ac20f1a6c9c03d00d91aee68c83ae8d370064037468b86fa0f1208ac53f0b7d01de03b81150d361a2a0d9c6bb03651676308859c9b2300ac1d64d658df21a5c33f86f71ac935f61f080689aeb07340fd4d6580ca001c1dc4d61894204da381c6f90e05357e17a83609a47348c1b04d5d86fa0f3269ec1c71a2a1b3468ec1ff1a3a0952699c68300c934c62208cae9a470abc332418d831a024a069c0d300d9347617a833106c134661c183810c65345e0308d0b1a2d343632486648507010c0c682828317062c5eb4315827a1944187430d861a18ac18a4d019a6a022a65ec0531a011d6e0298d1c8eb3017465e4757807601ba338c0550ce11d460c88d18896f12dc25c425180f609423a5c4271a191d2603e8d5e8e8f01f46ba4745886a348a3a1c0551a791d062168d308e7f01746be473d8322358239bc4251ac90eee1488d3280cb013c0324061809e0182033c04f00cd018e027806280d3013c03441ff80a607fa129c07b04a5058e03c816282cb01e40b2408b80aa0eea03bc07701150fa603e83e8877301541dc43bf80aa0efa1dec0550779080e0298202840f014c103420180a60802102c053040904de028813682670144099413580a204d2097c051025d0f9e03e83e687d701f41f5425580f609521f6c07d07d91cce3a887368e331d4438c472f8ea21cca359c75b0d6519ce3a586728d371d2c34d46f98eae3572337c7570cdd1ba63ab86f881e31ba407846d98dd21b6235cc6e90d711cb6397872c8e271cbc38946b78e5e) (ReplayFast.packedGroup 6 0xc9443d4f0d864624ca578cf0d08392a4e1bf83fc8e3f1c7c2e385c90b86265a3cec79d0b92170c4e349c39386171c2e48998938727142ea8a9292e717242e18972932b150c29e8e808e57130c395479d9602173c4e2471f8f3a17342e789948e331c6438f49b99386173c2e589b893872bc42e989c29e9b01040494527835e149a7a5c2b904953c1e2858f069e930c9445d4f478082035c0494f458a26142c55b4f43865e21924e6c31f13992ace2898ab2952311d45484e158c9a18ca548c4931c2a0dfc5484f41836e14ca79fc2db06853cf62e28a049e770cbc42f486d865e21b279cc5df0c7e196a79bc32312993cd6086886c9e6718a43344f318ea61ce42b44f2f8a76177c77349d989c62762796c64f06253cae22c85329e5311642974f27857e0ae405f4f25835e069c4304a899e4a2a22738c38b1ce13c962e28f2495132a242e985d113292a264dc85d515113c962e485c713253c8e1d5855e9e370c9c78d438d871a153a790c35d1e3f192c334472b8a1e1caa78ecc8519020f3c63e4f1b8646254278cc9310636274a78bc2af0c3d3c5630b86649e2719243194f11835e069c45f4f0f8c3e0af42cf4f0d880210dc20f4f0b864a2332784c1af102d3c1e2878aaa9e0b06142984a19863e2862781c32511ad3c0619288d29dff11f40164efd8abe07bc2d04efb871a100277cc32f10c53bd621f82a91de93bde31086549deb098c01584009de717746774ef19ce61002777c113021e2072776ccb70c653bae23f863299bb11bc6f48cdd090d3ba623f81391c1123c647889129dcf0edc2b44a4986aa2922772cdf70caa18ec4fa4ee3872e333a510c31f144123c618f88f0939f0c7c4e74ee1864e294276fc5dd1c853a5674a87729dbb06bc0bf4edb864e22a2406c1b11019386e0d7852b1c3605fa76cc1d1054a098a5e7cbcf06d62f4276bc113035e2f6276ac4d709b2130c53149d193a20c7c505485390d60c7c4294ec18552182a747c4d709b22782742c0cb1d090e2625583888d9f06643674ba787a62e9a725c0cb1d1d36061168d809c8f014c7254ddd884e391a6bcc0cb1af1356e0cf8ddc86b70a4c1ad47578516356a06fc0df0ead39de0cd8e768f870cbc3e141e18066078271ec0e51c7939061508e409aaf03946ab4dcf833a373a128c29304a11d2e067874a8e9310bc3a4474788561d1a3a2c1a10e891d0e14a87428e8301543a04eb180963b021f3c42307cd12d632484b49c9303247244e33855a38ca664c5731d611ed61538cc881a717543da40398072034a66ac5b319a932861528ca09da716541e34ed18aca19c2767c2db061d063614f821c81ab03540c6476d845a05243b64ecd864e1dca6efcddf04052e9e1bb8035045a0bec5d3867f0dda345404580a904093b2e318831299e708dc6794ec981b2025a6b4c43f055216d430446719bbe19c25d3c14900cd2e460e38b9097330cbc19388549553267c2e78aa88fb31f6460e4b1d97322e9c6094b1597762ca40a18b1c94ef191431d864115fd054e0a98b1494eb29d46b48a7694eb17742ed8a749d8f0c9c19788569d8b070c14b81fe9d8700ec07981209d83091413b855d039607ea75fc4750a013af62a4802c993b18dc64e865a87cf0de420283e69d7715dc6d74cd183a2334275cc0db00e93ade0aa80c700c13ad61b28dc106c13ace2a583f50b71368e0708da3036d181e0e4821e8c0b181405e86069d63189c316823f19d60a7c10d41e5838607fc0f286bd0d853abe0228092977f2c740a48bbe9d5b132426784d515413aae01f806e9d2303747484e878aca3a1a754c46f090d3a963a7846f1d4930d60e18c3499930cec6644d4d9a9a1b4c72b4ea785ea0b2a752c70d090d3a8e2428632973305f40bb8b98867b007c0c3833d02d53a863168496966b11cc24b4b3396622cd41e78b329d3f02e40578279058d2c9e1e78b269d3b0324115828b0df204c433f800300c13a6e0e38cbc8d830a443604db1844e36c261ac2231d1930ce61983d7186906ce0d98d2a9ad7168c2d08c0f8a7a157a5d1c2971ad52e565ca8c0f02f62e8a5cac17d02ee2e52728c69d025d382e2398e0a96330fdc2dc4b1786aa3392585c1971ca12c265848b19160e05e458b4b0996122c2c0bd8b2c961305f40bb8b089d2b02bc0df8e949bbf004c0028dde9d2b016402b8e949bb30ddc6ec4e99835e30ea58fc14d163d3a565dd8e95029e3a5e0a38b149d2b01645dd80571d272c7c0a18b18977705540a8814917751e5e10386a3026d1da63cb87689d23092403a4e8f8d0a1bcc1eb83b9000e018a746c28b197936060a48d808ce319c41004e8b84c60d1c12e4e8983863a1e14c82009d0b1134699cd330e0d3a0e01f80728dd71bac37e4e8181760f1a73fc57f1ca939f640d8327101939ee1bf83fa9cf3192c3334e7789f20592077c19701de04da73ac051033e1a52739c47d1ce30e343194b918522081a548c049075921e60ce81368f870cac19289308f3b2a442ea89c28b030cbc43c44b59a1a36b427587f5172214bc687830108e612d42498cb10b0218ca3c0c09107ff0ffc20d4317827a0c5a3b4c7690f02044c3b947978f861e5c087879c8f87043408587c29cdf016c10d8023017d39b62f98e638c8e199272fc4731c3319443194e0588f613fc1d984be9b2f14fc08a8e190b71))) (q (ReplayFast.packedGroup 6 0x51c0aa815916513fa61158dd69fcf00941d64fe58bfa09642dd4fe383ae096a7f0c3411b8d3f7e1c183ac9fbb075c6694fdb846201827ecc5cf0b962612549c43715253a5e00c8fd8859f0b3c19b41a3829e068c5dd8e969fb300a41d64c5785f6315a484c909036220527ebc1d1054a08627eac29f05913f4e07d813c9fa310f41c283cc921f00340098cbc902306c40d78810903b207448781a7119120760d881af10393f3e21a85e89f9b03cc09f4fcb8846113a7e4c41f08ce0fc420e4181859e06041a986b11f8f1b6c19b404b80963df2693c08101c6349a6bdc0d11af51a4602786909f8b15fc65741f983f20d146694db985f636e27e1c083054a02fa760c42b06f60ee20ecc25f04b607642dc4d61833e3582208c5b51d81025606c84370822025400e83fa9f8314fc2dd4fbf8bda19927dec5ed0b753eee7dd8773065e1f427ddc325064e1e327dcc3510cd1030e06480648063030c0188d169f6f10cc0e18d009f6b0b3419b4fb38aca327262bc2f918ad3ec6089848a9b8b189c18940b98172016c02c82d3068a0c34189864b06c919be019866f1b893ebe250873c9f5b3a842af4fab8552075c745435b83320d6a3abc2fb0ead3bd62da8ef49f5303cc09e4e37805638da68fc0511a3d37361518dcc8367031c0d94fa785ee3b1269ac5651ca634d41024d018aca34047434e4b87ba00d40314dd78d8e1a14030800504011cf60a28e4b07ae32fc39e80110006375a585c07916153e960248ccb02413e8e0d38cde9f4301241d54df181c6350243bc32f10ed17d62fa8df087df0fbc27f4cdf88de04342448cdf19cd190e28586429f3f16ec650858e9f3b01fc042841c9f37020404285049f330ecc6db84169f2f04e425c4f5797f63b9a636c6290c5604124e9c7750f1e0c943e94775865e0c9c3ba48ad915a31b41b88c30939b0c9c4e6485390a6274a7a2c62f0c4e0c42560c63715812b362c4863290df0d544374aaf9e8a2abc56649638ca23d5a410ca7712c51f0e3e1832710413e562ea893c9c570b4c7154f938be23e2430f4f91873e11dc24b4f7f8bd616ea775c64d1dd53c8e2af80491e453df60428f7e9e473df4791496786ae0d544b34f8f86aa0cda7c6c61708353e2e05680b50581386623d8e189f0702f47c14f89853a0a8c2dd4f87853a096a7c2cf1905420b027c1c0b305812efe5df815102862ca27c0c6190b753dfe1bf802c9efb0dfc2af4f7b8b5a094a7bccc711eb73b9c7ad4ac194ee2b027bbc2ab04353dd609e83129ee70abc3074c7394a20d4c5194c7185a638625a9c32d065e20d218ac315061925762e4895c899b2d4c63883d318e50b8e26682e29ebb0c4c78dc0ff0c653c6605883649e0717bc2f880be9dcf19447754ead8b7e17c412d4e9d85ae0b640164e8f86ca381a5fdc2dd17f539ae721861e895f12bc25486329c8702c4059860e9a73260c5504bfb85be00b252ec2ad04352236446888909ce2972446c4e109b222325fcc0531d392b9e222852a955f143c5574aa19d1e39ac7ae8aa08cbf0d5432f8d39067124be78d892e95a7194423f82df0c65128e23885130945045e64d802d022e1252561c4d7146d19863308e4315a6142c5734a9d8c620c3a436cee7064e21b254bc9f50ca922de037824a915b0dac1b68c2a910f0d4c44348ab915622dc28988ac916b22f428488b49267194c31947c39e061f0c54b48218f860cb4410431b92660c6c18e8832926721ec195893290470cbc18f832d10452a6e197887c94bf0d5c1aa8a1681ef03dc07c8632925f2804196892e8d9f071c36749638c722b0a495c92b1d5a3c62495c327125522c624083fc914f0c9c4b144c9914e131c27088b0898b297c26284df0992298a4c1c98309ba138441e4983930613a4420489d89ba13a444e48a7953613544534a5f953a22a42698a5e898b224426288b296472fec59183d717f128c631b863d1461214e1978852958318fc5604f038f8621aa773cf03141935261be83c88cb717647734641864a27aa22dc6410a2611c46a4865a836b06d4332445588b6115405f49cf864e273a7b8c325118d3dbe32686331d7b151c75e4f6d865e21827b5c39b092d3da6239849700960eb401581fa9ecf188c27d4f65865e20da7a7c4e513c1274e7a789d29e933d244fc4f6383ce07c40164f6188fa38aa4e2c5d30b8a27126a6c2891a99267e2e985c5133d1d963b2865e937326e42e185c90b8a26ea556c50b0a1e2ab24d2c50b134922ae285850f11553d7e1c383cc9ebb139452f4f5b88fa32927acc47d1e253d5e23e86329eab1c3c7544ccf8726333a7a9c46f09f53c3600d802b075538a629e8e289cd311bc7344e8f9d1e39aa76ac4d909ba13844464aa99552170c2e489a092570c7c196892a9d1f136c26f8a6c93b327644f08a0109ae27aa4ecced51d1e276276ac9db09ba279a763cec713c20c944484ead86323c32735c8c71122135c4544a97864620ca429cf4f10a5298603f8085015a02dc73549fb93f63b5426688a91d5a2a724fdca9714c227ea54bca971542134452e4a61898e137453049fb94da131455b49f58c6e18f431c8a2c93a721ac18e89d293db27b44fd850913e927b6287850b13d9133627384cd09c6222a7a8c4731e250b8e17184d509d22982171c88d09a222b2170c2e105c600b27a7c3270632) (q (ReplayFast.packedGroup 6 0x40c45c1902f0436087c11082f500c21d4433f82930d3a2dfc09a82ff060e126c7af503181c22dd406e8b0701ca2e1c0608e9b0e7940be01580b3078d40b62138b8aa05706441488d80a0530514813c13b16e13e6e24d84a11f352ea60cf819b17513ba6155802702023ba43198ee70c9a087a774c029004e0aac2c1821f1b5e3ba2812c69d204a0bd41828b71029204d2812c5791931408e2d28262a04315fc71283c69bbf0f5c6ef85610c32183280fc05701ba02fa80ec36d16fd406e2928b8aa03301ec14986f0a02f2e34809c43517152b56145829116fa2b545bd4e939dde2e0a748c36d16e938b668c8e2c9c9b016c7ed806116ee00bc0e48035005a34645c04e239d222daa5e5cbcd16ea0f3c5e542238446070c14580d1087e2e2c5c28a5500fa109402a8bcd1d261bd469b8d050de207fc0cf819b05ea2ea65b88dd516e523265e6805516fa0344118803300ca19fc3768d1511922de414581c3192207fc5c682f5087e2e2c5c28e4d1d82067c0cd849b16e2388c5b948c9979a2df406882310066019434487090d0e1b5c33f86ed0842404c2b09015171a10fc5c58b8500fa3b0424d84a116e223247e9830516e62dfc0cc8ba8a02b2df411880d1051e2fb43098e5d056e099c5bd5013884203446b18b85087e2e3430985118a22114a7e5c0db1c6a2c1c5e68231006638527cdc13f16e13cd65b58b749ddf10c45c540758e0601d45be4ed586620da25b2c19f17151c0e1248eb880eb036c7558b8106ee01d4655806d0e062e1a03ac0db1d562e0476a803d16ee2d945bc824100e92d961118b650aca1bd46828e889dab036c24d8e9b16e23b54755837717013b5606d813d003232ac0368b870e0609245be4e939d263b0274dc4a117153a4e24d8b8b09422dc409e80190e413856065806497c70a345bf4bcd87ae0f3c5838d8d17011c0e5e68be3160d14461eb84330e6e0ef43818511171523a61bc88e9170135ee03d8e9a9aef1be465e867f000a3ada6b3c22304562ddc5838d33995a363c5c34cad99222c1c65a80db14a932460688299045631ce1eb8ed09527103c54947b5851632f461a81c716ee1ed45bd47578eae2dc2608c2af0e970dac5bf470386ee2e04003800d051e184c068842500aa1a5c38187090dc6171c2f185e50ac215945bc8b8b01a2184c147874b0cb22dd45bf8d8d05562c1c72a869104622dda5f6cb7d17c70a3c068822107ae3b445bc8613084a08ec5bb803300ca1a1c34486d70e120adc2ea8d7a979b0884120824716f22ddc7db83cf1702363452a4bcb9702367c5b5c37116f901c6038822516ed29561b88b7488330a6c21483c5078e126c256856117162e2432c81a10bce3774391873a8603036c65a806f0032007409d84ad17122e2c2588e0316d60c045c083c3087210642028b8707b629525b5cb8b096210f4180cd0d10da19645bf83010eb12d962b2837708660efa550c49b1da62e2c23384350cb206846b3457586760d34669456f8aea15ba54fccad1ad529366d980be947328e45b283d7192128e61e783d316d523ee550888d911a3b5427484e311411bae27186ea8cc3225c47d8a8314fa3e8c51c440988120c9419789e28cbb197431b8660945b175444b499b8ba617444cd44e789c2139c54f4a13949a0d4c5164a1194560d4c525497f86ae0d54508497786ae0d5450949678956129c319488792ce25dc1a9897e90fb221c437c86f10f92c7e58f8b3702922fb258fc15b163d2f2652f8c72977712cc319440b97f6381a204c89b064e2162202c40517c610245c34405881610145c24ba9851a1a4247fc0cb1a6623fa382c40511fe16b438286fb07d12e9617a874291ff10147e548e9807e01b240ac81511fe043c47448ed9dde3cd447648d9974a06c40d388d8974b20b40d78808947b04040b54a2394460d4c51e445b82be116a5cec5d11301068e5dd81a31d252e5e1d7837f08352e3e0d78ce68fcf11cc70a47cf815a06f23e3cb4d0c5a3e6a244c46d098e12223e0c24f010a01fc041808101122ea45c783e502be1f9a3ccc7c70f321f043e783e5172d2c7658e8bcc972f021403f8081174a2e74608817d172d2e76042807f01022e945e54b9587423e72588c13d06211ff63dd85d30ff92c3e5ce817b18112c365ca8bc884d32c3c1348b0d04ce2c42134c26904d62cfa5a6c085010616fa25dc47309d612ea59ec7411aee39da587cb0f167a09c45a64ea187423a846ff501180521204807c16b0a0940360418085022907ae2a181eb1bfd37860fe824a8407070c1138202882b10546f0500b843e092a481c903021e23aa464c13b004e087a45ac4e1115d22ae45588b5119140262a290078bf216ea802c0f70059400e1898f5d1cbe04f2800c475092a3ffe09285049ff3075c12e46eb8dd613747fc4d91803636427fec04101313fee1d084929ff3124c4504f579eae00b2375c4dd05c611cc450439986f20fa4375839899b733342368cda9fef151410985bb0bf20d9a7bfc5451efd3fd607a80f90a013fce22c84169fe30bdc7f8480f90360c7c4074ff1852e081254ec62915393b462198ed09fdf0aa41314fed88720f2a5d0c52f01c614c25c9cb9302f605dc5d04b93972605f46064bc997922e0a5e6cb89179a05e45ec4bc997aa05e45e44feb8b5a1fc27edc0331fb52ca6019806282b3) (ReplayFast.packedGroup 6 0x16cc339cee71c490b861a08b7284bb0f8c05180a1050e009c10f8e331bb5028e050825d171a0a545bd8ed90536028a12ec0a1050e03a4013825d0876110421f8b8717062e2c5c282e1043e0bd4307867316e212846b08cc11d8119ce01380a1050e0b8410f80ff06160c145bf8fab20c1183e1eb8bcb160d0b862bc80a084bb0284143801f0042009c05f825d04c62dec1448b7d0af2182415f821a84bb0084143801f017e02840148019004e0b8412e8583043e182410d860f057e0d745f18b7c8b07160c566425d80520cc4050828701d2009c07f848302062dc42008b73170a09742b0858b17062cf45c545ff868e33441a1425d843e183c1ae8e8b1e7d02865bc829705222dfc5bd833b16f20a2c5be8021050e028480f8b07052e2dfc00f8e4116ea29e45c3829116f60a645c680a9013600a401382630b660d846fa82df1dce29d42fc8b8b01fe38945b88faf170502865bc829716fe0a1c050836505222dec14b80a386762dfa050c299171a10fc5c2844117060dec5c5801f14f22e1c1488b7b05162df414b8b7f0152029405180a1050e03a401386570bfe0974131827706620d045bb8b73038613e473b86ab0d5e19cc39380330a362c1c292905094f30a645c6843b15a929d633185b30c65299e24d85230a4a2e245ba84ad00ea2e0c58383d71d8119e621f85b11c9d14668318b8b03a607544b38b8903a200ac00d83c7171a2dec14a807b019e02cc21e8b850b8216b428b8519160d145e2918429009e0f846868dc914ea29e453384530a2e19e2831c02b079103be14c84a10aca03ba39fc429086610bc5c38b83170a021439f506185262dea82ecb750322373c0978b7f05ea0d8482dc34510a500460ce868300a2033c80c8b7b0cfe1bb400480110df20a5c1468b7916fa416c583905d047e397282fc36d01c22dd282ec5610b161cdc5c1505b847a15e472e5059819e392c5c08d1900c60f5c1f08b83171233242bf89670791391e0ce8051019e00040038003006604bc5bb86a71a4a396437b85610e6e2e0c2c58b8d08520a6c3784d8f80f6033c11682f719f61b147238b8a9aaf0a746ab40c38456030a54fc2491b1e187454f4d418546350281cc0c702ae018a7f8c075160e2de41168b790ac201d458383d90866056c5d28ff11d121b045bf8b7716f60a846ab4ba58d96345437b867f0116001c03346f3852a1bcc0d0819516fe2dd415083d7019e368c1108ed1047e2de2379c3d7019e10cc02a829500f61be433f9059174a15945bc8e5916ee00cc3798064974b01ec14a843320b2015406786951a0a1a5c37b83d70cea40e41de8b7109361bcc5bc8ba50281416602a80cf0d2e1bdc1eb85610cea40e41de822116e2126c09e8141004e006416f80ff046638a45bb827d03f53dee14a8f7aa0af15fc5bc50559d762e32829c4ad16e1033e06580cf208d414603a8b74a09f08b4338430186022c1a826c431170610d4216904b971a2e141c28eba9aaf09dc6ab4d9984c610041988d98a0930334064904796ea01d45835045970232c45c1504387962e0a820c57f043540fe0a48b06a07b00cc5bb503b82aa2dd281cc4a1077940868108b74a06f19fc34e8dcea06b0be45bf436f86de2dfa162c277058940ce77383c4a0430dbc5be501d8d162e0275cce9b16e101b60368b069c4b11041e64d9f852a2e341448b7d0af203726b4cb750e070c1480e46f39cb21b361198b768d3703846cd43e784420ab4120823f047615e45838b7d16ee00cc1f38b8307ae385433f86cd0dda1a6c4648a548d372df415686090b4a389c5bd8c991ad22e147608e9b16e21436182874a87cf00cc2bc8443088232bc1f38b810b4a0f7470a867f0d9a1ba47138b7b1ad22e14202842306f20fa21f3c2ad08821822180c07514a904d66cf8b8106ee0bd4777807516ea051c0c883cf01161bcc65f8e9b0269034617c8b7080eb03445c180750601036e1518d5281a3036c0688b790482408400e806c81a30344180cb7f07ce3ae203ac075171a14345bc8eb9048e09245bb8b7d060210ec1118b868a1b036c2868519848201b2286c24100360aac10d857f0af22e0c03a8b8c81a303441804451878e0df45c043e784920dac5be430181b6015c1808b8300ea2e3415780bf002e01ba180c05701b638c45bd8cb516ee3ae41248b7d0522070c11081fd0d3607fc3618d211c4e1694363872320662e342d68b85202e363465d8cc508f613dc24d83b30ac20e145c68301166a2dc45c584b7033e13d4290851881a303445bc82410afe3892068c43d0872108402b80db20662e34068870316f9034614c80db196a2ddc0e181fd00a62e1403e8b8b170e08a406886131b1a2e04203869b03fe1b0c36586c50df61c2437883e70a1a1142819c2af1d76110401280be8d370bd406d8b7905f62dc434d813a8bcf0dbc5ba43c1971a184c21480d10ac20a1c05e849b07822dc4028819d0f2e2de41528b7b1cae1c942f38e8d8cb22e2a3cbc19d00a20bf420c86f10ebe1b14007820688330024005879687830f0420c4d9380f6071c61a8e8d16ee08841158d93160d03be10386a301dd064e0c8819320632dc4817c30516fd3c6e07e8f1a838b07141488227040140ae072902d170d3426684806481bb03945c3902d0182037458380e116ea40ac5bc8145032200cc03d80b30162)))) (q (q (ReplayFast.packedGroup 6 0x942064c02901f603f407f80710042007c05f80a116f215bc11e80c1013a2dfc0298b7300f2026c06686331716066c34b870101922e140b1c5b106150336331830906cd03261bd84f9033101c60508b7900a603ec5b9807901361084064816316f603341a18b8300e206e21a1c0cd044202845bc80c902c62dec21080b300a603ec5b98079013610f42208b8b170a2e340cd84f90d2e1c043a488e9067708b458340cd81422de4064816316f6108404e8b7f01f62dcc0668b83087a11045c58b85171a066c2d68d1c819b02845bc80c902c62dec210805301f62dcc03c809b019a06e65c6843f17162e140cd84f906f61a5c38081998b560fb2066c42101f62dcc04d8b8b0aca066c6bd40c981422de407d8b7301fe033c0d68b87171a10e421b8b831716141c5c2856509f2033458380c9018e2df45ba8d3b17120f647f88a64819b033c5c3807516ea033454f8b7c80e3359c5be822d00e22c1a0b1c0fb16e61abc21080b3013a2dfc0508b7900a603ec5b980790136006405586950de21a5c3568d050e4a34dc3808163171a066421e843717062e1c2b281b900263a1c1108d6716fa0cec2d286c90bc50cee01382518676098a0dcc0b30e6e01bc583419981f62dcc03c809b084202845bc805301561ab434b870102c603a40138b850332098c1988e77171506665c2842100f2026c02986970e0216946fd819909f22e2a0ccc421005200641f683eb06f2100c1d68b8082c710840748027088210fc5c18b8b170a13e473b837b0ce502760508b7900a603ec5b98079013603a40138199013a06b40dc86ad04a21084220843f0d2e2e0c5c58b850e0213e473b837b066a058c1f64251813a03fc07e856f013a06b407d8b7300f2026c0cc80a116f2014c01480fd01fe08f434b870103721ab40748027171609445c284f91cee0cd45bd8e8b0b66169431983ed06f62e0c2598e2484a32dcc128830b8a021002128c0530b4a16d43678b7a847b2e2c218842d17062e140efce250cf22eea0dcc09d035a03ec5b9819901422de4029807901fe03f404d802901562e2c2188b830b0e36ba0d6c01f0042030406780bf08762e1a04ec0fb16e606640508b79013603a400f8021004e2e340ef80c1019e02fc5c38439086e2e0c5c58b850aca196427c809d0e761bfc7e7874702c716947458b7a813b033c5c38b8b086e2e1427c809d0d5a1c8c0b1851b02ea14840d681b916e9077e5c680fb16e606640508b7900a601e404d81df20261a5405586f11a0a1c8c69b823d093609445c18565077e004c3494251893603ec5b98199005212b45c58b890cb237746db8b86847b03ec5b98079013606640508b7900a6404c34a87251a0a00a45c5823d0aca0f245c1423d8cb202845bc809b004e3f3c2d28e8b16f62e4417a823c83bf2e340508b7900a603ec014856103be1934327823d04a210a42198b87194e2e0a128c5a50ac22e345b9819900f2026c34a87251d1a17a211ec0fb16e602845bc80fd0136009c7458b7b05ee08f20efc561171a03ec5b9819906a202845bc805301fe03f404d8019004e18cc2a2853d1d162dec1a181c7066a0c2c1288265202635ec11081fb16ee077c5c5866d0cb2292a185c079013603a43688d210d5a1a3c0b28433085e13dc5c18cc5170908f60cc835100a601e4126833517220d0c50a86c70d8a1b8437885e106b50286050830516fe08f4109836b06da2df46d18b74847b16145c180a1060a2dfc09c830b01f62dcc07f801f004208f406080cf017e2e1c21b843b170a141c5c68b8b0cda13e432c8a6b156108f6013821b044216145c180fb16e602841828b7f033201e404d85a7170e10941b5836d16fa2dd472c823d179a2ddc58380330d21169e07d8b7301420c145bf85851706009c10d85a7171a007c0108df11d21169e02a819900f2026c00f802108661a5c38088bd170e169c05f8e3501ca3cd22d3cb87086610dc5c28b8b06f613e42d383ec917b0904583823f17d9161607d8b7301420c145bf80fd01fe0c2c3198139005216147128fd1171a2e145c585070cda13e432c88bd065e2b722c6c5850b1a18ca050c0ff01fa009c050821e8d5f066c5c546ab847e2df2339c3ed026b0cc481140a380ea092479a40a1828219342b9863281370a1c09a8b8d004e028404d8579043d026e09a8b8d014215e416f82f5026a2e3405180a101360a1c013821b044208fc5be8289051a2dec5bf85b3060a0c1c3198b7102062dcc3398241160d19ce0a48d17052700cc72a8b76826b028c0508287004e175c1478b7d026a376c12ec23f043504d61478b7d01420a1c0138135047e086209ac0a3052a2dec2db828f16fa0a6c5bf825d1706028405480a501360a1c074802705ea0b7c18283070c662dc4241810316e60a4c2b08673160e2a7c09a8b868ce705246ec812f170232fc6548eb10d0a2e1c5bb83d716510a4e10d8e59044208f45bb8b070066052468b425d8146028412e8b850ce60a4c5c646738052009c719858b0b620b7c339429380420a1c00f825d170a10f405f80a1004e0a541478b7b16fa0a4c10c82bb20b6096a149c25d170a10f4051829516f616dc01482df2065097605180a107c6097416f829316fe0c143558b8d051e2df466485b88d5700a42c58e2508fe3ba4082429385be028c050802905360a4c5c68b7b0b16) (q (ReplayFast.packedGroup 6 0xbd4777805316e2065c03c809b01d2347c3508147208d028e1b48b7d06860aac1ad805316e2065c03c80a11706014404d8579171a028c219823b160e1be45bb867f02923f6a1b4c02706d208fc6a5436980f2014c5b8819701360d0c155835b00a202845c18369170e10940558cbf01d210d617a83cd9ac22e2a1b4c343055608fc6ac435b8ac202845c1805316e203a400f8021004e03040679049017e2e1c5be8437047e352c5c58b8505ea356a1a1c05302ba31b4013834320922df411f8d4b05be0c421a1cb7f0af22e34038833581422e0c219813781422e0c0298b7100f2065c074809b1d361d7a050c1370142415a128c439170d08f602982fb16e1077e15082a716fa2dec824822b1af502860298b7105f602820ccc22d16f1058e5bf8e3116f504de01483c701420bd40298b71004e02f410f80fd85f62de2050c0a11716014c5b88421033e10e45c380cf01d2026c21e8b8500fa347c059801900de40fa050c01901fa2e1c0508cab160d02860508b7d00520f1423f849b078e014c5b880e91716067c09b8cbf029241242b0805316e2026c7f48b790b1a162c0808b8d16e610d458540a181fa2e1c00f8021014203946a0901681fb2e2c0678029078e15841e2847f0936014c5b8809b01d2067c213875f00f210645b98b7902021632068c0d100c903ee11580c301a300140ff40a180a62dc4074802901420a7c150829d16f22dfc5bd83c5078e126c2b08879019b1a8c5c840a180a62dc404d80e90052007c01080bf203e03040708b0716ea05140c88d1f00f22dcc08081030eb101c602980d080db10f45c584f91709014e04d80e9005203ec07e80ff16e601e403880a100da2e3415182af05520ab45be8b7f16f62de4824833500a6058c0668b831716077c5c28e77085a344a066c07100da2e341518b7d055a2de411482af16fe0aa45bd8d9d00e201b45c682ad16f2014c07d8b73055e2dfc1548b7b066a071c1518b7d2092028405e8079013603a401486c30d8a348435486f104aa059421585a50199058e0368b8d01fe03f42b7406d80e201b45be82a1053a0a7c5bf8b7b16f2058c36181990ac20bdc5c8419982c61b0c038806d16fa0a7c5bc82a116fe0a745bd819917060bdc3a1419980e202f46c3416381f62dcc038806d16fa0a845bf829d16f60cd414f8b79038e028405e809b01d200a469086a904aa05942d285ad019b13dc2008b8480db01c40368b7905561d2a036c071016200640668221045601b2066d049171610d40664135a092159461a8d3316ed0336050805301f62dcc03c809b0de234dc34a8d05019a2e0c2b28e870eb6004c17a83bf09360502066c071017a03fc07e80290eb1032634686910ac200d422840a181f602763578b7280e303ec5b986af0042007c03880bf026a2dd471a80cd171a1a6c5be84290192030404e8b7f01422de407d8b7300f2058c3da4135819a2e3480980fb16e6063c0b18135170a03345c680c90042007c03880bf018202845bc805300f2026c0748029004e02ac34a86ad0e4a06646bd85e916f616946cc416382c62e0c03880291b29066607d8b73031e01c40b18b830052195c6ca80a116f2014c07d8b7300f2026c010801f00e202fc06080ab0d5a058c5c18135170a032404e8b7f01fe03f407480290eb635ec17a8b7b06d20cc40b284f7080216dc31984b30af60f320b1c135170a03345c680c90042007c03880bf018202745bf80a116f2014c07d8b7300f203fc04d80e900521594219823d16ea063c05586950eb6379465e86ad0e4a2e2c18582f5002616941df85e90a26195c76a8164826b03345c680c90042007c03880bf018202845bc805301f62dcc03c809b01d2009c21781630cae06645c18565047a2dd40c780ab0d2a35ec356872517162dec73b81350bd108f606080751c6a2f347688b06833301c401483c502c6195c0668b8d085e008400f8071017e03040508b7900a603ec5b980790136126c5c5819b09f202ac391851e82c703345c6842f0042007c03880bf018202745bf80a116f2014c07d8b7300f2026c074816302720da45c583310336344c73b416382c62e0c0668b8d085e0324010801f00e202fc060809d16fe02845bc80fb16e6026c0748029079a15841284163819a2e340508b790aca0d0a066c0c90042007c03880bf018202745bf80a116f2014c07d8b7300f203fc07e809b0052058c1ad85a50a0e2e1428d80cd047a18cc2d9836716f60bd409c81c719f61b0c3628d210df61bc412a81610331033604e80cd16fd146e07e80ff013a2dfc1ad8507170a058c2b0858706862e0a283c5b1019a18ca1adc16300e202745bf80ff01fa15bc7b943438192008400f8071017e030404e8b7f01422de407d8b73013603a421582519716014c03c819b0eb602ac17a86ad06d20cc473b41638192008400f8071017e030404e8b7f01422de402980fb16e601e407f80fd013603a401480270cae198c3198b8b0336058c5c2842d09f202ac34a86970d5a1c8c68287011cee147c198849b0332098c5bd8d5f19f506662d2854507da38941bd8b82819301c407f80fd005203243ac8b828193008403880a116f203245c68d6716fa407c19d40c981422de4038809d16fe03fc07e856f01922dec0cc860d0c322df41158b07037301d47118b74833303f407f802714ea) (ReplayFast.packedGroup 6 0x33c06d8b8d01562de42b28b830ac20ecc5c2842f00fa0a640dc8b0716f6071c2d681e317020df465783c91f062e2c13285bd1ef6145c3698b891cea414a0f1c5ad088610bc01a83dd080a0de41cc87050aa216720e1c227038600cc70a81e30d7e1a1a128c05d017e00941e340ab847e0a7c0558561047e39745bd8301171a0a7c7378251170606e458383438de62e2a180c23f053e354a128c29f03722c1c0c982508407080c0198d0884cf33ac10d422384ce0ada068c4ad027901d600f813c80ab2e0c5bc805516ee088c5c68c91060101561458055019e1084059801f195a2e3421f8b85171601f41bd860f00ea1a5437c86f11a0a19fc69b83b91f360bd40688cb5160d01d600f8195033e2dd45b8807502622c1c76086f50dee341434481df01a1088e14582b3087e2e145c5860f00fa033c21080bd04462c1c01988c90d220cce0ca8b74854b2e3421f8b851716183c1bd807d038201540678421003e07f40e481d116ee2dec144826704ba1a543788d4d0da634dc71383b9011616bc7cd849f093a128433b8b71066640ba12ecba9047b067c0d090308327064c220823f0a3241020c9c0dd047906361198b770af2396206ec0e116ea055406e823f0319037672c8b77006603845ba80e5170e013c06081930466018411f86831cba40b45bd901901ba40c2032c033018240e40328b75046203845be414b84560a2c824801f0d061b1403480fb0296077e17a813a835b0df482484530c2641520b4c3d907be41120b3c53f0abd04de15685791cdd014e0298443026e38d479a413796fa185c21d8167182206b405f808316f605a45bc8579026e18220d6cb8900ae016402e8b0702962e0c1ec877c82d308a45c48c112092185c21d81ad1a2a19fc1b88b7500ea05a20d6c6c119f6158417d860916e204dc6cd4169960e056c03483df07b22e045c1837d1d75059e30b843b08ce2df42968a5480e31d5c58340538c2e10ec07281670ac22a7c2bc8577160e2de45c1804f08ca119c1168053171214b45c58b75209a065406381551bb22e042078b85035a01f45b88d7700b22b52029c22d07b2056c0298b81081e2e14215837b01162e9437b86c10d122dec0338d572079014e01a837702b608b45d3806716e219fc02c86ed00e2014c045416788760394151823d16f2186c30b816908ce14b45c58b75032a077c58381ad16e201640b3423d847e39ba0efd01f049236920d6c0c71b022b541488e9f16f505a60b4805700b2016c5838b7102962de43c6876d05f609143bb8e031d9905a630b861b02cf01c409bd00d0b3104c600f80cd893604f2051c29f04320c145b8814901462e0c10d85610af22e3439f8dd9019e02ae6ac8b8681470a7c82040a18aea391204dc17316e501c60728d4080a7007c0118017004a02145c2842b170615dc740401f81422e0c777801f171501460a48068803f009c0668b7900e20aac05582f50432007c82486aa803f028c5b9807101560bd401380cd16f20aac10f81030202160c09b8b7b00f62e342b0821900a62dc40cf80a117061284028809b01d2007c0988697117a1bdc5c38741170a051c6938b74826f398c6f340ab819a2de403882ab00a62dc40cf80a1170612840518b730206040404d80e9004e358435386f701561d7c03d807d001a2dec5c283bf0682158476c821f0b6e0c1c31940ab804e4124055816716f901c60668b79004e2dfc038813720922df414f80ab02cf158412e413796fe02845c180e900a62dc40388d610d4e1bdc69280cd16f2067c25080a316e60404028809b004e1d7c80c800d16f60efc152856102d2087c5c683111c0e192c32c87f8819b08f409b8b7d01422e0c0b38b8d0aca03340298b71033e128404d80e9015610643af40cd81422e0c0298b7101d20a741508b7b16fe0bf40668d6082cf04dc5be805316e2067c0508b830942028c5b9809b01d20a8c0d681690ebe077c17a82fd16ea2dfc070836102ce06da0b4c0a316e600a4013807b00fa2dec0b48b8483bf04dc5be82a3035a014c5b8819f01422e0c250809b01d20d6a09bc05316e2067c0508b830942026c0749049026e2c1c03a8b7506862e340ef835b828e04c20efc02700f601f45bd8b8503be16d47f74343a092014c5b8819f01422e0c250809b066b15946b380ee83bf028c5b9834106dd04de824813682d310fc2da826302d2100209bc05316e2026c09ac19f1b0103be6f2890f077d028e09a80ef171a028c5bc805316e2065c04d8021054606b409b901f1b022c1a09bc0ef171a014c5b8819700f202845c180510136108421f843b0d2e2e145c58b870dee0dec250860f077104d60298b7101462de417d80a117063bbc5be9049026d03be0518b7900a62dc40cb807901422e0c04d856508660d0c0778b7d209204d419a8b0705fa077c5bf40ef868602845c180a316f2014c5b8829d05422dec5bf81c705fa03bc5c5434381422e0c0518b790aca014c5b8834305f602aa1a1c05316e2028c5bc82fb066902ae0508b8300a62dc4074801f0042030406780bf170e10dc5c58d5b1709028e01380a3015641245be829f04b902ae1a1805316e202ac1558b7f05f204da055c07900a62dc40cb809b00a2028c1a180ab197e02845c180e9004e10d410f434381423a4a051c0a11706009c1a182ab06b60da45be80a30432))) (q (ReplayFast.packedGroup 6 0x6445b98b7501020cf405f40db80b62de40e3807b084a06e458383d700ce0a2c1159049009e007c37c86f11aca19fc362849b00d207fc09680d0819f016c5bc81c700f610940dc8b0707ae019c145822b2092013c00f80cf0de23594362849b03fe0bf4068c13d16e1033e21281b9160e0f5c033805b16f20a2c115801f033a2dc406781ff0d96345433f80c3000e04f424d8dbe819f016c17b8b7880b7016c1558b7f01570dac033408b818e3dfc549405b80b6019c0dc8b0701162e1c6948b85019e2e0c11a80aa819f022c5c3805b087202fc012857f1b6d02ae5c5808b170e019c0dc8b07003e033c1ec805317122e34055828f06f610ac03e904903722c1c027801f0de234dc0688741077e2dc42868f9a81a30a3c82481b9160e013c6f1867f0ac239545bb8fdb1a7640ea067c42b00fa022c5c38067209206e45838053171a0a3c12e86750d22158414940ab847a067c813408b80ce0acc0dc8b0701162e0c05585610af22e345f6828f0c26033c11a904903722c1c09a802f000e00d4019873717022ddc37a855d03921b5c0fd8265056d033e309842503722c1c1eb90490cfe1a2437687090a2102ae0458b8300ce0acc0dc8b071caa2ddc0198231026a1a1c36b90150156086c1528e6e8157022c5c18067056639545bb81b9160e08c401981350d0e1b5c80a8b8d20920f9c30880cf01562dea067c289044502ae02d8067056606e45838fc316d623245ba408b80ce41240dc8b07003e15fc73f8b77171600cc118842701162e3428c828f0c26087c18082f5047a2e241d98b8500fa1a84068408b8afe1104128406783722c1c5be808b00ce2e1c0558b79053e15fc0c940ab83722c1c1168067170e2df4045805d015606e458380cf16ee04c45bd86c10d86348409b80db170a021405f82a305422e345bf84291b1d036e0678b7702622dec5be80ab0d821b0c690813701b6019c5c3808b00ba06e458383e30846363c5bf82a1017e1ea42b885770b822e342d687aa826f071c06d8b7d011602f421e8441170a2e346aa8f7a8263036c0338b8716fa022c02e81b9160e35cc0e18eb1087a18445c08b85006a0f7447f40cf80ce2e1c5be808b00ba02ac0dc80cf160d036e0338b8716fa022c02e80ab03722c1c1108245047e2ddc5bc80cf819e19fc68a81c51d122dec5c684411ae5033e0dc8b070066033c00f8e151a560f840a480d11711019e5be808b00ba02ac0dc8b0700a6187421c8e3d171a35cc2338b7b052a036c5bc81c702620884122820116ee1b0c68a80331a4219fc75b8b750a5a2e240ad806707be2e042078b8504da3dea098c08b0872036c5bc805d1ae62dec0e3861d00a62e3405582c905860a841328b7f02621b0c3638d210e463dec5c28cbb09360ecc5c685711c5e13dc3a28b8a826306e40f08b0681b708fc14f857f1cdd022e098861d01162de411f8fd4811704c430e80db170606e4583808b170a031c5c083d31706036c098861d01162e140638b8106ee014c5c680f103c5031e207846481172e0c0988053171a10cc30e80db015606e4583837b026e031c5ba817301161bbc0f18d2104420b24161829d04ca2dec0e38f7a83c710cc6808fb7038e2ddc6ab8b7a82e706e458383d908ce14b45c4413780fa04c40298b8d05322e0c219861d01b602ac0dc8b07003e03c433883d908ce2e242968b8b16ea06543ad80ef05ea3e6a098c0db170602ac0dc8b07170e033c1eb842502e62e146b18d370e0e04dc5bd80831ada2de40f186110c32113c5c68407053204c4758822716ed04de1268173170a2e0c0dc8b07170e0f5c06d820316f208fc66481371ada17047f58b8c840702ac0dc8b071ac61bd468281e1845a1b020b9cb83170e10940dc8b0707ae033c06d80ab010a35b45bc817303c607845bd41e3815606e4583829d1ae60b1c164805904ee08845b88b7705f6080a0f0c291209d070e14e82c482e7036c0428d6d16f22e1c5c181b9160e18645c68299045a04c60dc8b07019e31ca078c1b90675036e0558b8301e23e0c05580f1017a06e458380db1ab22e345c3827906862dea078c1b9160e0884122823f16ee2de401980f1171a3a243658d150dee19fc09a8b87086e2e2c5c287411ca604c45b8413587ae3852078c1b9160e00cc00f8053170e2e2c0678d7907ae3e6c17a8202815706e458380ab16f2078c110824516ee00cc09a8b830aca159c2b18b8d00a618646e68b8704ca033c1eb8425038638545c5867f0d021bb468a86e90d7a3e9c0f08b7f05ce05cc21f8b8500fa0dec760866f093a128431282c101e105ce2b28b8d0546158430485a51a7a09e45bd41358ac204d45c38e3d19620ecc20e413583722c1c0f1824516ee00cc11080ab16f215840678369084210f42208b8b170a2e3414c836f17020df41e48dc902e60f845c484ad026a2dc20b9c07d019e06e4583801f1c2a1a4433f819f033606843768b7116e62dfc25984b114ce12b40b9833f092a3a1431984030aae0ea21b7c44307ba101447f83791c2a176433f86e907d10da60dc8b0703c609145bb803301562de41108561195e2e041ee8e150cfe34547d38b7f05420942160c5c509f20fb2068c0d116e1078e0558b790ac2036c5c6856517060ecc0f18b871c7a32c420e41e383c60a7413c82c086b740a45ba430187c2148c6d58e1483c7) (q (ReplayFast.packedGroup 6 0x12a45c18ceb07ae01746a59029044201a202ec053000e03845ba800d0e062de2009c07500a606e45838007001a2de406e864d0cfe03845ba80e5170e030405780ad003e0f840ab80651c962ddc5c08cf303920c0c716400d8cfe06e4583822d00a6001c0708b7501ca2e1c03a80c103722c1c0068b89095a2e0c1eb815500d100361f0815700d1001e03a8007170612b45c481b9160e004c1f0800d170d004e03a800717062e2c2568b8903722c1c5be805d16f2014c060814b0e0e00345c384270a46113422981ad080e184c825400d96fa014c0718a54800f0034003867f1a2a1bb45be805d16f20a2c0dc8b07045601d424d801f171610c41dc801303be07fa006c0070cfe2df402e8b79051601d424d81b9160e0f5c5c380cf001a2e2a003c01f02762df402e8b7900ea126c17a8b8b051606e4583822b00a610c4033819516ea38d45e6813501f6001c6df86ca80cf014c06081b9160e013c07780cf170e0f5c6b28001026901765be801f0a1a04ea02dc23b0431003621886ed00a603040dc8b07009e0ef41df83d7001a38d419986f880ab417c029c01f00da2e2c0cf8b71027a01b402a8b8300a62e2c0cf8b710786026a029c055170606e4583805b16f201b40298b71033a2dfc02e8e3116f6029c33f8d151b71014e04e8053170e016402a8b8300ba019c02d8b79051606e4583822b003e04fc17a80a70cfe345467d81ff040a2dec002856101063f446ae80bf170a2e04154836f1719029e04e8053170e01545c181b9160e019c02d8b790456022c80e409d80a62e1c02a8b8300ba06e4583806700b62de4115904901562dfc7188b7b013a15843608d150cfe029c2568b8902b635f2053c0cd00d9027603680cd0137014c5c3805900aa2e0c02d8b7900ce41240dc8b07095a2e245c583e10a460ecc0a58b850e0e11340d6840680db014c5c3805900aa2e0c02e806700b62de414581b9160e08ac824809b16f601b45c0803507ba022c348867f00fa002c68a8b8503fe10f471882f716fd01b604d8b7b0106014c5c3805900aa2e0c02e806700b62de414581b9160e4124027837d00da1bc403e8b85087a38c405f8b7f055202741e08cba813b01545c1807d170a10f4657406d81362dec0418053170e01545c1805d00ce01b41e38e31017e0f145bf82a9078101b6362805900aa2e0c0dc8b0700ce016c5bc822b209210f45c2807d00da0f242b080c30f6a2dfa036c1b9160e013c033904900b2016c5bc828b00aa2e0c21e8b8500fa1a3c354822b017a026c5bd80ab16fe027432b83671bea0bd4198834103fe2dcc007806d02c9027624d806700b62de4145904903722c1c027805900aa2e0c21e8b8500fa1a5c37187270456014c5c38441171a184c36a8265171602f404d8b7b1bba17945c485a5094e12ac7fc409b80a62e1c02c80551706019c02d8b79051606e4583822b2092013c03d81c71af6395c37885610da61c94341808b17020df41d98daf078e2e145c680bd0b5a184c12a85e506aa34745bf408b806a0f7470a405380a601545c1843900ba06e4583806700b62de41159049018e029c7188b7b013615846588b81006a022c37e86830d8a018404e8cfa811701545c18439013615841e3837501162e145c6805d018e029c7188b7b003e1d2427b8b8b032a066c5ba8b73030e05b204dc08b170a2e3402a8b830872017406380a71c622dec2d6805b16f2071c02c8067051606e4583822b003e1b0436186cb1a421bec37182550bc60cc4308846508060fac27b81610135031e0458b8500fa01545c1843900b20174033805b16f20a2c0dc8b07045641240638d7b0186058a063c06700b62de4145904901162e1403e81b9160e013c02c8055170610e411580c90ac232c47f6816917022e2401a84ad19f22dc40a28d3b16e9030e02c806700b62de414581b9160e08ac824801f0eb60bd417e9026814f2dfc0d08b8a811701545c183b30ac2016c02a8b8300ba34a403382b3171a022c1588b7f070a021421c805916f20a2c824801f1976330c24d879716e212c40eb866d005a00bc0458b7f00aa2e0c65d805900ce412402d8b790516126c3cb8b71171619640d084ad17120e1421c81b9160e08ac02780a719f2375c3d687231541029e0dc815b160d022e02a8b83070a10e402c805d03722c1c033805b16f208ac8248e3116f6329c1d9856101161b046c98b811a2a00d433f80c307be2e2425680cc80b341345c54055803e0154053805880ab007c02a82f5204e015402d80fc813b0bd400f8129204d015604e8055170e06e458380672092016c5bc828b0456033c0298b8d0ce20f4c5c082050d961b8c06d80d11a6a2e1421b8a93018e16946d340d1803e126c09580d081b7016c5bc8055170e033c0dc8b0700ce08ac14582051a2a19fc36586f7013a412400f8061000e0efc24d813d019b2d945b8409d803e016602c80cd0139033e2b28070813b3bbc02a8b8700ce016c5bc828b20920cd4038c05317190166033805b16f206e40384055876a019c02d8b79051606e4583822b2092324402a83d7084a2e3404e8b7b01060aa405f805916e2033c3b3804f0df21bc43488d650cfe1b140028069025a07fa067c19d02622dfa04ec05b16f206e45838067045632445c683b500aa033c5bf82af01b604c45b88d9b01020272098c2af032e) (ReplayFast.packedGroup 6 0x54a002c86f06ae21f2001c6050c1a10fc2df4001800e2dc4005903500160bd40048b790006001c5b881b9160e00145ba81450002014c06080b1003e00346798b770066367c0308b7b0cfe074434e80a101d64172006c1b9000a00040068052801706e4002800100a6002c006cb7d01ce0a3c038400b80122de4000800716e2014c05780ad03722c1c00f80dd001a2dfc0078b7b1b3e0a545bb8b8d19e6072411b858905fe002a007c00d16fe00245bc8003000e2dc40dc8b07000a2dd40a280530182007c0e880a116e6345c017803316ee08dc13b81f8801b014c0728b8700122de4001800716e206e4583800516ea051400080a9014a030414d8e47171a018433f80111ca100260038b7103722c1c0028b75028a00040528053015e007c1458a79052e0a445be8b8716fe2dec0048b730682391471d817516ee406c0d94009800e2dc417d800105222dec029828b16fa000c0dc8b07000a2dd40a280c11a2e00d40198b811d622dda001c1b9160e066400081b9160e000c5bf828d05362df40c68b8c8007000405481b9160e002400186cc800b0004054805303722c1c0708b7d05160a345bc8b7f000a0024118800316ed0016000805301c22df41468b7f05122dec1478b8d05162de4052800716e206e458380051706003433f8e9b204900360298e3503722c1c0708b7d000a2e0c1eb800716e20304028400580020a345bf828916f60a3c5c6828b16f202940038b7100a6030405980ad03722c1c00f858b193e0bfc1838f5f0292126c72690250cfd000602c80008007014c05881c90442086c32780af015a06e4583801f05fe38b411a8b8101462df2000c053015e02b40dc8b07003e00040028b790006088400482ff060e08d41198b7d16ee0724005c01301462e02004c221000e2dc402980c1016206e4583821d19ea2ddc1188b7d01ca03842bf8b8716ea2e0c75c873c8007001c5b881b9160e05240048001000a2de4005800716e2014c06081b9160e013c67c80030066347c5bb82f500b5002e00f807b00f22dec5b981d1014100160dc8b07000e2dc40a480f10002001c5b8800b16ca0012004c007019900160048b7d01e2001c5b88053018202cc0dc8b07009e1be43788cf917f219fc3628005093601a410083b70ac2410a005c00716e2014c06081b9160e01ec03c809f16f62dcc75386a48013001c5b88053018206e458380e116ea06446c04001800e2dc402980c1016606e4583804f16fe06740008b7d01ca03845c38b75028a00245bc82fd1b6200345bb4009800e2dc40dc8b0700a600045be80e116ea05140058b7f018233cc5bb8033001e1d440308009206d003e0dc8b0719e62ddc019805301ba001c5b880e116ea05140728b87033a030402782211a963f5c0e98b7b0afa406434190588003002c0dc8b07000208c4115806316ee07245bc400180a603040dc8b07009e001c5b88b7f033a000437886c51a4a1be433f800b016601545c0805d16f20bf45d1875b01f6019c032856100be003c09a88791706126c6ae405d801606e4583805d00662ddc02dc1c900a602c402d405d800e2dc45bf819d03722c1c027805301820004697405583722c1c01a805c8003002c5bf800716e2014c05781b9160e007c03d807d000200245bd8b8500aa2ddc0e5804b1702018c02e867f0d3a05246e7406785fa07fa031c053016206e45838221045608645bc405d80a603040dc8b07003e022c0308e3506b501565bf81b9160e001c5b8814903722c1c004800716e2067402980c105f201b2005c00716e22dfc0ce8053018202bc0dc8b07003e0bd40058b7900aa01ec03e800916f62e140e880631702012c5bb805d170e38d40728b7516fa0514036405d803e01ec5bd81d100fa2e1402980af00962ddc00482f5000e2dc405981b90886019c5be80e700ba19fc34e887909361a2c1e68b8280bb014c0598fcb00b901b60978d0b1fb5019e0038b7100a606e458380e101ba2dd4109814504661dba031c0550012000417a800716e2067402980c103722c1c0338b7d01ca03845c38b7507ba051472d806280cf0154004800716e2067402980671c6a179a033c2f5000e2dc40dc8b0700ce1a740a4812e80cf06e4583867f046a022a032c053170e38d4072902080ab001c5b8819d03722c1c17a80550d422df202ecfc51705004e0e48e2c801b003437c86f11a3e19fc3628003001e392c031820717020f5c2b08caf1705003602980e5170e001c5b880c103722c1c03d800916f604bc7588cbf17021a14725400b800e07f4186400780a606e4583800701c22dd40aa806d001a3454029800701ca2e1c03a80c1016602c40dc8b0700260bd4328805d16f2019c11082bb19f601945bd82db00160a6414b8b8d16fe33541ae86331bbe12c45c1400b80ba2de40068d1500260bd4033822119f62dec029800700ca01d4328806d01c22dd406081b9160e013c0ff800b0df23b3c0c782e080cf01745bc81b9160e08b4033406d80a640ac003406780ca0d143e1406580ba2de40068d1500260bd467d8b7b0486014c00380e116ea03945c38075093603040dc8b071c762ddc6d88ec5205602945bf8f190cae2e2c292851c80bb004c029800701c235a2009c01f02750036029800701c22dd40728b8700ea03040dc8b07003e19fc0068b7901ba19340098b89095a))))) (q (q (q (ReplayFast.packedGroup 6 0xbd4032811f17f603a407980f506222fa41a8813306e60cdc19c869f0512188c1688d2109fa16ac129407b89b21eba031c80d11c90056030834d06920c9c14589d9043a0a2c030821906920d34193829b093609940318177035e06ac0d2836d13ce24bc3e589f70f92044408489db00f600543a78ce90caa27fc3108593066e088c36f83971ea9005623786dd0e1a1c7419b8ea91bd213ec1688391085a36ec00a407b81e214546fb8cef0e9e1b7438e8f8f1c2237a416885ab00f5018e145821906920d3414d80630516018410c834d068e06ec0b784f518250a2e1a48853068e0d241a6821900c2041c193829f055605bc74a828b02ca171477c428b88e601c424b839b0eea2fec157828b1cbd0abe5fd802d0a9a397a155c107068e08641a6834900c20c9c14f8ef9054b174420442a1802e3f9a14fc1bb1d2a11cc24b8f911c160e9c429829f201a1e6214fcbfb1cbe37cc14ec16f05150a6e1a3834917310a5e1b282a11e2d0a561578364852710e429742918fae1e8a147c9f919ce23aa146c5c302c9018e0af806280c30d3403084c104a10a2e317862d0272041211ecb9904790a162fe8dda81e3057c078427980aa0aac0c34255816a2fec12a4267845623ba12ac6511a06102a031c063113e044c42f406180c20952071c52f01c614c2030c34d06920874030834909d608641a6834704ce09e442f885b10aa21ac42b83550f860a2c754839710c6164c2cb88651de621a213cc279050a069c66f832f13f109e619789ea84cf0c9413383270485099e76d8327117622143d782cd02be1c2c36d8f8e80c313ac10c834d06920d1c132827700c209e40898327051a19243348351064a22ec1338884851b235c5288fa315b909e61928eda80c301844f580d1865e216a030c12304f21da412188ed021a1e0c32486650cd2217c42a8857055e0d440af828d08de121c66e870b0e261b6c3aa833919d216ac06885f900c10a361c7839310b211542998bd7083d0a2e0af870b0e261b6c3aa8ef7066d09e643688530f861924334835f02de0a1413c835104420cbc42f846f0f5e057c38587130e361b6c3aa84fd067233a42d5824d077621940b28ff717850a165cc89d484f327e47d1886a84ef0d34136c3490439099e3d782cd02be3f1c385425d859a057c19b886d04af0d446d64255869a09465d081b70a61090e1218903021a042c4f542439152206c089886a839713ac0e587f4847b2754192888484633dc4500422b86aa0d4c47a40cd8c9207fc0664227947a33640b5421d9cfa087419788ea843b0c9473e4219843a19441a683471c3a374c10c8a3d0621088e4fe81af11cd086610e834d068e38746e981ff0ca20d941558a3d062507fe23d8d0d1c3a07fc10c84ff087e374c1c48e08843b0d24429420388f6080c27f421988f638743248dd30971081e2b98312840b08fc76c828482ff05fc48581a7118505660ac85971255080e23d8e1d1ba612da100cc99043e0ab47e0413189161b6409841ff88f6387451e8f1283c3078470241f9865e21a20f1c393088a14ac6708fb083c3374c70e41df92fe28420e9c9dd064e29ca0e1cedd1bda070a0e5cf051c39071e2f68d0c837306e40e2c3271df1070e1aa8fb4837323341928a04820304040b841b3955e2b72071c0e31b1506b61f9901081930c1406441a18a923f920cfc43f0821067632b8ac0833719246d9419981b210520cbc0251c6d06561698f5a83270b7c7ae41918c6e208209ac1350989063e411831a831b15044ca4189808a0dfc20983ac830f18a4765405180a228e41ec83d507a22d8a028c051030e0f7c1ed8b66830f32341f08b6080a30144647417f83623c2203dc29500f505d62828189083504b60968bfe82e70e5c66d416d842a076a0b4c20f042618220b2c867065e282206ac04501a9058e29c856880a301446494161822605fa0acc9d106320c9c517415782ae2bf42ef8b0082af176c2ee8afa82a72bfc58285d91605052e3258f74828b0fdc7ff8483024201240208d7e826f16fc2dc82a90c1904d609a84d1113904d609a84d509c2296a09ac889098e222a03dc07b1a2104c616682ea825f0c4418982ab04cd04ae0af81a706a6339c6f682ce82530b4c7bc410f8986388207ec3551a8903ee32386030cc903c667280ef8ec203ae36e871d1ece0cda070c3870789037600d80270241036e05881b681a32054068810d02262192068c8a5021627a2067c0450d750336691866881930aac1b040c798422e6c1358c24818710dc1fd40c181f23bfa057c4d1076e3cc467440ab824a3612054c0f502d9029e1c383c8814b120c2408ca4814717b46e840a194be28ca04fc5d50ba226b204ecaaf15d9026e50d831913c1022e015825b04c20aa4759407d87ee368203cc027003207ea01ec03d00e501d62f6866680e30e8c24b406d868a0d92034c3451e31019e14283471dea106a032c029003a047a031c06311fa042c4f24063821a043c47140619202219a02ec5091589016e5658aad15b5016602c8bef02922ce202cc155028e2caa02ac6290c620c42029cb6d16de19645ae405194720f745b4404f8a8a14fc2cc40359bf63f7c2dc403382b22c7a017c4731ff5007e27984948027095c2df401187ee16fa007c417001b1074005c0d9012500263178627061d001e5df814d02b6) (q (ReplayFast.packedGroup 6 0xce605c8ebc866f02e47b7433581723c0a199c0b91c59012e05c804a866302e420543238172293218cc0b91be50c1605c85f4860702e47be419581720652094c0b90251045e05c8116836b02e40da430181723a7217fc0b908a90bf605c8bfa85f702e47b141978172065a17cc0b9194902fe05c80be805b02e401642f78172326a175c5d313150ba6122861e85c3152c7ac42df9fa60c42168ca1914e50b0628088b10a050a9e160898480fb17b41fb807d1632076431382a700e90b3e325828c859b174c5ce41e18c920782165c5ed0cca0a7c6c186290c963ef416585008593371c28142c58c5618bc16b807519a63ef2160c5c914dd0aee2e985c5130d0ade2a28f9e85630ac42e58a7b0b96174c4c483270692277a158ca7114e63f6419382b08567192c7df42b186922772155c3f700223f84281429f8c5a189c27f85b10cc90a6e1938164851f02e46c4428d81721f54071866481d702e40f38f630a960312043c0eb010d0a2e1cd849285130a24448831d14350a2618f832f10e109f678d813c84f70f4c62e42778a76196a136c3d31871099e318849681733eec05c8267063e0cbc3bb42678fb60c743c6426598ae2fca12ec229167d095e0a38b3084a716e42df82a91fc504264f6810913ed08e6196892c845708e401e42239936125a10cc9631ead04160b78104818b18cc03bc483090200b201bc0c5006e01da109c38b1c5507e62478cb681c7038c33441e38b2614fc77e41c382c206ae19381f8834b117c30f41839d6a19aa0b0c8d5064a282a0aec3b71619055e105824a82a705240a18b1a82672ef40a88b2082630db41a8836b161e2f3a089cca119fe0c3a088c33f1479042e133822b11ed0426501851313dd03c65598ae480af015c01d900481db26f42e589c680ef03b40bd807681d7126c1718a6d099e2242074c15702a5021e17188b314c6139455b407b88363abc20b406780ce2a342ea89bc80cf174c2e8899880cb2714030c9bd0b922bca017cffb0c5a37fa00ac34d04da018400a802f1ee2005410c802f00ca3cdc10c801500ca29a410c8347002a0194520802f00f6044c0d784d7010e03a403381e3150903a603280e8810f07740f78131072e2b42033c07b09ae086400a8065035e00bc0338ad90896172c2958ad10e52059c386838f1f61019e03d84d700ca00bc08981af002a086415e859715a20e5c7d887150e1a1ae439481830a56021c221806681d3005410c8ad70b8a170c568859715b10196078815d005e01ec08981af002a0d1c132815f01d21c5438686b90e52060c18c8087142e194451b84d715ce14ac70b80eb1476110c2258ee106be3ad420d841f149e17b40cd806481d300541a380f102be01ec017811301d103c60178325068e086400a802f035e01ec08981610d621c6c07881091cd2235a084ca4103862b72078c3470432005401781af00f6044c0b086b50e1e1ac436d82571f6a2904074cac30f5d01ee00a802f00f60c94454407b81d20d2442980f1035e018400a834d043200bc03d83470ca206ec0b78325117623440af810908e6041c24b838f005e00541748c0304fa07bc60488cd06d614e42aa872f1f6904260af8b8f03861ac446b86db1f723ed2078c349068e08f2075c1af1c2e19a452840e986921f0a051c1a909b6337a017c06104320d241a6807b002a0d1c4758a0113f227540d7815f005e03a450580a302ca03ac359871d051e3d4c08389eb053e3cf2075c07b002a0d24503821900c20d341a389d511d628040d789f902be00bc0748a0b014605943e987d10e521d842948f3908862834324819b01d60d4433385f50b8e1e044f140eb802a0d241a3834d0432018401780e9141601ec50389d511d628040d789f902be028c0b287611e7228340cd86490e5214a422186e50fa61f441b982b30c3e17dc2e389e307fe024452640a393f2280405180eb0dca1ca43b083730a520acc221861f0bae17b432e8a0c81470d441aa80a3141903a64758a01035e03a439480f10a5103a64ea88eb13f2057c50081af0d661c741478f53020e27ac14f80e881e3112c4f0402f8692018400a821913f228042858a0d0c92199401785ed02ca171450285970f8500be1a48061002a08644fc8a010a162834324866906a20d3447581af01e21b941b98729141618542e585cd0a5628144f184c1005e2762078c349068e27541a688eb02be1b7438e83370672188c12684fd07c616ac0b28da1022a282c074c5cb140901ee00a806104320d2432680e9140227e403d850b141a39b4078866480f70d2400a834701d2275403d821913f2057c0308a01021221ac07587291e9e149a084c9d50c9a0d441aa8a0d173e199c078ca0b0bf20a32074c0e900c2005410c807b06920d1c11e83251176231c0af8b8f03861ac436d825c81d301ec03080150216231c0d7834d043215841a4834704ca06ec45d888502be214c19182e90f8605bc6018593042609ec4668c05180e17141dd407b86920d3400a88eb0646236c2c989130b96165448a4015864e0052033c0670c3d01961bf8e4e802b0cbc13b806104320d241a6801509360d1c13281bb10aa214c4e9885f10c21dcc328815f035e3b7435a86b10d6e1c3c38d86db0dce01ec42d847301d2019400c8049007605c42498c0d165a3b1c26083dd1c3503a60b78bc080cb) (ReplayFast.packedGroup 6 0x1456650824a8a23234c2e3889a87f30fe4194450d8c9236a2051c5cf0b9621244bc899d135a26cc05188dc897712ec273450b909a237c4bd89a1136a028c4d745098c5e0fd4180450784b612c2282c3f9201d140e5a6821887eb0fd42df44ff81e21d9227ec4fd0b9e17342e5899289fb13f44dd85d5151513f62e885d3132d13e6273884c8367173c2e98af6813b2abc04e81b30a122b1a27bc9c90b9626fa275c839101620ec423884501de2142273c5cf0ba6232a25dc5cf0ba624445708a47154a028c56744a989520c4a234c24f023212ec68c8e8084af11a412b44e1978a0b4226fc57f049512fe68784be87c30f845db44db89223e921f2c3e512b5136664283dd18f90f3e26c83cf07a60f7463f44d998f62d5c1eb8c7885a3151416844cb83da14f41684001961a2c241e98b930002132c0bc8bc685a33bac168802c89ab0ecc6d78dfa89a739ec09b44cf87ba0f5c63744cb97a60f4c5ea44c78a8a1f9a262c9831346137c427412d88c204b2261cb5518ee0f5c63a44b98a7a0ef2096c89114c6286c224812c84bf097c0ed444994f629642248a6c889f07b42ae844e80f702cc03d43cf96b20f3c5ad44478af2092a1f0c3e107ae2ed2222c445118a111c44a44b7997638fc6fd448195a2144c55e44679a86272a22ec8b31176144c46b42579666095c0a38b27164909ee05a83c4810f1174043422984f608a42408b51099a0f3c5a742df85be119a222c4450896226222ec2e308b912ce7bf8fc10b3d12c600185ba882b105450f42a98552096a255c5bb0b7a021414744a780920f0a250cb41189e0f5c626448380920eba11ac7f10fda1f843d8879b0f821fba116c235045208b45aa4235969608d4629427b84f6120a24fc029003a048224ec48b15510e1e1c380bb01c1126e11a8233045a3112241cb49168a0f3c5a34481845a09ee13d83dd07ae316a13dc27b18bd11fe1e5805088df2d3c1e78b5088d305242348b2284af095c591446987ba0f4c5fe44679066134c4a3445d88ba139426588b288bb231c2698ab680bb2ba427288d480b7017402d43e5927a0f944a641a991ae2bb40d48916887f22cc55b81a91209016e55a8aeb0a26016a02ecaad00ba016a0f5c3490f3903667f9840104463caa021cea1172a0e847c88af1008602e40f580930166036420084688583192c7908665059210fc1fe82c1005205aa22bca4b146a28fc7978a42815f18ec0574159863e056443b43eb83ba15520acc15907d60d2418f832d0b9225cc2cb891887d7056418f834907d5056622b85c302b1115e2e289ce84cf099c179445588f61f12229c4d90a5511466fe8cf70701113e0fb80b8889b0cec30f40af8a7602ba220c5c90b8e20fa21ec53d0fcd10e61cf8300886f25ac3d7896c86ef0ddc09043f39a1a0fcc21d83b8886b2bbc1db8a6e80c73c9403143bf9bfe2e541df8ea0885f13a421741118c5604421c0c459083d07e61c081f8886711dc7b5442f89821baa0cac62d03290a6614c8ed084ef191413b417f82fe1714216cf11102606c4483442b80822bc2214c6370c7a28c42e58a2a840b010401d82050495044631881110a01109e02483b0884b0e5c1ca8892884718cc68c848f1f411086318847908ee0bec179441983be174c4434415872e2872036c0b500d90a5614a858e8823130424a813488170c7c54d44078c623dac16b82db00e20c02202c47705b5100e3d78aaa86430c8444b43fb88ee0be21f9cdad1bde3432078cf0701e10fb64bb8a1287cf18e41f3436f89ce0dba1f5c3eb12de17144b843eb8b92174c51343e9933e26742e48aa287cf18ec31e8a2485770aec4c085c7130d0aee2e485d514ad0a9e15d82a687c70c7c2c04111822219a200fc2f7003d0f364ae8928878b072410d43c381ee04821e0c0ff062107d61af85f71cf107a623c81f503d200b21dfc5410a860b6a1dec6270c5e18b47d4812e8773088c29940d1864e03421dac32f105100c601988ab00610e66086885c80632ee45b68c010062307a191cfd306450e4609c812e87170cb440443898ca23e5a1bec909034e06bc460437b85f21504094437988ba115c05f437799ae03da1a1c343116a2a621bac9850baa294a1b9ccd715a50dbe45f84d911450dae1938f4286d30c9c4f843679d7e3fd40b54361805600740fd435d88e612fa078c0f1159107660ec85bc865311d47ff410991560ca4084435988ea18ca0cbc01d032d0b7e26884e910550b6e08e835882e30b6c76782df0bfd033e20b80cf083503d607a817086b7144c58b4359823200b21a1c4d5098e228a19bc32f117d0c8e0798b1c85d7064c7ba42d188fa0cda158c2f7051503be1ac86430a16057c077409b81360bac18f82d101360d242e98968849f13ac6da42398bf617f405f41d783ae09820e9c24f182d01d603a8343112101d61ad82b103a6174c45385d10b8a026c19382390c961efc0b289d7057a01d42f6835f0c3e117419141d383a60d6e1a1888f0692174c41e435386660bca1a1cec7065e0bae539834905d50d0670181f103ce0cfe17b849481c7038c33241bd816206f219ec891065a209204dc9cd0135088e05981b681af035c04b40b98172088a062c0b9018901de05c807681c702e4071421981720862157c0b9055d095605c8254867702e479340a581720292060c0b90181))) (q (ReplayFast.packedGroup 6 0xd2c20c854505e213f404583af0b1a002c080806b841a0fdc20c816f00d504061ef83d116b101ae1b183f1000214b43ec404d8b26016c1a28545178a0d241a5821105e618c431582d705b2094c2f182d507ee04042a2806b009a042e6508516809b026c085854506c601340c4803f04963e24659813b03460532026c09b021615145e285a50ac20d8c110804d18aa19ec086828480d7026c0858545178a0d8c1c7804d0cf601ac04d810b06c615145e2810d047216ea086c25b01b611f2085c10b06ae043421442118b26016c1a2854506920d2c2f1808b0906151422483bb0422328416384c68777112419c84e0850b171c1dd8c6483430cbc212405b80ae2f141a283490696016c21084970342079c176820d00963a5c20782b71c720a1215bc0db0a650a162a2856f0b7508362a282851c7216fa0d0c05b178a108424b80570fea0d142a2836306920d2c179862b05ae0b642038253027e302c1818cbb007e0adc22385fd1966372c0d180050299016e1a2805706920d2c17782f1023a016c0d0820d09fa1384248848f0ade376c207852e89c728a418e88cc89c30b1c224824a80b715145e282f70ade16ec650825b1f0e02c445b40578692015c0f9805b1371137e6e98500837b0ebc313808a80b7015c0de805b09ab07cc2cc405b85da07c40f981e7068a0d8c1a484e10a8a0aa41fb84d513f613b420c805b1915135665d834503e6026c53081f103ce0bc41b183490172103c20c805b048e161202dc05b0b96173c07884f6837b06f402b41eb8ae2125a0dec34903e613f202bc05700bb05640f5405780ae0bcc16b862f00ba29841a4834b068a0b5426a81bd0a32141c2dd8f890a2906f61a5834900ba298402b82f305aa13541a2862b0c6218bc12983f702020b5c16c84450379135633d803f00d63f220dec09b083229841b1804d008a11f40de825b1966131e22385ba88fb1ef41f8c8f10b96174c46f409597ba2f7c1eb8b1a809b0fdc1f8804d011a02541e780bf1f12137a185c67b01be01bc224841b01660e6c24781250615112633d80df083d015e1a483db0892015c1a28349069611f429f8363037613d447d80dd0a0e3e24456447d80ae1662224c05700ba080e1df859880af01741a283490696164c02b820307b627ec27685930136041c214836303763f340a28c3117ee051c28d4203868a0d8c1a4834b037613cc0438fcd083230c45fb81470a360ca41fb89b880af0d142c9809b05de041c02e836306920d2c101842900ae0f6e0ac879c87ab3d1c12540578c9a29842a2863308fa11ec07a84f500ad0b1e7a382c701ca107a02bc1bb11f603741e180570082159c293420385de131c10142899e3a0a2463d83d518f10a261e883db18fd0436086800480bb0d24144805d05e60b6416b862f0c5618c41a2834909fa11162c9816704021604283803f06733e24125405d86920174144c1591385080e0ac82ef06920d143f3811d0232152419c8547017602d42d6405d85de01740ad85930a7e059c329842282b70d2427e405d868a0d242f1805d0b3214fc0b3804907563c341bf85a680bb178c2f08461068a0d8c1a4834b023a04640dd80990b32059c806839f09220b6c10182890492049468788ad00ba30bc5d88c1b0a52056a02ec449192e0172144c3630276052444d85d5109d080e2cc84d502ce14fc0dd846106c6080c03782490482167445685e5051211142718c7f18b232242b288c08bcb13a414442038962080c26944b1817a02cc25882c703a2092a2f1c3490b2613f22f0c3450bb72f2419780048bb3050c5f8415391361744466413382a604ca2e3cc65189209ac5d645c19f0e092a28cc59d05461464156824a8b6f037c29b45b391a6171446645ad8c1616b22d7c5d310a116b6041836310061eec3f48807100a2f2463343f583e6059a030c9c500c1022e04583f48b4f04dc05e85068b3b02c4059860c8b1f152c29142a385460b1a2c6c247079d162e12380508b131ebc244809f15010dd62c585d10ba62632166c2cd06e916165af8c8307ae321a214c1df17920d5c2c4839709161c4c3aa84290ca9154e2a98585154d1036033858b09ba10322c5c99d0baa29f2030c15900c116265e484dd06af288c1aa8357141d161e313852281a71edc06987b2855316fc15485b88b0b0e4c1cb8a8c8aa70e541cb8a7e881b312c5d98c7d04ea10342a989928b03059c181825285231f3c148457d8b9621222bdc5d3145913fe2e9842d117e13fc467457990a221044238e1f1085147e0d3851e8aef0c7451745758f7a147a2b8c62d169a0bda0bcc28f0bd624ca0adc179101d01661b1879f00b105363de880e829305345fb814916b905360a6815b164109be6428b5d07ae3202077c1590a21016613781bb01de142402c87df0fca1f8c3f540ef8ef21e1c3c8877b0ed603bc3c2456995220ca2050c363037602842b3cb5d02aa30c2050c31d0141158e0ac853b909e1724469452997ea051c61744d989b22d72284c50902aa051c590450997d6052459742d585aa0c04045850883b30f1c6d783b3017a0762293ce67101d139627484e515c617445434525919a0c7c43a45239d5a16e201ac3031d5a00d2282c0290a0914861b1808709e600cc002851a8a3f0cbc18e88f28a3b2d741e98c808a3722ac6454519858e402a28bc5790b75) (q (ReplayFast.packedGroup 6 0xd41d1843303960d141b18349013600dc3fa87f308b23524329814108420c04319849505e6073c2a784c105d2175c2f885b10c0e106c12382830832068c02c887b11a222cc1db826480b333bc02d4037803a001401a83a3086600dc7558247015a0c041794037868a0d2400180050b2e026c00e8419069606ec01a836300b2108424a84f300ba050c01b84ad033202540a8814f165d017629280971bf205644e24035803a00140e58003068a0d8c1a4834b0b2e0a846c88e970752106421080350fea194c1a9805d1ae23634299405d8fea04fc0998c0b0c5e0174111816b1d7e03bc73d825280bb04cc4078dcb0f7900d6002801d0006165c1a2834908320d2c6058363037600dc0018005003a165c1d482a10842125427983450692072c74b8d910ac6017417981f1051e00d202ec62b0c5e094c1d9813b06b900de0a68142803b000c2cb8061000a072c001834506c60d241a5809b0142106400e803708b23fcc1d98288806f106405080370cf6026c1b182470492017463e8bad189231ac13884c480bb0d8c04d85530342103201bc09b08320d8c02e83b305260f1c015858f02b2054a00ec3450692072c03084190696000c00280a106c60b9400e867b048e09241c082f3021a0b645ed8bad189231ac0b5813b04e230642ec8036803b026c20c8363003a11647f983b3079d007604d841906c604345ed8b57003a05440808bad101e14b40bd83cf18320ecc6e3401d81ae3b2404c861f079e00746d7410d8136154c0d0837507260c8420a4101975a2f6c616814f0229028604d8363037613d42ed88fb17c231f4618814f085a203c1cb817702fa2284440818110e50186002834506c60d2c09b806b02b2020403f80ad17921e8c0db87bc800b0d2c00280030b2e01ec030810d0006072c002859700c20bbc1a48345092202847948d908143124408c8049060602843298d19075a1fcc01640a188320d8c68784690292189c29180a080c300141a5806100f7127c2414061800a012417781cb00060464248848f00c235c403780ad01660afc6878caf0c3e390c25e817880c30014248834501360d2c0dd81cb06c60d2420c80611a923f34043852104de15a4207832880c30d2c1a283490396001404d82f1000601846c8807b0c2e18741258c9903aa16ec0a3407b8922343c25e83b300f632ba050c1590b65025e2e984ea80c30164248811900920b6c181839b0b1e158c0ac84e50141001603080051a5a037c299405b8b5e233a002c3450006165c04d80610696001406e849f03960d8c1a4841900b613c41e4805c80b70d14178859701360bbc1a4834b020205642a782611a1e016c1e78daf1f32259c30f80d70292067a02dc45908be016c04b819e820307641e786170c3a092c64c85bb0c5a189c25f406186960014001859703960d141a4849f06c613d42ed809b037a076402e80df0511001608c8005049e04fc0e58653068a0d2c00182f10b2e026c08e8363069207440ac8bc900c2040422881490a2104061278101091a0f3c0eb84590016016c0cf41d1800a093c001811d02320bbc0e88d2d01be092403785370c3e02b4246817883a3072c002824f0ca60d1400182f10b2e026c08e811905de0d8c1a4841903a2124c02e847703b10746260848d03a218cc2558083051d018606f82491cd601ba002c003000a05642cb834900c1074630c81d104960ab40ea821e800b000c2cb834b069200140ef844900cd077e0018345000a2f2410082f10b2e026c08e811905de072c1b183490696016414781de840313046da8086800b000c1a2859701360d24217800501be092430f85d7083233bc2054005868a000c1788597013610bc08e811905de072c1b1834906960164147800503bf074425585b919420ecc125861d079d074630b83cf09b2259c71f4005823a04641a5834500b20a3c0e5800305e2165c04d842f152e1d4c39c89f503760bbc1a483ed000a077c29c81d1095616e465083b3049618740288257095e13ca0e8c5d70c3237842b541cb8b2a000a0a9c55302a62d5c0a88bda837b05645e4836309ea06ec47d853b0a3e30c20cfc84f119a226c1ca85c6828f056403041438286053c0a38bbc82872f440a18bea831306dc29b40a38976028c285413784ce125c0f381f10ae104560be880e82033fb41dc83ca80bb0174080851c809b1aec0de83a88007000c02684d480bb31e45ab83d918f9015e273857c80070d2402e800307b5013e1d3843880070d241a281890a7e000c17986310c560b5c16c84448007062429f804d00ae0d241a280031bf6045409b859d0546328421d819f0495000e02482ef0312013c026805706920d141bf83ab081e000c0cfcd2d0a65000e29f81cb000616ec0e88259049632cc2994003833e000c10481da839714fc10083390a0d06260268598809f013402b8349068a013c2cc8b4d07420e9c1cf830105e6123c08682db0c6612c432981cb09a501761a483db009a0fd42cc404d809a01720a6cdd50ae904362488d2d0b6d01ae210849680b705242968508809b015c1a28349178a15142c9809b00b601340f381f105da08341688cbb09fa022c1d7810d048e0d141a583490b2610641b182f10b1a31e40f8800b16ae0f64035410d809a091c1a2836300ae164c04d805b009a0bb40f38bc503e20b441a4820d1976) (ReplayFast.packedGroup 6 0x31a204bc2d30c962bbc55d8639091210d423684a5020e049c701823b062502562e285d31dc626a2042c65519d218ec55f85c51571020e0028a88809b13242e283428097192c0a58cd705d500ee70c838d015500161a2803b02f605640028011847601da002c04b007607c40f3817b02b201340048119000900260b5808a800b00ec11d815902f600ec0ee81e703e201342b8805700961044002838f092a13cc22c82e90be2096c004832f032219543a7874d0e621d7400888cf115e220c1ad88b88023174c2aa8539109500260088365001101360bd8191009600ec0ac82f10099018678c8092809b015c0f882d3009a13c479481e7069609140d0808b09e204d40dd86550eaa1cb40308617083e024c78c88ac80c306ec11d82e90886002c6bf80610ba601ac191832f101501ae0c3810480970d1402540539f5202a4018404b8076079c0f880530096015a029c15902f600ec0358077068a014a03bc1f103ce0b4c328850306260c3c2a5813900da0bea029c17b00ae00ec03581590696091400d813500a6015c3e381e709e207c4041824701ea01da029c0971bee1d3c386805280ef079c1a584f1026a07c403b8085012a16ea07ac617034502561a582d30c4e137c18940859c72334c06d88ac80a70dd402982cd07260e5c330404b85e207ac1d68e970095020e60a83b10097012c2c7406b847600ea029c09500d500ee0bd805702b20b4c701834b0076014c3288059023a046409982af010601fc0428f8d0955016632882d306960d1470180dd028e050c02c861701ba19440cf80850b6208642538041083d0166107815280a700ec0ac82d306960d14701817b00ae016408e811902d6006c0c2808b051e03d40e0820b03b60bac0298ef50c32185c065c24b0cf6106a029c2f50442066415f8f470c3a092420f8491031206ec17180310612032c40e805302aa0db428d40cb9876304c6138b37187e30c462084310196341a02cc03b02b20b4c1a583451c0605ec02b80dd028601640a386270b76185c03d844907aa107a02cc0dd0286083c02c862702a616c430b819f8836105c02086ba82a716f40d280c3810a0de202cc49f028a32dc06e81430b7618cc183861709e201ec228841f037627ec7a388ac8077056470182d30076016408e81191cbe034c147405982b200ec32882d306960d14701817b00ae037424f8143028e016406186170bde127c14b8e071d863b4c24f842702a5030e2de80c30349051e1a5814680b311ec107836509be381a01dc159068a380c0bd805705a600ec08e811902d60a3c02c8185036206cc015819e8367037c2e081b28363328430b84aa830b380c08c811d051e0b4c1a5834508ea141416d820b03b603c612c80f080b30564701803b023204740bd816b051e0b4c1a280571f26016410580f186ca0c5202cc1591c0600ec08c811d02f605ac14780571f260b4c1a583450ae200b4291825b0c660fe41bf83850956124c2eb84c1030a06cc02c87210a65016604b8c9d01e2174c02c4185860e09040a9c2cd079e025c0a98ce30ba20cbc1aa887e82a70cbc2bd40979336025a01dc15905a60d2c1a28e0302f6015c06e849f0286109c0c28019007606cc10781b10c2e16ec1b2815283673dd412586271f0106c60d28e2509e2068e02882cc830b05647018345069603740a1849f02f6015c09080f30346061406185230b7a3d142f88364830b064408384f10a5e06120d2c23f0c3d068e0ac8e0306963fd409041a1804a0ebc7ce408b851e022c016419f8186383a0c2c9fb0caa0dd433e8588828732846698f8702860c320bdc057056605661a2805702b2061402b800302b217b41a282c505e605ec08e81190956060e65085ed03320ae40c141998c3e037c125417b82b2071c0838159059604d40bd417d8bda05f47df861f0c4e3e1c7de41858006079c0c0c5ed1f7e189c7de8cd30cd505f67df80c30b0d05ee1f386550e9e1c340bd8a210912100a0bdc5d3063e10da0bcc02502ef153c72f416b80da2d340a9c13d1e89051e169830f1c060d146a7814682a306b42a78e18829b192c1af8d46829303e41c440a384a2028a0a3c31302873b0c12541418c66125c1c1854e827f0a74569413b8266153c0168633091e3e7205cc421017218cc66b8352826f1e7c1ac8e1319ae0cca099c39b1ce2003a08ac64b021b0a3c319900304160bda02bc32f00ad0406005841681df3c7c6e0835f1bd60b22076c0771bf1035e0888531051a0bcc31481850a01035618f832f0b9e20e2050c29f1bf20aac799405780ae13e204fc31d109d026e0d381b11219026672181a4812f2a3c2ea89be812b0dd42e985d11d52263a035c3751d52027c5414061885a14ac19b405d966e30ac6218c27187630dc72483d30531016e5998c3307ba09b202cc0f1134a17444c84045892201ea01fc3b31a6216e201bc8d71036221445d845d02be197a01ac1b301d900761f08b1280370ecc0ec802b0b1d00167ce806a800700dc0018597006a00741a4834b000a116400d867b007e2e5a00dc0030b2e00d400284590fe60d240e58037003a0d2c79580db0446035420d837f075e006c0f8821f0676092a002c345069200dc00180050b2e106400e8363069606ec27a88fb037a2f84618814f101e05f40bb8bb3183a011451e804c806f007400180050b2e)))) (q (q (ReplayFast.packedGroup 6 0x380c0f381f10ae200ac1fb8e010a4608ec6e98dc4805701040018e0303ce07c42b88495001a0d24022801b00960b4c002800909e61164123823b00d60a5c187807d061200ac2e9897d08ce262c1aa8584805700ac53984810b0901f657c85d3139501161a48005008a1e72029c049085500c60068031009707cc1df40458082000c00680450ca202c42cc40458692001401a8041008a012c006800306920bd411083f50a7e014a025c00d00060d2408c811d0012079c10140458082000c701834903e602e2020c349001a02bc04f82d3029a012c020819b00fa01140538098808b0034169814d033601f43258e5f023a0bc409983bf0a9e008c022407d8bda20041bc844c8083012c04f82d3029a192c00680af00fa025c053864b06ee0124020841f01861072053c597015d025e169800d02320bc47ba83bf0416021203ec2d3029a192c2f6880106f20694033cfa90625012e04f82d3029a192c00680af1c06165c0f381f100ce012c03e8373011600940bb81a080fb17b4400837905d1019e03e81ad026e153c0d080c48097027c70181f103ce02bc2cb864b05a600340b781810096019c27686bb00ea029c2c5800b15e239c420e4067812e0032025c5970c960b4c0028075014e012c033807f0fee1e8c3ff87cf02b9012e2cb8e03001a116402585ed05d1037e2cb806481af0014032409f800a02bc2cb84e30ba6027a057c349015d022e10c802d01160e341c1800e8173001401a40af800a00d4057864b001a00143ce80b183e60efc1fa853f201a0e741d283c301620bca057c005015e173c04f40b18c5e0c041d2855e812f13c4794400d86960d140064095800611d43cf850502320bec0c2408d80060b4c70c847b1c06079c0f9808d06e60e34807408d8006399470181f10ca20b4c03b80eb041e04e4747406f8006025406f809680cf0b4c70181e703e607c405c404f813a06ec027400d800a0034037404f810e026c620400d801a000c002834900cd00ae5248af8801b0d2400680050056071c4e1403185a6380c0f3814080571c7c006804f09fa19240f9853f07ea00c4015404f801a13f429f83f5201a013a033c08d00cd02ae3258b1080df0d244e1400d801a0d2400289c2801b01bc1698349058a0d24002800d013d01be03782cb015616640f983f51f4a0bca055c349000a019c0378349000a07cc2cb84b707ea023417984911f9a035c0dd80af010e11840968c97192630fc21f83b706f901be1a480ef00de037424f817d0162056a037c0ef0692046408e806f01a60452037c0ef05e203bc08c811d000a041c055828f069201bc0c18fbc80df16640778349020e00142cb808d001a01ba077c34905e607cc0028066813f027c4ba40d99e2a14ca06acca319fe199a060c4f511f62c52058cfa107e902be2bb88d481571e8c3c787e90fba04ac3fd406f92fa213c4ba88e1025626c2006c5d50b9e2a52002c349000a164c00281f3001a0b4c7018345069601bc05583bf015e03042af862d0c4e15040588147041e0d9426f8310819f23ec45640c1800a165c0028557000a07cc0068e0301560efc02482d30696048407c806f071e041c3198c710c6a04d432a874f0e1a1272057c00503e602ac037800d06960d1470180af0b2e157c2a080ef01632bc4020800b0126105c0598efa815f001400680ab03e6380c32583bf0696155c25340ab800a01bc2cb871e8153012408c848f0c66034c18c406f800a07cc0068e0306960d1417a822107ea14fc2cb808d077e129c325865100a70124278813501ba05141548507081e104c05880db056e01bc029408d85a607cc70183f50a7e108c32580490b2e40341a58fa5030a0e7c16d84d3016601bc2584083873e0b6a027c04f1ea1015e68c8ea28063012429f900d1e1a332c0608580805719241798631019a094c2868e7a801b00142cb80d507c5001602b8595068a00140ac82d300ae020c018800d0056008c0bc402b86961944169808d023a046405480df0056025e01682fb0416025a054c08d02320474022834b0ca20b4c04a802b8056021204ac65105a600b41058297061d023621980a8808b0d2c32882d303ea066c0f083731de202fc19d83790836105c33d808d073600b417d8156801b015c0ac8005010600c404a834b0fe61164169800d0156011424f80dd02a2036204ac34b0062020c002815909ea0254006c65105a602bc70180a9015607c47398d19001902be24f80dd00f605440a48af100820482055c65105a602a473980ce8153380c1b982fa8133194416981f50336033477880cf06f2025600b81a0809b0de420b403180ae020c0028159009a0d2c01884c105c6012c6fe8095036d00c6041804d006205641a5805708b2001402580951e8100c602b808302b201341a5800505ea08840dd84f3009602640408017004201fc056879f00de04f4018409986960b4c1a0811d02320c2c04c820b1eea189c0f38f4b04bd026608e82b105b5012e1a582d30c96012c10580850476380a042c11d023204ea026c005009a015c04184f11e52021204bc61d0495025615f8098810b001427682a707d202143a787530e9a1c3439c875d0e2e025404b81910152172422b89b3137e03f44d340a995ea2aec56f80fd1489025e00282a7012a0564169864b0226029c04b85c9134e26dc05783b70b52) (q (ReplayFast.packedGroup 6 0xc1df8319015a3e2c69f818d046a118c0548008803f0014005800d0002192c169800305c2200400f80530b3d007e1698e5f0a9a0b6a000c349003e0014005864b05a6000c02281f50336012c71c800103fe05bc012825100863bc403280571a72174c1b74057837605fc61e8c13188230a419685ab1a35010e0e3800a804b002c0028045000207fc0b7804b003e015c05681b7004a403403f804311f62c72021c7a10b921e52012cd0d0c2e14d2000c0450096002c001800106c2009201bc04313610096002864b05a634342f684a9006d000600f84f5001600140ff804b0006002c01e80451a1a17b40f681f7000a05bc02b8021004a01fc05687f3046a3a046b781b7000201d63b5832b0f2500c649b803111b5010e4be89a30086213a038c1b701b10116002801f0016011403881ff014501c6022804b000a002c03a805700e240341f98a6080eb1154732813906f501c602580050016034c02b40458006166c0258005008a002a02bc37b053a04a2022c64b05a60c3c189835f027212bc332837b0a7e011200fc349001611cc00282d31cbe000c02581cf003e07ec011c0711ed1007e0058473000a0b4c72f855b092d002e1a2800b05e2001400f81f50016192c001802301ba015c10d85910692096c7bf85730afe0f0c69f84f100ea005c03d84a706f2014203dc5911511010e7d188e08047007c01183bf1cda006a011c01f1cda002c002864b003e07d400180430436008c675848d06923ff412881bb0cca34fc01dc6190075010e00282d30c96002c08c8f74803f002c1788349000a192c005801f008601ec04682d31372127c2a281451dd9015e0028057001501ee1a4807b00863284045408d8a7a01f6253855e80f70014021800b05a6019e7d48f2c80af192c169806680a714fc253816680870014005801f01ba192c169800300863ddc7d483108087002c00180050c960b4c02180f901e604ba021c0050c960b4c7ba401f869200ac00280570376007c00581190c960b4c03d8043032e38a429e8475091e014c03e82f905d608ac09e80330efe1dc43c5876b0f0a1f043bd407d8016001416980431c52123c607407b9ff600bc5ca83fa8087002c1b3800b0232001432582d30006010c319847700f60be413d82ea80f7002c00282d30c96010c31981f90abd010e00280430015015e015800b000a0b4c006801f059e38a40fc853d05e2157a029d00d05f2059a027c0031ae9010e00183bc803f0014169800b091a000c00f8e290b45007e00580030232001409e848d0c960b4c097400b868a0d240058e6d000a014c316800b03ea192c169800300f5002e029862d0086003480389b900a601f4046804b012a0034046804300a618b403e9007003e000c02581f7007a23ec0dd804f00ae00a408180ff0182025c58e8093001602cc200855d082d025e40b85c31031015e02180530c5a01f40069007003e001402581f70c960b4c24280570426040420e807c812b2984052408d809e094203ec34900fa39b4021807d0117402438f407d8692014c31680050c960b4c001807d09fa07d403dc04b078a0baa027c3490006013c03d8e6d0b45013e03d8043010a013c002804300f6021416080030b220b0c07d804b0c960b4c663855d09e2038422780ad046a06dc2328008810b17e47e0407b8096014c03d84f080fb014c02580050c9618b413e81ed0c5a0b4c00182eb04f2086a03dc0050c960b4c00184790b3e16840f681f504363dd203cc2ff06be19a2029c34900a6001403d804b05a6000c03c814b00fa0324055407d85a6192c103863280f7014c0258349000a192c169800300f2166c0fa83c51ee901be001806e80ef33f440f406f8b062972035c825065e24e2029c00505a6192c029863280b7297402ccf770ccd014e2ac804a809f007c278404b9c060012022c0b70c11010e1a48345000a192c1698ca1008a010c31682ea808b001432580d48087192c7ee8fe30c0239e2020c8db127a0224493403b8c2e039c1824037839a370a018c3e5129a256c493815f03a500ae00185a2803f3834021401b8006167a008c1ed03ee007a006c0030b410016001831b1046000e0018349000a16542c980348013016c1b884cd099e11ba001c34506960034020800306920b4c0228009003600442cb802b03ce07c41b981a1011500ae001865105a600347018147041600ec1bb849f00a50046020800300361944004804506920034058801100b1006e00d80450692001406f401b801201142cb80410036041c1a4800d000a051401581bb09de27ec04e8c4103520db404d819d09fe15e2015c4f100f6114200dc009001a0114020800306920014701859703ce07c40d0801b09e23ca407681bb09e204d404e8be5192a31041be843f029e0edc4484009808a0104004802b0062047408c800d00061944025834905a60214099802300dd00c6015811d02320034004804100061944025834905a600143fe810c8057002423980410006194416980051c0602343fa8b350062079c03b813f02de06ec1a9823700fe01b43d1813105210026004800d00960d2406b40098082000c1a48045001a0b4c002802b0232047404a816b00120a3c08681e70416076c31a824d006e01ac0cc8f470c3a107c248852f009d01ae30b85b50c32032a015c00d008a010400182d30692) (ReplayFast.packedGroup 6 0x9403e8081010600c403880511e92144c3228ec7026a0edc0b94051804a009c001803100e201d403e85d100de01442044031804a000c03f8057004e000c012855100fa0164325807503ea36cc19d80bf08be398401882a507fe0244047834e80b3000c03d800310da020c040823d00b23d24289847100e63b1c2e8840908b2019410e852f02be130427d871909450196001834d0ba601da02cc00308ea01cc2e88059081100c6325847500620194160405988b20fdc0288175069d015e01280030ba60d1c03b4027804a000c03d802700d60094001807303ea01641bc82a4804f01ac32580250006009c03e808113f6020c0388ec7072e015a035c02500fa009c0428003010201c4118808313f601ac7634027804a009c042c00300ff174c00a8076804f0094001807d010a192c01382a50106020476383b709e6021c118807f007e06ec10e83c91d310216012800300fa21b411880830a1e0204763808709e617441db8409007e0f2464a408393e60c94459408191a20c94503407f807e045c1d1811b093101f62ca807480f7171403ccf0102c901de427832512c901d6012800300e7172c0b040718c8222a2037c0710ba6262c4d589c1072e11b453b8ee30a7201ba038c5d312c901ae1cb806a80af0edc3228ccd0e221ce402b866480d714e42368a77199a01c4388871300d62832038c4d70c7e0edc2878cda80df1c44389806b8e6a1554173869880b736f4701402580b6000c012832f065a174c40f406587de192c0888f210142370428082271ba617cc0b48f2c80b70c9c19780250ba620da02bc5d702c5014e3258078809f0b4c010806d162100961a480250f8501363278295061d009600a834d000600942ca85cb035500960018ec7004a15442cc801d06d60af429c806500ae014c2eb804d10da37dc677874f0ea60d4439887391e523cac2b584f103fa0c3454e8cb91f52125c027824a809b0acc026405780ca000c1b585390aa2166415e801d1d8e009410e81bb09e600dc32a874f0ea61d5438687390e5a016c035805701a20e5c7718fb10732122a035c1fd048215b41db8811166e0f5c295405789e600fc1e4886d06d63b1c012804d00d60d1c02b406b821232547d98c6080b7274c02d406580060a9202ec3271dc9016e0fa804d06f23982026c327009901561b28054804f009c16e820b1ee90166730819b10020cea02bc3f72001014e22c8f0e80a31fcc22c83f70836024414083350c3d013e1c783ea809b17140b2400b865e002a025c32f065a209a022c32f0715010e2cb81e2807f11dc145403b808e081201bc3271ed900c63ea81b4805700143e18597081217340d5402589a213a4193885c80470edc5da401d8c7618e41b4401387ee004c164400586920d2c0024009842a05b46fa8a9c800b0014004801d0c9e0234701401d865a00740b3800300ee17241978830803f09541b2401d8012001400e800d0046007c2608f291119007e001801f1bee1d3c386838f05a6009401585571c3100ae6fb874f0e1a0ed4754894b0b92248a012c0770b9224fc666894480473e94701401f800600041e6401d871e001400180090a7e168401f8023068a0e3c00f83a5004a001429f8003001201cc00e81350ca2014c701401d800637dc3a7870d003a31c4235848707690076278806b003a01da012c40f0c2e37ea00ec4a104e609d4261801d1f123542011c2d30002000c4a1893b12b21374674874f0e1a3aa4666894f1c32252200fc0050a7e002478685231e46380a004c01f181e0cb400f8005002e3eb408e811902ce0efc000800300e6157c2a085430632063400480bb015a0d14036879f046a1e94127846306aa0f3a00fc345003e0014327853d077e0b4c2118e02803f0efc00f832d0006009200fc00500060efc00b82d30002403429f8e5f1c06046404180230bae0cb4001801f05be0cbc412401f8002000c00f8cee80473f0472e80f0803f246c2ea83551269002616980030c4e0c64004806d062d005e000800316a5002e196882e80030d2c000400983aa0c6405a821a80030d140008e6d0692001400580010012005c00f8ca1201226e200fc64b05a614f421e83c3094e07dc2af401780560014004800100160b4c71483491942021402587b9032900261a480011cda00ac00580010012005c002864b05a6000c0fb853d09960f0c040807f015a06dc00f88fb09ea2c7403a401f800a0004005853d05a609442578f2c802f001432582d3000610f4239804f023a008a004c0011cda000c2d1800b000a0b4c000843d0a7a192c03e804a800300140018001001207246788a5d1cf1002600280090002192c001804b01ba016a004c0030002002c002864b05a6397c23981d500de0162000c00105e20d240008009003e0014005800d033607d432582d30062033477882d3062604e4090801700920132018c0090002003400f8031000a06ec7fe849f0016066c0fa864b05a6000c18981391d86048400b8049017e00ec47d84f5078e00dc0728051057500de0dd822d11b20172018c00b000a049470e8d0d0336127c1fe8ffd03ea0374131864b05a6000c12880710626130425684db1a7e117c30c8043006e09a424d80308087000c15d8229004b0cbc220883080130d2400d8005001612d40dd801f03c2000408e811905a6397c006819b0c96))) (q (ReplayFast.packedGroup 5 0x10416f80228023004c00d8007077e001408380010692000c25c855f1d060e94278802f00b603cc79480270376019401988c711ae0164459400d801a004a003c00700260b4c00d82f303ee07b41a48011067e00347948013000604d401a80171bee012c3a785d50e1a0cb448e891f199e248201ac013000601cc018cf950baa01d2017c0730b9e01ba008c4f100260b4c00d844f05e5001e009801b00220b4c17980010692000c01784ef0b4200f42ae8035000e0cf401e89fb09de06ec0188037061a08b41a888d9106a20a4416810f105500de67888ac806b157427789fb0b4200f40dd8309006a22b413f813d0646011447c403593f613bc0dd88ad00633e0c30e847e805f0b4c179855900060b4c01782f280230b4c00882f2805f015c1758cf10055006e00d80128053004c1a48013004a000c014832d006900a649285cf12a5002e005895506562332009c0130f85005631685410ca20bf41c8802c802700bc00a8012803b09e402a40138026165c03f4013802610242e681c2802700bc1a6801d00fe00bc763802909e2004c32580e2802704d42c981c3002601dc2e1829a8027164c01b81c310da177429f804300260e3c1a3803100ba00e475280d080630874041823d08b63d22015c3c10c6500a600e81c3005e164c01b81ef074200a47508dff00861304317862700560d44018886d00a6107c0c58532805705c401540319dbe3bcc3b18083006201e201bc36b010100ae1878311047e03cc01d811e803b00bc1a6801d00fe00bc0f7802b081217340b0401d80fe164c2798087043a3b1c0148063006e00740d5865501a2112c3aa872d035e114a031c123037608c4121807100c62f6203fc025037101de2788243026a048c074860517cd00be3e180770b2e00ba03bc077004a0712017c02f035601de03b82210f8501c647d84f500e101de017802500ee28144988597141501c603881bb043a048c76b40778f8600bc0b080250b2e3c2a01fc0471ad500e61938f3a805f00bc2e783271ec900be2e78076805300fc01781e91ff5007e6238233044a2d4462880391cba2eac1358c62803300640148139003e0cc203ec545021501ee31682d3095e0942032c32b115100960328349004901d6195889a80e701cc493402792a225844a08059128d0096013802500ea174c49340758ba601ce195884e80df257c19588d480d7085c1b24065804e1f0a02cce1f06da1caa02bcf7519e22c42028c0510936097459d4051845e08941198b42804f000c4e9802680631ccc13b4027804a02140128003004e01d4018864b03ea36cc19d80bf08be398403d4031804a000c03d800310da) (q (ReplayFast.packedGroup 4 0x38a456981291c0600440008049001200b2002c0130006006c1a48007002e0014006807300020d2c1a2800f0ca20b4c172802505ea34fc00a830f1a9e0a5c03483651bea014430b81b71e9a0a1c4b088db12ae20cc49c84b304d2069c4ad805f018e177c0f28c22802b004c003801b002e0d1400680010032003c0018349000a0d2c00a80dd093e048410d8049017a036c2af83c70c5a33b403984f51e5600c200ac00f0ca20b4c00184731cbe04746758014802f003c001804703da0054094400f85a6000c17981ed03ee005410c4007800e002c2c8800e801314f416981ed068a0022008c0031ad5003e00982d3000e003c0338029042a14f43278e2901ee1014008834b000600fc09040118696129a007c0130002004c169802905e607dc0f68345000e14f4327800f03260e1c026400f800e193c014801305a60bcc29e8345069201ac01582f90426365c38f82d305e607dc1a2834b0a7a0d24327855d00fa0044109800e80230b4c1798633014a07dc1a2834b06920be457880610055002e01280130006002a003c0130696001c00982f1000e004c00d80110006005c25c8fa50abd005e1a48ffd000a0d140008003097201cc2af84911a92005c03a832b056a224446b88b311a2206c44283b706aa022400f8f85175d005e49c8957128e) (ReplayFast.packedGroup 2 0x140018001031d0016429800180120d2c00280ad000e00241a480031f16002c000806d05a6193c027843d0a7a38a41a2801d095e01ec0df80ce80170b4c0018005016e02d405680211cde0c54000806c8013274c0024007800a00943c4832506561f3400187a6800b0014003801305a63d8400585910a7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23582 : (runProg 6 (evenMask 217) (s23582,get4 s23582 0) p23582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h76 h79 h94 h96 h100 h111 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s23582 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R Z5401 u124 124),Z940,Z940⟩,⟨Z1923,(R Z7287 u111 111),Z1923,Z1923⟩,Z2866⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4816 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1116 94),Z5717,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u121 Z2126 121),Z7778,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨(R u65 Z430 65),Z5017,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R Z5869 u124 124),Z1379,Z1379⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z3670⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5247 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z6893,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2651,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4752 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z5467,Z970,Z970⟩,⟨Z1977,Z7398,Z1977,Z1977⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z309 7),(R Z4861 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R Z5772 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2207,Z3425⟩,⟨⟨(R Z488 u76 76),Z5064,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1404 28),Z6755,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2454,Z3750⟩,⟨⟨(R u7 Z725 7),Z5274,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z6938,Z1755,Z1755⟩,(R (R u116 (R Z2717 u100 100) 116) u124 124),Z4108⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4774 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1006 116),(R Z5564 u124 124),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u71 Z2022 71),(R Z7483 u111 111),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3030 57)⟩,⟨⟨Z334,(R Z4884 u76 76),Z334,Z334⟩,⟨(R Z1229 u96 96),(R Z5809 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2242,Z3498⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5155 u124 124),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1487,Z6802,Z1487,Z1487⟩,(R u121 Z2541 121),Z3825⟩,⟨⟨Z811,(R Z5305 u124 124),Z811,Z811⟩,⟨Z1805,Z7053,Z1805,Z1805⟩,(R Z2771 u125 125),Z4272⟩⟩,⟨⟨⟨Z162,(R Z4792 u76 76),Z162,Z162⟩,⟨Z1074,(R Z5673 u100 100),Z1074,Z1074⟩,⟨(R Z2077 u100 100),(R Z7627 u111 111),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4935 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),Z5840,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2258,Z3610⟩,⟨⟨Z615,(R Z5192 u124 124),Z615,Z615⟩,⟨(R (R Z1600 u79 79) u96 96),Z6856,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2613,Z3882⟩,⟨⟨Z885,(R (R Z5361 u100 100) u124 124),Z885,Z885⟩,⟨Z1836,Z7141,Z1836,Z1836⟩,Z2839,(R Z4376 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4733 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z944,(R Z5413 u124 124),Z944,Z944⟩,⟨Z1931,Z7296,Z1931,Z1931⟩,Z2874⟩,⟨⟨Z267,(R (R Z4839 u76 76) u100 100),Z267,Z267⟩,⟨(R u7 Z1132 7),Z5739,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7790,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3359⟩,⟨⟨Z447,Z5037,Z447,Z447⟩,⟨Z1386,Z6715,Z1386,Z1386⟩,Z2402,Z3696⟩,⟨⟨(R u94 Z686 94),(R Z5255 u100 100),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u65 Z1701 65),Z6897,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2657,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4758 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z975 28),(R Z5497 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1987 7),Z7430,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z4866 u76 76) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5783,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2219,Z3443⟩,⟨⟨Z499,Z5072,Z499,Z499⟩,⟨(R u28 Z1410 28),Z6760,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R Z2478 u46 46) u64 64),Z3759⟩,⟨⟨Z771,Z5281,Z771,Z771⟩,⟨(R Z1759 u100 100),Z6976,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u54 Z2723 54),Z4172⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4778 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1015 116),(R Z5575 u124 124),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2044,Z7531,Z2044,Z2044⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z340 7),(R Z4888 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1233 u96 96),Z5817,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2246,Z3505⟩,⟨⟨(R u28 Z554 28),Z5164,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6813,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u121 Z2548 121),Z3841⟩,⟨⟨(R u65 Z840 65),Z5311,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u100 100),Z7061,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u62 (R u54 Z2781 54) 62),Z4285⟩⟩,⟨⟨⟨Z166,(R Z4796 u76 76),Z166,Z166⟩,⟨Z1079,(R (R Z5685 u100 100) u124 124),Z1079,Z1079⟩,⟨(R Z2082 u100 100),Z7669,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨Z387,Z4947,Z387,Z387⟩,⟨(R u28 Z1302 28),(R Z5850 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2262,Z3620⟩,⟨⟨Z644,(R Z5210 u100 100),Z644,Z644⟩,⟨(R Z1605 u79 79),Z6865,(R Z1605 u79 79),(R Z1605 u79 79)⟩,(R Z2634 u52 52),(R Z3974 u76 76)⟩,⟨⟨Z894,Z5377,Z894,Z894⟩,⟨Z1894,Z7173,Z1894,Z1894⟩,Z2851,(R Z4416 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4742 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z950,Z5425,Z950,Z950⟩,⟨Z1954,Z7301,Z1954,Z1954⟩,Z2878⟩,⟨⟨Z289,(R (R (R Z4847 u76 76) u100 100) u124 124),Z289,Z289⟩,⟨(R u7 Z1141 7),Z5747,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z7808,Z2177,Z2177⟩,Z3385⟩,⟨⟨Z458,Z5044,Z458,Z458⟩,⟨(R Z1390 u92 92),Z6720,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2408,Z3712⟩,⟨⟨(R u7 Z710 7),Z5261,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1714,Z6923,Z1714,Z1714⟩,(R u116 Z2693 116),(R Z4048 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4764 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,Z5507,Z982,Z982⟩,⟨(R u7 Z1995 7),Z7457,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z321 71),(R Z4872 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,Z5795,Z1177,Z1177⟩,Z2230,Z3451⟩,⟨⟨Z515,(R Z5086 u124 124),Z515,Z515⟩,⟨Z1447,Z6785,Z1447,Z1447⟩,(R (R (R Z2503 u110 110) u111 111) u128 128),Z3776⟩,⟨⟨(R u32 Z777 32),(R Z5290 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1763,Z7004,Z1763,Z1763⟩,Z2757,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4783 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5586 u124 124),Z1044,Z1044⟩,⟨Z2054,Z7581,Z2054,Z2054⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4896 u76 76) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1253 57),(R Z5826 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2250,Z3522⟩,⟨⟨(R u28 Z560 28),(R Z5176 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1553,Z6832,Z1553,Z1553⟩,Z2560,Z3861⟩,⟨⟨(R u65 Z849 65),Z5324,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z7073,Z1820,Z1820⟩,(R u62 (R u54 Z2789 54) 62),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4801 u76 76) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1088,(R Z5695 u100 100),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z7707,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3318⟩,⟨⟨Z410,Z4960,Z410,Z410⟩,⟨(R u94 Z1331 94),Z5857,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R (R (R Z2292 u76 76) u100 100) u124 124),Z3645⟩,⟨⟨Z650,Z5218,Z650,Z650⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6884,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u116 Z2642 116),(R Z3984 u76 76)⟩,⟨⟨Z904,Z5385,Z904,Z904⟩,⟨Z1900,Z7257,Z1900,Z1900⟩,Z2855,(R Z4500 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4748 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,(R Z5448 u100 100),Z964,Z964⟩,⟨(R Z1973 u118 118),Z7362,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u116 Z2911 116)⟩,⟨⟨Z298,(R Z4856 u76 76),Z298,Z298⟩,⟨(R u7 Z1148 7),Z5755,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2188 u110 110) u122 122),Z3410⟩,⟨⟨Z476,Z5058,Z476,Z476⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6733,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2423,Z3719⟩,⟨⟨(R u7 Z719 7),(R Z5266 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,Z6928,Z1735,Z1735⟩,(R (R u116 (R Z2713 u100 100) 116) u124 124),Z4060⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4769 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z5536,Z999,Z999⟩,⟨(R u71 Z2010 71),Z7469,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z328 71),(R Z4877 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1215,Z5802,Z1215,Z1215⟩,(R Z2238 u111 111),Z3458⟩,⟨⟨Z535,(R (R Z5136 u100 100) u124 124),Z535,Z535⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6790 u111 111),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u57 Z2509 57),Z3789⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5299,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1787,(R Z7031 u111 111),Z1787,Z1787⟩,(R (R Z2766 u118 118) u125 125),Z4244⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4788 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1062,(R (R Z5661 u100 100) u124 124),Z1062,Z1062⟩,⟨Z2070,Z7600,Z2070,Z2070⟩,Z3231⟩,⟨⟨(R u71 Z364 71),Z4914,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1271 121),(R Z5835 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2254,Z3570⟩,⟨⟨(R u28 Z565 28),Z5186,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1566,Z6849,Z1566,Z1566⟩,(R u116 Z2590 116),Z3868⟩,⟨⟨(R u65 Z856 65),(R Z5353 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,Z7078,Z1827,Z1827⟩,Z2826,Z4356⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4810 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1104 94),(R Z5704 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u121 Z2119 121),Z7769,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨(R u65 Z422 65),(R (R Z5000 u100 100) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1347 28),(R Z5862 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2310,Z3661⟩,⟨⟨Z654,Z5229,Z654,Z654⟩,⟨(R u1 Z1666 1),Z6888,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2646 116),(R Z3992 u76 76)⟩,⟨⟨Z911,(R Z5395 u124 124),Z911,Z911⟩,⟨Z1914,Z7265,Z1914,Z1914⟩,Z2862,Z4619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4716 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,Z5402,Z941,Z941⟩,⟨Z1924,Z7293,Z1924,Z1924⟩,Z2868⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4820 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 Z1119 94),Z5726,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2128 121),(R Z7779 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨(R u65 Z431 65),(R Z5019 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R Z5871 u124 124),Z1381,Z1381⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z3689⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5248 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z6894,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2652,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4753 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z5472,Z971,Z971⟩,⟨(R u7 Z1981 7),Z7410,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z312 7),(R Z4862 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),Z5775,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2210,Z3427⟩,⟨⟨(R Z489 u76 76),Z5065,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6756,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2459,Z3754⟩,⟨⟨Z758,(R Z5275 u124 124),Z758,Z758⟩,⟨Z1756,Z6939,Z1756,Z1756⟩,(R (R u116 (R Z2718 u100 100) 116) u124 124),(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4775 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1008,Z5572,Z1008,Z1008⟩,⟨Z2030,Z7485,Z2030,Z2030⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z335 7),(R Z4885 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1230 u96 96),Z5810,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2243,Z3500⟩,⟨⟨(R u28 Z549 28),Z5156,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1499 u125 125),Z6807,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2542 121),Z3830⟩,⟨⟨(R u1 Z814 1),Z5307,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z7055,Z1808,Z1808⟩,(R u62 (R u54 Z2774 54) 62),Z4274⟩⟩,⟨⟨⟨Z163,(R Z4793 u76 76),Z163,Z163⟩,⟨Z1075,(R (R Z5678 u100 100) u124 124),Z1075,Z1075⟩,⟨(R Z2078 u100 100),Z7636,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3255⟩,⟨⟨(R u71 Z369 71),Z4944,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R Z5841 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2259,Z3613⟩,⟨⟨Z621,(R Z5196 u100 100),Z621,Z621⟩,⟨(R (R Z1602 u79 79) u96 96),Z6858,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2629,Z3883⟩,⟨⟨Z887,(R Z5371 u124 124),Z887,Z887⟩,⟨Z1871,Z7158,Z1871,Z1871⟩,Z2848,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4734 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z945,(R Z5415 u124 124),Z945,Z945⟩,⟨Z1937,Z7298,Z1937,Z1937⟩,Z2875⟩,⟨⟨Z268,(R (R Z4840 u76 76) u100 100),Z268,Z268⟩,⟨(R u7 Z1135 7),Z5740,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7791 u111 111),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3375⟩,⟨⟨Z452,Z5038,Z452,Z452⟩,⟨Z1387,Z6716,Z1387,Z1387⟩,Z2404,Z3707⟩,⟨⟨Z689,(R (R Z5256 u100 100) u124 124),Z689,Z689⟩,⟨(R u65 Z1703 65),(R Z6898 u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2658,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4759 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,Z5498,Z976,Z976⟩,⟨(R u7 Z1990 7),Z7440,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z317 7),(R Z4868 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5790,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2223,Z3445⟩,⟨⟨Z500,Z5073,Z500,Z500⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z6761 u111 111),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R (R Z2480 u46 46) u64 64),Z3760⟩,⟨⟨(R u32 Z772 32),(R Z5283 u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1760 u100 100),Z6985,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u54 Z2729 54),Z4176⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4779 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1017 u92 92),Z5576,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2047,Z7535,Z2047,Z2047⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z341 7),(R Z4891 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1234 u96 96),Z5820,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2247,Z3506⟩,⟨⟨Z555,Z5168,Z555,Z555⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6814,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u121 Z2550 121),Z3854⟩,⟨⟨(R u65 Z843 65),(R Z5312 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u100 100),Z7062,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u62 (R u54 Z2783 54) 62),Z4287⟩⟩,⟨⟨⟨Z179,(R (R Z4797 u76 76) u124 124),Z179,Z179⟩,⟨Z1082,(R Z5686 u100 100),Z1082,Z1082⟩,⟨Z2083,Z7697,Z2083,Z2083⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4950 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5851,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2269,Z3635⟩,⟨⟨(R Z646 u79 79),Z5212,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6874,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R Z2635 u52 52),(R Z3976 u76 76)⟩,⟨⟨Z897,(R Z5380 u124 124),Z897,Z897⟩,⟨Z1895,Z7193,Z1895,Z1895⟩,Z2852,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4745 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z5426,Z952,Z952⟩,⟨Z1957,Z7303,Z1957,Z1957⟩,Z2888⟩,⟨⟨Z294,(R Z4849 u76 76),Z294,Z294⟩,⟨(R u7 Z1143 7),(R Z5748 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7823,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3386⟩,⟨⟨Z459,(R Z5045 u124 124),Z459,Z459⟩,⟨(R Z1391 u92 92),Z6727,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2413,Z3713⟩,⟨⟨(R u7 Z713 7),Z5262,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z6924,Z1723,Z1723⟩,(R u116 Z2696 116),Z4052⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4766 u76 76) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z984 28),(R Z5508 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1996 7),Z7461,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z322 71),(R (R Z4874 u76 76) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5796,Z1182,Z1182⟩,Z2235,Z3452⟩,⟨⟨Z517,(R Z5100 u124 124),Z517,Z517⟩,⟨Z1458,Z6786,Z1458,Z1458⟩,(R (R (R Z2504 u110 110) u111 111) u128 128),Z3778⟩,⟨⟨Z780,Z5292,Z780,Z780⟩,⟨(R Z1764 u100 100),Z7005,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2758,Z4212⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4784 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5657 u100 100),Z1046,Z1046⟩,⟨Z2055,Z7584,Z2055,Z2055⟩,(R Z3069 u124 124)⟩,⟨⟨(R u71 Z361 71),(R (R Z4899 u76 76) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),(R Z5830 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2251,Z3524⟩,⟨⟨(R u28 Z562 28),Z5180,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u32 Z1554 32),Z6834,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u54 Z2579 54),Z3862⟩,⟨⟨(R u65 Z851 65),(R Z5325 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z7074,Z1822,Z1822⟩,(R u62 (R u54 Z2790 54) 62),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4803 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u54 Z1089 54),(R (R Z5696 u100 100) u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2112 121),Z7713,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3321⟩,⟨⟨(R u65 Z415 65),(R Z4964 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5858 u124 124),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R (R (R Z2293 u76 76) u100 100) u124 124),Z3647⟩,⟨⟨(R Z651 u79 79),Z5219,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6885,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u116 Z2643 116),(R Z3986 u76 76)⟩,⟨⟨Z905,(R Z5388 u124 124),Z905,Z905⟩,⟨Z1902,Z7258,Z1902,Z1902⟩,Z2856,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4749 u76 76) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R (R Z5452 u100 100) u124 124),Z966,Z966⟩,⟨(R (R Z1974 u110 110) u118 118),Z7365,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2914⟩,⟨⟨(R u7 Z305 7),(R (R Z4857 u76 76) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5757,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2189,Z3415⟩,⟨⟨Z484,Z5059,Z484,Z484⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6739,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2425,Z3733⟩,⟨⟨(R u7 Z720 7),Z5267,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z6933,Z1743,Z1743⟩,(R (R u116 Z2714 116) u124 124),(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4770 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1000 116),(R Z5540 u124 124),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u71 Z2013 71),Z7470,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4881 u76 76) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1220,Z5803,Z1220,Z1220⟩,Z2239,Z3471⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5137 u100 100),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u94 Z1475 94),Z6793,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R u57 Z2518 57),Z3822⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z5300,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1788,Z7038,Z1788,Z1788⟩,(R (R Z2767 u118 118) u125 125),(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4789 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R Z5663 u100 100),Z1070,Z1070⟩,⟨Z2071,Z7605,Z2071,Z2071⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4919 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),Z5836,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2255,Z3589⟩,⟨⟨(R u28 Z566 28),(R Z5188 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1579,Z6851,Z1579,Z1579⟩,Z2596,Z3875⟩,⟨⟨Z859,(R Z5356 u100 100),Z859,Z859⟩,⟨Z1829,Z7137,Z1829,Z1829⟩,Z2827,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4811 u76 76) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1107 94),(R (R Z5705 u100 100) u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u121 Z2121 121),Z7771,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3328⟩,⟨⟨(R u65 Z424 65),Z5006,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1349 28),(R Z5864 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2318 u46 46) u61 61),Z3663⟩,⟨⟨Z657,Z5232,Z657,Z657⟩,⟨(R u1 Z1672 1),Z6889,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2647 116),(R Z3996 u76 76)⟩,⟨⟨Z913,Z5396,Z913,Z913⟩,⟨Z1919,Z7267,Z1919,Z1919⟩,Z2863,(R Z4644 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4724 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R Z5406 u124 124),Z942,Z942⟩,⟨Z1925,Z7294,Z1925,Z1925⟩,Z2872⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4824 u76 76) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5730 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2131,Z7787,Z2131,Z2131⟩,Z3355⟩,⟨⟨Z436,(R Z5027 u124 124),Z436,Z436⟩,⟨Z1384,(R Z5872 u124 124),Z1384,Z1384⟩,(R (R Z2346 u110 110) u125 125),Z3690⟩,⟨⟨Z679,(R Z5252 u100 100),Z679,Z679⟩,⟨(R u65 Z1698 65),Z6895,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2655,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4756 u76 76) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z972 28),Z5476,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1984 7),Z7411,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z314 7),(R Z4863 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5776,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2213,Z3428⟩,⟨⟨(R Z492 u76 76),Z5067,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6757,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2463,Z3756⟩,⟨⟨(R u32 Z761 32),Z5277,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1757,Z6940,Z1757,Z1757⟩,Z2719,Z4136⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4776 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1009 116),Z5573,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2041,Z7490,Z2041,Z2041⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z337 7),(R Z4886 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1231,Z5815,Z1231,Z1231⟩,Z2244,Z3501⟩,⟨⟨Z551,Z5161,Z551,Z551⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6810,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u121 Z2544 121),Z3839⟩,⟨⟨(R u1 Z817 1),(R Z5308 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u100 100),Z7059,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u62 (R u54 Z2777 54) 62),Z4276⟩⟩,⟨⟨⟨Z164,(R Z4794 u76 76),Z164,Z164⟩,⟨Z1076,(R Z5682 u100 100),Z1076,Z1076⟩,⟨(R Z2079 u100 100),Z7652,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4945,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,Z5842,Z1288,Z1288⟩,Z2260,Z3615⟩,⟨⟨Z625,(R Z5206 u124 124),Z625,Z625⟩,⟨(R (R Z1603 u79 79) u96 96),Z6859,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2632,Z3885⟩,⟨⟨Z888,Z5374,Z888,Z888⟩,⟨Z1879,(R Z7167 u111 111),Z1879,Z1879⟩,Z2849,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4735 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z947,(R Z5417 u124 124),Z947,Z947⟩,⟨(R u54 Z1943 54),Z7299,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2876⟩,⟨⟨Z286,(R (R Z4842 u76 76) u100 100),Z286,Z286⟩,⟨(R u7 Z1137 7),(R Z5741 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,Z7798,Z2166,Z2166⟩,Z3382⟩,⟨⟨Z453,(R Z5040 u124 124),Z453,Z453⟩,⟨(R Z1388 u92 92),Z6717,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2405,Z3708⟩,⟨⟨(R u94 Z692 94),Z5258,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1704 65),Z6900,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2659,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4761 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z978 28),Z5502,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1992 7),Z7453,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z318 71),(R Z4869 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5793,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2224,Z3446⟩,⟨⟨Z503,(R Z5076 u100 100),Z503,Z503⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6764,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2498,Z3762⟩,⟨⟨Z773,Z5286,Z773,Z773⟩,⟨(R Z1761 u100 100),Z7001,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2735,Z4187⟩⟩,⟨⟨⟨Z87,(R Z4781 u76 76),Z87,Z87⟩,⟨Z1023,Z5580,Z1023,Z1023⟩,⟨Z2052,Z7548,Z2052,Z2052⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z4892 u76 76) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R Z5821 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2248,Z3517⟩,⟨⟨(R u28 Z556 28),(R Z5170 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6818,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u121 Z2551 121),Z3858⟩,⟨⟨(R u65 Z845 65),(R Z5315 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z7064,Z1817,Z1817⟩,(R u62 (R u54 Z2786 54) 62),Z4292⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4798 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u54 Z1083 54),(R (R Z5691 u100 100) u124 124),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u57 Z2086 57),Z7701,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u1 Z392 1),Z4951,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1319 94),(R Z5852 u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R (R Z2289 u100 100) u124 124),Z3642⟩,⟨⟨(R Z647 u79 79),Z5214,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6878 u111 111),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R Z2637 u52 52),(R Z3978 u76 76)⟩,⟨⟨Z899,Z5382,Z899,Z899⟩,⟨Z1897,Z7198,Z1897,Z1897⟩,Z2853,(R Z4472 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4746 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5427,Z958,Z958⟩,⟨Z1963,Z7334,Z1963,Z1963⟩,(R u54 Z2894 54)⟩,⟨⟨Z295,(R Z4852 u76 76),Z295,Z295⟩,⟨(R u7 Z1145 7),(R Z5750 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7827 u111 111),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3388⟩,⟨⟨Z461,(R Z5054 u124 124),Z461,Z461⟩,⟨(R Z1392 u92 92),Z6731,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2415,Z3715⟩,⟨⟨(R u7 Z714 7),Z5264,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,Z6925,Z1724,Z1724⟩,(R u116 Z2699 116),Z4056⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4767 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z987 28),(R Z5526 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1997 7),Z7463,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018⟩,⟨⟨(R u71 Z325 71),(R Z4875 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u32 Z1193 32),Z5799,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R Z2236 u111 111),Z3454⟩,⟨⟨Z518,Z5104,Z518,Z518⟩,⟨Z1461,Z6788,Z1461,Z1461⟩,(R (R Z2505 u111 111) u128 128),Z3780⟩,⟨⟨Z799,Z5295,Z799,Z799⟩,⟨Z1765,Z7018,Z1765,Z1765⟩,Z2761,Z4232⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4785 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R Z5658 u100 100),Z1049,Z1049⟩,⟨Z2058,Z7597,Z2058,Z2058⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4901 u76 76) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1268 121),Z5831,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2252,Z3545⟩,⟨⟨(R u28 Z563 28),(R Z5181 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 Z1557 32),Z6835,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R (R Z2584 u52 52) u58 58),Z3863⟩,⟨⟨(R u65 Z853 65),(R Z5338 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,Z7075,Z1823,Z1823⟩,(R u62 (R u54 Z2792 54) 62),Z4316⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4807 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u54 Z1095 54),(R Z5698 u100 100),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u121 Z2115 121),Z7714,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3322⟩,⟨⟨(R u65 Z418 65),Z4965,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5859,Z1341,Z1341⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),Z3649⟩,⟨⟨Z652,(R Z5220 u124 124),Z652,Z652⟩,⟨Z1659,Z6886,Z1659,Z1659⟩,(R u116 Z2644 116),(R Z3988 u76 76)⟩,⟨⟨Z906,Z5389,Z906,Z906⟩,⟨Z1903,Z7260,Z1903,Z1903⟩,Z2859,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4750 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z968,Z5454,Z968,Z968⟩,⟨(R (R Z1975 u110 110) u118 118),Z7366,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u7 Z306 7),(R Z4859 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5759 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2200,Z3422⟩,⟨⟨Z486,(R Z5061 u100 100),Z486,Z486⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6744,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2426,Z3735⟩,⟨⟨(R u7 Z722 7),Z5271,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,Z6935,Z1744,Z1744⟩,(R u116 (R Z2715 u100 100) 116),Z4082⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4772 u76 76) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,Z5550,Z1002,Z1002⟩,⟨(R u71 Z2016 71),Z7475,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z332 71),(R Z4882 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1221,(R Z5805 u124 124),Z1221,Z1221⟩,(R Z2240 u111 111),Z3489⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5146 u124 124),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u94 Z1476 94),Z6794,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5301 u124 124),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1790,Z7044,Z1790,Z1790⟩,(R (R Z2769 u118 118) u125 125),Z4256⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4790 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,(R Z5665 u100 100),Z1072,Z1072⟩,⟨Z2072,Z7607,Z2072,Z2072⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4931,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5837 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2256,Z3591⟩,⟨⟨Z599,Z5189,Z599,Z599⟩,⟨Z1592,Z6852,Z1592,Z1592⟩,(R u116 Z2602 116),Z3880⟩,⟨⟨Z864,(R Z5357 u100 100),Z864,Z864⟩,⟨Z1831,Z7138,Z1831,Z1831⟩,Z2830,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4812 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1113 94),Z5711,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u121 Z2123 121),Z7772,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3337⟩,⟨⟨(R u65 Z427 65),Z5013,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5866 u124 124),Z1358,Z1358⟩,(R (R Z2320 u46 46) u61 61),Z3665⟩,⟨⟨Z663,(R Z5233 u124 124),Z663,Z663⟩,⟨(R u65 Z1689 65),Z6890,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2648 116),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z917,Z5397,Z917,Z917⟩,⟨Z1920,Z7273,Z1920,Z1920⟩,Z2864,(R Z4688 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4732 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5410 u124 124),Z943,Z943⟩,⟨Z1928,Z7295,Z1928,Z1928⟩,Z2873⟩,⟨⟨Z247,(R Z4825 u76 76),Z247,Z247⟩,⟨Z1129,(R Z5736 u124 124),Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7788 u111 111),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3357⟩,⟨⟨Z440,Z5036,Z440,Z440⟩,⟨Z1385,Z6713,Z1385,Z1385⟩,(R (R Z2347 u111 111) u125 125),Z3691⟩,⟨⟨(R u94 Z681 94),(R Z5254 u100 100),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u65 Z1700 65),Z6896,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2656,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4757 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z5495,Z973,Z973⟩,⟨(R u7 Z1986 7),Z7419,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z315 7),(R Z4864 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z5777 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2217,Z3430⟩,⟨⟨Z493,(R Z5071 u124 124),Z493,Z493⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6759,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R (R Z2477 u46 46) u64 64),Z3757⟩,⟨⟨(R u32 Z770 32),Z5279,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1758,Z6942,Z1758,Z1758⟩,(R u54 Z2722 54),Z4168⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4777 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1012 116),Z5574,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2042,Z7515,Z2042,Z2042⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4887 u76 76) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1232 u96 96),(R Z5816 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2245,Z3503⟩,⟨⟨(R u28 Z552 28),(R Z5163 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6811,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u121 Z2547 121),Z3840⟩,⟨⟨(R u1 Z823 1),(R Z5310 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u100 100),Z7060,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u62 (R u54 Z2780 54) 62),Z4284⟩⟩,⟨⟨⟨Z165,(R Z4795 u76 76),Z165,Z165⟩,⟨Z1077,(R Z5683 u100 100),Z1077,Z1077⟩,⟨(R Z2081 u100 100),Z7659,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z386,Z4946,Z386,Z386⟩,⟨(R u28 Z1290 28),(R Z5845 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2261,Z3618⟩,⟨⟨Z631,Z5208,Z631,Z631⟩,⟨(R (R Z1604 u79 79) u96 96),Z6864,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z2633,(R Z3927 u100 100)⟩,⟨⟨Z892,Z5375,Z892,Z892⟩,⟨Z1893,Z7169,Z1893,Z1893⟩,Z2850,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4736 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z948,Z5421,Z948,Z948⟩,⟨Z1951,Z7300,Z1951,Z1951⟩,Z2877⟩,⟨⟨Z288,(R (R Z4843 u76 76) u100 100),Z288,Z288⟩,⟨(R u7 Z1139 7),Z5742,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z7799,Z2171,Z2171⟩,Z3384⟩,⟨⟨Z456,Z5041,Z456,Z456⟩,⟨(R Z1389 u92 92),Z6719,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2407,Z3710⟩,⟨⟨(R u7 Z707 7),Z5260,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z6920,Z1712,Z1712⟩,Z2665,(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z4762 u76 76),Z35,Z35⟩,⟨(R u28 Z981 28),(R Z5506 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1993 7),Z7456,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z319 71),(R Z4870 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5794 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2225,Z3449⟩,⟨⟨Z514,Z5081,Z514,Z514⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6784,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R (R (R Z2501 u110 110) u111 111) u128 128),Z3763⟩,⟨⟨(R u32 Z774 32),Z5289,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1762 u100 100),Z7002,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2738,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4782 u76 76) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5584 u124 124),Z1032,Z1032⟩,⟨Z2053,Z7557,Z2053,Z2053⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z343 7),(R Z4893 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),Z5825,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2249,Z3519⟩,⟨⟨(R u28 Z558 28),Z5171,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6831,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2556,Z3859⟩,⟨⟨(R u65 Z847 65),Z5321,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z7071,Z1819,Z1819⟩,(R u62 (R u54 Z2787 54) 62),Z4300⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4799 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u54 Z1086 54),(R Z5694 u100 100),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u57 Z2089 57),Z7705,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3317⟩,⟨⟨(R u1 Z398 1),Z4952,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1320 94),Z5853,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R (R Z2291 u76 76) u124 124),Z3644⟩,⟨⟨(R Z649 u79 79),Z5216,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u32 Z1614 32),Z6880,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u116 Z2640 116),(R Z3979 u76 76)⟩,⟨⟨Z903,Z5383,Z903,Z903⟩,⟨Z1899,(R Z7199 u111 111),Z1899,Z1899⟩,Z2854,(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4747 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R Z5429 u124 124),Z961,Z961⟩,⟨(R (R Z1971 u110 110) u118 118),Z7337,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u116 Z2910 116)⟩,⟨⟨Z297,(R Z4853 u76 76),Z297,Z297⟩,⟨(R u7 Z1146 7),Z5754,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2187 u110 110) u122 122),Z3390⟩,⟨⟨Z473,(R Z5056 u124 124),Z473,Z473⟩,⟨Z1393,Z6732,Z1393,Z1393⟩,Z2417,Z3716⟩,⟨⟨(R u7 Z716 7),Z5265,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,Z6926,Z1726,Z1726⟩,(R u116 Z2705 116),Z4058⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4768 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z997,(R (R Z5530 u100 100) u124 124),Z997,Z997⟩,⟨(R u71 Z2007 71),Z7464,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z326 71),(R Z4876 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1205,(R Z5800 u124 124),Z1205,Z1205⟩,(R Z2237 u111 111),Z3456⟩,⟨⟨Z519,(R Z5113 u124 124),Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),Z6789,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2506 u110 110) u128 128),Z3787⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5298,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1773,Z7027,Z1773,Z1773⟩,Z2764,Z4240⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4787 u76 76) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1058,(R Z5659 u100 100),Z1058,Z1058⟩,⟨Z2059,Z7598,Z2059,Z2059⟩,Z3211⟩,⟨⟨(R u71 Z363 71),(R (R Z4903 u76 76) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R Z5833 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2253,Z3550⟩,⟨⟨Z564,(R Z5185 u124 124),Z564,Z564⟩,⟨(R u32 Z1560 32),Z6848,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u116 Z2589 116),Z3866⟩,⟨⟨(R u65 Z854 65),(R Z5352 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z7076,Z1825,Z1825⟩,Z2825,Z4348⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4809 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5701 u100 100),Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z7723,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3323⟩,⟨⟨(R u65 Z421 65),Z4978,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1346 28),(R Z5860 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2295,Z3651⟩,⟨⟨Z653,Z5221,Z653,Z653⟩,⟨(R u1 Z1663 1),Z6887,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2645 116),(R Z3990 u76 76)⟩,⟨⟨Z910,Z5390,Z910,Z910⟩,⟨Z1905,Z7261,Z1905,Z1905⟩,Z2860,(R Z4616 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4751 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z5458,Z969,Z969⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7392 u111 111),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z308 7),(R Z4860 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),Z5768,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2206,Z3424⟩,⟨⟨(R Z487 u76 76),Z5063,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6749,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2427,Z3737⟩,⟨⟨(R u7 Z723 7),Z5273,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z6937,Z1746,Z1746⟩,(R (R u116 (R Z2716 u100 100) 116) u124 124),Z4084⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4773 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1003 116),Z5553,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u71 Z2019 71),Z7479,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4883 u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1227,Z5807,Z1227,Z1227⟩,(R Z2241 u111 111),Z3495⟩,⟨⟨(R Z543 u76 76),Z5153,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1485,Z6795,Z1485,Z1485⟩,(R u121 Z2538 121),Z3824⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z5302,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1791,Z7049,Z1791,Z1791⟩,(R (R Z2770 u118 118) u125 125),(R Z4268 u100 100)⟩⟩,⟨⟨⟨Z156,(R Z4791 u76 76),Z156,Z156⟩,⟨Z1073,(R (R Z5670 u100 100) u124 124),Z1073,Z1073⟩,⟨Z2076,Z7613,Z2076,Z2076⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4934,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),Z5839,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2257,Z3593⟩,⟨⟨Z609,(R Z5190 u124 124),Z609,Z609⟩,⟨Z1597,(R Z6853 u111 111),Z1597,Z1597⟩,(R (R Z2611 u118 118) u122 122),Z3881⟩,⟨⟨Z877,(R Z5360 u100 100),Z877,Z877⟩,⟨Z1833,Z7140,Z1833,Z1833⟩,Z2836,Z4368⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4815 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z5715 u124 124),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z7777,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3351⟩,⟨⟨(R u65 Z428 65),Z5016,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R Z5868 u124 124),Z1378,Z1378⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3666⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5234,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6892,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2649 116),(R Z4008 u76 76)⟩,⟨⟨Z938,Z5398,Z938,Z938⟩,⟨Z1921,Z7283,Z1921,Z1921⟩,Z2865,(R Z4704 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23582 ok23582)
