import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s42826 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 1071965570347876394) (lf 90117)) (node (lf 125906229436549) (lf 16643981352) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 137997836746760) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 6494001586253917896712) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 136348770959400) (lf 1155211) (lf 1155211)) (node (lf 1062946280693858444) (lf 1116991671688183860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 1103489670912180246) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 7231952416195958210572) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 1080990363735162982) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 9150593969139103825978) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 134701180911652) (lf 122610110881991) (lf 122610110881991)) (node (lf 3219847) (lf 7969903249436533407766) (lf 3219847) (lf 3219847))) (node (node (lf 10404368996933625331722) (lf 8634112140179386712092) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12685107357) (lf 131955757547606) (lf 12685107357) (lf 12685107357)) (node (lf 123160269340830) (lf 138001057972280) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457325) (lf 909834881834975264) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138823) (lf 3441003) (lf 8191264197013148352568) (lf 1138823)) (node (lf 10847144912193109426215) (lf 9150539918246993887276) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 13356277897) (lf 137998104870924) (lf 13356277897) (lf 13356277897)) (node (lf 1630363545429098570) (lf 7305577262904345001996) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293049477) (lf 12080021515) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 837769592289312822) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 137999044395034) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056403) (lf 693635709294297108) (lf 2056403) (lf 2056403))) (node (node (lf 14295408787) (lf 774704900767809564) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 13690945612) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 1130511269750145062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 6493992588950267789338) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 1008905279020367912) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292335) (lf 9150612004428334268512) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095064) (lf 1103492972534120516) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326265) (lf 828752495148089380) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 8781650087062056714310) (lf 1409392645)) (node (lf 31339370061861) (lf 9150611975841031946284) (lf 31339370061861) (lf 31339370061861)) (node (lf 99739700883462732043010058) (lf 1130488178797658132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 6493947545257412608012) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 1116994971498381370) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 117659958689846) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 137999849668640) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 738671708118220820) (lf 7986667575) (lf 7986667575))) (node (node (lf 1252047979033059346) (lf 7527091322972686172188) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9076653869361651826838) (lf 9150548947436481200212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 138001460477994) (lf 16711885015) (lf 16711885015)) (node (lf 3227927) (lf 7305703371390492999706) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 102260621656104) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 8855491124144743727206) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1103512763877933126) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 855775192826593318) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 1008892087766876188) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 9150422829054728552500) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 137998642053140) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 76971182915596) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957261) (lf 123154631229530) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 138003608223776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056413) (lf 6789149499130388987926) (lf 2056413) (lf 2056413))) (node (node (lf 12416360585) (lf 8412670146501176623132) (lf 12416360585) (lf 12416360585)) (node (lf 2039993) (lf 136353669906516) (lf 2039993) (lf 2039993)) (node (lf 15101304989) (lf 1103492971191943216) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 972862187813601306) (lf 3211559) (lf 3211559))) (node (node (lf 15235080355) (lf 14362001448) (lf 15235080355) (lf 15235080355)) (node (lf 11953940565911115702276) (lf 1103473177297993736) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 65427854647335) (lf 1103512765085892696) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375445) (lf 8781505954281794551846) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 891809488611885104) (lf 155659)) (node (lf 1026919682161262724) (lf 8855247897879028072492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1468229559387799623) (lf 1103512759717183496) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16175128805) (lf 6789194527430081380360) (lf 16175128805) (lf 16175128805))) (node (node (lf 24740152582149) (lf 837764098019508268) (lf 24740152582149) (lf 24740152582149)) (node (lf 1433647) (lf 9150593965840568942644) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1130514567211335702) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 8781478918390379118604) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1080992562758418538) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 8634112156672061128762) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631495) (lf 1130525563267301412) (lf 122609976631495) (lf 122609976631495)) (node (lf 3285391) (lf 1071939182068891670) (lf 3285391) (lf 3285391))) (node (node (lf 102815008792731) (lf 131951865233436) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058221) (lf 1080987063388209242) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1103512762938409016) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 1071965570347876384) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3309935) (lf 7969903274725300846660) (lf 1204363)) (node (lf 127005875364007) (lf 8412679162496524402732) (lf 127005875364007) (lf 127005875364007)) (node (lf 1777861) (lf 1130504670935449612) (lf 1777861) (lf 1777861)) (node (lf 9224444023324234498250) (lf 8191020978444014092300) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7526974222789667537028) (lf 954863185889493046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 9150422830154240180278) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 1103489671180615706) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1728691) (lf 738671705165398036) (lf 1728691) (lf 1728691))) (node (node (lf 14295474325) (lf 1026906483658653724) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669463) (lf 9150593979034708475980) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 1130514568285077542) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326221) (lf 6789149501329412243482) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 1116991671687872552) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819341497) (lf 126458870415456) (lf 12819341497) (lf 12819341497)) (node (lf 15101296856) (lf 1103500669115629636) (lf 15101296856) (lf 15101296856)) (node (lf 3162431) (lf 7010555471708161441828) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 8781623067663315697738) (lf 9463472261)) (node (lf 10920724719606218145828) (lf 131952938975276) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 113813212455107) (lf 1130493676355878932) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856929895) (lf 7453178237092054122508) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695883) (lf 1053954472319729740) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 8486511180285328752694) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 138000520839200) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 909808493958610964) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282224791) (lf 100066027552796) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136309) (lf 8412724220483030745172) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777877) (lf 138002265882666) (lf 1777877) (lf 1777877)) (node (lf 3162395) (lf 7453313352777456877594) (lf 3162395) (lf 3162395))) (node (node (lf 1297089471455658000) (lf 1008918473160097832) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 13624729795) (lf 131957099724906) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1103500669518282826) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 6789194543922755797030) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188972292932182020) (lf 10470121500) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 26941055082509) (lf 9150503893848021368884) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 1130534358286712852) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855513644349823500462) (lf 6493992581253686394892) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288604689) (lf 136348770959450) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 8855392020763685584954) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 134701180600356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007229) (lf 999881586956910614) (lf 2007229) (lf 2007229))) (node (node (lf 101165137297544) (lf 9150548916650155622428) (lf 101165137297544) (lf 101165137297544)) (node (lf 1414164371814629418) (lf 14362034262) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008927826794610844) (lf 1103500667773452336) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326247) (lf 8781623041275036631066) (lf 3326247) (lf 3326247))) (node (node (lf 55528894275619) (lf 737320) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289283) (lf 1103478674856214536) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911075) (lf 630578717441228808) (lf 16040911075) (lf 16040911075)) (node (lf 3539285) (lf 8781559997477323096102) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 1071953475720052784) (lf 548883)) (node (lf 30239321546787) (lf 9150404810258172526636) (lf 30239321546787) (lf 30239321546787)) (node (lf 15503777987) (lf 1130485979237498892) (lf 15503777987) (lf 15503777987)) (node (lf 1974501) (lf 666609712812425228) (lf 1974501) (lf 1974501))) (node (node (lf 42334217674757) (lf 1116987274916986924) (lf 42334217674757) (lf 42334217674757)) (node (lf 7449485359) (lf 125356405981236) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1130522263792844822) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 972854491232206860) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 15704612970) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 128655343566906) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976533143) (lf 137999849701414) (lf 122609976533143) (lf 122609976533143)) (node (lf 3547567) (lf 747682203089240090) (lf 3547567) (lf 3547567))) (node (node (lf 837756402579759242) (lf 1008900880973791272) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 34638576148527) (lf 15301640282) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338129) (lf 1130512370872401982) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 130849266335776) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3391859) (lf 8781623064364780814404) (lf 1597587)) (node (lf 1035927981531652230) (lf 1116987273641672748) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118760544960648) (lf 134699570298892) (lf 118760544960648) (lf 118760544960648)) (node (lf 1126030764498763978) (lf 7231799293808627335180) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 385041) (lf 1080963975456096310) (lf 385041) (lf 385041)) (node (lf 62125695639569) (lf 8486457137089800208438) (lf 62125695639569) (lf 62125695639569)) (node (lf 5839167571) (lf 134700509823002) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 855765297221861396) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 774704903854850076) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 126457528238156) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248956297300) (lf 1130522264866586662) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3260687) (lf 828746997589950490) (lf 3260687) (lf 3260687))) (node (node (lf 990895282651873428) (lf 963870381587218472) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12752224440) (lf 131956428636256) (lf 12752224440) (lf 12752224440)) (node (lf 7181492323) (lf 1130534361507938372) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 7969822192339821985828) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 85771235426332) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 7896026217641687826484) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634004080183119200394) (lf 1103478675661520916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076833871) (lf 738667307118886924) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433759) (lf 963886877818667092) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 8486529194683838267446) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 134703328296992) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147481) (lf 693636808805924886) (lf 8121147481) (lf 8121147481))) (node (node (lf 118209782145171) (lf 918820091930968092) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 123159530176596) (lf 12416639157) (lf 12416639157)) (node (lf 2040025) (lf 138003608223786) (lf 2040025) (lf 2040025)) (node (lf 3490077) (lf 7305793443383040573466) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 1008922871206674472) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 1103463281693196296) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 134704670638160) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342667) (lf 7453313359374526644262) (lf 3342667) (lf 3342667)))) (node (node (node (lf 145138219352073) (lf 102263909990440) (lf 145138219352073) (lf 145138219352073)) (node (lf 103915728511141) (lf 8486457135990288580660) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472097464516) (lf 1103472078725873686) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 747674506776330252) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 1080987065200279648) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 8265105217603160948794) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 1103483074781839396) (lf 48934106488855) (lf 48934106488855)) (node (lf 1126034063100707004) (lf 8191210135125922136086) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 118759605059720) (lf 10469720092) (lf 118759605059720) (lf 118759605059720)) (node (lf 1126004373065261234) (lf 9150593984532266614870) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12913153249393756520526) (lf 1103512762401538096) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162411) (lf 972867685371379744) (lf 3162411) (lf 3162411))) (node (node (lf 55528894308389) (lf 15033172008) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369674949) (lf 1103486371437723656) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 6493920521460625080328) (lf 16040911047) (lf 16040911047)) (node (lf 3227993) (lf 882806686598234154) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 8191210153817619808312) (lf 1138821)) (node (lf 56628540203047) (lf 102266124582956) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 137998104789004) (lf 127008023044291) (lf 127008023044291)) (node (lf 1925227) (lf 6493920523659648335884) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 98965375369268) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 9150666023434607001652) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 134700509429786) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 5682272796012252938260) (lf 2023651) (lf 2023651))) (node (node (lf 10182836931262867980292) (lf 16107266160) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104703966975552176150) (lf 9150539935839179931724) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 1130504672680280102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 855768595756744730) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 11543085096) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432179320012849198) (lf 15704342618) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332287299617) (lf 1130525565012131902) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 6789149506826970382372) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3539315) (lf 972886377069412422) (lf 872488965)) (node (lf 22542605918217) (lf 9150593961442522431532) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829040083011) (lf 1103512759985618956) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906726061) (lf 8191029985643268849676) (lf 15906726061) (lf 15906726061))) (node (node (lf 1216014783430656010) (lf 102263910252602) (lf 1216014783430656010) (lf 1216014783430656010)) (node (lf 11216124826914795094032) (lf 8265105215404137693238) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586627) (lf 1130534358689366042) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 6789140490831622602772) (lf 8121147479) (lf 8121147479))) (node (node (lf 152835740327954) (lf 8264952078723155656732) (lf 152835740327954) (lf 152835740327954)) (node (lf 7010591510958326464662) (lf 136353133035596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 1130534359494672422) (lf 14564384981) (lf 14564384981)) (node (lf 3195157) (lf 84667764391962) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 1080963973643681832) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 128658162139236) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1103500669249847366) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 999889283538616356) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 837755301926486044) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 8855256909476329340980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1103490770289606676) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 855760899175350284) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187857) (lf 1008923970718318603) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 126456051843126) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530389) (lf 16442327072) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521802424) (lf 82468741054486) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563860629) (lf 9150503880653881835548) (lf 14563860629) (lf 14563860629)) (node (lf 16711622839) (lf 9150639019429028773972) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224209946) (lf 1103489672657010736) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244321) (lf 891797393983979546) (lf 3244321) (lf 3244321))) (node (node (lf 11208532131) (lf 117653784674344) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128261) (lf 134699301470216) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074083391570215076) (lf 134706147213392) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244369) (lf 8781478932684030279718) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106507) (lf 125353654517800) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 8265105214304626065460) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1130500273559961622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 828739301008556044) (lf 16175194289) (lf 16175194289))) (node (node (lf 1543675923) (lf 1053967666459263076) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1053944574500356154) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1103489671851704356) (lf 52232641372183) (lf 52232641372183)) (node (lf 211114286514272) (lf 7969876227838769135638) (lf 211114286514272) (lf 211114286514272))) (node (node (lf 50029725442067) (lf 9150593952646429409308) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998078618) (lf 9150621006130030886998) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025162959) (lf 1103490772705525816) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 91264834125856) (lf 3309867) (lf 3309867))) (node (node (lf 125906229436579) (lf 15435874344) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289221) (lf 1130512367248523272) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 6493992579054663139336) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 1071957873766367274) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 118753162035242) (lf 155653)) (node (lf 810742502000967812) (lf 6715425585324827770924) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1468220762757849154) (lf 1103500665089097736) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 131407143297191) (lf 6789149491433807593480) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 327691) (lf 1269899) (lf 1269899)) (node (lf 1062952877965025420) (lf 12080332852) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376005711) (lf 1130511268676403222) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 7453313345080875483148) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1117019160754192486) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 123157785346106) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 137999715794980) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227907) (lf 8191264178321450680342) (lf 3227907) (lf 3227907))) (node (node (lf 10404369013426366930954) (lf 126454307012636) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548469) (lf 136353804124246) (lf 1548469) (lf 1548469)) (node (lf 123160269275294) (lf 1103500668310323256) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522861) (lf 107757508788256) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204359) (lf 3457387) (lf 8781623061066245931070) (lf 1204359)) (node (lf 10847144912193109418018) (lf 116559775957036) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1777863) (lf 1103478675124649996) (lf 1777863) (lf 1777863)) (node (lf 1630363545429098538) (lf 7453151215494289850380) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112710479093893) (lf 12080734260) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 8412553067204515938358) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418129) (lf 1130500273828397082) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056371) (lf 6789095454835348815892) (lf 2056371) (lf 2056371))) (node (node (lf 117110136283283) (lf 810733698323644444) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 8412724216084984234060) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1103490771497566246) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 6789140494130157486106) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 1026919677798285352) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292319) (lf 125359358771296) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095064) (lf 1130514570298343492) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359035) (lf 855774093314965540) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 972888576092667978) (lf 4630618117)) (node (lf 26940786647049) (lf 125355869110316) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 134700106776596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 6789095450437302304780) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 12482723851) (lf 1695889) (lf 1695889)) (node (lf 16174686381) (lf 1053942375477100598) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 16442015776) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 7969732111551181389844) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546515) (lf 8633895967397272535068) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 117661971955796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 134703328297002) (lf 15101272277) (lf 15101272277)) (node (lf 3277079) (lf 792718202181648410) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 1008908577555300392) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 128658296356966) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 1130534361642156102) (lf 15772442819) (lf 15772442819)) (node (lf 3260743) (lf 909818389160345638) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 1053928084040663068) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 102266661453876) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 1103500665894404116) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994799) (lf 972854491231813644) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731785) (lf 125353654517850) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 8486421110491804434490) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 138004682096672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056381) (lf 7010510428015306260502) (lf 2056381) (lf 2056381))) (node (node (lf 14563844233) (lf 9150539909450900865052) (lf 14563844233) (lf 14563844233)) (node (lf 1531963) (lf 1008923970718351446) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 1130514568956166192) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 999883785980477466) (lf 3227943) (lf 3227943))) (node (node (lf 1017911383462019235) (lf 123151745499176) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13758931139) (lf 1130494775062216712) (lf 13758931139) (lf 13758931139)) (node (lf 13208400242012121219142) (lf 1130534362850115672) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391829) (lf 8191237165519779430438) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 7969885249331675054128) (lf 286731)) (node (lf 8412526040113556504708) (lf 9150395803058917769260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504854511682) (lf 1130534357481406472) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892581) (lf 7453313342881852227592) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 954857688331354156) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719403) (lf 123157382692916) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 134700241387542) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 891789697402585100) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 1117021359777448042) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 8855473085556978401338) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631447) (lf 1103512761596231716) (lf 122609976631447) (lf 122609976631447)) (node (lf 3318163) (lf 8191327228716233981974) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 136349911810076) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058205) (lf 1117015860944044122) (lf 12685058205) (lf 12685058205)) (node (lf 53332690018385) (lf 1130534360702631992) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326257) (lf 111056043720736) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335435) (lf 3342703) (lf 972885277557784644) (lf 1335435)) (node (lf 819750800901554310) (lf 9150548925446248644652) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564237449) (lf 1130507969470382092) (lf 14564237449) (lf 14564237449)) (node (lf 1126030764565946594) (lf 8781316788803793485836) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7527046280383705464964) (lf 100064886997046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176731410598) (lf 102266795671606) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12396716473473078771728) (lf 1130511268944838682) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9224480056518695862450) (lf 747678904554356756) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925125) (lf 1116978477548240924) (lf 12147925125) (lf 12147925125)) (node (lf 105015642841255) (lf 123158993305676) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 134701315129382) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 7305658335394219212826) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 12080021544) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819308721) (lf 8855491120846208843872) (lf 12819308721) (lf 12819308721)) (node (lf 1859683) (lf 1103503967650562116) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 792723699739787300) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 999917870841004112) (lf 10000343173)) (node (lf 10920724719606218145800) (lf 136350985551916) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 129206509478091) (lf 1103473178103300116) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856929871) (lf 693631313797922828) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302663) (lf 1117004867103031372) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 8855446061760190873654) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 134702522892320) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 8781559987581718446100) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429708439) (lf 837755298638151708) (lf 14429708439) (lf 14429708439)) (node (lf 66524279136297) (lf 8486511196778003169364) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885013) (lf 16844980266) (lf 16711885013) (lf 16711885013)) (node (lf 3195163) (lf 7969822186842263846938) (lf 3195163) (lf 3195163))) (node (node (lf 1297089471455658000) (lf 1117004865827602472) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14161600707) (lf 136355146301546) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542276) (lf 1130522267282505802) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195211) (lf 7010591501604692099110) (lf 3195211) (lf 3195211)))) (node (node (node (lf 145136608681988) (lf 94560953106443) (lf 145136608681988) (lf 145136608681988)) (node (lf 1351106279510458404) (lf 112162266251316) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871693) (lf 1130488178931875862) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913600174) (lf 6789140486433576091660) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5436088337) (lf 1106010) (lf 5436088337) (lf 5436088337)) (node (lf 1387139475112869924) (lf 9150539925943575281722) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1761367) (lf 137999715483684) (lf 1761367) (lf 1761367)) (node (lf 1941725) (lf 792716003158392854) (lf 1941725) (lf 1941725))) (node (node (lf 118757323341960) (lf 117658213859356) (lf 118757323341960) (lf 118757323341960)) (node (lf 1414164371814629402) (lf 8412724221582542372950) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 1130522265537675312) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 747687700647411744) (lf 3408169) (lf 3408169))) (node (node (lf 29140078370853) (lf 1026943867054456872) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182403) (lf 1130500272620437512) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007367) (lf 5682263782215928414216) (lf 15504007367) (lf 15504007367)) (node (lf 3408215) (lf 999890383050244134) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 8191327243009885143088) (lf 548899)) (node (lf 30239724216359) (lf 100067101294636) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430101703) (lf 1103466580496564236) (lf 14430101703) (lf 14430101703)) (node (lf 2040037) (lf 6051198665889813790732) (lf 2040037) (lf 2040037))) (node (node (lf 42334217805837) (lf 11543863340) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 126455917625396) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1103503964563554326) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 999876089399083020) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 1117024658312331376) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 131953878499386) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068439) (lf 1103478676869480486) (lf 135804653068439) (lf 135804653068439)) (node (lf 3383707) (lf 84665214173210) (lf 3383707) (lf 3383707))) (node (node (lf 837755303000948874) (lf 1053936877918584872) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1432179320012849198) (lf 1053968763756265562) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332689952801) (lf 1130514569895690302) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 1071975465952673824) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3424627) (lf 909835981749305414) (lf 1597603)) (node (lf 8486322024707295297670) (lf 11543461932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 137998105182220) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 7305586270103599759372) (lf 16175177963) (lf 16175177963))) (node (node (lf 647185) (lf 1116992772475125814) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 9150539923744552026166) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 137999044706330) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 972858889278324756) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283269) (lf 8412490002516081475612) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 128656551526476) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509781) (lf 1103503965637296166) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293455) (lf 855768595756826650) (lf 3293455) (lf 3293455))) (node (node (lf 990895282651873420) (lf 100061598367784) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12752224432) (lf 136354475212896) (lf 12752224432) (lf 12752224432)) (node (lf 6913024035) (lf 1130514570432561222) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 8191183121224739258404) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 774704907143184412) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 8264961099116549947444) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053955576194228362) (lf 1130500273425743892) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 110620845065368920025317422) (lf 747674506507845644) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695903) (lf 116557561413716) (lf 1695903) (lf 1695903)) (node (lf 3691405347) (lf 125356540198966) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522515988) (lf 134703462531104) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8120901689) (lf 693636811356061718) (lf 8120901689) (lf 8120901689))) (node (node (lf 7896026205551422750854) (lf 8265060165114212745244) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 9150611997831264501844) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 138004682096682) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 882790194729222170) (lf 3522845) (lf 3522845))) (node (node (lf 2617548835) (lf 1026937269984591912) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 1103464381204840456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848296484) (lf 138003205521488) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457357) (lf 828753596270444582) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122437) (lf 112159514787880) (lf 1122437) (lf 1122437)) (node (lf 97318390243469) (lf 8855392017465150701620) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 1130493676490096662) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211025) (lf 6789149493632830849036) (lf 7584211025) (lf 7584211025))) (node (node (lf 11879456905) (lf 15033491552) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112755220) (lf 9150548933142830039098) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232641470535) (lf 1130504672546062372) (lf 52232641470535) (lf 52232641470535)) (node (lf 991345) (lf 7305793441184017317910) (lf 991345) (lf 991345))) (node (node (lf 118759605043336) (lf 8412724189696705167388) (lf 118759605043336) (lf 118759605043336)) (node (lf 9224227824150620029082) (lf 123159664394326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1576312652513886286) (lf 1130534360165761072) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3195179) (lf 999889283538255904) (lf 3195179) (lf 3195179))) (node (node (lf 55528894341157) (lf 1053967664244621352) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295801989) (lf 1130507969201946632) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 675614713715015688) (lf 16040911015) (lf 16040911015)) (node (lf 3277145) (lf 909828284765110314) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 7453367412465659838520) (lf 1204357)) (node (lf 10846928735012546469922) (lf 112161729380396) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8486466157489704943750) (lf 1103472078054785036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076801067) (lf 6789068428839538032652) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 95118293082253) (lf 1008905281906409524) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 131953475846196) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 137999044313114) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 693635708623208468) (lf 2023635) (lf 2023635))) (node (node (lf 10182981046450943836164) (lf 16644104312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 116561923440716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 1103486373450989606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 891797393312579610) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 918833285130780712) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325111) (lf 16107044954) (lf 12819325111) (lf 12819325111)) (node (lf 6510288929) (lf 1130534361105285182) (lf 6510288929) (lf 6510288929)) (node (lf 3408183) (lf 7010510435711887654948) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 999907975236288582) (lf 1409359877)) (node (lf 31339370061863) (lf 123156845821996) (lf 31339370061863) (lf 31339370061863)) (node (lf 58829979623499) (lf 1130534357749841932) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177957) (lf 6051225687487578062860) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187979) (lf 1008908580441292858) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 8412679167994082541622) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 134701180551200) (lf 6107586579) (lf 6107586579)) (node (lf 8121147447) (lf 7231862348601457147924) (lf 8121147447) (lf 8121147447))) (node (node (lf 152837887811602) (lf 8412526031313100505116) (lf 152837887811602) (lf 152837887811602)) (node (lf 9076653869361651925158) (lf 8265105231896812109908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 134701985955882) (lf 15101272279) (lf 15101272279)) (node (lf 3227925) (lf 972862187813290010) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 1116992771199516712) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 9150666049822886068324) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1130522267014070342) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 8191327236412815376420) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 918820095219302428) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 9150404814656219037748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 1130512368053829652) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090855) (lf 882782497342226444) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1140957193) (lf 1008923973604081750) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 9150639002936354357302) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 16844980256) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056427) (lf 972859988789952534) (lf 2056427) (lf 2056427))) (node (node (lf 12416376969) (lf 112160655638556) (lf 12416376969) (lf 12416376969)) (node (lf 1515701) (lf 128657088397396) (lf 1515701) (lf 1515701)) (node (lf 1558295504352788506) (lf 1130511270421233712) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 7969885237237047148570) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 1008923970718318632) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 137997836353544) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 138004682096720) (lf 1892455) (lf 1892455)) (node (lf 3260753) (lf 7305766428382346068006) (lf 3260753) (lf 3260753)))) (node (node (node (lf 221195) (lf 126453166161960) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 8412679166894570913844) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 1103483073842315286) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177905) (lf 891789696731267084) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812111379) (lf 1117018061242564708) (lf 1812111379) (lf 1812111379)) (node (lf 103915996881045) (lf 1080966172667232314) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 1103490771363348516) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 7453376400973216923670) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 123155772080156) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548475) (lf 126458199326806) (lf 1548475) (lf 1548475)) (node (lf 123710025162911) (lf 1130512370469748792) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375405) (lf 891809487940616224) (lf 3375405) (lf 3375405))) (node (node (lf 99517413499013) (lf 1117021358502264872) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 1103492968507588616) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 6789140484234552836104) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440987) (lf 891820483057057834) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 1071975465952673834) (lf 286725)) (node (lf 1026919682631049378) (lf 7896017206044386557996) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1468229558850871362) (lf 1103503963624030216) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 135805189808295) (lf 792708304429465608) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1663115) (lf 1138728) (lf 1663115) (lf 1663115)) (node (lf 1062952877763625100) (lf 8412724202890844700724) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449747535) (lf 1103490770423824406) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 828739302619283468) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 15435874315) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 9150611983537613340730) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1103500666968145956) (lf 135804250415303) (lf 135804250415303)) (node (lf 3252619) (lf 972859988790345750) (lf 3252619) (lf 3252619))) (node (node (lf 10404369013426299748362) (lf 9150638988642703196188) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1548461) (lf 1026943867054456922) (lf 1548461) (lf 1548461)) (node (lf 1008928926440472734) (lf 1103503966845255736) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178801) (lf 1071964470836232224) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 3211631) (lf 891820483728162884) (lf 1335431)) (node (lf 127005338427555) (lf 963864884297777196) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564253833) (lf 1130500272888872972) (lf 14564253833) (lf 14564253833)) (node (lf 1630361895557480490) (lf 666609716033650700) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552966797) (lf 837769595577647158) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 8486340043499488362550) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 1130504671874973722) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859795) (lf 7010456383720266088468) (lf 1859795) (lf 1859795))) (node (node (lf 10537312389) (lf 819740897712603164) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 8634085144969901506636) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 1130512369261789222) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 7231862351899992031258) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 1053941275965161512) (lf 121506572230805) (lf 121506572230805)) (node (lf 105015911309487) (lf 8855473106447699329120) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101313244) (lf 134703328395332) (lf 15101313244) (lf 15101313244)) (node (lf 3440955) (lf 909817289648717860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 999910174259544138) (lf 4630683653)) (node (lf 31338833158153) (lf 126455380754476) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291233317385855918090) (lf 137998641659924) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 7010456379322219577356) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 12483387450) (lf 1302667) (lf 1302667)) (node (lf 16174686353) (lf 1080963973643976758) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 16844668960) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 6494001592850987663380) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 8855256896282189807644) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 1117009263874228308) (lf 1515577) (lf 1515577)) (node (lf 136904298930389) (lf 138001863180330) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 7969786158045244817434) (lf 3293463) (lf 3293463))) (node (node (lf 999903581552459926) (lf 1116994970222805032) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161584323) (lf 131956831289446) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 134703731048522) (lf 15772442787) (lf 15772442787)) (node (lf 3293511) (lf 91264834158630) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 1080949681804935196) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 8486421107193269551156) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 1103503964429336596) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080995317913796814) (lf 1071933684510359564) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3288473609) (lf 128652189450330) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 9150503897146556252218) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 1103473179177041956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007277) (lf 7969741119849947774998) (lf 2007277) (lf 2007277))) (node (node (lf 14564139157) (lf 116558702215196) (lf 14564139157) (lf 14564139157)) (node (lf 34638576115755) (lf 1053959967663145046) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832803997) (lf 134701986218032) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 1071941381092147226) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 128649974726696) (lf 1351717) (lf 1351717)) (node (lf 14295802051) (lf 134699301552136) (lf 14295802051) (lf 14295802051)) (node (lf 13208400242012121219110) (lf 1130534363252768862) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473749) (lf 8191246172719034187814) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 8191246178216592326704) (lf 548875)) (node (lf 1026919682631049348) (lf 98967589650476) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13893165251) (lf 1103463281961631756) (lf 13893165251) (lf 13893165251)) (node (lf 1974503) (lf 5534689831825006821388) (lf 1974503) (lf 1974503))) (node (node (lf 42334217707533) (lf 94567328858156) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719399) (lf 8855464075059188760628) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 137998776270870) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 8781541968785162420236) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 15704580202) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 126456320278586) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 1130534359360454692) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 8781650060673777647638) (lf 3326211) (lf 3326211))) (node (node (lf 6862900449933387776138) (lf 810742494416699432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12684992669) (lf 15033172058) (lf 12684992669) (lf 12684992669)) (node (lf 6510338137) (lf 1103489673596534846) (lf 6510338137) (lf 6510338137)) (node (lf 3375413) (lf 1071967769371164704) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3482023) (lf 999906875724660804) (lf 1597579)) (node (lf 1035923583015338118) (lf 117659287601196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613961) (lf 1130512367516958732) (lf 1613961) (lf 1613961)) (node (lf 1126030764565946570) (lf 5682272791614206427148) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 7527046286980976582794) (lf 1008906381418037302) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 112162400469046) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078755344) (lf 1130512368456482842) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2040053) (lf 81366679289876) (lf 2040053) (lf 2040053))) (node (node (lf 14295408773) (lf 10469310492) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 9150611993433217990732) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549291054346977364) (lf 137999850012710) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3211535) (lf 8191102050933888303130) (lf 3211535) (lf 3211535))) (node (node (lf 846763051944411276) (lf 918834384642424872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685090993) (lf 128657893703776) (lf 12685090993) (lf 12685090993)) (node (lf 6913040483) (lf 1130525565414785092) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 7231952429390097743908) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 1071975465952673872) (lf 11074084997)) (node (lf 10920724719606218129416) (lf 7527091336166825705524) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 129206375243971) (lf 1130494775867523092) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929839) (lf 7969687071156861091852) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433735) (lf 13691347020) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 9150593966940080570422) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 138001057775648) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 693636808134836246) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 8855274910680699322396) (lf 14429905047) (lf 14429905047)) (node (lf 66524279119913) (lf 8855446078252865290324) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843417) (lf 134704670638122) (lf 1843417) (lf 1843417)) (node (lf 3244315) (lf 8191183115727181119514) (lf 3244315) (lf 3244315))) (node (node (lf 158336117121040) (lf 13690830888) (lf 158336117121040) (lf 158336117121040)) (node (lf 15235342531) (lf 136355548954736) (lf 15235342531) (lf 15235342531)) (node (lf 195719848542244) (lf 1130525565817438282) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244363) (lf 7231952430489609371686) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188972292932182020) (lf 98965375057960) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1351104630041640972) (lf 7896161325630509187124) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793800333) (lf 134700240994326) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317645164718) (lf 7010501415318493364236) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436219409) (lf 1138778) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112869908) (lf 116560715481146) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775721031) (lf 1103478676735262756) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941693) (lf 8191147084731138834454) (lf 1941693) (lf 1941693))) (node (node (lf 118759605059732) (lf 1035913683048022044) (lf 118759605059732) (lf 118759605059732)) (node (lf 1414162721943142426) (lf 8634085150467459645526) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 1103503966308384816) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 90162772344864) (lf 3457321) (lf 3457321))) (node (node (lf 24741763391493) (lf 1035951066443415592) (lf 24741763391493) (lf 24741763391493)) (node (lf 14295867589) (lf 1103483072902791176) (lf 14295867589) (lf 14295867589)) (node (lf 15504007335) (lf 6051198663690790535176) (lf 15504007335) (lf 15504007335)) (node (lf 3178841) (lf 828759092217905194) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 9518817198302440800260) (lf 3539301) (lf 8781623053369664536624) (lf 9518817198302440800260)) (node (lf 56628003282983) (lf 837764094731173932) (lf 56628003282983) (lf 56628003282983)) (node (lf 15503843527) (lf 1130488178260787212) (lf 15503843527) (lf 15503843527)) (node (lf 2040049) (lf 6124985642184786214924) (lf 2040049) (lf 2040049))) (node (node (lf 80999653353768227677749252) (lf 819754097556504628) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 9150639001836842729524) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1130525562327777302) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 1071933684510752780) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 16107233392) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 136351925076026) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1130500274633703462) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 792718200034033690) (lf 3178761) (lf 3178761))) (node (node (lf 837756402512576650) (lf 1080958476085461032) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 174826577149998) (lf 15435874394) (lf 174826577149998) (lf 174826577149998)) (node (lf 6510338081) (lf 138001460625470) (lf 6510338081) (lf 6510338081)) (node (lf 3506485) (lf 747687700915863588) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 8191264204709729747014) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 8412724198492798189612) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 1103500665357533196) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726117) (lf 7453160222693544607756) (lf 15906726117) (lf 15906726117))) (node (node (lf 385035) (lf 12214951990) (lf 385035) (lf 385035)) (node (lf 91882494582086001678942224) (lf 116560447045686) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5704933395) (lf 1130522264061280282) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 6125057704176870785044) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 9150359765465805717532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 9150666036628746534988) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384981) (lf 1130525563401519142) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 891797393312661530) (lf 3326223) (lf 3326223))) (node (node (lf 8117414155484147122316) (lf 1008906378532012072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12752191664) (lf 126459138850916) (lf 12752191664) (lf 12752191664)) (node (lf 15504023779) (lf 134703462613062) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 7969903257133114802212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 810733704162213916) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 8412535051706494795828) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053954476615417994) (lf 1130507970007253012) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13503521126143666798638) (lf 76968632778764) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1695919) (lf 1008922874092453972) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 8634112154473037873206) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 138001997414432) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1693419988264353848) (lf 8191048005539336503318) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10134659209) (lf 8486421093999130017820) (lf 10134659209) (lf 10134659209)) (node (lf 1515703) (lf 125358553464916) (lf 1515703) (lf 1515703)) (node (lf 1558297154224275530) (lf 1130504673351368752) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178785) (lf 8781532969282489057306) (lf 3178785) (lf 3178785))) (node (node (lf 2885984291) (lf 1117009263874179112) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 134705073340496) (lf 15906676901) (lf 15906676901)) (node (lf 3178833) (lf 7969822193439333613606) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1187977) (lf 9328869416) (lf 1187977) (lf 1187977)) (node (lf 130304007577765) (lf 9150539922645040398388) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 1130494776001740822) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856716849) (lf 7453232280287582666764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 96766755176584) (lf 15033171979) (lf 96766755176584) (lf 96766755176584)) (node (lf 101716973740197) (lf 117660227125306) (lf 101716973740197) (lf 101716973740197)) (node (lf 47834326425623) (lf 1103486373316771876) (lf 47834326425623) (lf 47834326425623)) (node (lf 991329) (lf 7453367393773962166294) (lf 991329) (lf 991329))) (node (node (lf 1269787) (lf 8486511165991677591580) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261210) (lf 9150611998930776129622) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1576312652513853518) (lf 1130507972423172152) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3244331) (lf 91262283989024) (lf 3244331) (lf 3244331))) (node (node (lf 99517413499043) (lf 1117018059967332392) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543813) (lf 1103489669972656136) (lf 15369543813) (lf 15369543813)) (node (lf 16577781959) (lf 74769609523208) (lf 16577781959) (lf 16577781959)) (node (lf 3342681) (lf 101160438923306) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 882806687403638840) (lf 1335429)) (node (lf 10847144907794660253730) (lf 8412670155297269645356) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14564253893) (lf 1130493675819008012) (lf 14564253893) (lf 14564253893)) (node (lf 61030076604459) (lf 7010429357724455305228) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479126669) (lf 1026919680415924276) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 136351522422836) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1130493676758532122) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 6051225691885624573972) (lf 2023603) (lf 2023603))) (node (node (lf 10537312403) (lf 16643981323) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 9150548943038434689100) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 1130507971215212582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 972862187813208090) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 954862082686615592) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 16643981402) (lf 12819325103) (lf 12819325103)) (node (lf 6510223393) (lf 1103490773510832196) (lf 6510223393) (lf 6510223393)) (node (lf 3424567) (lf 7969741127546529169444) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 1071965570347958342) (lf 2483101701)) (node (lf 26940786663433) (lf 8634103141776224976940) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979639883) (lf 1130485979774369812) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177933) (lf 6125012663782550487052) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187975) (lf 1053944576715079738) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 8486466144289054965814) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 137999715434528) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 7305649324896429572116) (lf 7986798679) (lf 7986798679))) (node (node (lf 1252047979033059346) (lf 9150395794262824747036) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9076653869361651925142) (lf 8412679184486756958292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 138000520839210) (lf 15101272279) (lf 15101272279)) (node (lf 3162391) (lf 999883785980166170) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 12214255656) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 131956697071716) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 1103503967784779846) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 792724797103882278) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7231862348606289805445) (lf 954848892238331932) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267570048622602) (lf 100067638165556) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 1130514567077117972) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090831) (lf 891789696731185164) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214731789) (lf 1053959969877868630) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 128655075131446) (lf 12550856883) (lf 12550856883)) (node (lf 121510599237829) (lf 134704670638112) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056379) (lf 999881586956828694) (lf 2056379) (lf 2056379))) (node (node (lf 14563860617) (lf 7896161312436369653788) (lf 14563860617) (lf 14563860617)) (node (lf 16711622837) (lf 9150666041026793046100) (lf 16711622837) (lf 16711622837)) (node (lf 15101305045) (lf 1103490772168654896) (lf 15101305045) (lf 15101305045)) (node (lf 3326241) (lf 8781541976481743814682) (lf 3326241) (lf 3326241))) (node (node (lf 15235063971) (lf 1026938369496236072) (lf 15235063971) (lf 15235063971)) (node (lf 11953868503918561476612) (lf 1103472077786349576) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 56631493189671) (lf 1103503968992739416) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293521) (lf 7969849215037097885734) (lf 3293521) (lf 3293521)))) (node (node (node (lf 352267) (lf 128652189450280) (lf 352267) (lf 352267)) (node (lf 846773498580074636) (lf 9150548929844295155764) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 1130504671606538262) (lf 1695823) (lf 1695823)) (node (lf 132507124990128) (lf 909804095509184524) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812127763) (lf 15301640203) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 1116994970223067194) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 1130512369127571492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 7969885235038023893014) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 9150611967044938924060) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107381) (lf 128657222615126) (lf 12685107381) (lf 12685107381)) (node (lf 123160269340878) (lf 1130514569493037112) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391789) (lf 999895880608120864) (lf 3391789) (lf 3391789))) (node (node (lf 125906229502117) (lf 15704342568) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 1130514566271811592) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 7010501413119470108680) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 108857020432426) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3342687) (lf 8781478938181588418608) (lf 548869)) (node (lf 1026915284114751620) (lf 8264952087519248678956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1468229559387742274) (lf 1130525561388253192) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 9076870067985174806694) (lf 855758700152176648) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 819749699509993516) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 8486511179185817124916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 1130512368188047382) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 8191183108030599725068) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 15436177510) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 125356808634426) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 1103503965503078436) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 999881586957221910) (lf 3260675) (lf 3260675))) (node (node (lf 87421711769747) (lf 128653330300956) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548445) (lf 1053965465221333082) (lf 1548445) (lf 1548445)) (node (lf 122609909481630) (lf 1130525564609478712) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244337) (lf 108857020432416) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3285391) (lf 8781541999571487998020) (lf 1597575)) (node (lf 127005875298467) (lf 8265105209906579554348) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630345) (lf 1103483073171226636) (lf 1630345) (lf 1630345)) (node (lf 131407411962059) (lf 7969660049559096819724) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6346382602072256233604) (lf 918834388870463542) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 8633913996089433210934) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540220432) (lf 1130507970409906202) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859763) (lf 7969687075554907602964) (lf 1859763) (lf 1859763))) (node (node (lf 12147990677) (lf 1008892084880736284) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669479) (lf 8855446073854818779212) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 1103492970520854566) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 747682203357724698) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186381) (lf 1080962874132037672) (lf 103914386186381) (lf 103914386186381)) (node (lf 860289795624386718) (lf 9150621011627589025888) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101313240) (lf 138001863278660) (lf 15101313240) (lf 15101313240)) (node (lf 3506491) (lf 6789194542823244169252) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 1071967769371213898) (lf 4630814725)) (node (lf 31339370061833) (lf 128654404042796) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291233317385788735498) (lf 1103472078591655956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 7305604284502109274124) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 112159514902604) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 12214550582) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 963886882651390098) (lf 134701985955872) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130743) (lf 6789149498030877360148) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 9150404801462079504412) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 14227816532) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272277) (lf 138001997414442) (lf 15101272277) (lf 15101272277)) (node (lf 3326231) (lf 7010591495007622332442) (lf 3326231) (lf 3326231))) (node (node (lf 158331889221648) (lf 12482723880) (lf 158331889221648) (lf 158331889221648)) (node (lf 15235326147) (lf 136354877866086) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 138002265931850) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342663) (lf 1071947978161602598) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 1116978478823964700) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 8855355988668131672116) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1130525562193559572) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 738667307521572876) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435957257) (lf 131950724382810) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 112162668904506) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1130494776941264932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 8191102048734865047574) (lf 2007261) (lf 2007261))) (node (node (lf 14564139145) (lf 8265105201110486532124) (lf 14564139145) (lf 14564139145)) (node (lf 34638576050203) (lf 1117010363385856086) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 138000521101360) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 8191327230915257237530) (lf 3309863) (lf 3309863))) (node (node (lf 55528088969251) (lf 131948912263208) (lf 55528088969251) (lf 55528088969251)) (node (lf 15369543875) (lf 137997836435464) (lf 15369543875) (lf 15369543875)) (node (lf 13208400238163494748198) (lf 5460866824533992112136) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490133) (lf 8191264187117543702566) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 8781541988576371720240) (lf 286739)) (node (lf 1368103) (lf 8412535047308448284716) (lf 1368103) (lf 1368103)) (node (lf 14430036163) (lf 1130484879725854732) (lf 14430036163) (lf 14430036163)) (node (lf 2040039) (lf 5682263784414951669772) (lf 2040039) (lf 2040039))) (node (node (lf 42333143932933) (lf 1008900883859898412) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228259887) (lf 9150611980239078457396) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1103500666028621846) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 7969903243938975268876) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 15704342539) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 9150639005135377612858) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 134701314818086) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 738675003700281370) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 954857684640038952) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564735) (lf 1117018059967332442) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1130511271360757822) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391797) (lf 122052099571744) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3359091) (lf 1071964470836330564) (lf 1335443)) (node (lf 1035927981061849222) (lf 1053936877918961708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1777801) (lf 1130514566540247052) (lf 1777801) (lf 1777801)) (node (lf 1126029664987136202) (lf 675616912067182604) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 7527046286980775231620) (lf 1053942377691824182) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695672361) (lf 8265096208204882935862) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 1130514567479771162) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 828743699054985236) (lf 2007269) (lf 2007269))) (node (node (lf 14295670933) (lf 6641602571436743295004) (lf 14295670933) (lf 14295670933)) (node (lf 100617327796375) (lf 125358016593996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248956297302) (lf 1103500667102363686) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3244303) (lf 792718200034115610) (lf 3244303) (lf 3244303))) (node (node (lf 990878240020267148) (lf 954863182198259752) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 104466222612656) (lf 9150666047623862812768) (lf 104466222612656) (lf 104466222612656)) (node (lf 7181475939) (lf 1103512763743715396) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 828752496758816804) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 3342721) (lf 8781650096957661364312) (lf 13221568645)) (node (lf 32438747504683) (lf 7822239241346715402292) (lf 32438747504683) (lf 32438747504683)) (node (lf 927853687049044106) (lf 137998641741844) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856897103) (lf 8781343810401557757964) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695879) (lf 963886874261880843) (lf 1695879) (lf 1695879)) (node (lf 3557187619) (lf 123157516910646) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 138001460477984) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 6125012669280108625942) (lf 2039929) (lf 2039929))) (node (node (lf 100615985488019) (lf 102265050841116) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405189058262908980) (lf 9150593983432754987092) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 16711950553) (lf 138003205521450) (lf 16711950553) (lf 16711950553)) (node (lf 3277083) (lf 8781478926086960513050) (lf 3277083) (lf 3277083))) (node (node (lf 1297089471455658000) (lf 963886874261880872) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14161633475) (lf 1130480481410842632) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 1130534361910591562) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260747) (lf 7305739406784581795878) (lf 3260747) (lf 3260747)))) (node (node (node (lf 145138219294724) (lf 100064886702120) (lf 145138219294724) (lf 145138219294724)) (node (lf 1351106279510409228) (lf 8265096207105371308084) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886822541) (lf 137998775877654) (lf 130305886822541) (lf 130305886822541)) (node (lf 1076488969238724782) (lf 7969732107153134878732) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731940489) (lf 1053965467436007520) (lf 9731940489) (lf 9731940489)) (node (lf 11363446580124630417428) (lf 963872580879171642) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232775720983) (lf 1130500274499485732) (lf 52232775720983) (lf 52232775720983)) (node (lf 1810621) (lf 8191183113528157863958) (lf 1810621) (lf 1810621))) (node (node (lf 972878684649324680) (lf 1116978477548650524) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015911276699) (lf 8855446079352376918102) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938767) (lf 1130525564072607792) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522857) (lf 828752495148040224) (lf 3522857) (lf 3522857))) (node (node (lf 55528357437477) (lf 1117015860944044072) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369609413) (lf 1130504670667014152) (lf 15369609413) (lf 15369609413)) (node (lf 16577847527) (lf 6124985639985762959368) (lf 16577847527) (lf 16577847527)) (node (lf 3211609) (lf 891809487940616234) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 7969849224932702535736) (lf 1106053)) (node (lf 56628540153895) (lf 9150422824656682041388) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503909063) (lf 134699569905676) (lf 15503909063) (lf 15503909063)) (node (lf 136355549855972) (lf 666609713483513868) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81000833945388945089052676) (lf 918833289358835764) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 128654940913716) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1130534358420930582) (lf 16040714443) (lf 16040714443)) (node (lf 2056439) (lf 8781623033578455236620) (lf 2056439) (lf 2056439))) (node (node (lf 46732801122309) (lf 16107044875) (lf 46732801122309) (lf 46732801122309)) (node (lf 93696104730989123407855638) (lf 8265096220299510841420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1103483074916057126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 828746997589868570) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 1116987273641295912) (lf 1286173) (lf 1286173)) (node (lf 174826577117230) (lf 1080992560946430042) (lf 174826577117230) (lf 174826577117230)) (node (lf 6510288977) (lf 1130522266477199422) (lf 6510288977) (lf 6510288977)) (node (lf 3522869) (lf 6494001601647080685604) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3506547) (lf 8781560015069509140550) (lf 1089541)) (node (lf 31338833174565) (lf 8855446056262632734764) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829174317131) (lf 1130525561656688652) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726093) (lf 675616915288408076) (lf 15906726093) (lf 15906726093))) (node (node (lf 647215) (lf 918836587893719098) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 963870381855916086) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 1130525562596212762) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 6493992585651732906004) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 131955086458956) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043093) (lf 1103512761730449446) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178773) (lf 909811792090578970) (lf 3178773) (lf 3178773))) (node (node (lf 990895282651824268) (lf 1026920777309929512) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12617973936) (lf 9150639028225121796196) (lf 12617973936) (lf 12617973936)) (node (lf 15772459235) (lf 138001997496390) (lf 15772459235) (lf 15772459235)) (node (lf 3195205) (lf 972867685371740196) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 819740903416971292) (lf 11074183301) (lf 11074183301)) (node (lf 58827831861283) (lf 8633895980591412068404) (lf 58827831861283) (lf 58827831861283)) (node (lf 1053955576127045770) (lf 1103489670777962516) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13503521126143398363182) (lf 828739301008474124) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7600842271574581133446) (lf 1117009265149542484) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550840499) (lf 9150620988537844842550) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522401300) (lf 138002265882656) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130777) (lf 891795194289324054) (lf 16712130777) (lf 16712130777))) (node (node (lf 12416376981) (lf 8633995046589074866204) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 126458065109076) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 1130507971886301232) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211553) (lf 7453376403172240179226) (lf 3211553) (lf 3211553))) (node (node (lf 2886000675) (lf 14227767336) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 1130488177992351752) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 138003608223824) (lf 15369543845) (lf 15369543845)) (node (lf 3211601) (lf 8191183122324250886182) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138699) (lf 123154631229480) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 116560312827956) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097464460) (lf 137998775959574) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7583965233) (lf 8191102043237306908684) (lf 7583965233) (lf 7583965233))) (node (node (lf 1204243) (lf 15033524320) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1008908577555562554) (lf 99517816152213) (lf 99517816152213)) (node (lf 65427317907527) (lf 1130507971080994852) (lf 65427317907527) (lf 65427317907527)) (node (lf 925793) (lf 882787995705966614) (lf 925793) (lf 925793))) (node (node (lf 32437539397651) (lf 8855446047466539712540) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126003273486450842) (lf 125358687682646) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1576312102422495310) (lf 1103489673193881656) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3260715) (lf 828753594659684384) (lf 3260715) (lf 3260715))) (node (node (lf 125905692565667) (lf 15301640232) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 1103490769484300296) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 6125057697579801018376) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 972878680487821354) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 909828285167910968) (lf 1597573)) (node (lf 10847144912192706764834) (lf 8486457131592242069548) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1630405) (lf 1130494775330652172) (lf 1630405) (lf 1630405)) (node (lf 58830516477995) (lf 7231790286609372577804) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552868493) (lf 1116991672963498036) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 7527109351664846848054) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998051014) (lf 1130494776270176282) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056419) (lf 6125012668180596998164) (lf 2056419) (lf 2056419))) (node (node (lf 12147925139) (lf 16644137080) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957911) (lf 117661435084876) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 1103489671985922086) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 738675004102967322) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 963869282075574312) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325087) (lf 8855464099248444571744) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212121) (lf 1130512371275055172) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522871) (lf 792723697592254500) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 8781623065464292442182) (lf 4630585349)) (node (lf 31338833174537) (lf 8855464070661142249516) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979607107) (lf 1103466581033435156) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177901) (lf 693631311247785996) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302673) (lf 1080966174479351866) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 9150548930943806783542) (lf 16174686383) (lf 16174686383)) (node (lf 14295916739) (lf 134701314785312) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 7453223277486374420500) (lf 7986798647) (lf 7986798647))) (node (node (lf 152837888065559) (lf 98966515908636) (lf 152837888065559) (lf 152837888065559)) (node (lf 9076626847213796245654) (lf 8855401042256591503444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777879) (lf 138001057775658) (lf 1777879) (lf 1777879)) (node (lf 3211543) (lf 1071941381091835930) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 963872580610506792) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 136354743648356) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1130525565549002822) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 828753594659717158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 85771235835932) (lf 1122439) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 8855274923874838855732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 134700107169812) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090799) (lf 909804095509102604) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473613) (lf 14362435670) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 131953610063926) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 134705073340448) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056429) (lf 738672805079711766) (lf 2056429) (lf 2056429))) (node (node (lf 14564139159) (lf 8265096193911231774748) (lf 14564139159) (lf 14564139159)) (node (lf 16711622837) (lf 131955623329876) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 1130512369932877872) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 909811792493494298) (lf 3162407) (lf 3162407))) (node (node (lf 12013854883) (lf 1117010363385823272) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512599404548) (lf 1130493675550572552) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808136231) (lf 1130525566756962392) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 8191210143922015158310) (lf 3342673) (lf 3342673)))) (node (node (node (lf 614411) (lf 131950724382760) (lf 614411) (lf 614411)) (node (lf 1062952877965025444) (lf 117659824472116) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465227) (lf 1130507970141470742) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 7305703363693911605260) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 15301959780) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 12482986042) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1130514568150859812) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 909809593470238742) (lf 3195139) (lf 3195139))) (node (node (lf 10404224881745549475850) (lf 125354795368476) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107373) (lf 9150666042126304673878) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926440472734) (lf 134702523088952) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440941) (lf 1071953475719790624) (lf 3440941) (lf 3440941))) (node (node (lf 125905692565637) (lf 16107044904) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 134699301863432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 747672307753074696) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 972886377069330474) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p42826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32e28aec0dd00f2071c3aa87570dfa1c0439e8723012a000c0208039027231a46058155192d456e37186df049e0a146a98c3b22aa338c06e82a100f243fc012802f03b244ac69c8cb90526066c8a38c3b049e338c017912b1972066c6a986e30dbe0a140ec8d39052600cc06e80790db6034c0e181bf08ae379464b8dcf21ee03f489dc55322754566424874aa2af1c043ab81c6a2ab1b8c8a9c6df050543fe12786e30dbe0b04141824f058235cc87780c30176098437186db013e03bc2298ddb076e302c6e7832100fe34e4146823d21fd454623f8ddaa29f211c3de514d890202e4395872f0dfa1c143ea87c1094a15b4201514b8e9644fe424872ca2770604894c74b0e02285639680b8849f28546a98ce3225202fc0e181bf0376379464b8cb921ee43ec87e824e8f9f1d3c41387ce849f01f436e86db226202e41278251162144e63aa81c8a26303f4898512999c644a4371913b22720eda88bd1170e6544ee6a99129225e44ec1988d390526075c1828ce31b161b8c89f80d9076e071c079875518161bf411f875f043544fe6a98a1510b244a4897913b066234e414981d7060a338c8798d8b00fa44fc8a49147054235ca42cc6e30dc21b7436d8081010606cc431825310b1452611d821b038e1d7c4238754a28f035c23e9145838e450e05c9141a2021d5289fd13b19c61b8c37080dd01c630ec605808100924424053913d82aa06c289dd129225e0c1467186e3192e0edc87181390e7a1bf43aa913921fa071a89cc197226e32e487d819b01e230ea89bc6dd226b020c0c850fba1f6066c0408c3aa25f1b8c36e912d874e0a841db50f38d461a5c0308063067e43ca894d129075635ca894cd53142a098c68682651876014c040828b22520d6c36e8ce3225a302c8978197014e02fc8778191060a0c8c1908cb9192e34e407e912383ae448a897c0e9051601f489781c3037e06ec6f28c97197243dc899c0fd017244c6395872d0e5e1bf438087050eaa1d2c3a081c9030215b409d512f8dba0e9c19091271a7144b602980810dc61b840778203014e00bc0b081b1225706ec86f512986b628546a986e30dc2030406380d1054a0a8469c8d7304c609946868c3b00a6029c0cb8ce3224e302c1018161005e437c0d85127847a03a40e38759224b1c1438c8070a24708f409c821b22431d0c4138764a23f04e4034911d8e7a44664238714a1c31d5c512c8490e71285650a899921c2290c37186dd0d461a5c3478a25074e44641a88d8b05fa0bfc02b820703b234e419f823f02aa302a88cc205141a07c46864a259332438415282a11a7235cc11d82351b1634341ad8204942b44644468d530db61a8434b80bf038606fc0dd8de5192e32e407e8a151b9e42746e1852109f2289288dc84d105d446636d86a10d2e070c0df81bb1bca325c65c85531b9e42746e1852109f228b2871c0f701fa438a840c0852101445e10d91158e161d9a40fc84b103d444e3b380b90e161cca884c6dd2211444687f8dda840b081400e820ca21f020c884510d83ae086a885c5831bc944260838194a20f0acc882c0b922071e14880c8470e5543fe36d80ed05661e1437e872b017211fc24090f4942b32e467190fb21ee01ec36e86db0aa628bc50a825503021d2c380872d017243f60758ddaa1f7065c0cc819b18d230ec87cc051014d43de36d848d091243d66e1909d1b9d43ce36e80cb019a0e9a878c611058d43be36e90ed817e03041d350eb80c60a94874c1d90455439e03182a503b208b2872c01f0066080a870d0db21c1438e86f8cb8a1c3184c52550df8dba43760418194a1b7184486cc6f31491435e3668355029a0b7c19e479f8d620fb42b184e08e231c443cf50bfa17e1e8a86ac6b10a6e1b62869c1df03c21aaa868c14d067d433e41f90cd90961e3a865c6b305aa0bfa864c6c70d5a0d5c36c50c7a10600d2862c381024e43123ccc84d0f31431635682d706be0bfa861c1290361430635884bd0a72159409484e2a17f21343c650bd8d620b5c09782fea17712cc26948338596085c18a47f790661a2a389c7130fee155285cc057040d42de2a785a88fff0dac3d3c7ff10121e9a85ac84d0fed42ce0bd836ca1631a2c3fd8841106542be37785a886eb1b741ba479190821e42856c361076142ae16282bf01ad42a634f869120c5429e1c386f0a14b158c32083f708e1428e25884d0a143076c84b509f8a221424088451f8792147a84ec08509260f2422b509b856a42663af88470f090dde36e837f06ed425e36e8376a12b02fc0618582a12712640e090918a2215fa3d4c8470f51423e1c286f0a11b001c001848109e2100c09d908b8f86422641387428beb17ac2fa86aaa10f0df416b82fca10b144c2be508383b607743555081892a115a83fc49d01ad41f608284c6a0f7157c23b507988fe12a283bc55f08f541d636e8b14a0bf2ce482f8a4aa0e71b6c36e8b10a0e31ef4837c8470fa941b608f81f5006941ae151866c8a3f0214249844e8a33147c34d8518a0d31b842d4458197fa154c603457d8b02034c2be5067840207e401a50658d421a4c831c38720c3159c378480d9096203282fc64520bb157c378505b8d521a6c0dc81bb0679416621d855aa0af043c0c74b3f967e2d342938b6e967f14a42958b3ea0ab12fc2608034a0a715b4828c4b70aa9) (q (ReplayFast.packedGroup 6 0x472636d91c7a13a36da3c7c78f05d5471669485df1b651c8e4248722a3870c1488651c18db6327c65785df213a32b28dfcdb72312375a8dec5cd22371a2c88d880aa37719245cc51b980a6029a8dbc8490ee545e68bc8762a31312648c451b59a522ff48ca80e5213546ce0cd80b9012e46c639588470e4146be02a80aaa35b020402480a6a3571b7458651a98dc61b8489e51a78916123c6d9470ba34e46543b391730e162ff43e29192a34f34a41df9198a34b1f1c387c0b90e1e1cd28b9c75f0ece1bf438587150f8a45ca8d1c70523431cbc05c516da2da0a448b78d4717ce123c8cfc0b90e561cbc37e87050e2a1f048b9d17300d9466605c84050e5e2f0641d87c0961701f414886dd0db64664242867517822c2c129919da20a0ad28cdc6fd0e5602e28cccd2d1b6e465424787670e161f142028409077e13ac6e39197892a161a8cac1d70439464e1df8404a3230efc8c7c4f9081546362ef8404a317443469e51898a22161a8c3c6db0916123c8c2cd63213a357a8c1c61d077e154c2235109810644228c0d09d1b7d1f3e07b80fd22563282380c24f0f9e1c048b1517581ca091c05c872b0e5e1bf438287150e82459e0348cef800604e2612d175017128be07e870892631c143a081388e03455415280630dc61b8436e86db06420e9c11580c501a6070c0dd803303a207640d98457145e1c046648ca3184a33bc69e8d6f1ac6066c2a9826712611c068b7916723021c041318265183946061488cd7185e32bc6e680e90336124489951678dc61b840d98c2119d632846628d491aa209a40cd8553126128be0df80c522ce31da3e7c2a500c61f3c0ec8a2f22c545fe8bd80b88e131c2405c517d90761d028bdc74122f320ec39747098e121cc28bbc0e71acd45d639982b7856e1e263858788a2e7001c20251718c3a32228b7c07b00fa32828b6c0ed01ca30028b5c8470e7945a601e80e3227701a4880c0b921c7440438a47cf8f9e438a893c4f90281438e37183b71b170a940318a2f864208aa3e7c6e30dbe020413f824f0dc21b6c00e802f006644ac89d9127017e034c0e180ab014e115c0d88459032e1f3c0df90e28f9f00bc89581d10dc61b7c13f807d052e45a46c58a2f194635bc6b180fd0922154c30e84450f9e06023a7c8270e9d28be121824104c61c046be816117f91c0614b807d0db6122c30e8a2f04b61dcc380872d017203a464d855319c1362e6778c9d197a342467f80fd01d2362a893c6e3054a1b7489383a6a2d31b8c36f82a504fe1b748b383a706420cc463e8c79048231ca8b3c02f225600cc36d80d3038606fc22b8c7918e631ac6448c9504c618742a98a2ea1c7438c63b513b8dc6093c893913aa2c71b8c1db49f383e627ca8adc6dd04a6271a89dc02f225600cc00e86e30dbe0a94040827f0dba1b6c87783a7014e034c0e181bf032e115c89d8c7918ee31bc64a8c73052201f48ad513ba1c644ec14b807d1ac633fc66b8dcd22b7098c0748491220d44ee36d861d13f9438e6628d3d194235446a480e9052201ec07e8d8b892244ea127c6e30dbe093c871827f21fe0a94031915b01021b7436d8d8b22c60e9c06981c3037608ac6f28cb90066115c6e7855313d1458e6ed90ff07560cc46c59162a2cb065c0e35163a2c6109c2118170a2c7325c6718dc322c6378c29f854d0afa37942c984f913b5458e35086970a46166427890690a3a276a6c5c6a30dc61a3c87190ff07560bf46c58ce31a1a1b7c350869f0d2e0914605842d084e10bc6ed90691b6217646e18de301d612041dd859922c60cc464b851d09e229e40f88b6aa2c70a9403182310bb607342029149a29e1d5287fd0e31a1a1b8435086970d1e34e487f8239046e302c6c5842d084e10bc0ad816119c636c46e1851d1bc6138464b8c691bb641a42788599099e2cea87fd0e31a1a34e40e9915b010243fc36e91491ae60a846a9807d052643f48b183a7060a0eac10d8763107643cc39780d708fa02e28b1cd53052601f40e181bf1bca325c87b80b90e5e1c143b1910d06160eac6c550fda1fa338a384c7090e8604e28a4d0e3049e1b8c36f82ad04fd44be1469106a1c7456c127826104e6354c6b9807d0516438c0e181bf0376379464b8cb919c643dc07480b9225e34e488380e9047a08ec6058d8b229244c2888c22b060a04e2871d15b049e09cc6b98d5321c60a2c03e82612221446688c875ea2bf055463450e3a1c6065c89b8cb922b6093c1398d73225e34e411e823b1816362c8a4c16119c60664634512fa2b6093c13986e300c60a940ec822b224f0c841db510b807601a2871cce322b6093c1398d731aa60a2c074915f01aa0a9469c81d7224e302c89783052292362c1918167192e378c87181390e7a1bf43aa81c90b12163c885512fa2be449c60580d522b6093c1398d7301d2354c145807d225e056c0e38c970eaa438c37e872b0e7a02e409d90f709d6161c6f25127a2b6093c8af82a51a7209cc8938d72a2c3211c3af515fa2b6093c13986e30dba0e9c8aec355076d456e8ad80c522b9456e61d824f22aa338c06e82a100f21b8c3708d5322b6457406581c3037e06ec6f28c97197206cc0cd80fd21ee1b6c89880b9052634e4115830502721cfc380874b02fe09544c3515d849e455467182a11876098436e83a7060a45740cb819b226e) (ReplayFast.packedGroup 6 0x1e8c8398ddf24662b7488480830dc60e3c1d9890d0d1e1a8c36d8391121e15bc91c80d101a606f464a820d18ea08c4874822b0bb631dc1808c730066074454b81eb08ae291c12d8c8905861dcc244866b1092209464b420da21215bc91c80bf01a2020c371838f07661b8436d86dd042e2f0c91d8193036e2db4371838f07660ec40298273058e0d6c106523b817e442461e80830db6006c0c38b6d130e067c6088273014d48e6884856f0dc60e3c1d983b1121a1b6c86f802f246e31d410b8bc316da0d6c0c84b6d8dc61a3c35186db060231cc54b81f10c162ee22b7c6e3071e0ecc1d8890d061e15bc86f802f16da48de14f822a96db1b6c1ad8361152e06445e58ce703d6291c161920c8adf0c3c041890d0dc61b8436d86dd01a215bc0db8987032600bc1158c4d033e307a2b7c1bd017e0344187910901061b8c1c783b3121a1a3c351869f0dbe1b6c36e856f130e064c017801b0456029c0548c4d04e60c046738a9703e204545dc8b5b07ee17622b7c30f0db6243c371838f0762065c91b8c4d16da34d407c816717c6038c0e3856f0eb245f409d52378dc60e3c1d983b1068a243434786a30db608c48748301152e0c3c16882ad0db6182c5dc81f105d6092491ac7930edb20b43b652339bbe1e8c839890d071e486437186e10d1e1a8c36d86dd15ba0e445cc8911121e0ecc64d910918de0c3c660829f046243a411585db198a0c0465e802f0066074454b81eb03260654523825b036e034c16180a50ee6115c3358b331092335c6718435104b209432c5231a4062f2a871c0b921c601aa915c1b70325377e3d186dd2456020c88481010326437c0de8ddea45f1b6c5be456f8db60e445cc856d0ade48b68a181ca9bbf1b8c1c783b10dc21a5c36d86a102520d840b2851b0b462e645ad8bcb16fa2eb4293856d1bbd2db637085a30d2e1a8428d86db18ea330469a8d3109de163c5b6522b8f460e3c37183b30f460e3c9148bd7121a4864915823f048a48b2915cca502ca48aa486c6db121948b664e90e9193d48ae65a8c9b0dc21b6c65985a90b322eb2914c6e302c20ec2913c6e3244b055c1d850e9853e43a23d1c7a320e52b7636d8adc8f471b6c3d18adca44316a42c1419181061b740ca81910dc61b84017801b0202488410152238b1e13bc2b5851b0b462db2910c273036d487e37e8d148ff3212c3fc47a385a2486436d921f17961aec1a59221152e0dac3d187a5109a21043c6879d05d60c540f8821717722f0c3798609179148861ad86e30d1e1a8c910521f8db624445cc82d124321b8c34786a30d2e1b7490f8345068e1b6454b85410a9e0bfc5be857d175a047c093856d032632da910cd75194a263417f521f8db64864371868f0d461b741b587a3109a1e341b08d75194a06ec4c683a705fe0a941508a971a32355411a82eaa43b1ccc05c521b994e442463f52198db627f290bcc7d221232923f1c84b0fc5485616682eca4270b341b5521188ae364a907d10d194148363798bc8a4170b341755209a392364a903cd930916366a902c1bb074d480e37a8baca21306e488451ff81061b748ff520181061b7401c803b185631548ffc1010346064a39cc73910921c5a8fecca10c3a32ba2c0c58117ad186e30d82ad22c547ee07e91d2a3f30a2c1468d10a3eb35446a387cf224d475e246848923ad474636e81bf06460e9a513c0ef23592636080912a8c370ab430d86fd05521b8c37086db131a034c0dd866f144e06c4092899902c20ab437e82a90db62634069866f23a2090c2f98be2a3a30aa436d898d01a619ac337835b23a2339c106c6090419474615486db131a034c897c5f30cdd289e49b80d3017e031451390f9225e47440cd85f3198147462f98c9ea25f17cc60f50f9817e031487c4a278dc21b7c36d886b014e02b400f805508ae11c2435c86b144e303c0cc8c14944f067c0cd8c4090d7311464d819d1831186e1a286e30dc21a3c350861b0552289c0b3816109c60d6c4c680bf037606c48d6893710d6037c0748c18931b1b748fa486b871e44bc435898f2136263408a8c4ea25f1b7411a8a19146628340bd91d0944f186c15486dd23ea0aa437086970db61a8406981bf038619bc4cc823d17b62f5460385f117f2148460085a509f2164c5134c258db6199c337867108fa309284dc2a9051a1b6c897847d0cde19ac2ed8671213646528fbc2f9040547d61aa83a6a3a30b348e851f386b6080a8f8c25b23df02e489f87728ee3211c3b8461b849e0d141c786db0dba266450c8a47046a0d54509821705a20d841ad8a451496283417587970f1a1ecc42688150f460da4379861b0b9a29243048a42a3db1b6c6a4909d1a8d456e36d912f22b627f28f5c1d70bbe088a8f4d10d0442177c6a351e7817247968bc910ca3c720ec3b151e1827231da8efc235047a2f7a8eec759221720ec38c4705847a442a37ec24f05221c048ea870523b61bf40df9109193e33040ab8c4d0332451237ec70123b61c1437e51db80fa3442382c0e919811bf63808c75049e475414880b90e561cbc37e87050eaa1d046888cc1239b473436d813b09d607342c4857d1a6a13e42b68d25173242748ecc61d1a51475e694909d1a4947562428d2ca3a702e48bd8140a39b03dc07e91cca3a30bac85f836aa39f21343d151cda256327a8e5c0d3074d))) (q (ReplayFast.packedGroup 6 0x19bc30185a51b2a14846c8918f8b2613e45784c45a4124974395872f108e20ec3aa8741027203e48c78c1923fe3112910c19702ea48640dd86e30dc2021c06d81b724860984128826701721cac423875524be0ec40ec922123ed4a1e904925d037a06ec6cc8ce11aa2038c03e8295250e02e4945c72b0e5e211c41d87550e82463a943c1bd0db64a046e6909d1b7e12046eb528181a6034436d8487091636fc6f292738c0619ba904d209037a0c1404a8d351aa205d490c80d301a2032c06286db045600cc8b284571bca18746e65209812a4824928cd11012a475c92e81bb1a3a49440ba921901a6034436d807d052a02e4397883b0f8249cc694861d1a7219bc2ed91910be23492939c09523ae497406980c50db6427422b92811a49475e36d91d6a413034c06886db241249be2488483091a43dc33786031b6d482692e81bb24de1f043e1883b104e1cbc3a192731a82482414b91651b3549ce93787c110761cbc9438cc501c649cc03f916501724a2614e8d52a50f49bc3e0883b0e5e01f414a9285a4d202e2941c0d3018a1b6c67f909d08ae33f4940c3b924ff13e4201526fa4de49ce18281bb01a6034406580c50db61b74115802f0066064c22b819719ae364c6a480e300fa0a548a2526f860a49740ba921901a2032c937861d0462176c2fc91911a8d49be182925d01a2032c11885db232245942fc8dc2a4bb02540ba9219037a06ec8848c7518de31fc64a80e324d631dc03e829501721cbc41d87c124ba0c149378c890c3a459464b526f81a6034406580c50db6427422b8c8700660ee411985db080949b62ed822ca4c3164c255525da21206f464a926b037631fc63b829518de038c03e9272a2cb034c06886db225d02560ba9219037a06ec88480c50d461a5c36e820f0686459492e8c6f18fe3254071829924d649fc936926101723044395872d0072211c42487210dfe31dc0eb926f0326065c04a8253155549fe0dd927d8dc60eca93dd10d1989447e8b388050ece086c0078005223d459e38e874522cd49e624890f6a4ef45e411052758cf2338a932ccd7213a335292ed26922ca44240dd86a30d2e083c1a1926524ba33140de86e11aa2352c2d28593159d49ce05c83970e6249c641387aca4d3038c0738cdaa4bb0a648b28175243206f406980d124ba209c3d68396a31f031436e918ea4cb45940ba9219037a06ec06980d1018a1b7466780e31a82497441387430eb6463e09c81c701ee49928b2c175243206f40dd80d301a2031436d9165061e49a46678d99047a084c10b80e31aae350403e92710cd6366c248861d0172364c397909d08ae20ec6c883b90f82463a938c6791b36365424891418b2602e48a081cca2cb06ec37183b3221249846088039037a325493581bb18fe0a6463780e324da02e439688490dfe1cac42387550e2a1c840ba9219018a1b74034821124de45940c9526fa21231bc06980c50db600c407b810108ae005461e8c890872067c04b5261a21206f464a926b037631fc14c8c6f01c649b405c872b108e1d5438a91ff187a00ec034823918e649843d1526d80fa31da935c6db09121234644909d190d49a60dd830f2402333c07180690e2a211c395873d2412499e1498d40a4cb065c0c952098376333c07181bd1b321b6c9048c5501f204ec27c8d91213a364c03f8489017148260dd8ccf01c606f46cc91ff185601e405c84890906123490452639aae0c3c63c5261832e44240e38c6ea4bf071c65e525d8526075c03e86db0e621d9405c82230bb6194433790f71bc9481636e82a1240944fe00a80b9227e1bfa3bcc8050ef1496e33c8666a4af495c65c52598de612aa92bc3671aa5495622b8d628f7320ec3dc47c78f621f1a929c6790cd5433e867920aa36346c405c514b86ce02e48a5817ea0df02e4255906f0e551ce601d80e3033201ac39c8118a4a3038c660524f9a7a0d9c6ab524d832e066c3d18c28a49747740e3524983b2362a923c36702fd490e06d9242a48b00e401d8c49181e1e8c6295243812a01ac920d10b0e4948fe07e8138a47b0d9c12c5233896e15b42ab522b80c643a2911c07d04b11e3e425878ea443020c37186e10dba006c02b805324554866106870f00ce0d544c6d1090d461a5c0b4898d0679377e07181c7027232768be87588e1f32743878c410dc648646ef8bd6a43348641068c9d1946091c1aa8ca49bbf05841db4c9d8e1e310410686e10d461a5c3508c9d02c2058c0aa8cb5193631ac19e83a31bbe32dc56e851d0826488256ec6e115b9377e37086970db61a849114c9d841a0c1490c86970db61a845eb8ddf07460eac1d08ca521e6326c122823f193a327c0ec8331045a31ac2ed85f90be632b465c848f246632dc29084f916f948ce91984eb247704fc91cc743104e1f0c204523381c615f42c38589092a07346578759077e48be41d87c1080946e6275857d196d377e10686a30d2e377c1aa833c9bbf1c3c9138c4096db1f7c3d8872895bb16a42be490d82b62f5a387c20d06aa1b8c1db86e30dc2044c3878ca503620ba464e86db0f46209643589868f470204078827323711c3e08986a30dc61a3c17f86db152d15be38787de841b1b8c3708ddf041a06c436d87a3130e2e64620838f07621a3c350835b152e04545ad84e30a8e14e45d6857d245e15b465b420da432) (q (ReplayFast.packedGroup 6 0x49bc64492918aa64a1e30e8b98a4df0254635807b01a6031436d909d08ae321c1dc85df080a1f0441d872f241302e40718c6ea20f1c0c04a86a30d2e1b740e181c1068631fc6358c75220e31dc1b39209042e2aaa904c703038231d4883823d18f2311404a8c6b038631fc63b8367239a01ec14c8c6f01c61b7493292091619499664b869f0d2e1b6c36e825f16121dcc3038849213a1cb4644848b017149561dc922ea4131a7c34b86db192e181c30e909d1911441e38181c118ea473404a8c6b00f6070c63f829918de038c06980d10db6441c10e85db0cde325c2ef8c87213a322424580b90e5a21243b98c7706ce187412f51cd83ae31da883c1c10e0602546358c75038631fc14c876310761eac63b8ac586ce0e52381c6a30d2e04dc3818ac5220e0e3c1a191cca3b71b6c245848f24c9475e1c7927ca133426411051cd812a326c18786dd198a0d9c55551078e06441c6675099a1320ae2883c7032262338456291cd220e0a4c6625107812a326c03d80d301a21b6c883830b199a0eac66480e523ae338c337866b0bb619c415c878710761d8c8ca8cc4a3af3324248915b1989473611f823d199a0eac66451318386333a418c84b10621a2a883d27b0ece20143a2923e9ad7075c1b38c5384c20962614c83b0e8248fa562ccc10e07038c56281c30e0634d48eb8c29188a34e468891db052e02e4395872f108e20ec3aa87412399311606980d118831b6c9294c29958a1c0c06980d10db634548b186fd11b319bc306866a8e07070c071809501a6031436d88d9185231043ac875b1076209c38187190e821cc46228069047a084c1088ca31ade01ec07e80b9002a12241dc9254988b038c00080030276311411e82131ade02e427c8483091247246b14c4581c601c2620cc290386038c0e681c7032e310439e8743108e209c38a87850e621d946298069006e00040028039188a034c05f80d1018a1b6c14682b3057202e410e82610ce2193c053866b1875314e0e1823d188b35bc2c98d669883038c0e381cd0dc630a41db81c3012a310411e8ca31ade06642c78c5302ca35aa620c0e3038e07343718c29076e070c04a8c41220e44943c34c41996e163c6228cb5027603e40b28c40a20f065c0e180fd0332066c09d8c451ade30dc633828d0566329613090f8988b15b44f44c2991b20c2c0e180e30756361c6228cf318521c6441d8759039a164c6c04c45812a329403d80e3249a34fc89882930172120c244848d239235f246cc0e3012a482446c8ca319420a4c88f823f0756329246cd20901c601ec07e923f1bbe1cf43a181970336211c41387150e621d946148c4507562362614c239183f00f403448d981c62364614823f18420a4c88f48d98f46236411f8cf2958b038c04a8c1f220e48245628ca71aae03f491f8ddf0e7a065c0cd884718561c5403587a3007a33da562cc1f220e482407186e30532447c11c8ac524de03f491f8ddf0e82065c0cd883b0f560ecc1c9836718421e8c675526f812a03448b780bf2432328c65082c703ae19e46598cb9090a187405c91c10e5e478c1114ac5a20e307c90481370d461a5c1a1809501a6034434f86db158a48646518ca1058619ac65c91fd0c3a42748e0860715b12b16071829901a6034437186db00f603f491f8ddf0e861d04413883b0e621eac1d982c301720e4c335836702f6354c561864b1589441e60f8095193e347491f874110761eac6888ce7852a0d9c1c94c1f826e02540e280e3220e327c68e807b250e307c93781970332313487c82611a220a541b3927d0f46339c947c03d03aa09643ba883b0e3201aa946d10b0f0d49be04a8c9f01c649ba943c095193e038c0cd926fa4c60d9c688526381fa01ec92f817ea20f04dc04a81c501c61b8c370830f194e03f48838197036206cc0e3805107661d643ad883b104e1c643a087db027613ac2be858900d602fc06880c5007a00fc67b8d8f04e602ac163845908ce19c46ca90791b25441e04a830f194e01ec93780e3026e02fc0628d95250e00dc01c803d007e30ac67b8d8f014e02a43d1826108ce498c6c9823d051a11fc883528ba20201c2943c095194e03f403d8137038a038c06980c50dc21b6c0358715108e1bec39e801502760ee427584570afa364c2d483bd077e363c20e8d90a4df075c6a0525f8e9a1d2c41d88490e821d5c92ec13b0392494627592218b1215f2904c0e3047a0a3488f51878bb619ba622c0d301a21b6c69e81d7052602e411191870bb619bc6b948d981c6034c06886db223e01a4149829b000a087c2ed866f1aa502560de809511b2494469a48d9a4ba06f488480d301a21b6c94388d924de311246cc6e10d2e1b6c350807d00fe33146a491ed213a13e429085a51a96164c46c4c45a50e49740de81bb221231146a08cc501c6488490480b8a443331406980d10dc21a5c36d86a1053a354c33786030b4a352c2908d470b2613e45b95209a4ba3314071920925153116934920924ba06ec6228003240204e414a917e988b49a4943920924ba06ec06980d10196031436d86dd188a064c017803101ee115c09c8743104e1cc43e180b9052a0a5c1168d931b36176c30191911b2147fe14a828b1aad3116943925d02ea48640de81bb2212034c06886e10d2e1b6c36e86a1244249a462280b9052a0a5c12a8ccf1b36) (ReplayFast.packedGroup 6 0x30748c181c521ee093c14b80b90e5e20ec3a087c10e5a21243b986db0aa64abc84e8cd7191206640cd8c5d185e1e8c87c82611a194abe0bc817b0dc21b74643813b0ada169458151838e0605dc9409182a54302e439888270f5a0e52940c0d301a21b6c90892791b7e4a049505211a4e636fc2418db6a30730740df8c73052a02548b780b90e62209c3d6918298cf338484e8199033637346338c370c3a43e4130825ca30731cc14a8ac4a1eb1b6c87a4c738db636446cc909d0aa6364a60ed1ed0aa635420bbc09522de43dc95c8177197232849678297017105de0bb86dd15fe05dc8c18c1d18e648440e1913124c631fa908d183257243dc04a916f038a093c90880b9052e4b9c07e8c76a42331cc95780fd25c931ce8c192b921ee05e490881c325ce31ca0bbc1772306307495c90f7012a45bc97692ef01724bac20086970d4214840e292e3049d4bbe8c18c1d012a45bc395872d108e21243aa874b030203f463f8c6f038632540e4859319194bb60bb9183183a4ae487b809522de05f495780b925ce4bae0e192e99a820a5c6cd52e7812a034c06286db038a093c14b8c771aa213e42a9813b1a921d0c22b882707721f0c201525da4ba4a6a957c72f10761d0439588470eaa460c60e81c7255d4b968c192b90e06034c06880cb018a1b6c64a8553257632228c1cc1d257243dc04a916f026e06fc94d8d411b360a5c05c872d10921f2c97291831b254b9604a870322de4ae460e90f71b36350414b80b901a6034406580c50db64aea0bbc17b02ee48440e190f72422093c0df84010d2e1a842908c7325c70a5c970cc771aa24b7e27c8b6898e748440df929d0756065c60e92b9012a45bc05c872b0e5e211c41d87150e824abc0cd8c73027613e46c38c370f46342463ec24522d131ce63e8c110f4631cc96ec03d25b7091403452afa55e31bc96cc4f9027548460cb8c1d257243dc94e809522de35046cd8ccf052e06640cd80b918aa30ac39687a321f2212467b82610dfe1dcc9084c1da57243dc04a916f251202e460e92cea5071b7457f836718ee354427c85769a1b02548b7825904ba07546868d090c3a4a0a967d2b921ee1c0c06980d10196031436d92c325774aec22b4c1d812a45bc95c90f7251202e439588470eaa307496b8c1d012a45bc95c90f7251202e439688490e960d9c967817ea5af071c66252d188b2114a965ccc50332313a60ecc1d012a45bc95c90f7251202e439688490e964b2c1b38185259f004496752cb832e02548b792b921ee4a2405c872b108e1c5494e8cc5033630843d18ceb194b00f40354c1d832e02548b792b921ee4a2405c8731104e1eb439688490ee64a74156817b25964b4496b8005007a49146758c1d194a096296bc09522de4ae487b928921c54b5622c84a4a5a731dc6088c7321f2314e0ea8c52a5a3066c6628cbd03aa099c12c52cb8e064a2406880cb03b24b2c11552cf812a1c0c8b792b921ee4a2405c8731104e1eb4397883b0f82034406592cd880a176c11892cb860a0e4a964c01d04594b1e350856b0d2e100429086dd15fe2bd42a992c589f23222961c0952583486495fd1fd19714af630e8446a5130a5494452bb8e5e20ec3e083b9006649b420252b9a1ee123c2408ddaa56f0a5466252b589d64ace07e813aa563115c6a4506f8b2641ba957d13119c14ab688587d8a55713e4954d23902754a9e30e8b10a4e71b6c93952a5852a0d9c0088013030a10fc12f52a3a34a1022950d09d1b994a7e27c91d2a423350404a916f01a6031436d803d03aa005412d83b90c3a484294ec70301a6034437186db253a19ac38083b2a53b1b7c87b867ca34f469c6e184871b9d4a6e6cc81c118fd4a6601e824322cb01a438c883b0f0e0ae287bd1650e071b8c38181bf0766311487b5297a2de328494ac1d72225440e05c9103057149be2f88d5ea4ab3114651520986ce2bda87bc703037e43dc883d10705360a7468e51079a720a646cd50f7a4d21c0c0df9107241234e46718d9b1bca354c04a8cb900f643dc05c872d10921dcc3a580d3017e031436d836703ae096413090fb02fe060c00885531b9e42742298dc308b245346ed5209a4d21c0c0df9107012a1b6c9048d351b3232dc6a8836724aa122c2479181a302373292acd5103ae025465b807b01a6031436d80b90e5a1cbc424883b0ee61f0412f861d1b9a427422b8dbf07724632904c49124d2025406980c50db6482490c916f194247f405c861d213a115c39791c124aa32b2904d209198a1244934807b01721cbc41d87c1241249bc398882710064a4c2a98d48a52715cc2c98d4aa4df034c06286db0866115c1dc8d11231a47b2904c49124d201ec05c8731104e1eb438181bf0d3e1a5c36d9209213a181c06280d30db61c0c0df849100f602e439888270f5a482422b83b9213a1cbc41d87c124de33048c68cd4a4df441c38186e10b4a1b6c06280d3037e124403d80b90e62209c3d6920908a6116439588470faa1b749378367161a2c0c2c991c92523177c696526f9b2a49ae2c984a4a4131b6c56292911b25473630e8af88e071c0c8e68c76a227444c10e51cd8e06441c64a926b18ea473404a8c6b00f6034c06886db052649bc64b866f0bb64a4c10e8767100a1ccc9045293847a311463c526f8e0631d41499107192a49ac04a8c6b0db6)))) (q (q (ReplayFast.packedGroup 6 0x17c46d9526d8906039c255856d0811491e03d85531b8e039c24180b90e5e20ec3e0872d10921dcc3a5872b108e1c5403080c90186126c6d9914d04b243dc0bf9163800601aa8a6c1d10026075c202926d1a5143de0cb86e10dbe098487b80a7015a015423850f78dc21b7c36e8477185e024c57347cf8aa61f3c8f6402182f605f487b802122c60aa48a68d98a2c7325404a86dd229a36641d383051bbe3382899c6710571315601380d68043008403d86db22c6021424b845308ae11641dc913305120aa46ca8c5518e544ce36d913322c5481e8f68c77091a4aaa8b1c0210aa643dc0be817b012a1b748ed8d9305520e9c1828ddf19ad343614591748043154c36d83671a1a008401380cf256143de04a86dd00c243dc8a68d99055247441d383311a6a455e6c3823f012a0aa436e83a7060a1b6c6eb80e722c6455c6e651639bae01ec23f8d510526479a8a6c3671aa143de0308d0d229a31cc154809523a2154c03d86db21ee445c8abc085092e035c33582c522c5445e6e38483222d43de0308d0d0aa643da8a6c55300c2343424690f700f61b6c88b8085092e114c22b84590772453414482a918fa36528a6c6db00f6154c24691172267125c46c5117812a1b746c98dc70552474407383a71afa0c141988d29052643e60eb823f222e02e287bc061012a1b8436f86db1a92021424b845308ae35041e182a923a211ec06b80f122c534361b38c1d06ce1f3e2a980950dc21b7c36d8d49010a125c229845708b20ee41e1847b0f9e33fe6a58c7d80f63156073914c8f9f0a2414780d701e234f2381d2731b6d05e66f284f9192d05de3508697080214849704095a4d21c0c04a80d301a21b6c0bb8179195a427493992c28f934a1c6c9464d86ce06120bcc17902ee0254381916f01a6034436d86dd0c9a070c0e092af21ee1f24923909d0f9e31543a588490e5a31f405c4c558302060c07e836718fd1f3e06880d30e0605dc0e192af012a45bc899928f01711f2687b864d038605e40bb86db0dba1f243e78c55213a31f6967920698ab370c8d38c53890a47223e7c7c921ee0344069870302ee19340e192af038205e494e809522de02fc36d80b90e561cb442388490e2a1d2c3b987cb25721f3c84e8c5301fa06141b38cff1b25314e63f8c89254a4af23e7cd9106ce314a3e4d0f701a2034c38181770c9a070c95781c122663432326c17902ee0254381916f01a6034487b8c55255e06fc1278297198a31dc3e7864d0302455c3a5464d8e06315487b80d101a605dc957824f052e331494e83ab1a7e47b49408179012a45bc05f80c5032e4b2c0cd8c210f46014487c8ceb015200f4122845900d21c5442387c9088a19341618b9a98ab43dc381929d02ee4a040bc809522de1b6c05c872d10921d2c3e58c55075606fc1278c7d0302004407e8c8718ee427495e8c8898fb1b6c96b909d253a4a4c04a916f01721cb442487cb0e56211c38a817918fa335c67fd2e3257931f636d909d032e02548b780b90e5a21243e5872b108e1c540bc929d03364b8c95e8d7d185e1e8c63e8cfea5c7001c03552d7832e05dc94e809522de33546bd819b185a1e8c63e8cfca527065c04a916f198a34fc0cd8c210f4631f46754c558e5a21243e587730e9645bc36d81c518aa060c0c08011244e0d9c6c88d9b213a4af46c952278e62209c4018cc52526354262ac0bf018a1b6c0cb922725724b4c6c88ccf213a06640cd8d9318aa30ac30e8051088a116405452d38dba4b3e1b38afea573338c6cd90fb06ce09840c2800f04b1489e91392caa4c71cd405c525f86ce497636d86dd254d476e64a85531911319e6f2855321e905e60bb870301a6034436d8c67038607040bc92af24ba4ae4923909d24e6481c1b3925f24c6476a92fcc9709163222923c1c1038605dc04a916f19aa321c92380fd24bd4ae66a3927322654abe9578295052e36449398d9aa55f35046a39273251149760bc8c670382070c0bb80950e0645bc06980d10db602e439688490e961dcc923909d24e64a3c92e817f001e03f412f9171192d49766338179251e1cbc41d87410e56211c3aa81c30ad605f41b3925d199d4a3e39588470eaa4b5a923cc871a8e364407e924682f305e487b928f23b7476c671528f82ee44cc05b817b032e4a7404a916f0332066c95784850916472462e8c2f0f4643e467f8261251d4abe8a890f4a26747b42458d5282f3319c0e190f702f244c694492e882f3319c0e090f702f6065c0bb929d012a45bc05f80c50db602e4395872d0e5e211c424883b0eaa1d2c3b987cb0e823434629909d02f2338c8988cd7254a1874221825d08b2024c13080ad183105e60bc817b032e070494e809522de06640cd9133027613ac2be91838b120732899cc3d18221e8c9694c53832e33540cc819b18b630b43d190f918a633f2686c0950e0645bc05c872f10761d040bb80d10196351c63b923f060a17e41184c6782ee0254381916f183a4a048c181c521ee093c14b80b90e56211c3aa8c671a1a071c6704d0d98ce1c0c0bb8c1d012a460c0e290f7049e0a5c940916f0db6154c686909d19ae44cc6444d0d82ee02548b78cd52266321a633c0950e0645bc0bb9281183a460c0e290f7049e0a5c05c872d10921dcc36d819702f634346338dbe9a1b05ec0cb80950e0645bc94e81772502) (q (ReplayFast.packedGroup 6 0xee4144909d24f201ec05c872b0e5e211c41d87150f824634150928118fa177c68a921f1a42346401f824700d946360108d9b18e6463468e4399810a1b6c06a845308b20a2434b909d0d3e181c93c807b0dba0d9c1cc80b901ce47246ed929116190e6614486970d3e181c36d86dd0e62209c3d6929d07322c345888649233e271c10b8d2ca53b1cc441387ad0d2e1a7c30392c31a71468e93491a2a50334948ad8d5ea347008493c807b19fe468c6cd829701721cbc41d87630e56211c3ea86970db6033484e869f0c0e1b8436e9281253a2c34588864925c236b666a85a51b594a7603d829701721cac423875502f64a749735281a50236da94ec72b108e1d5494e81cb8396164c66a52e7838e330294ec733100a20a414b85df25394b1e18283a6a5030a5c04a86dd1a5a36540eb85df074e0c1411141cb839633528d1c0210d2e1b6c066909d0d3e181c67f807b0dba0d9c14a92c7161a4a0407391a2a50349e405c872b0e62211c41387d50f5a4a041cc52e5878603c423d52818dba1b6c34b909d0d3e181c58692792502177c9728d2ca5031b749408d24a5cb1b6c36e8b110c924b862ef926119814b1e96392d781ce376a963cd39052a1a5c36d909d0d3e181c93c80b90e62209c3d692c298ab315422b52c38dba2c341cc9281842e271a67fc6db019a427404a86970dba1a849408cff183a350415283a7060a0cc463b8521198a03f427c8ddf02f62bd28d1cd2d0bbe36da6cdc24f1b3533fe94086db019a4274010927900f6354c6888d41053633fc94c91a3258533fe0108d531a220a6c60e80cd010a1b6c06a845308ae11641dc8cfea5871d8c3a0829b012a1b741d3830523d247d411f8c7723a234fa8bbc0e522ed4a0606680850db64a0406a84570772114c22c828919fe3072940c02125324ac494052b9a5120e52958cd4b24f201ec94480b90e6620144148731104e1eb46a9929d0bb6018c1cbc231060a0e5a94ec6730cad4a660738d4aa50300849408d52a52700e404c5281804249e403d838f220e02e439988051052307468885df0cae19cc6a547cf9b9e1a7c34b86dd25010336010855324f201ec6e380e7019a0a2405c8731104e1eb46a487cf1b260a941508d291ac6456e11e915aa503181c8e28b0ca35f08f415c40cd8aa6371c07380211b9e49e403d80950dba352414b80b90e5e1cc441d88270e821d8c3d680cd248e364c1d38305235d491e1b391179b8e1b8436e85a519ae36b62c98b02819b0a5c04a86dd1a5203346c983a7060a2b16886823f047a35f41d58d628f9f154c6e780cd852e2b12010c6db019a0084042909d092e114c22b8dbf08b20ee41e18dad007e375c03d80e709021f3c14482a3054e35bc69a823d22751f3e24080e70db619ac33786710bb6129c8388404804303346e6807b0db6375c073847f0042035414482a3054e35bc69a87cf1aa100860668dd70042354436d866f0bb603346e680950dba4a046cc83a7248e445c947c47f23254a0636d866f0bb611fc073807b052a02e4396872f109220ec3a587730f824a9420291178be236fa010c0cd1b9a375c06480c3093636fc88b8d9900423542936c8470bb61e14881d1330ccd008636e8095074e03346e683bf08fe039c010807b0db6491c20285db0cce19c4881828b0cf235ba881c47f01721cac396884710921f543b99102a48f0c146e6847f01ce01ec3e087c31076209c397874301720a4c69a91af866248fc8ed5117819a126c6df83bf0186032423f80e7004201ec36d8d51052a02e4395872d0e5e211c424883b0faa1dcc3e084050bb6199c3389103894e116421d845b08ba09746d68c3719fb09848d74c7d891a4662066ccfd05520a2406a80c70aa61b6c0668c731b263654229845708b20ee463e40cd99fa0a9c151828901aa031c2a9807b0db60334881909d08a6115c22c83b90786445c2ed86650ce2467c6968d671b6e369c11e80e5091a00fc89d519f80f6039c241914d81721cac42391238faa129a88bc07b222e34b46b38db7047a0394246919ea22f01ec073848318fa34946af81d7047a444a881c6db1b8e358c69480e709061f3e0eb823d0172444c39585db108e19943c29132819b33f406687ce99fb1b6c67e88d8a1ef025436e83a7060a358c2f9828b224634a2681d0ab075643ca67ec02119fa340c2a9807b0936125c6d99117258d340e2a980950db6340c335866f1a920214229845708b2352c8f68027077242ac63e8d3d0be647e2681c4971a9133f604a86e10dbe1b6c923829521ee021484e849708a6115c335866f08b200cc013801f07720f0c33880d708f6036404f80f10be618241038d0319fa4a646af50f7a48e0a548818553004201ec36d91db1b8e03f4073848301721cac396872f108e212441d87d50e961dcc3e0876302fe43dc335866f0ce2176c9368db324e634a418781d7044543de6e384830192033c061849b1b66453487b8258a48f154c36d8d490f9e021424b802708ad440e030802100f6025437086df0db61f3c14a9247010a427424b845308ae035c335866f08b200cc00f83b907860364338847b013e03c42f98609040e340c6db8d251abe120c11e91029a0701ec2468c7d1a0634b46b382392205491e2a9807b0db6371c073848301721cac397884710761f543e092470cd619bc33885db24da) (ReplayFast.packedGroup 6 0x12b2629c43318a5318695a802104ba125497586db091e12046ed912f010a1b6c24a845707860ee4948829500f634b46b38da703ae08f401f806d0e2a211c37d875f002a443407d80fd060e318464681571b014ad6010809504ba12542c185890b0e13ac04286db08ae0ee4229845925d60a5403d80b90e561cbc423883b0faa1f0420184a5239146be04286db08ae0f0c01384530dbe0a7c06b80f120ed097697583670042025412e847d25aa46bc6d99189256a49cc6e784851b8d49ce1539272a56b32241c786a30d2e1b74694834323af0c3c55551af80424bac12e92d508fa0d9c245847f087a46bc6ed82a70e0546be36d86dd012a11f41c786a30d2e475c94891a7235e34e48c4830f06862a9a6d6c07118eb47740e6425da5d60a54010807b012a02e4397883b0e82097463a925f1b66462424c92b5191131d612e92eb052a01ec05c872f10761d0401080950556161c27592fb25fe31d46d681cb1b66462464452ff8db644ba97dc0950556161c27592b3235d41e614f8c409b5b008404a82ab0b0616242c384eb25d60a5403d80b90e5e20ec3a0872d10921dcc39588470faa0d9c2b586db18ea075c12f843b039646bc6d692f50cca19c483c92f9a37e323297ac5db222608f49374dad854636b28d7cdc32312325a0e5c07b039536b6155809518824bc46e142ab893212746e1425da5d60a5403d80b90e5e20ec3e0872d10921dcc39588470faa0d9c010809504ba497c15585870b0613ac2c484030812004c12f86490956371a155d2eb052a0aac1b380d500c601ec05c8731104e1eb4397883b0f821cac423871525c64b32155c25d0c8e100497583670d3e1a5c303925f238a46aa12ec0210db60aac12e8dcf093a44ba12ed2eb052a01ec05c872f10761f0439688490ee61d2c0108095254a4bd412e42ab9b5a4bac14a807b01721cbc41d87630e56211c3c280210db60aac6e78d291ac6127411e91952267176c899866485574bac14a807b01721cbc41d87c10e5a21243b9874b0e56211c3ea878506ce0e3c01080950db64a9497d92f325f2161c15584eb0816176c33286711a5a46bc6b34dada5d60a5403d80b90e56211c3ea8021012a1b6c6d6829f04ba373c24e866b0b0619c46e392fd8b1212aa12ec06325d60a5403d80b90e5e20ec3e0872d10921dcc3a5872b108e1f541b38021012a1b6c36e92a525f24a3c92884030bb6116421d845d09d64b2445e825d0b0e0984061849d015630ea6d6c0210db64bf46e7849d1b594bf6975829500f602e4397883b0f821cb442487730e961cac42387d506ce008495292fb25f20a8c6ed52fb812a4944201843b09d6097c2c381d7093a34e297cc0950db64bcc2c384eb0816176c3378ddaa5e712746ed52518806494425252eb80424bac97b92f298a7314c87a52f7886647b42408d4aa5e7025424a85830b12021436d84570772114c22c843323da4bcc3de88470faa12946a552eba5d64bdc242848b1b8d4bde975829d004201ec04a80b90e561cbc39888471076209c3ea87c10e821eb497b8d49072e351c8c48499256a31da1cbc3bf072e352c69e86750956494420152f3812a4bca1cbc29f00c60a746a5928f0bb60e5a97bd2eb25c2008263ac0951a4a462424c8c75256b4ad42c352f581aa4bce2c384eb08054bc6370849925df161c63e8582a5c30a7403d80b90e5e20ec3e080951a9234449768d47231212649708c76a5db177c9478d4aa5d7008495c8d52a5c3161c07e830f09d6474a95cc6db093a4ae4897c2a7225d4ae604a929d25864ae497091891a2234f463b823d25d30c3c88f52e1a5aa36cc23f8db6a5ab121c2408dc6a5870a3c14c8d14a573025403d80b90e5e20ec3e092b91a8e12742c384eb00f6462468881cb18ed4ae604a849d0b0e13ac6a492a1877e100a94ec49d25231b6c6d6c2a324a531f628085a8839703f4066c30f23a5008636d8021019a072c84e8dbf1b5a31f48d18d9919ff379414b848f00f6025436e80b90e5e20ec3a08cff1a6a0a941d3830506624a0691f8c9499ff0a5c247807b03ae0e642ef8cff2225468e63e807b06ce1b6c84e8de51b7e123c14b80b90e62209c3d692b8a1f34b8c2024dad819a354267fc23d1add072e06681cb18fb039c6eb47338c0e19562ef8b08839700840668de51b9a122c03d80950dba072c6cc8d51052e187432a8d35054a0e9c1828331145e476a32ac021019a37946a882970db60e646b7823d13f90e6603d80950dba0a841d38305075643e46c341cb804203346f2925f1aa103369348cff004203341cc8c7d1b360a5c93c807b01721cac3978733108e20ec40287d50f8220a40e587011aae31cc6ca8675233e19520e5c02124f201ec67f80cd073231f46cd829701721cbc41d87410f821cac42387d5012a1b7414f81cb1b5a36541d38305066248fc6464dad8db6427437086dd162236b48cfc0850db64634324919ea31b021436d918c839701ec14b80b90e56211c3aa817b0396071c66d41cb81721cac42387550db642740e580b90e56211c3ea872f10761f0404286db0ce6467e25584a70ada116420183b908a931f603d836724d231f28c6c40508120ee42b692d508a931f693c829525410e6667f80cd0042468c1cc8c7d01ca039c6ca82a11acd31f601080cd19fe468c1cc8d9b010a1b6c06a84570786))) (q (ReplayFast.packedGroup 6 0x31f66b580950dc246ec2c385832522441c63e80950b0e13ac948807b01721cbc41d87c125061cb442487cb0ee61d2c39588470faa160c2c486db1b86129422c92451b664a960428452a48b008403d92a5257a351a8ddcd6b093a441c24e849500f602e439688490e961cac423871500424c749708d529ad7008403d86db237635ac97192451b2242746c99291220e366c05c872d10921f2c9899314a5c71b6c241847f230149166b591bb00424a44883924500f602e439688490e961cac4238715004201ec9719317263b0d9c98dd16303094c5e398882710061cb442487cb004201ec6a885730b1647b46a78441083a116c6a2528781721cac423871500da00148894d6ba376008436d8d6b1b22427424d8d931b364a1c6a05315a57a3502989c6db213a364c1de841f1b1d35ae23e91bb004201ec6b5910701724c4c36d909d0e62209c401872d10921f2c23e802125c64c5c98a93198b2215ca98ac47d004201ec98a53178e5a21243e5874b08fa030c064802100f643d46a9844106ce116422d845d030636c461d819700aa02a298acdcd257a3542971c72b108e1c5497153138042491636e8d9f95fe0d9c6a34d6b88fa01ec24b849b1b66349414c80b90e5a21243a587730f9635ac92284409ad70a6406180c900f6116422d845d1b3e30b402a8d471ad602aa952c07b248b4a946a351bb80421a7c34b8401248a4a4430391bb1a3a4b2c6cd51bba48a4a44883848100f646ec05c5209a57a34428ddc48125221cbc41d87c10e5a21243e5872b108e1f5438a80210db64824989808508a6115c22c83b9094e46ec202531389021004010807b25c610148e285df088e34d4660864924c1482637085a500421b746f28ce31aa6164c90452838802100c20483b9077e1c2c8e28dcea48b1004010869f0d2e491468e92831b364c2e30392cb8bbe2e52941c0d5090201ec36d84971b26499c984928ea4cf1f0441d872f24ce02e2922c481055a01ec985910701721cac396884710921c543a5931309d64a0c067802102ea025437186e10d461a5c96581530676055c03581b1007a4912941c07b01721cc4413880300424a0a989c72f10761f0439588470e2a12040be53118e5a1cbc424883b0e961f049828402a617120403d930b01724c3e14a930d85323442985c49701aa120436d872d0e5e212441d874b0f824c1420293098bb6496a983c0cf0d461a5c965815302be0cea965c07b01ee03fc0c2818106ce4b2a982c02100f600441df818526070d9c6a44021a4d200828fdc5a90a02351c643829723f54c0604a86970dba1a8415392731b220e9c19892ed8a7a1472975c6df0cfa34946af823d0cea27fa973c5830b0e1b8435186970dba0a841d385a90756140c19f52d59b22462463f92c781fa49be05c917b0275426604a86db0dba0aa41d3866b0cde0c1433885db0be249bc692823d213147a605c872b0e5e211c41d87150f8205f6035800708050086010809502fa160c8f48586a56b0cc41d351e98dc2318629d85a8961703c4399470b8db60976042845682fb097401086df093212746cd817d1b2231843858d5f0cfa1c0433a8d25047a27fa385c09501aa1b7412e8021093205f46c883a7060a12746cd847d00f61c2c1988d471616321a385c021093205f412e8d910dba035404a83ab1af60e9c182849d1b3611f403d8d25053608fc05c917923d105f612e8021093a366c24c869f0d2e05f46ca870b1ace1c0469686070bbe08f44fc470b812a035436e825d004205f46ca83a7060a12746cd847d00f61c2c198925d9a9647266468b0b852e28ba385c17d004209746ca83ab1b0212746cd847d00f634b414d85df047e444c0eb8d4a82fb0974010849d1b36125436f86db239205f433e870b0e02364c6ab861d0cea2f22385c021093a1b7c0be867d04ba366c8e48297092a126423e807b0d3e1a5c3038b0b0e1602e2585c0951ac634a48e2823d16151c2e397883b0f821cac42387d5077e4a3c20185df09d634542be867525f905f612e8021093a366c8e48297092a11f406a807b012a1b74385817d1b260e9c1988305145e32220bec17d04ba008424e8d9b24ba47220bec70b0042125406a825d012a1b740bd817d256a364c1d383050662335c6ef8c88a56b11f403d825d004212746cd91c9052e02e4397883b0f821cac42387d5077e100c275857d0b1219cc255470b84ba008424e8d9b23920a5c24a849908fa01ec03392b5258e34a48e28d930e1608fc1d58d7ca58f008424e825d24ba366a95ac25d004212746cd91c9052e125423e80d500f6025436e817b01721cac397884710761d543e0876325ce075c2ef928f04464b1c6c9525185220a6c68a516d80ce34f4688823d0bbe45b28e4c021092a11f406180d50192097404a86dd239235246a083bf074e0c141988cc518ee03f46ef8139032e066c965873d0e8630840288847104e02a43ea87c308b249428e4c25d004212746cd849508fa01ec6a48d1105364694976512f861e369e30e8aa698c312646db425da4d20972399c063053e035a33bcdc71bb61874200869f0d2e1b6c36e87331a590976010825d0866125495a8c610cee4724629c6db090a44bc87a4677810a1b6c010849508ae0f0c84e8d9f012a160c2c4845308b2349462992911abe472411e803f00da1c6441d87d90cee) (q (ReplayFast.packedGroup 6 0x4abc05c872f10761d0432692ff1b0236649788d909b03008404a86db0dba1f242c3858325f646bc6c0836715f218749788db29b0313ac6a38511256631da3e4c6db0dba36fc6a88de5213a0d9c8e68dcc8c9b01ec3d68399053e0e5c95780b900421b6c6c092dd0f910e5e3d68399004201ec04a92bb261644c405c872d10921f2c1cb8d411b36366498b8583235e364a1cbc72f10761f0439688490f961d2c1cc802100f602548d185870b0613ac8d78403072e004432651a3804201ec6f28d5123464c5c6e6530ba0f20e6295dc7ad07320a7c031802100f61b6c6c0913101721cb442487cb25ba35046cd93171b26021495d52dd8e62209c40180210dba2bfc2b983670b263312958c45d118d36061cc829f18821eb61cc829f00f6025436e87ad074e0c141988d812562093c614924d052e02e4397883b0e824a0424c923f190d30a603d8c29052e02e4395872f108e20ec3aa8741247e4b72614d30b18ee30a43ac52b1893a126c6df8c8719aa164c91f8c9d993a07326c0c7ad0732025414f86dd074e0cc4182802100f64ac41278d8125ce1254982829701721cac396872f108e212441d87550f961f043a0931509d615f42c49317039a335a98bc3bf25794c562018011077e050464453058732025414f86dd074e0cc418283ab198a34fc63b80fd247e377c39e81970336211c61087150f4601c41228ceaa5cf33fc6a84d818802008403d86970d4215ac6c08521052e02e439588470eaa2da427c92dda5c231ba958c7ad0732025414f86dd074e0cc418283ab093a4ac46708d87192a03f491f8ddf0e7a065c0cd8847186e1c543d18071048a3422958c7ad0732025414f86dd074e0cc424e802100f61b6c6c092b101724b3412a8b98a59b1b7457f52b1892e1eb41cc8095053e1b741d383310e5e20ec3a092b1191203f496c52b18e5e20ec3e0872d10921f2c3d68399012a0a7c36e83a70662030c0648063004201ec36d83bf251e100c22085db09f2116422e86672592304493dc2c30155360635086970802148437085a5198a31dc2c984f916c51eb63d68d8100421b6c93d87c99a8236446cd909d0f9149ee6c0913100f602e4398882710061eb401086dd26324b3c926cd510932351a3d6cd812262008403d80b9249a1cb442487cb0f5a36646cd84951b260efc98a47ad87323604898807b01721cc441387ad0e5e20ec3e0872d10921d2c926829f00c6008493d8367030a0044966527b9aa212541cbc731104e1eb4397883b0f821cac42387d51aa60e5c6a4524d9b020e6414f8063004201ec04a80b90e561cbc423883b0e2a1f0493d92b1249a35d495b85db045a076496e8cf6a56f02e4397883b0f821cac423871521f14ac62b584010d2e1a8429092df18fd49ee03d80b90e5a21243a5872b108e1c54010931d07320a7c958524d853e018c1929237046200bc2ed815309d610226c0c0210dba126c6c08d9f9b3e36426c0c49d00f6493405c8d8100f6493405c849d004246fc93bc6e10b2616945c6524d892e0e6414f86db261231f2904c02125a546fe95b8cce9b03366414a8d5098fb1cbc41d87c10e5a21243a5928f080a4c146c94399812a1a8c34b86dd18fa0a841d383ab067e0e6423e8719252235f61279279091e46fa38cc47d09024b9c9714399873234b463e80210e320e646c0824f075601ec6be4d81854202541d586db0cd6340c6c0823f10e935f69048d8087331c6463e809500421b8497385a507324934660439985420e3c36d839924a6366a38ccd7d18fa1c6412783ab00f636046969209812a0a8436e83a7060a0a6c05c91418e561cbc423883b0e2a1d8c8a04d7d9afa31f438c824f0d2e1a8c36e82a1012a0eac1d3833f00421b849048d251982462493b52098dba0a8404a83ab074e0c1403d829b01721cac397884710761c543b1839925e235ec8a0c23f00d23336002821a87330a6c03d80b90e5e20ec3b18ccd22820e646a84ccd812a0a8436e83a7060a0eac666823f24f5450603d829b228135f638c8c7d049e00846be9313092a34a41df9209052e3442904cc7d0e32093c010807b01721cb442487cb24114c4e66086e124ef1694926cd3522af164c5c64d7d812a31f415086dd074e0c141d5807b0536177c05c89e30e5608fc11c8847199a33cc3aa924d038d1c6604a8c7d05421b741d38305075601ec38c8d811a5a08fc6b589e30526352a4f1d27701711c6663e849d0dc2169424d83ab00421c646df8d2519aa278c6bd471998fa1b8424e85a50d2e1a8c36e82a1012a0eac1d3833f004235f469a8cc10b2607340a6875916c620ec27687191a6201ac0ac803b189935f624e8c7d075643cc6be9156a3770a4c8864d7d98fa1b8424e85a5092e0a841d5802100f646ec1498d6b2626335c6be89e38b2608fc4f15313a51e1ef4423875526173314970c593039946ee04a82a10dba0e9c18280b90e561cbc423883b0faa1f043b191bb24eb10140098222a377191c15086db0bb6199c93a867124c131f663e91bb1b294b566cd930b1a3946ee63e80210dba2bfc1b38d4a9ad71b6c9844c7da37631f468e8d6b004201ec04a92e10b0e4a4427591071b364b54985c69f0d2e100498552e1804201ec24c849d092a36446cd8d930bbe0efc94793150f7e491642487ca98fb31f48ddc47d0902121423f929121e9) (ReplayFast.packedGroup 6 0xc3c55046fd8db646120c1c39700421b7c0c1867d0e061c0487f86fd0cea279c3c2c247047a487c68c46fd8dfa0e5c0c187030e0243fc9758c2900f602e439688490f9634f436d909d1ac6008403d92bd077a107c6ad4703872e1b7c0c1867d004223645628183226201ec01086fd072e1b7c33e88d90e0602e439688490ee61d2c39588470e2a05d43c247038db6366c6c88d410cea427438147859aa6495c57d44458c3a35020c1c6fd072e01ec04a86dd03060aa41d38305088a1e1497f83210662126c6bd8c871a1a351a3c2c397088a1e148fc90988f0b025436e82a9074e0c1403d849b1a4a08f414680b923ca351a222cd5f093649cc84c918b1a79060e37e80210dba060c97f849b1b3d060e37e88d90f0a0e5c010807b0db62bbc6c88d1d213a08f41468d931a8202e40eb872d25ea212433786650e961f2c06380c10ce24674130826504c630ac67b80530156029c22c8197088a094c0c14aef80421b749678aee96cb20c440c4aef8dfa23641478b970f0b01ec36d80d5093634946c88299047a02e4395872f108e20ec3c2876315de176c8814aef9a4a46546a348d9872e008461246fd872e008434f86970dbe100446c867d0dfa1c0487f8607158a4b2c68a46fd91b244c401083970dbe19f461286fd00f61b6c05c872b0e5a211c42487d50f962bbc6cd8d410cea4c5c47384a725a2364a577c8d9226201ec05c872d10921dcc3a5872b108e1c5401083970dbe19f46128aef06ce2bea46cc6fd0db62d9415488d896cb1bf497f839700f62d948ff80b90e561cb442388490e2a1d2c63c8c7d06ce347411e807098fb008403d931a98f301ec1cb91ff01721cb4424874b0e56211c38a8021249e4c6a5b2c39716ca31e4961828d1a3931e65b286fd172f01ec05c872b108e1e1436d8d11047a44cc9434b65872e34f2381cd930c3a2e5a37ec021072e1bf438187010dbe19f4612913100f602e4395872d108e212438a874b0ee62d9457d8367158a366a57dc02100f61b740c28afb0006003c03682af04b1309636e924f15fd2d9636f867d1a7a2bbe6a98ac58cea2e6a381c497093a1bf406a8401072e008404a86970db61b743508703074e0c1419083310a422b14612828b18f22d9412a8aee984b0e5c03d80b90e5e20ec3e08741262a31e46128d8722ea3252612cc25258931e66b784f918f12b162008d511a9231dc1df91f509f21d1c3e384028e07125c24e86fd0186035406780c9072e008403d86db0e0647fc05c872b0e5a31f442388490bb61f543a58667259219c425584a708b22b146e68d9908ba0d9c61b8183032e02a2562c58b2412365c6c9845b0852363a381c497093a0e5c010807b1a82354469e8d49051e0efc05c872d2622212427687cb1a9e110422d84291a891bf61cb870318521b7c33e80d5004201ec04a86dd01722b14397883b0ec633f41d390ff060a47ac68a86fd0cea346412389e699fb1c0c56283971852008467e8d5725a634726abc07b01721cb4424874b0e56211c38a802102ea08f4943806d0bbe000c6cd9257030933f69698d569853441c92890fe958b0e5c0ba8703080245b46a94703893a03541cb807b012a1b7438183a7060a2b1469a8d6f047a0a3405c91e519f92b161cb8c29158a47268fc918b85263452562cc29012a035436e8703074e0c1424b839700f602e4397883b0f821d8c8c58c25158a34a2612c07b01721cbc41d87c10e5a21243e58021077e4a3c22385db184a094c966518b812a035436e83a7060a34546b1918b077e08fc2018d5509f2474463c4c2981aa0e5c03d8c2899fb0354614c6db1a7a3444146823d01724a1c936872a8e0712741cb80210dba1c0c69a8d6f1b3208f46a887c986ce2702381c703092e030c06a80c9072e01ec36d91ff01721cac63e88470bb61f543338671094e482422c8d1d1b26355c22e845b047a46746158cfd1b1d1c0e24b8397004201ec04a8d3d1a820a3c05c872d2622212427584f909da1d2c63b8399a60e353a1cbc09507320a7c1cb847d0c9a46bc38192790f92366c2458c288f9349e401080950f924bc46db51af8c9a11f4243848d1853375c6e391af0b05193623e8481090a11fc97190f50b0649cc8d78db2872f0e5c1cc829f00f6025436e8c290c9a0e9c182833123921c0c92e824ea39301ec6a591c91b7d468e6a592d31b2936fe6ed8d81893636da614c39707320a7c010807b012a1b7432683a7060a0cc46148c41049e36fc07e91a325ce161c6a584eb052e474a614c64d0732025414f86dd074e0cc41828397004201ec614824f1b7e468c97384951a96371c14b8d80a347100434b86a10ad641e629092de9b7f19341cc8095053e1b741d38331072e32326c0c0b9262e49143964c29880201ec34b86db0d4212743d685211a96323496680fd09f22d9412a91d28f5b12746eb464d872e365401086dd259e352c1cbc7ad07320a7c03d80950dc21b741cb838f074e0c141988c290c9a36041278dbf0b0e160c27591fa9b7f01ec6a89281052e45fa6c0c09524e636fc2c393010b0533fe2c988e098530e5c1cc8095053e1b741d383310f5a1a5c3508401260a193483c8cff0b0e4bb42c1464d872e4c141cc8095053e1b741d38331060a0e3c3d680210db630a46cd92cd0cd6340c16188e504a622321cbc7ad07320a7c03d8095072e))))) (q (q (q (ReplayFast.packedGroup 6 0x32bc2ef83968f0b1b8c37086dd1381033e01092c0819b193401092190db603343e59289019e36fc6a5861d0f09033e0678c7922121b740648095032a00bc07b8d0d08fa48dc18292691bae32346a584f900fa474a692cc771bbe331263cc02119651f2e01080cd1a1a032432680950db61b748838c79196644240ca80f7238e49a43e54d0d8042486497984951b8e33f630e8d4a98f31a5c326869f0802181c06680210d42376c6598d2d1bae177c8848c8d0a4224c627c8b7a82ef1a5c34f84010c0e31f463c40cd88fa035406780c90c9a025436d86dd01ce03346868cfd251205dc8848195005e03dc1168d25086642748f68c8700fa02e491b872f060a24c2692c5f9093d33f6066864d220e33f2686c0212432025415592f1092a351c30e8db299fb039c23e80c9012a1b6c36e81772212065407b87cb086642748f68d25190e01f418787088f9711f401092190f9601f405c872f10761d04612861d1a5233dc6444c25992e33dc69c47cb88fa35246888c7700fe0c3c05c917b23c105de01092190db632b465c909d23f9033606a80cf0192193404a86dd184a065401781012512033411685db02ee1254073847d072e352462e807d0076438a0bbc64d184a442406680cf0dba032404a8195005e03541169237060a176c94480e708fa1f2c0bb807d256d1f2e200849f0dba032404a8c25032a4a2407b910901ce11f43e5807d01721cac397884710761f543e08741231a04e464a47cb8dba032404a8c25032a4a24073847d072e442407b92071aa1033636e80c9012a065407b91090d461a5c1a180cd092a1f2a62dc61d18ed1f2e94480e708fa008490c8c5b18fa01f405c872f10761d043e585df192e33de187813898b7100434b869f0c0e039c23e83971a52316c64440cda2121a8c34b834308021a7c30386dd0db6032404a8195251203dc01880e708fa008490c849f08aa11643e480cd02ee01f405c872b108e1f5425384a50b262e543248ce28f93100434b869f0c0e379469a8c950bbe316a066d28901ce008490c87c918fa01f405c872b0e5e211c41d87d50f8212948cf856d192e033469c4c7d9aa6177c68847c988021a5c34f86072512039c63c807d0f9131e66888c7718b70c3c56c4c2581ce11f4010921919720a748b791fd092a32dc05c872b0e5e1cc4423883b104e1f543e08803233e4c623e4c0b90e561cbc423883b0faa1f048c6464d8042025437186e10dba0a8c934864d194e020c89b8195004604043e480212436329c900847d092e127424d8d931b3236441df8c248c9b193494846fd8dc21b7c0418081010a305423b92b1195d193632680210d2e1a8424e849b18b61bf465987ad221241e46464c5b8042126c23e80cf019249a404a86dd1a8e32b403e82952212065405c8c8701ee1cbc41d8741027233f41878d248dfb008424e849b092e193434b86a10dfa32bc6e6910920f2322237ecc5b093a11f406780c924d20a8c04a86dd0dfa44240ca802f01ee08b42ed928f072e1f0c14a88271aa231dc3a192d88dfb008423e80c3019249a415186db19420a5437e839708b2116c22e85db19563054333805524f5316e010849d092e11f40649269012a1b7462d8d291a9232bc6e6829900fa31f262dc47d261e49a415186db26120e5a326d2690546008404a86e30dc21b743268ca7010644dc0ca802302021f24010921b194e480490c847d092e127424d8d931b3231e46c849c1810644dc0ca802302021f2667b80d68c9b49a49488021093a126c24b847d019e0324326829500fa0a8c04a86dd01721cbc41d8741138233f43e48cb30f5a44240ca8c5b191933f601080950dba32b48848195190e00bc07b8139060a48da3e4c021012a1b743e48caf1b9a44240ca8c8918b703dc96c49c18c9a01f414a847d01721cb442486ff0936125c06482a318b633f44e08dc698b701f40109219012a1b746568d251b6606540eb843f01ee040400a803b18b533f6010849d092e11f406480950dba1f246578dcd1a5231f68848195191203dc4f3c30f253d193601080950dc61b8436e929913ce352c650864d010644dc0ca810118fa1ccc67bc0f1036d31f60108ca1221231dc36e8083012a06540808c4f0076486424b849d093635246a88d4718f310fc612c4f9172f01ac2018afba29e1c524f3d2912532125c24d8d111a8e352414c89c180fe11f4151802101721cbc41d87c10f9232cc3d68d6b2212464464647c98042486421d86fd80fe1b6c1cb80b90bb61cac33388470ce2448a1cbc07f234a4a3a0c1cd1d1b361a7c34b86db0c0e36442ef8b92804349a43e4839703061bf44f38d4b0db611f4010807b0dba359c97f8d2d047a426c4e0825313c92bbe36d91808f931bf40c186db1bb6123c24587859b6e42746e346fd872e008437e89e70f921c043c289e8958b427430347c993ce1bf40c180950dba0aa41d387c905162b14182807b1a5a0cc497f8c8d1b021eb407e929e958b1bf43e4828b012a279c36e82a9074e0c1403d823d23cd279e0c18d9524121f2246cc4eb0b0d1f2e8ec8d388f93060c6a546fd83060e5c6b34183872e008404a86a30d2e1b6c36e818308fa02dc240848508fe4b8c87a8c5321321bf43e4909d2312364c69487cb25711f26240847f00421b746928d911b6608f43e492f68f970d0c644870386ce) (q (ReplayFast.packedGroup 6 0x2fcc5fe8c0b06ce187457c85812312181c32a8bf880db02541288cb3193603ac036929084a34a440668095093a01b40bb8195027a338407587ac832b371c0758cd682ef36540758cce827b154c96940cf80422f6c0758c00819b35240668d530916328404a916f198a033c09e8d5309161cbc41d87c102ee46242c38d4709d60efc63e840a82ef354c2458d510aa6489a067ccc51a92354c2458095019e04f605c80eb1a95033e6a9848b0e5e20ec3e080cf249a0efc63e8404819f1cc441388030e5a21243a58cc5091635042a985770ae613ac2c78398819b352c151802117ce03cc6508d4900c202543708cc501d601b494e80d70b4a35442a98cfe812b025414a82931a3902569868d4080db126c24e847d22de02e4036849d00421b8c1d8890d00420254010836702b61604966409582b62fca036c731104e200c39688490e9611f46a08d491942351c6a58d51198a154c2c9857109d613b41cc4021819a033c934806d00420c343804021819a033c934806d012a1b7415283a706620c140428021226e06542298785032e03dc24b8d25052e093a010c095019e0334934806d054a1b741d38331060a018c36d909d010a008490c8cad22de328463591af027a02e414b825519721934855866a827b1cac397884710761c543a08cef00d501b60678085012a1b6c36e813d00da0654018845701aa11f424b8c290e0901b6067813d0db642740668021193e32b4651823d051a01b4127848f0bbe4a5a09ec0cd0042025435186970dba0a841d383ab060a0cfc09b9109242e327c11f80710e2a211c3af8177241d033e93480cd027a025436e82a5074e0cc419084b50dba033c04a80cd074e019c4c640cf8dba033404a802124321b6c0678ca1051609541288ca30c9a19ac68182c3111119366598c9b18d61b8434b86dd0d42127424d8cb70a4216948c78cac896b033409e80950dba0a941d383210dc612d41db84538dba020c04a819501ee00bc89b8197019a0a941d38331060a018c3c28d25018611f403e91470172114c63744b5819a04f404a86dd054a0e9c1988021195e45bc6358095019a1b741d383050042326c659847f01721cac397884710761d543a081cd027e16242c991b8827b03343518697027a12d488491770c9748141d5833e896b038c0108c9a827b033404a86a30d2e1b7409e8289074e0c1425a8083221244dc0ca833f032e03dc1d591c91a4912d60108c9f02ef0a4c650413d827a12d406680212432019c36e864d049e05dc247848b23aa194432591ed047a271c12991b48c9b04f423e86dd0c9a020c04a819501ee44dc0cb80cd221212d436d82a90cde0e9c1828d252132121c87b8c88827b04f403e807f1a9104f60109219096a03343268705055205dc12780b90e56211c38a813d0c3a456c69447058dba020c04a819501ee44dc0cb9109019a0e9c1828d2500fa02e4395872f108e20ec3aa8741038e04e4637464d896a00846518caf193e193423f8cb28c9b08f40108caf00fe033404a86dd01721cbc0678ca110760aa43b191c3074d12d60668021012a1a8c34b86dd05420e9c1d58305067e04dc8849217195e327c03f9141017211f438c8c411af9114e397883b0e824442188c675094d0c3624b92fe80db1b6c84e8021012a125c38580310786437c6558ca3195a327c8b7803f01ca08f40368715108e1cac05c848119650af6245915082f3316c64b41779ac634f430e8d72827b1b740418095032a040469e8c4f0e0a3442066d27d0042486404a86db0dba19340668ca71b36020c0ca9201006204f403e82970c3a364c22b847d24d2438a09ecd41019b193404a86e10dbe1b6c066813d053e1e14067808508a6115c9728732827b033401080950db61b740bb813d010a427422b8cad0062065209ec1770c9a441c06680212432025435186970dba033c0419109226e06543c28343032e03dc08081790b0e13ac15e830d0c3a34a46d98c8918ba1404187803b1b9604f439e88470e6e046c267841f1b450c361868d48857b02542c38c691b8600ec2808c251bc61cf442387370236133c20f8db082f31b740418095032a03dc8848021243205e418691ed1a5232240eb830f155604e412987431426209c15e876515be1924111430d8dba020c04a819501ee4424010921900fe122c30e8d1118ee0c3c09c8743104e1cc494c80b882f31b740418095032a03dc8848d531bca309403e92790e86209c39892d7017105de3269107019a008404a86db02ee161c275817908660214229845708b200c41dc83c321be32ac65c8c9f238200fc247840b0f7a1efc3e28847109220143da86ff0ece0f7c1ee8021243216bc8b78ca103ae46548f5801504720c4418684b5237905e6066809502ee161c2c184010c9a1a5c35080cf22124bb20bbc6970c9a1a7c2008607220e033401080950db605dc219808508ae00c41dc90df197247042478405120a1f0441d872f250905de34b864d0d3e100430391070042486435186a1234e1f2463c9109068614840bb807d02f218748e28dcd126232220bcc6dd010602540ca80f72212325c0bc8d39061e4b5c8e947c98c9a10048d38021220e033490c80950d461a5c36e80e70f96020c8848195068603dc0bb87c900fa02e4397883b0f821d049418c2509f245c23e5c0e70802469c0108cb9193e) (ReplayFast.packedGroup 6 0x33c23f80b90e5e20ec3b1813d0446075c5f3413d854635aa036d27d027a01b4229843f853e1b6c2f9925a827b1b8c09e83b284a30764103413d827a364c6a082511b3618740108bf3199e1b8436f86db1b2a10bc2168d970b5211c46c7859908b62c9209ec13d087e00845fe852100d910fe036813d04a210fc290c29f00c61b8c37086970d420ec41aa815b02ce08c42d4857d08af105c28e443f8042302c92f8be684a304f4036829f0db6127492941838306336c0708c18830703ac06e8c32827b04f46c98d990aa6366466792771b2904f609e8dcd248e352209ec06d04a245bc37183b1087e148409e8ce101d611fc37085a52512060c09e8de51aa20d9c30e81d5088b47bc12f413d8dc216942a9813d22ae3312128c06d04a215cc2b88457088915ce14a91bf1aa2352c2a992768ae30a7c23e84872421115e22b85219bae04f46a5445781d6331409e8ce0888b45bc05c86790889060e36e8ceb1a1232f41b385530305111639688490ee61cac42387d50dc60ec421f80f3053e45bc03186e10dbe1b6c33582c701920984142804924520d540d892370152074422c923d1a9633149358d50887f018c1aa90e884a300845f3836704a10e6624c8606839718746f240cd8e6202e2036d27d00da033422982ad24a903360e580cd0042109c5f941cb819a00840e5842717f9072e351869703960d0c21f80cd084e0e620e5c06d03821b8c0e586e10b4a00842c08c071802455c5ed443f988a01b2186c54d0b51094637085a500421b742c08c0718022f6c0c1c59315ed033603680d3252203346c98d9b088a094463f86a30d2e0d0c68e80d32522366c6c885df00422fcc34f86070dc61b8436d86dd03062c2456a817b061626046ba81610361094606992911b3604dc94d8553088a060a066c69700da034c948869f0c0e1a8c36e80cd1a52373c8e28251068632241879303154909466e386e10382335c2d28dcd0b262ea2066c06d01a64a4434b869f0c0e1a8c0668343061a094421f925f1a2110fe187857706ce31da128c6db0dba09441b38da6873300845f3836708ad0c3601086e10dbe1b6c36e8c0b1a72325c92b830f154e148455040cd80da034c94886e30382072c06642ab88ba03848d942598de62e6a0e5c15b0761033634b869f0c0e00845f18c0b17f216049654089a3620262036d16f0dc201b40668453073215cc0448d931b3618740e592ef080231cc2b841cb89320c32044c6a30d2e0d0c36e8367011234a48eb8c8881131a8c34b8343012a10041b3845701e60224326830f24be325a044c3670db61b744528aa1154e10f42a981790c3a10fc07e8d391bca0aac0eb858709d6072c0a087430e82209c41d87070eee1d3400a825902fe00dc0448261032e029c61d45738732033422986a30d2e01b41a180210d3e1b6c35086070ae62fcc6c98d1d1b22366c63f85df0c3a060c56a8553061636646ba81670a3a2b722b9c697019a1a7c303839908a61a8c03683430dba0d9c2b98d291912373c8e2830f154915ce1cc80cd08a61a8c34b806d068602548b785728aef1b6c36e830f190e325c0bc86548ae70d9c36d86dd0ae62be4550861d0aee34e22b9c36708ae15cc2bb864da4be34e22bbc1d7061e321c6378c8d192e05e42ef80eb24c915ce37086df0db61b74553852188762a7c216847088af008436d86dd17c62f548978c0a8733033422986a30d2e01b41a18d411a2231dc187825108024bc460e8ac684a31a7c34b8d470c0e31f456c40cd8d461a5c036834300421b8436f82a3019a1c3c6538caf17ae327c6358cb300be03cc18783990936035c04082510df90e6664f8c6b061e1a5c350929d195a148465b84f91581033603680cd08ae0194200849b25e20a8c351869706861b8436f839901e6035c04084770ae6364c6398d95256230aa2b9c6db0dba0d9c45288b9117a22dc8ed843b061e34a222bc6a30d2e0d0c04a916f0d424a4494e847d0a42115c6c98d1d1b22366463f83bf09f2154c55b89d9042e102c0bb926688af4a74948836708fa4b348ed845701fa34a46d98dcd032a279a22bc47d0aa6476c69a8ce10f5a03f418780eb0e110e6635186970686008436e8be317aa2fcc2c08702819b0a8c35186970686008437086df0db62f9c6a08d491a2231dc02f80f3061e033424d80d7010222bc455825188ee10ec45340cd98ee1a5c350929d1a8e14846a884f90aa62ada036c0cd00da114c1cc82512312100422b8d9318e6366c30e85719b32333c37086db0b4a365425ac593170d115e8c4840108a60d9c22b925f222e2bba22bd1890802319c96942518d2e1a7c30382510dc61b8436d86dd08ae364c68e8d911b364b542ef861d161205ec89e898088af1a5c34f860706ce115c6948db31b9e177c8d544578dc2115c2c185870a0616a222bc3670db61b74953813d1bc9114e95f870e87330334036830d23120e646c983670f9d0e6634b806d0d3e45bc0668251061a4624303856b012a1b6c36e83991a3a36446cd85df0c3a060c584817b235226021ccc13706ce0e6433b92f887330d9c92f847d018634e467181d701d602e439688490e961dcc12c826121f605fc07d915e861b0c346c992471b990c3637085a5061a366492f8de4861b1b6c2a991a325a6333c6cd85930c3a2e1a128c0210d3e1a5c36d86dd17c6))) (q (ReplayFast.packedGroup 6 0xbf236cc6ad0db10de636e837886e31b741b847378106415a0c7c083031d0636041818c8327020c0c940b9886602e239ac6b3210d00860108c008e6300845fe472f80422fba396c02117d51cae0108be68e3300845ef470580422f3a381c02117ad09e613c86f08dfb492c034468f80f603ec0cc817e8cab16646d6464b8b8600d22c0c6370de115c63c98521905a1e020d7c38504fd06b60d786ef035912d60ad83b488a7191413f441b851e03a4159440d8c8a11c20e5c6f703990646032841a830720143d741798616447a05cc06d0d461a5c05c91090c9504f625a870e817302e409e817900da0eac15086dd074e06fc36d8ac30306070c4f2852103222e4c10b93131a59064634f8697084e181a0c1c02117aa2fbc1858be282f304f4387806d05421b7405c83a7037e070c1d580210dc61b8434786970db616048ed85531a6a361c6a88293061648fc553874302f6209c4a187650362049c886816314ae1b641a68ada827b01b415086dd01720e9c0e1813d03221484229413d80da02e41d582a10dba0e9c0df813d0306070c37186e10d2e1a8420681b102c6146c290824f02f2072c30e8d111a7e353c18584ef156d148603682a10dba31141d3440d87560a8436e83a7037e04f406990ef0db61e8c8d682c30cd6093c0bc861d1a2234fc675830b046e26ca0c8c553188a072a0c1c06d05421b7405c83a7055a060c92a8452830702e437186e100da06cc0c182a10dba0e9c06986db081a187487f866b05860642206c6551989064696682531465060e03682a10dba0e9c0e181bf07561b8436f843b23b6154c6708d351b0e30dc185819b08ee250209ec02117aa2fbc5f1830b032102e609e86970d46148419f81830172103225ac6db173241cc36d817b130d103637186e103661b6c0aa8824830703cc03686970d460cfc87986e30dc2060c89e91ac830701b40df82a101e6020406b80490dc61b84351869f0d4209cc0aa81e30362051401a80a9081a0f8c1e940b980da1a5c3518521067e06fc37186e10d3e1b7c0d980b923124a74303824f08a618746888cc51842351c0cd85df12da10ec23b895481731b8c37081b3027a1a5c3518521067e1b7c05c8c9b196e305423b8cb30b4a164c22e84b512a502e637186e100da06cc09e82a10d2e1a8c290833f0172060c2b88ce083071b8c37081b3030615c62a9885f096b0554435418381921b6c6a881cb0ae230da05cc06d027a03cc34b86a30a420cfc0df90f3054201fc06b847d096a33046708cc518320a4c2a9861d21fe126c0c18cdb19aa02e422e83bf0e6a110433bc7b10fa112d6036813d0d2e1a8c290833f037e43cc25a806d0d2e1a8c290833f037e0a84879813d01e61b8c37081b300fe1b7432a818302aa21ac4a58255228d195637086df1842066c6a5847708ba254225ac2a101e601fc2a98d351aa230dc149819b01ba451a09ec02117c601b415086970d46148419f81bf21e60c1403f8be70526064432a808101e204f406b824f08fa12d497880cf17f202e48bc91ea896b00842c08021180e2f6c37086db1802169425a465580422f6c5eb86e30dc21b7c36d81b3179e066c600847708ba255a2b8c66b03360b0c42c88528a430eac036443d908e1d220c8c02117c62f9c149861d027a302a036c6e300da0eca04ac0f9027101b637183b100da02540318355246e00bc86f81bd0d2e44243508175041a14840b3851b0dba020c0c986e10b4a064466b8c891b9637342c784ef16e506460cb843f226210f415e807f03224512290c09500422ff45f3843f0c3a302a21eccc50c3a338a0e5c1cb1aa1064687e80eb19f905de01883fe812b01b40c88d9300fe333c0ba921b1a3a442435186970686083404a8d410c3a366c1518d9502ee11fc05c872b0e5e211c41d87550e821d8c21e8d75061615c221ec02117e6059c6cb81958b3207320c8c06d22121a8c34b8343032a441c37183b10a4205840c8843d01e6012404186e10dbe0d8432a82c3085a11c405546558d1e1a7c34b86df084e10b430385d90c2d06461ad852102c203cc0c880d1087a09cc16385778c22081221ec175041a442404186e30dc21b740c181b7032603dc21e8d2919ae322462e8c2f061e067c4a4443d80fe05e415e80b90e5e20ec3a08139061e344430e8d38832b01b488486a30d2e0d0c37180950aee0ec4290816702c2442421e8d2919ae06546448dc718ba372c18780f90ca316642b9cc9d027110f629080f3054610f42b9864d8cf20b1a2b9c16702c20a8c0ba820d22121b6c161866b01a644dc21680a50ae6193421d8ac7061e34b422d8d208c9b1b842d4868f0d42138c556830f1a5a31346988d21099e2c5c2cc8cc08ae71b842d4868f0d42138c6468c6f187a32446418599099e116c58b443d8dc214840b080f3054615cc03e910902ea083404186e30dbe1b741428477036e0b1c0c9867101ee10f412992cd08762b9a21ec43d146515de03686e30aee0ec221ec43d0876060c32680b90e561cbc423883b0faa1d042538139061e34b2326cc8d182231bc61e80eb008202222bbc35b188a06422b9d1091a9234446628c771a9601fc187847f01d602e4397883b0e821d8c2b8c1390db603dc00790df0446034c8c3452182ea0834884802117c62ff45ea8299061e04f4605861d17cd04f603f80211802) (q (ReplayFast.packedGroup 6 0xd0418b48a9915214ac4564d7d8102020c2b081b291af020c7a58ff706ce405a1ecc38707b11f7e040808302ae06b21ecc8c5005203146be81532182065c0408083035a06cc089812702ae05542b38d81119623a445988d7113e0f641a3888087b312cc0428081242a1e543e084d507ae0f6447d8859121610ec7418e0b1fe6094c3ef4d818d8a1b626bec081010605640d64d7b8dde0eda6bac383076135ce752819f1c8935be0cc819b1c3935ae0ce8e629ac71b142a086d89aaf447409c4d53853e351a6a8c0550155353e0a684bd09c2107c28e4369a39e0da26a4c07d051648726a3c1d9045935162ef84089a8301fc244919a9a7b03940738faa9a73162c2ba4d358de62f12698c5af0ba134b622e845b1c3d2f7e3188637089d0c6e2408bdf08110c4e1898683063534a601c845d012d349630e8442906b011441a4d21a13a147c68ec6370c55344607c80fd1c1d343608690dc9a13016c01a4d038b7e1b2c3554cff85820e14322809f050533f62ec86410c8602ba677c28b03aa098c12d4ceb8cea0ae2671c1b9020e054a66bd17f027d333e16a838b05fd331607880aa99830e6c16e8370997b159c05281b699730edc0df8caf85420e9a655c49d20d5329e2ae85a899473f541848ee4994316b42e64c9f896214942694c9b8f5e202a64bc80d0b9932362d691bc86bf0d7c644c12705fd321e0978c8386b60bfa63fc55d0de131f62ae84e098f304040c64c778c661bc2639c5cb10431f244104c6f8f2e0baa634c6a70bb1319e16b909698bb1f8c40685cb0d0a134262dc35b0605314e366833c989f0fc4626c4bd09c9311625e84e298830e0c3784c3d87060bfa61dc3f70bb130de366814d067930be2db862898571b340a685390a3530962dd85b9006930861bf86f0983b04c41804c198252138a60ac2c3076530460b281b098170b0c33e4c07859a0db2312c07f00fa16bc3124c018966156a5fec7c5178244548d0800b04392fe603f848b23352fce00d820296cb2d942f24bef80aa02a25f5d2a504ba0f0c83b4be78e461efa5f1c40517bf2bec0344bdb851e0e4a5ebc6b30d5e08225eac5bd0c512f3e147921d03060e4a04cc0df08be010c04c408981be117c0218088972715840db4b87807e101457d806a964b397c2308f80962f01240544b098372041c0c64af98c8a11e257bc05b040e0814019813107fd2bbe2a685a695b7043416b818c95ab08141c58205040e0b6417f4ac381c2010c230809890b318d442c464b8b8a192a2ffc5ff0906123481945ffa08a120481a45fb8bf617fc35545c78b8e1aaa1e6c5650de10f2e1e683cb0d552ade03e82952295111603e829506ce1112555d119043909de13b81ab144d2a9e3e587fb0aa92a96259855495430b5417e4a9f870e0ec24f3c49903212766241919a938301840df80d693670eb4378498d807211840359241012d260631b862e92db45ac89c464d854619324abc42f02d925562d685d082ff0d9c14a843d0ee205fc007825e82ff0d9c0bf4953873e035a435c1c310d52546336866b129716f431749438a6a12f43cf49418b321292498c3bb0805243632e80d6917318e414248b781fe054a452c1c9012e1d5e391875691131274417486b855241fa42cc5b70c5d213e319862e909b118404b484b80660822424c5990391211e2f8819090830bd4104483b827644841114707a1121c1a41cd083040d20de35686f0906b133c08d482f855219b2416c30506c60e9a415c4eb0bb60642414c5630de1209e386878c904b0eec20242818c7209fa13ec2810dda09f2411c3ef08e12076389878c902f492c03548118c720a0a407c71d0f120aca1e3c3c7078a1aaa404c05304f611bc055427984f609e2403c069223a48fa1a0c7990f190ce619c869d0681022603c8088900b03748d94397890e0e5a401c12b20d91fde03e923c8feb039c25247f3890649823f8c07f25791f9e23f8c528e7303ec39c47df80f2490a3e9c48108091f4603c92928f9f015c8fb470fa3fa1c3a0bfc07b02fd026603c809884b701f412d418180f606020c2c07b0309110e03f8442888301fc220409780f2025a12fc07d04bd111e03f84468f9721043fb479d90821e723e4c841101d1df6425877c8f6720ec3f8473b90761cea37dc8470df51e5e3d987968f071ecc3c1476f8f661dba3a9c7b30ea51f0640487e68ea320243a847bd905a208a3ddc82d0fa51ede41688108e1b213438647b1909a20723d7c84d102d1be63d886f88f5b1ec441547858f62201a3c0c7b10fe91dde3d887de8ee71ec43dd4767900a20a23b1c82710051d7e41387f28eb7209c3ad46ff90921bfa3a6c8490f6d1be642786f88d1720e4345474b906e1a2a3a4c8350d151c36417868a802b1c3400a47078e0e005237fc6ff00291bee37d80148dfb038c37e474380c648da3a0c6c521a91cf61be90bc889f021422740af810202ba055c08101550c0635983008457018c1154451810a114222ac08508a918ae36d862a8467018c119422f80c608ba116c063045908c6031823086e71b741b944e38d62138a317c6db0c5d054e03081528153020405440a78102029a056c0810159176635785d889d31ac427444e58d621392270c6b109c1139e35884e68c5b1b6c31646318db618c2314c6db0c510bfe35982fe86071acc18142fd8d66) (ReplayFast.packedGroup 6 0x37fc7e18e7104863ef432683ab1f8e3f047ba8fc509160a741554211810208e41088df31bd20eac7038df5061e066c42b443982c20d6c4778854886f098406380bb0102020c71f826921e23cba1d4c26100560064103826706820d8448f8da3018e031444283a9074e23fc0f78fa2875309840158019040e0e3c42f80c7005608ac041886d1e3d099e04686eb06820d8448f8da3018e00ac115826101760214129826707560ea4326862c875b38b471e830f1c890ea6457886311360ea46c8855d10c10ea604080830a821e92133c08d0dde031c0628c3e842308e411a8e04811b0d041b0891f1b4609846df802b112e0ea413383ad011a1f3c47788ac811b023443740919f3e239442882af10c9023644c83a904ce1e741d680c7005608ac042808100ee1f7c31e863b10c2217c7cf88e51f4a399c7ca8edf051a215c428885b086e10e4046809101fa084489f48998752099c1d680c7005608ac13080bb07560b1c3ef863b10be21b66ca88e510ad217e1ad886c8f3b098406380bb0f390eb613080c70176094c1d688990f3b217c163879c9133094c430479d8f3a217e31987de8f3b021442c879d10be18dc3ef485f90b605ec463479d9b66217c47143ad810a0064015820710b22182133c3a904c2006401583ad04a61e7413391f311ad1e7613080c70176020400c802b01060b1c3ef863d0c6618ec464886310fa081c6d388f8875b0ea4063802b0456098405d80850102020c71f8ed11e4e3cdc3ce8f1f04d23cbc1d582c70fbe3ccc31e8f39061e117445343a98102020c1d68dad075235cc133c0810106099c1318e4087530e0c1d483ad115605ec44c8d9711dd36b61c183a9075a22ac13080190056080c46b817b11ca22646cbc3670f4922ae13080190056080c063822b0102215c428885503d6235c6ca83671cda09947d4489786820d8448f8da3018e00ac1158261003236b41c183a9075a080c44b885710a221546cb81670b51225e1308019005636b41c18203075a0ea43768341010a225c44c88ef0f4a372c1b3885910da235a44cc261003200ac1c18203075a0ea4063822b02c222ac43a8d971131225e13080190056080c6d8817b11ae375c44b486d90da07ac0f9887890db21b40f7889c912f21cc0f588969baf021404084769b9f07bc6e1c5af0b9936b61b0891f1b4636b46e188691b9723bc6e3c2531221370e6df8361123e368c3ef8261018e031405d8633058e30fe1d383b291df23bc61f819b033a3ab261fc8ef0102385c0cc8e5491cb0204733819b1ed91f7e042801900561bc435986910fbe2f5c3178dc7187e22644728dc310e9371e00c802b17ae1acc42a885110c6370e0f5825319d130fe040808302f6304c61f819f193136fe06380c5010a0e9c036485f810236cc42f88e710ea024c15781ef1cd136ce6d886f310c936c6040808302f6024c46b8e4104c638fa6d6cd91019203142d485a50a66161a6d3c09303de38ea44dc89b10c5368e1c38d7d1b3f1bd447b4d99887618826cbc1eb11ae36541b38f9b1bfa08f47d44d959f463b7c1878f949b2710ec2aa4d91805200641ad81349b1f134c1768d878f2e1fa26b9ce3f04d23cba46bc081010638ec78f82651e411e7600c802b23e515062a0830f1d323b340cf8e2c8bd317a435545418102020c7888e9f033e38f21a0c341005203140a9879d0a82247a3cec0c50052054c1a0879c912b2f5c14248878c7e0a0a3cec91f06c236021a0c79d112a235c1a0888691e31edc2e54887871e031c05d82c711e10d0646b88c506821e7444a8869071e1bac042888711e235bc44988ef04a6244433c862c9adf05ec4764bf983de3282478c6ef076523be04080831c7e3c4c0cf8ea091af1e7446b88e18de6246244ac341112a21a246bc6ef0dd60204454c2c3050522563ce80c5018e0e9c44a489b82f6239244ac7a5110f1bbc912487786b60ec2430c6f511dd1e7601480c50f3a054c29e8341115a2314062879d02b2057c43b80c7074e2182437c6f50de623c2430c17b10c20ec41c188d710de225243bc029018a1e740a9853d11c11e763ce88ec8f4b02043d28d6f1d62067472c47a58102020c3d2479d8b521e723d2cd731e311e76062802902a6221c6228341118a1e7442b88a902f61e923cec0c50052054c62281370102020c3ce815b06b622b40bd86f511aa226c08a8e0f1bd63a6c01c80db0fa331d403547a58102020c5fc8ea68f3b1e741c783b107061e9443b885d1b0e1f4243bc17b11ae218604080831e2e390c0cf8ea28f4b020c43088d5113605ec08a83491d451e7635d82d10dea21840bd836b0f4a1e7418b834b10ed361e1a5885098831acc6204bf99e3a067c7264887818a031c1d3888711d9238637a88e0910f489401480c502ae0d04462815300322fe442b817b070a0e0c09a8895097a1384443886f869a21ba443c8870102006401580831c863cc404982671b0e229a5fcc8c5068221a40bd8157244a02ec042808101060e141c183b511ae3c5c7a48e431e623d1c06e82950dea07343aa8bf90c9a3d3a6c3cf2307ee082a46bc349069621b2456c6f510c11f7e01480190d661ac409a47d18a56235a1ecc03900d649043e843418fbe2a7c1ec88c5026e0204041838f070e35f40d68113024e0d0437a88ac86830d0437a889a86831aec168834905da)))) (q (q (ReplayFast.packedGroup 6 0x36b60de8dac9c6317b4718486587122192447c127111d3b7e1b08d628e6f06f439b4dbf8dba36fa76ac5df11c93b4603d807d180d3b3e24a92a49d9b150c2d44eb183e609b2757c1d904553ab60f885cc9d4b14d42704ea38a7e1462750c37d06e13a6e14f82309d3300bc00d82089d0f47a4000800d172d39de18e822e9ce30764117421f97c6087a5efcbdf0c5539b607288e49cd31aa419f4e678e2a01aa72fd11d00d5101e1dd84069cb322dc0b9441b84c6106a472cbe311c9395624e8e4d8386160a45dc1d71175391602b81349be70f5c6984d6b9be635ac78e4e418aba138a71cc6bd0d722f1a6d6c10f21b92c5e0778b16927706f463c49338b8200d2220c3bd08b61102497c3a706f6425a494c5f30461248e24a858291cf0e2447349219242248c49781f11265248e0f581ef12752486490892903e6248a333c561071a36b21e8c08500c20cdc19790d30d560f4401a46658cca03543334e318d321a4434f86a521a638b614f822c9c1701ec07e913e91c7177c4714e078ace06da702c56309cd37fe25984d09bfb1bcc48d4df5a4461de46a44df3833e06647264deb80c205ba6f4c2390df937960cf80dd012d15be35284e6895315bc2544de38702063a6efc7e90f2e0bca6e5c7470f0a15d26e3c2f31b6710dc2e94db1852646526a7c6cd1a9d36b631f86f09b4f02e43984da38eb607326cbc7c3178242248d080090275365635286990a392016148807b1009364614c92e89b1f43341794d7d8c8a423a6b9c645014a11ea6b7c1f30ba52f8e009800517c532f601f806b07be1d3438b4ca38b5a172a639c38518df0b0c1db4b8797ce025a555c4a50dee129a4a5c6430de124661dd8b869223209c175490990da3282483d28d0569240e16581f10b5a328435f911a92030e3465e48f986f60eca477c23d04723e9a473c64303fa31a417e48958dd222520bec71b0f8605f2472d1730439238e14d821c91bf101405b821c91bb17e46a348d7854a4ad2469c467119b0f0c22748c9a1a608aa463c38120c106162a98184917f0f4435548bb8526088a45ac10b0a1a054a458c1a318f122be29d85a08ffb1ef43fe48ad86f63302422c797108a1b52455c063045a00ac06b48a78dba0dec378489b897a1b3435548998b5e172a44bc6810d06363a449c5610b49223e1a98cce911b16dc315487f8b5e31cc310412385b6048c18048758c9216c43104861871a191405282828daf0f9c1fa803482ef006c0bb46c580aa02ba31dc085129513f644288b5120e085c03b887510c21e941d683a90192031c334807709fa21d431d802b04560d04062802d0d8a06441d386d7111a244443f86491f8d22367718fe11fb63f7432484f111b921fe04183671946237c76784f11e55218643087a490eb031c015822b075a0ea41c280770192021430b885910ca19a443a88b110fe240448989090696085c445cfbf1fa218747ec4875818e00ac11586f3120622cc440890b113e085c32483471fb121ce2d7886f8b9a21b6637881490cb020432181fd0509218e2a586d889fb0eb41d488bf0de6230427e86f71175214e5558068875b0eb446244fd8a9e01dc1338341018e031401480190db21a6c1d3816d076205c43778383085a138409a43ad916a13f41d6889304ce21a403b8853018e0314476817b0a9e1b6443083a71b8e020c7988f27060e3cca430c0c9018e021434c86c30fbd0eb61d6891e90bf0e0c17e44fd875a247c03b8d6309f921760f785d289fb13f446f47eb8fd638dc22d8e308fd7117422f8ef68b570a4c8cd44fd89fa0e1c03b80c7018a0e9c1d844fd89d622d403b83410192031c062802b010615fc27e86c3046616ac3f588ed02f621a23ffd0191de20c2c7ef44fd80ee1b642a5807710a613ac06480c50afe22d41a0808309fa217446a88d30ada05ec3f5cf4d1daa0c2c79644fd868201dc45a87ff10a61b6429184eb019203142bf84fd0b5723dc2b688ec89fb1b041688341018e0314040885b09fa217c7eb8309074e3f7a27ec4b10176021404184fd1daa3ba43f5825304ca20c444d8eed0b561934318485f818e0314185830f074e406242dce871c720c2c73b4853818e00ac11547ff89d60324062857f05a2020c4478853111622340bd84b30ada3d342ab8ed506121ffa3d2c5510db111de2a786d8875b22d44498da3075a21a403b834108ee23b4466817b10b511de37980830f4a11dc473890902f6094c798834b10fd216e06380810056020c049822b10b511de04280810c6e11da1d6c8930dea368c47b855f0759216e7218e2d061638f21d6c8691ade0d0406380c5010200ac041822b074e233404983ac90af0f5c74048558f8213423a5c7c10e9521462b384768fbf18bc31886330cd91f3e29f851a8f3b3abc751819b1c3501de1b0891f00ee1e7444947a58c7a375a3cec6f30c770ea448c45418a86138221cc5cd086f1edc3c943a9870a0204161888685570b2c176407780ee2312133c3871af90846364845683db15742998c448123195c3b3921c811b3aa40cd8e1280ef0d8448f83410102020c6d1808d04ce0ea403b885111de36442b1887510e605ec0498e3e80ef00ac130801923e601dc0418f1f03da184404841ed81063c7c063802b04560eac4364077818e00ac115826101760214040807703da07ac21b84390422) (q (ReplayFast.packedGroup 6 0x3b942b281f30f921fec5ce8ff71706414c8ad843b16713b962b28a5b14fa1b0454084b70f961fec9198c8382ea430a368c6d117171dfc91846d18da2430464188ad1476446c0f98b8b0b5e320c55ccab916e62e3456784b712212e2e36890c12236320c3bf8a3903e62e2c2d78b71096e22b456686c105963f7a499c6c90d5616fe2df8932998318f41f684708da31dfc9188df32236320c3bf83810b5e3b9484d8b8d0da228ec25981f3122233045674ee58b5e37cc88d8c830efe0e0484d8b8d0966330456786bb1dc9475e2938b72a237320c8d78a8a99071bd46f990c1115a446c3bf8c830702425c54e8175170648cc3fd8bcb096e16bc8eb8ae0a2371dfc5ce4c839906446a8cfc5351889320e1c081311905446e37a8df29fc310cc2aa4df38efe46c45df877f1be62eca7efc68b0f2e0bac1a389ee9be71dfc5258fdf236a1dfc7f082c90d2a0b7489092311fee07cc57088c7167237cc40a879705d60d1c5004fe1a36a1dfc89081f31fc246545704fe18efe2e747fb91b522423f7c8d882cb218a05d41028a01068e0bac3c68fe1216a467a862c381212d3f864638cbb0b3a34027efc77f213537d61458df49dcb0b2c1a4870d107a1b52488c2cb06922442463c63d118d1dfe3bf91b117461dfc8d88edf8dee18545de477f9dca3b7c3bf48379b0e13523bfc8ad1fbe1dfc862861515163f8480c8b8d096616bc5b98a3b159e2cac36081f30596446c6f9477f9fbe22b41c086dd0ace20dc7f090190b5e2e3425990c51fba0d841db82ad16e628ec56791d90d8207cc165877f0d1609bc3cb808705e2044c0db4fdf9dca3f7a886c1f322193f7e76f88ad218a185437b8fdd1fbe2e045af8a4915be07cc16585af0d8212c48f051e59f8237ca698c4371a611c4e389880aa3b32b3c5b991d915154786386880b1b85476e0518e0698ab021462a51aba3562ec2772c5651dc9476625b91d785961b043e54ee59dca1a6c8eb510da21a28328ebc1290a96138a41bc63d106d47562d78622a3a315c417951cd8b621afc32491c9842e17928e3c3ed22f5471624a857e917f125c45f825c8ffb1ff431051c38066131a8e0c4d51f8222628dfc1f322050f2e1e58190a37b0f5c6ff91b99f82174a42ac3d710a946d616b91aea367146c28e84990b0546c630991a6a35f0d6c64451ad944a1efa891c2cb03d6448a43ac43b10e946ae3248ba8a353125422851a78c22405a8d1c355186d46561aa9194a33f300459c843b179546561cd838107614646559834713a926be1a68349135d463e16586bb062946361728370a317020c84b4ad98d761adc56c518981060dd28c3ca31246628aa172c2e305ca00d28c2c083010206d28c0c0d501860b1a55cc6b90d762ae28bfc11b21c207228bdc565025215242745179825206da8bbc1eb05d545d60ba855aa2e30f0c22a50e382ea438a8b6c051014d308631f8c20932307cc4c8515f80a203c405349b786920d344db515b8d6218f48abc563114d452e35383708f931e443e482f1229617428a8c6c90d55452e1ea811309cd451e21c82f2a2831524271513d873e0dc24e9c1f303d6274a605c63f181544de16e837890ab226442a8812a2671bbc2b09131831e425a5b3c4b116cd44be37a8ba2a2470d1c17548c78dba231a890d0f31539447e1eb8c5ca22f157c2d0511187ae2262886c1f1133144261eb85caa20f0b2c35f870ca2070b2c17550ffa1e2262a87ec6c9082e145a87dc6470cf943de02980ae8f4b0d143d2486d90da37ca87ac2cb06920baa45fc3cf117d26460f8899096d7149c2958b6a88c7024c23150f38dea2a2a878c6f512f543a63cb82f0a1c70dec86fc2dd07360dca86ac053015142fe0f88a00a17b204c40a87970f820bc434484d4a1372d4484cc6f516c1421e0f88ca0a0ff2e842928b74a0f30f5c85150738a4e259a836c2a90cf941861c78c15870a3052610c6dd18412a8e061825c85db485417682cb1545415e364860693730d241a689b8a08b1e9c1b64b4d969a1bdc3798b4e969b2d3437a8b5ca06b2d7c3798b60a0332d7c37b8b50a02f3fdc5d886f317653fde37b86f517993f865d68fdf8dee2f227eeca8b0dee2a6a7edc01f04113f1e0a68ea29f8b157c2d24fc389aa3f063e088129f7b131401a4fab83723e9e083818e9f4b20fc86687e305da1a242694f9b8b5e3ab27cac4c50d553e06076914c9eeb1a343784f6d892e19f272cce5902e13d3e16082869e9b301c85f920a9e9719245ab4f4987de17621fdc3fb1e8f07fc2ec4dfda41a2f2a48acdfd12293cce3798a9a9e5f2a6c6efc6f31539135e6ef84d69e3f040409a4cdf9e3e162c2cc8cde9e571a241764f279e3e3742790c52b0a4a29f278fccdd0b26377232ac0e70ca92256372889482fb039c0be4179847e05e2675c0ed19d53c7607181c89a73120c69c431b81ce0c6a6a7c5391a9d0e5e073839691df08fc477489b8d62226a6a2c48f1a892136070884c931b03844c647f7852a1fda3f9c0eb0fe51fc624587f08fcf11f43f34f198aba150273bc1df1ced110623f84409e270a7c4944923837a248a778c1bd031d32261c58c889bcb01046f24d738ace35ca774c63911193b961b0886291af06fc46b4c878706321a1afc38b06bd3b8e36e819300621b6c89a80d304ba06ec0364ea185ae3a82617c635185d) (ReplayFast.packedGroup 6 0x4160828034a64f01440575325854a0c84464532385b20bf2990c56307ee1382921c1bd24854c7e2408485201d4c76072828b01994c6e019802b004a00741c0918ca62f12f498ac6cd029a14728bfc0f922fd4c4e2b0818ea61b1bac3778282a4bb012492e4c4582ae3112615c4bd18551c4e25985af07ae172c21d8712a48f01642704f178b7a491a721d30d1c86067478b53118aca139a752c4bd1d492f5632d8bd4a61f1ba437381b0a61b067c7214ed5833e066471e4eb383b20cc4755c2a504553a9e2478ed4993313c490f4c178ac613a2609cc171932067c6094c17833a066460b4e579cae385274fce271d4e066c7594e579d3e066c7554e439cae0664721530b93ea26a40f98996941f07ac0f78a8e9407280c52a81eb141d280e0f881ef14051d5e06e819f1bca1d5c0e7530987060be41db52f9807a4be2983c231045a0c9c86953058de62622981c38703654c0624a88cca5ff17cc11652fb8bda1aaa97cc24300d11c0e7718702a5ef0efc2438404a5eb00e4035436b85a20daa979c331064a0ed2978c485091e3a2a882c291220a33aa977c55d1d991dce3b98728909303ac42452ed89260f240c85113840a094416a83510706015c17f4bfd97fa1014006801322254bae1e191a8911b18d444652e7892219620d7c63f035d4b961538230a5c7254c75052df822a0aaa96ec14d02e1241e072890700d14b5e23f84a6a5ab47dc01a811f05fd4b4e1be8300a4a30d4c16a9251257d4b46097854909c9333e0988ccea59f1254227524f8d66493a966c56308f54b2e7b6865d0c514b2637784e2a58f0e8c1da52c587064b02961c35507694b061a88aa0a52716bc3db92930b994afe1a98c528f4f1e9c2ab4e6d851a39b2188c0ed062100563e380148f1703b415a84a70eee1e2a73bce7703220f2c0198327045d4af6277921ea577123449852b9890213c449852a1890e4a8278ec58f1e394ade0838ef0a56b0eec958c4cf07b94abe0728068a54f07c4484409581c6025401d8e5ea53f1c6c035529d8b7a4a0a1b9c38106e530662b28c18a46705ec91951418aca04a48a0481781c6205a94dc565214d3b9e18483071dcd4a6664d85e6a52f2034650929383ca09fa948c37f06e14a262b785d8a50b452c941c6390c554a061ea8430997b0eec65e527d8c0647b293dc209040e49e61c4927785aa49ce1a982fe82fb12040be4ceb852233aa2ffc56b0bfd491e319924695f3029457c430387160c0a660c56319810fee32283fa9877190461d523d86fe0a023f3c4810fcd11de1be923c88eb1b1c1ac847688e711d43758472a4db00fc0354b9782fa422409d801100062e5a935c04d218d49a616082bb01ad499e40685d2a4cb045490a4e418a8e39027a7c09b1e9d11e6040808508f149860a8833ea4bf2df45d6856d1731497607780aa97270e1c5c9525b8966135292bc4c121b9495617090dca4a715f424f518789860f4a71cce39230d080e101925183b24342927c2d51a051c1632f92410cf909ae129826a8c371cb430d8704a49b1b741c0911aa4970fac25f84e6a48f196c3154f958d923e52913c085244d490e0e18372a4830a8c315461b8c360994395484d8086213291ec2d705fd48de0dd90dca453094c7a64bf3805e2fca913c3c30069489622a85b9078617625a5c9d1042e2d2a90fc0f90275486e1618286a4330aa41d345ff891217fa90bc0e3038d2a5654a8a0aa423187412d470b8e1601b2907c3cf089d21b605f886c98a705348688c53241b0a941165209834605ca903c2a90cdd47ee8fd8a4a96cf13e49634b458efe2d9c5a252059eda4a92704c6cb23e61aaa6fdc03b00d5188e3d8862291df38246fd88ef1f3148060f58248a3ff07ac90551fda3e60cea54aca6104a62a528fdcbcb04a62c528fcc1a70de147de16c82db006947ce16f91f2a3eb07040b851e9947628cc2b68a2c9c1347a470451f385c200d28f6c2a70459134634084d0a3d7048c18082d9006947a612182351c05434636690d0a3c32bb49058a7690a302944284303824e0c0a704cfc911de3822082c103020a1aaa8ecc6390db61bc257cc56715f111160eb8444974f27bc10b8ba6a30f1adc5bd511b8ac21bc20d4c7710ea9009e0138639071a02942b382850bae11ea013c5b70c7218bc3158497010a1abc2278027071a18e45f5895306ea062406b86db05760a0c0d486f092a70e744a9507b8c721b6c2b0908e97d70e3404d82c10505005e00b802700be01941ff8430889341ec5f584492101430e29185a89b6736cc17550538de62b7a7fbc6b917013f7e35d8ade895319d42544ee583e607c44cb4df38ac2168262ac49718a934c641f86d4990712cc5cd4b8b8ac2318255cc5610b5128c636888c78ac20c32436c0c30b0d1dfe25984b716811b4636891b117461bd43bf47c98a522cf23bfc6d10efe46c45df46d18efe48c4463886d0aca16bc3e486d105ba0b243548a3114762b3c0f9834917160f54270853515712e2e69882ea918f1f243bf8bb290db28c46f987c90da20b7434a82c90efe426c80b8a3b159e231c0f9834910da2caa518c6d105ae1dfc89047c98f922e2a3e5d0ab076d1f2637a8df3218237cc2b285af0da20b74164877f07021f245088a2b14621b0425b87cb0ff6320c8c347c987021dfc36882c905ae0b742d78df30d52))) (q (ReplayFast.packedGroup 6 0x25869468cea92731a5437486e50102462c14183ac912b0ea41d6484b957e0d1c4ef481b87ae29a2250c0e712310c5e35686b10d660c5c8c88a74862f1ac44d786b10d66293c1a5899c86271a54374802b003202048c588950759073e209851c822f039c0728d6481432d4c0f889d4802b148c37385a9022e206c2918113002a05ac35686b3014205347908a788143148c089801502d64cfc359881b022e073c49c86b1099e018437386af0dd212849a48313062e06dc98789010142268453c81b90486104c207926907fe3562250c81b022e128429589608943148c35986ad022e0054089816b02e6206c0e78939151229f44d4884b028e052c11c8243132216646638cbf05860aec1188a990bb612824c8ccd91aca1ce41d58991196112862cc80e70942334c6528afb081124e635786ad0d6624e42958a8f135207bc50549398d5e1acc388c9a1150a07bc50341cf822e206c26781130a4600540b986af0d5a1acc1aa81cf040a2f7465d8cf90076038c99c841f00d633ec680871f0b3212043bb92591511073e29186e70b52148c089801502d6045c40d81cf0e2224e44b0c6b3151524e60cb8523022605ac35686b3099e14ac790814b12723e9c60949398d661ab44d481970d5e212c49c8cf90f46014c1048d5903b22aba49cc6b30d5a26a40cb86af00aa166c65d87a30412331c0ec823d197d212e5ec859917fd1c4626786ad0d661c4449c852b12791c4699f86b302261b9c35786e90d6206dc9878901013602846718a3500762fd45ee884b07fd073e08980151036133c37386e9269200ec1898197039e06da189c6b3022e148c089801502d6206c356831714a62a2435d86af150a100499f817300c204dc1a286e9266e4cf40a58413082e49a454383b3042e16b41c785e70e220c4a18bc6ad0d664d342888f20839f1abc358890101422cf208bc81b099e148c089801502d61b9c35786e90d62045408b8c99267e0c5c0db930f19c64ce44b081cf1202026c0508a35167b2cf41e083fe967b1abc3598cf919a22fd413982091ab2076437e8aaf847a347a51ac0610a461abc34686e90d661a4c28b8a3519f233445fa8d9d04e608240718d43076635640ec828b10d6347c50e8dae946b1abc35886b307fe00cc1048b3c839f1abc359820517ba32ec67c80e31a02107c2cc8cfb039e1d6c0be49618a4605ac98781b9020e05cc4b089918d2a1ba41b890dc92c3079437486e50756258413f86af269a25d64c88a3503d627aa4b0c3ab03ca06e434886e90d5a1b94491827f0c5e1b441d38927855219f480b431799322abc2918015103632a418b9339022a249c359896103e24cf2493c6ad0b1214ac4b081f112550c5e3568115062e14ac4c54317822a148c4ba83172672249a4bac6ad267225e218bc523022605ac0a582cb02e61acc99f8117022a018409b83450d5e1a4434686e90d261aec3c7831706320e3c107821707664ce459e8975040a105c82b933b24d132a640d85230dce4d1429585a9266d32660898523002a2d3e1aa8172955f2abc40d4b4b84e6081259ecbdd102e32ea557c6ad155e14ac5704b3b8d0e0baa557c5230dce16a45674a1d847a3a9a40dc523022600540b586ad02e64d5440d8aaf0d6242624e9c5991975263e4e986af0d6228744c749d38d5e1ac44e94aaf80c204dc1a286910d1a1ba435686b10d661a4c46a8b4f167629bc9a9814b029a145c55782cb0d761e3c18c8317041e2d2c1c79057076612748558b4c90374d543588b3d269a2d423c7c78f0f351c46388881a967b4d542918113002a05ac35686b10a222d0437a8b3a919f038c03540158a46005499c93428e0f1ab435886b3139e2d041a68a6c802b133c38380150d5e1ab4213842d1b3a3694240859901d6073c3ac875d17821ddc20484ab0bb619c430b4015832e148c0898015068a05b40cc842d1f5632a200ac015099e1c1c29186e70d1a1acc3498427085a35dc6d285a902b61664640851d243e29e48be81150eb22122383c42d19a10056291868d0d2600543838b3d1996056c4674b3da6aa00549a98599167a056c6bf4b3d8e0e148c3468693119f109c28e47078d5e1ac435989cf167a07c45364015a6aa00543838cf102b631c490f87470f0214b42cc8d008e0f1acc357804d04120744213842d0e0e056c6bb8d7f1af21664240852d1262453c3f647078a461a3435886930a3a233c59d85991b4a36d46458045077603e43838c98802b1abc3598ccb1976056c0268c6d19b2082407c81d1198601f42138cd3085a334402292b9077600529aac523267128760f88a1ca6a71abc35886b3169227440f88a6ea6a3074c10ec28d04394d3e57d806ea69b148c66f934d19b11ed68a787b4a69b163c2cc8dd4a697119c1ff49618d5e1ab44b0897c970f0384950845d170d4d2620f8bf4a68f039c93653458d5a1acc53e86ad0d622d0408a8968a6871ab4358909aa68325e408a8b4e92c31abc35889610a5625ca99fc6950dd2462c1a0533d93420454493533b893a145a99cc6e70b514ad602292b4a66f1ac4359896714f2045459d533589e213bc6de510581da44121a1c6cb06854cce166825306d94cc620b9056a3931afc8e45201a46a4802997c7af0f190f36358838d07994cb60f88347059621ca995c60726560cac355532b854a2322994c3cf04b9) (q (ReplayFast.packedGroup 6 0x1c5438f910b23361ddc18f82971c3a38ac444867125fa161263ac0d901e6379c7128e1126f638540ef81e10066030c6078c0d032213fc7138ca50b3231d29becc0f181a11fc24084831c463884714850925d94dee149823902f236449bcd1a51c354d6e27584f926b54dde03a80f4a0df120c837537582f24dce1d58e1aa6e30214711935f1c494dbe2ed86790cd92d3e02f80f301ad205e0338b4e872701ec05a80011c1e0e4c40b836326db065c0c6536b81b202f40388ca500d608fc70980371c2a0764913535780ce0d140b48221029a05cc71280d926d61074710928f0f8e1c7c0388ca500d608fc70980371c2a175c9ab536b9c4a384406c80c3017e387c696926d0e3e1ddc25285890b2615fc7145369851e466a9b2cafb00e147f61988e1d054e08840a2814900c20c14042849701ae03647088e17079701f414a80cd228a49c40cb8ce70726383c1b1818c863f01f414a91a084430ca418f83291bce02cc05b814d060a057c70d8e25090211fc2428e211c4638ac20e92ed1c3e176c301926d1c2a1c5411f916104410ca6712815b029a0184240847f090a38847118e2b010a0f2497693650d96180c03991fc863f053423e8c0f181a05cc194831f1c4a12042428e211c5617c41e55367a23201c29b2c085090612147148e2b00ea21aa9b1c2450472386c1928e149a130f1c68452f980c6303c60692f900d2384c01b81d9007e00d41e38e1ea6bf10b4696935f26c310bc713535f81d611fc2cc89411b461f6a9aec0c1018619b2911c28b1c2d47be70c824301da0a4433a82b504c6385a789ce251c22098470b836303a212040758f131c560a5c8f74f1383b209f41138f12a3df01f48f79222a6b7054c706535981ce01a29abc1d924f535260768767091e352470b533fa67e1f4a9aac49526514a5691f8e0e99d70efc1de8e210842387a50ec07d25291e1e71285df091e03b433a8a1d1bce1e1c11d8e1b02ce389c70891850fb22f0499f84048f0f4d543c38ceaa6ab177c2478bc123c6101400988e2943b03b414d8a1ca6a71204712534b81da38929a2c4851c494d0e30c845090a700040058852916b054c45a81090bf54ba69748e0ca67f0efc71183bb1c3e0034148867501da1204931914d0eee116499f93011c514cfe33a87f31c2116462c88e28a67b1d54075815d032a389a8d2c3ab1c393dce2138e2100fa0a6c2ef848f1c2210b470f83bb1c4a101407591a48bdf056c70d45e98bde17a23cec5990b163dca287d121022a43fa282ce430f3913fe28284ff0d551426284850f21a53b7676c858b1db94cee5258a3b0a56288a99bca4b261f1bd451d52d78326350e1bf8d429f5314543554fa3829605ba764cfa31d92117c7124fa388c2116c7114f9f9f523e7c1478fa29f530a2c14a8fa89f4f34146388cfb1f4e311a946cbf51d3a2fea92cc49b24b149f635786b303b2082292cd27d0c0600cc0c8519189e204fa8c2c4810b3212aa7d3c4f100293d1e02d83fe87b3036c1ec4f0f80a204d274ec0550d5e1ac474e4e5388b6394c30e8ee78fae49142214e9f80b204d274ec3c32695394e22d92d69ca302043fe82849b73039c25592ad00d52e8600a80a18d5a1ac435980a1174214942948a749743028435686b31ca24d4a050c6af0d5a02849a98527174207c44f740a18d5e1ab435885250a520282642c4f109da324a62ccc851b72316499a80149ca3149c5444b6d96da129a71fcd53050937260738ca524da33e26ced26f1b2e366600884029ad73c5c74d4d4d868a3b9c3ff4d4386ee06ec1b84cd9837a44d2669c6a7125d3346086818c88cb11949804cc78876024c7474cc38b623662488c6bb122132fe098838b0aca461246dc0931cf12356042884e91a32344293852b11b52346468852911a932c6258852709a5319e3208c66917b02140408083012639f471f843b02f622f2654cd6b1d3d326604080830aca4c0a633c56307ee11e261dc3f11d491ff600c802b04111dee21d87fd0aa9188e13582530c461dea609c081110d25464a8862c967b020459e8282811b023474e4b4b9ca23c3c0ce8ea8967b020400c802b0c86082413e45718ae209aa557c19d1ca51f7e06480c7010a1f7a54cc08306eb0dec1ba4a8781060df46334a858242051c29c816e8adf158c1fb856f1875294e1bf82a1212e06ec06b4a4f825224024d7c08510b1251e32183fd1e8d24961bf923d10970a14383c0f1015118a62dd81f718750ba61748707068a251a174c0150c520ba44258349069a26bc08a89e1068a044c37386e914a6293c4924a578dd20eda425c3450dd20edc1a286ad0d62212c5a0894794a60c5a425c629022a0ba400a81130dce1ba43568a5710962a141a38a4f128d2a1637386e90d5a24ac527c1b7149e14fc6824a578c520ba41a2801502261b9c35786e90d66294c9a281b716961ab465d8d051a0215342ce8b7094a7044c0a6853f02d9293e35786b31695281e6ac841f1ab918a635686b30c5229f45038a358dce3182314c629135f1ba41a283b68c5318a437385a5140d18a61a28015022626bc31481730a0605a2314c3450dd20ec415080f300be1a4437286b3146a05340ae933f138221ac24a8de10c5237246a6861d14ae0d2c4d24a35868a044c0b6853d140f1ab43599120935f1acc53f481b903629d24c8c44b0c51) (ReplayFast.packedGroup 6 0x3e0128e151c4a201c00582992342478c1878223001e1c22005ce25100e19a471080251c2a01ec05a8e0f037206ec0de8e0d1c3a38a400584ef19ef109471349c39c4a201c0128e15138601ec00080091c1e06e40dd8e0d1c3a397c67b49c3804a38544e18d458526385a4e1c6691c42107c70f8e25137f201c494d1a1221649b246ed26d1171201e0758e10819719a471080cb084e379a065c807004a385414c8219042a387446e80ca900f19a471088071173107c70f4807804a385401f926d11721c5410b916b233601ec0048e0f027206e470646699c4a009470a80d301a212043348e0d037e06e40e08e1d1c1e38a4708829900f603ac8d08bc120de19c440384ed1c4e24a471589bf080a0eec2148e1e925338944948de7004a38543348e0d1c2203ac24081b91c1e01ec0df8e1d053246848858bc10bbe43e24dfc5db0cd9201e0128e150cd238340df8e1d053206e4707807b1c4a384407581c11c5241bc338848123422f0406980d1100d24a671284810cd238340dc8e0f00f6009470a8e1101d606fc70e829923422f040e08e2901a603448378671085e389c2768807881235142ed866d1c5519a67128481004a385470880eb0cd213e471481c3037a38747078d1105320c3c9cc46699c4a384424080eb172e379c9b08e111c4a03ac2cc8c9d004a38548c88669100d237688e80709173009470a913b00f6383c0dc81bb25d23872403c30f1c3919a60df81bb0386383468892d91c51032e0df81bb252a3832012c0250196379c0a489288197032c0128e1101c6070471481bf1c3a22e4034910b1c2e0c7c0a7c4831c49032e01280d1019603146078c0d007a00fc7098e1f03b208b411586cb065e053c684441b8bf208b2012ce0d004a4e6c49440259c2238346f388b901c60094715939103b2384c70b803d00d21c5438e916b0f12201c70e841b0cd1201e0dd938d1a2204ea012cde7268a009401e88dd1c25009645c802501c6201c03480091aad201e45c80e3004a201c89d8e0f053a06ec70e49299c2222e4068822b03be109c70b8e21125238344ab81671c4e13c489381c3037a3874707837906ce26fc2bd859b1385449e45c80d10456077c2138e21125238344ab81671c4e13c47088e291d46163c2d389da9253385c0df81b90382052c0ae8e1d1c1e0de47148e2706ce13b44df48b981a2449c70681c11c52384445c91690462057471389290b1e38ac248842d0bf2387c73b8e20a2d3449c0a48e0ca24f45a489388b8a2d322e421380d1046217cc71088b91c2e01f4715848f052e384421791691c4d449e9ce85db0be617e47158e21085a387c1828e111c4a123c1dd80eb272e101470e87c30376070c8448d11224e38a29cec0d104624e6e182842f085a109c7138e1f1c4238948c8908b257122e60688de72736351c1188e1326c609147068e1b064222e29cdcde7017e03442ed85f30bf217dc7158e21091e4e6c70681bf037238747078e11053a01ec0718919142a487470f91b70ece195c338939d0456074470b87f704c20abc1638e18a73b032c0628c0f181a089c9b1832f029e3424709539b8bf2379c9ce939b1c52070c45c539d81a208ac0ec8e131bce091470d82431c320eac45cc8b91c214e6e71084f9060a04fc844817d1c494e4606892fea547422c09f46698cd23862494c0d1029224a273bc4ed257615d43b187c2861313e420440258c8e0c1405f80d1045608c401283051c2e0a5c03e80d10456076470982311c3a0c2470d8e77084e059c7108e27091e45a627893911b3939de6f39169091e4a8a45ccde701c6387406888b9060a3abc1188e131c2e17e42f98e211c56123c66bc31f2216329245ccde701c6387406980d1181e303446e8e130486091470c8e1b0cd238ac14e93971c4217e41168e771c2e13ac284807d1c52124466b466981a602fc06886790be61934334838511714e5e14e848f272e13e471481bd1c1e34449ccc07b0e114e5e66b939580fa385a46ecde701c603440ec8eaf11ba351c71085db0be638ac24789191c3e016c2eb927aa7270c141154025804a4a8e2fc8e20804b384470b8e2b052e01f411382a5005e176c247802508124e4c70693851c4a03ac95153939c22365c9c8c0eb1c49009601784eb270a383401284f9038638a29c5ce0d27160a9427c8e29038613ac2ed886d00494ca65ef9328804b38342788e2709f238a4015802501ae12547128e23072e4e3e2178de6a71b17cc70b81d91c2613ac019802b004a4e2471084f91c5221ac63a80f4a717385c0ec8e1309d600cc0158025052e38ac9c3886b1c5213e471086032713126c0c85387852e38ac1458e190be631d29c2c1bf02a54e0e24a8e28a7030e2486551d381ce4b828a4d149039920ee2f991ec80170c3c00591a123a6478c007822280170024005883aa6ff1e1c70a52a389d6176c20b92a31c413e0633a8f80a6f7466c3aa921d03060c141928bdb19ce38341b18e0f0e12485c07b936ca5fb383445ac3311c39086e0798de7007a389406c80bf181e303405b847f0902120c2428e231c4238a4715851125da22d4301830526c6385410d9119a23201a263ac0f31bce389406c80c126f6385463a937d045931d606c80f31bce4dec70a80c125fa388463a822ca5fb03cc6f3807d1c4a036406180bf172e13e465284eb1c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c005844501ae03640a28e152202177c2478bfc819b0cd4715848b0052008c005844501ae03642208e1d020e383c03d8109220203dc2fd8e21019a054484f83a71c520d8c8948184819b17ec71083351c56122c2a980290046002c22280d701b2110470e81451c2a041c707910101ee00c40c885db019a161c71445fb866a38ac0a28e150bbe19ba19ac5530052008c005844501ae03642208e1d028a38540838e0f00f6042c08491010062303c60685fb066a3ea43558cd31c2e0c148f343358016041c0848441066a38722fdcc0d181e002c08381090216110470e874f0c4e388c2ed85fb0cde3882313c627066a1aaa3a7c445088238740858109181e30342f492068cdf154c01480230016111406b80d9028a3854880848717f9033603d89e3019a0c143a783a706c606122a9c4411c3a051470a85531c42109c32c45538052002c22284411c3a051470a85531c561e1c70c8b4f0fe1154e0838109021611146078c0d028a38542f484411c3a002c336892f0cf20c8c70c823b1c350cd619a892e888b110470e81451c2a041c707807b220211f430284450cde38844168e2b093a125c7128e291c46154c0668763263120b670b87871c323dcc3f8cde7047e4dca337c445028a38543028e1708fa110470e81071c1e01ec88084990926126c7148e231c56154c93186770fe233ac32ccde7047e08f470d844787563862222c1451c2a181470b81071c1e111c71084990926126c7148e231c56154c30e844513c9111e0a28e150c0a385c23e84411c3a041c707807b220203dc00584471c56127424b8e291c46033490e874f222a061441691ba888f11f488085df143911167118e2b08fa01ec88092630cee46845e08619088a154c71484991c42177c8c9444588fa111c1df83bd11723882220c1071c1e03dc22086590e9e111424e8497224e38a2222c441021604246078c0d0bd200c42208605020e383c0a28e150212042c7d484450cdd449e711818506ce385a222c619088a385a7d4cc0f181a449c714848d091238847118ec9a7123b247d4512797e644769a98e2097e714449c44659888218140838e0f00f6042c0849101181e3034066814f1c523894240847f1c42388c28885fb25d911062208605900e3892220ce2b0cb2051c0838e0f00f644040a28e150eca498c33b921d0ece2fcc71486050bbe38849768e23083e38942a984411c3d181688092e70c3218125f9c1451c2a041c707807b22021d948d08bc1243a445401889e71c42177c5f98e1b060e49d25f9c1451c2a177c0838e0f00f644048d0910b1782056c87c8de68ecb04240838491091e122c7148e211c46427c97646599c56041c2ed8605268a18642ed8e2b1c1e01ec880921d0ece1962302c1071c1e051470a91011c2e075c3028765060e1fdc70d826102b6379c9a28a1d0472384c1ad8bf28ecb01ec88091b7142a123c2458e21213a388a302c8bb0eca49c46734145828a44722fec5fd0c0a1aaa880d127220238aa893c2971c2d4476017822aa2034404144802f25fd44066a28e149dcf001c4674ec9892e189c12e49bf8eee26fc2524d219bce162c2418807083e387c936871f0eee1fd44dfc4590a3d13fe24189be83c344046078c0d0a1238a40ef81e109fe389c2c58e2b1c2e107c70f8d210f0312147118ec90f0218741de8ee6a20300cc0c892ed271211f424c8e231c5638a42118427083e389c6f38e1f1a5a162c1de87f50fae4914221861d1c2d3446185830f26f11bf607b80031a224db437e4e5fa216201c72f4e77900e33dc6cb8715221645ac09f813909d600246558e2b24b238842408e5f863e385a6cbc80700d533de4038001000e000c01e81391c261d1c8be8d530f8e176c3e98e210c0638ac655c485053a46824e1ce1700fa4402494c23d255d22261228e1287a3164c7108481085e39dc713405d9c3e38841dd8481010a201c0058495111238ac02e80f3169e1ccc1508e151c2e38742ef922f063d01760428495111238ac7108e1f0016303c6068de71252176c2ef8e151aa60a7c3998e311c26017474d822d1c2e00bc0198c7526520f4470649298902201c48c48899c42387c33c800b092a0a8c5a78de70902201c44485db1231222624088071112385c70e807d052a24a23c0c8071c463b2423f84a48eeb1da48b087c70e2a1014003806e8cd3123c14b807d0ae7201c708914323a514be24084950196388c94787c50ece385c14b83578c3a1962111c2972421032e403800b0bb6032c6f382231c2a0a7c6a98e9b115608b41638e131c2e127424a81d1070a098401e8e2b1c4638fc14b861d0c86096c30b877506ae442c96d8e1a8447176c2ef8cab1c55032e0058e1126e24d7c71184950e662d3c70a82a30bbe38aa012cd970805003e2788d9c8017389440386691c42009470a800b090638a40e081c3037a383470e8e0f061e003c6f3923f016b422438d88dc801f19a47108cf7004a3854712800b090638a40e18e1d038238341878e11037a3444403865080173894708800b1c3a06fc0dd81c31c1a34447148593001e389c277813b0e8e1ddc3c087f30de614ba007ce25100e38444e18de7001638740df8e0d038638a42c981bb1a22009470a81671c360c2c2b9400b9c4a201c06589c31bce002c70880251c2a0a64066875b001e38340e092e11c51) (q (ReplayFast.packedGroup 6 0xfc70f9227083e388c2438e20863b1c5418e87a906c62f6a18ec02300161c5438d87a90eb6339c90b936d1c1d060e70b83051c324d2c011800b066e38741b38183083a0c94193831d1c1a4be437e8d56883b0cdc2058e1c86cf387470b80831c1e44dc1b38870866f019c198832102d1060e182934b00460d8c16e8bdb0f56060c885916725f20cdc706440b9c320c149a580670046002c1e5822102d10e5674d8d531c2600f471280d901820cd470d824500d2442c116937d1c2e0c7c63a92fc866b0c1419283211c1a39dc70e4233807a05e64678e10828308f49a591248223123c148934b1c2e01f49bf8e271ce20c940078e0c821716dc2ec4109854e17cc45540cd80be37aa05ac29f016a388411685db0be638ac9a28605123102d614f841a804702d47109353272a181401180cd1c1a440407b926e804718140848e15016a38840888e1d00460a841548e190f0e38aa011c4eb0046033470681091c2a042c1858e1b0222387405a8e2109e2389c88091a1221605041198447047a05e2119c1090881050610b8071271d042e275810a8223033470684eb02123854187810b82220334706910101ee1c24011c10b1c52008c014800b00fe388c24a886d01ad04460858e29001603542c341099c2204240858e291c2e01f4880829f1c324d2c0668e0d23361d5406a80f7001649bc27591830afd04260848e0f021e00c400d8023005200bc6078c0d045608b42f68e088217033470680b51c4213e488080f70c0a4e549374109816a38840668e0d220201ec0858e1926960424714848d16cd042605a8e2126a6042470e80290216386419a802300164d2c20580d7019a05d4018801b02820c141d382e5022105060858e19269605020bcc1671bcd04260858e19021238540668e0d061e0e52085c10b1c56042470a80cd1c1a01ec05a8e21220203dc014800b054618142058b4f1bce38940bc84811c3608cc384440b821638ac0668e0d00f602d4710910108fa125c24e92631c4638a43e383bf24fd0e569a58141016a447219ad34b021638ac0848e15019a383405a8e210552387418793530281042e30280b51c42042470a810b0f0e3862085c0cd1c1a042470a8d11021508ce18791a4830b4a3c711410b816a06147104109805e042c084934b1c5a3862084c175021608cc0178109028108ce05a8e21019a008c014802f001611f4247848d1c5638a4153823301ae0b84088c111098a21b2085c175016a38840668023005200bc005810b054a1814115830505c20444262814108fa123406b886d1c51097e1828708821718142ed8e1d0bda17cc08580b51c4238ac0c2c48f02830334706807b01ee4404384410b816a3884715848f00f6440407b8031005e002c18281411c324d2c1158a1524c6035470b91590f8e0d9c5ef825d1c460efc0c2840b11b238a205ac0cd1c1a042c19a8e150616386c1878e1d088e109c6f3825f016a176c880934b047a214c94343358bf202d2183ce25090638a212fc0b51c4a12142f88e2a816b3894018825f032203342138de7100e13ac70680f7016a04ea12fc0cd1c1a440407b847d0926388c712807f100e49bc7128807019a383423e84991c5244042498e2300fe466c38a84ef1c4e10742128e1f24da379a085c10b019a383423e8e25100e03dc88084931c4601fc384410b84be422438d84271bce0c1c70a810b1c3205169a588dc821700bc085829f02890c1e2138de704be422438d8745222a440418388dd1c3202cc0854307847a3334494425f819a383407b813882170334706910101ee00c412f829f1c2a385c03e810b0c0a468212fc0cd1c1a440407b80230052002c06b8b4f01b2379c09c87092112000494f4145a68a38ac301822c82830a7c0179392821745f48f18141105622ea084c305045d033688080f70062303c60681070212042c707807b019a051471582a30552386470e8e1726960d9c25a825f1c422fcc7148ec91c460614244912884bf03340a28e2b054638641538e15066a041c70782a91c3a385c1b3934b2202097c8dd83071c36056c6f380710e2a1ea41ca4335847a08ec2f78de684bf03340a28e2b054e38540838e0f0552387470b836703ae0a8c70c934b01aa01ec88080310ec2478c8db91a104be121c30c8334896b0514715810b0212303c60685e8828b041c707807b021604248808c0f181a05142a984b50bea388225ac48f0969154e0838e0f00f644040a28765096b181450a4145820e383c06681451c320a8470e8e1706ce0a7c70a81d701aa440401891b704be186430e833584ba388a0a2c0cd01aa042c0848031005e303c60681451c2a0cd471085fd032205441174335820e383c0a28e1500f60cd46f3848f005e042408584b5220a389225acc0f181a091c70d8325045e17dc97d4335819a051470a82a5055a12d20a2c145047a154a0a2d34b028a38a424883350aa7379c3c384ff884e388219ac1071c1e01ec880928a828b4d149a580cd020e383c03d810b02124404018921d222a035470b81d711c638846078c0d0a2217d40c840cd866a38ac9a280cd0289110670a91010bf503362208e21019a388c0838e0f00f6042488085db25da427c20f84271c52387c712844589fe379a0a2c1451c2a440401480230016111406b80d90aa617ee50e8e1688830cd471585530052) (ReplayFast.packedGroup 6 0x386c0a28e210306083c2fb8178828b01746f385f90882051471441839c3e01746f380cb269604241448e17054a387414d8e131c4a0eec15a8e710306384215ac5db0fa62f041e5429b807a090c131880f00d1083e031805d1bce008c6078c0d0486091c7098e1b03b239c4193817980b6175c4208d088213389406581091c4212040bc85db0be638ac14886751a92195a0f0d34b00ba379c9ac8037000e00fc01e87d31c3e384c3e285d703b21e2410382610569061638a914f267d05e60848e2101960ab402e8de70016351c709803d04864d6438e878923de08b410788aa821317e40f085f90016126c45540cb80ba379c70c81091c4a032c70a829f0bf20c72065ce251c320424032800b02f2032c242847f1c56388c151808501ad032e0bc8e17052601f402e8de7030a08fc70d8e25100e386408480650196002c8d091e311760c1414d8e2b0546035c03b83ab15310a6e70c80cb1c2e0a4c712880700ba379c03e91a123c622ec18292630f0a05e40c2823f1c360424032802300160a6c711808501ae0a8470e830f1c1a054c0af84eb0a22389c69c8e28853738640658e1705263894403807d24c61eb41ab417982f2385a0c2ce25100e386408480650196002c70b807d052636c48f191150536061406b847d2439061670b808510f60614711429b9c2e01f440382a3054238ac6558e1c830b17ac2f886311c56187443e4179852601f47128e19021201746f3847d093215cc71441099c2e3884065805d1bce38940c28e2302123854149839682133884065805d1bce38940c28e2302f2002c0848e2b052e0e5a0c2ce2502f2002c04287331c2a388406581851c560a8c06b80611c1a385c240805d1bce201c14988e5047e386c1d58e1d061e075e18f91e311750616240805d1bce201c065829b057608fc70d83ab1c3a385c4e1831f178243e20bcce2102f2032c02e8de703ae38547088e25065238ac24e81851c521f0c3ad91d2865301746f3829b1c2e19a41cb8328857701746f388071d4d061624b81851c49075e15d86ef0dd638fc2f98e2b05760b0c02e8de71c4a14bc0eb42bb819611f406a805d1bce19341638e2b0ce23894403840b22e62f8c4718e150576384c01e93590e2a1c7c8a78777251e12ac71184950b21102e02e8de71c4a201c338847d0816385415d8e13048a386c1d58e1d19ae385a205c05d1bce11f414d8e11072e388c24a8e290fe61f743b386568577354c9158609222505e671080d500ba379c6078c0d02f20aec163867b1366310470d8245047e384c70a82050c12354a15dc47d00ba379c011800b04c20aec37682751c2e384c03e81d50472091470a8e1b075638440db8e1d01c6060c14a921d1d361d0c3bc8f130fee102a15dcc0f181a423a0bcc0cb1c4201746f38e25100e05e424b8e2326ca4a3a0bcce2100ba379c7128e2b02f2388c24a81d79c5219a470b417988fa3884065805d1bce38944038be322e638ac4718e15181e3034219928f093e2f043e3852f0fb21c7c338867b26b2129c3788037007a34b470985d704e20942065c41b1c2a002c0658679057e38ac712829b0bbe38840328423083e389c70f817901ae385c04287810b3238420bcc499092638a4711807f0881032e20d8e1500ba379c065864d058e38ac14485df1c42107c70f803f00ba379c7128807090a270c0bc40cb883638542ed805d1bce002c15d8e25100e032c7108065083e387c01f8e1700fa0a4c0eb84411c52126406b8083005a021470781911c46144423f83bd1c163832220c41f1c3e017422240cb8836385471284810196385c714805d1bce01f41498572883738942ed8e17001611047158297053e22ac20d8e2100ba379c23e8e31100e19a471480cb092a213c71183bf0c3a01746f38d531c2600f414f822d03a23a6c6078c0d258a22b4161844726c609147068e1b1c164c1c6d68e0e888f26944c9861113e5110633c864d070a38fc31c866488370a7c02e841b1bcd107601e911888370c7471243d1a1a608b2194d3831c45017627f805d1c32488c1948e0d1c4a201c9b08367890213c41b3800d1b3901762168e1f1c4a384421383d126be38a402e8e2286533894194841b1c3210b4220841d1c52144402e44419c224d7c711441d884e10b470f83d11c210ca670880230016054c194815d1c4e109c7108e25085a387c1dd841d1c5213b4201914f2679107671284271c224d7c711841b1c3210b402e441b89fe057470884812446201c7138599039a1d549ca919a88170634707436789e200921b2c4811049083e71584971c46127471483bf00fe0744403847d0046002c10781d91c26385c1458263243a46846fa8779178233bc20184050c3e4d6c27b84f309f22d94706836511690c7618e849b03c3078420d431d872a002c4554145801612640a2829f072a22aa0a2c499181e303470c831d032213ac28885091c1a051438a916b06cd0f2e40382a5054e387470b8e2b00fa32aa1b3c22f060a04fa18ec80700660ee41e083c91c3e388c23f91ed1c2e38ac33a8e528307038c18280230016060c70c831d1c360f2c9a28e2b1c4a0cdc32a848108fe120c7138e211c4638a4301850125d90cde1228e130be6354a18ec1831c320cd47124183852a01f4071830500160ab40c182430816384c9bd81d9063a01ac0318023006e))) (q (ReplayFast.packedGroup 6 0x19a692892c48cb31204253465580860f743b980968c9b07cc40690cd0c4f2cec2e6462386b2358a30fd0ab0169182644382048c0b192c42746038de62802300c6cf202d17f634a835521a117ee2408b968beb0b346d945ef8be64b9202ec48b00b917ae3f58ef489af045426b45e984ba11ca2e7c35b10bd16461ad8476816714b43f687b3229e1d6420180b3039115d628f84308ae73c748ee88ce8aa7212487088348a5f06cc02881b08a1b0f5c8e045098af2169a283c38906b631ba27fcc2503fa061227bc101031d13ce7c5845f1cc112d602880a888af07c48a344478dea2caa222c8ad1605075e37586ef03ae31a418044418d6647dc38586aa883714fc22b440b8c5e0a1424b88d287971a3434b8d7c864b07c419282f2872b00bc00d8206872718e41bf828485731bd415c86d486af18f482e43378db631da19ac65b25390cc632f890c865f325c3b543298706316a193c383258a015c93b4323871a06c215cc6830cfe2e3415c8b9106462a0c4f481f1069a21ba192c4370b9d0c8e35a86b916d21aec56386b7172a0ae447588ed063f053429e82b5044e4b1418e84c30832147218ec35305760c1e02b804d02dd0aee01a811f24f50ae635b8b950c12096215ac2d506a6434214dc34d13d10a4e0f888728467378c1b8422186f60ec210fc6cb0679086e37783b0843306f48e2421585ba4952107c6af1295078616183ae833b0b340f9933304a63ac40ce82f083af0fac1fe84df23d5072e1f68c16830b190c2ec4183871630720bcc52720f1054e0e18584828b18e4317413383f604cc18041418c8a2142088c6490b62188a084c0f100a602ac83187a2817b119c8b840b5870e0eca032c0eb13b1018e1c1927680bb0ef469240238cca19b424b862e8017008c18281111c2a002c706810900c601949158e13270e385a011c05d00c603d40888e150212002c7068063017a02ec02e8de70046303c6068395016a387470b9387052e384c715922b03b218041958140816b018c71281111c2a02d40058e0d00ba379c08480b701b233dc72f80688223351408440b5821201746f380b51c2a0a3414c823f26f2386205ac109016e01746f380b51c3a0a3c14e8e191c4a38ac0a98335066e386a05ac109016e01746f38179064202d44448e1a821304249a98e2100160174211816a816b018c06081d9045a1b2c05e80bb00ba379c0118c0f181a0c841958e1b1a12091c70f80b51c31042603180bd017601746f38023181e303408481111c2a05140bc832106560ccc70d8247048a386470981d90283050405a8e1e82f3002c706806301b2030402e8de7045608c42fc8e251c424e2c5cb414f85ae4b4a0a2c111029e3852088c11100c603640a28e1902f21c6c38e875b0f1238440e582b882f3044403180d900ba379c03480010222018c06c805d2516379a0a2c1090016383403180d900ba4dd46f341118212017432c41098016383403180d900ba379c70e81111c2a0c3c0844111828a38640888e1d02a701746f3922b1c2600f40318e2501b2385c18f910b1b2d0516088805d1bce054c121823d028a384c0ec8e1482a7018c06c805d1bce002c7068e1d029e364470a414f822201746f3814f007a384c0ec8063018208aa0a7c05d1bce018c06c93952275051603180c100ba379c11e822b1c2905060ec8d0882230c140058e0d00c6036402e8de702134e548cd87090e2a458a065c5930ae9002e005814d00ca002c031805d1bce032c70a83950d920422065c0631c22002c0888e210a2238a471284830a0e389c2cc85a7019603640a0841713da2b244828213233505060318e111c4a002c0888e210a0e389c2cc85110b4e38a406580d900ba34847118d41042a08644da411180c6389400584eb01b201746f384811c2e0a4c74341098196453c0318065001613ac060805d1bce303c60683952456176c70988c90e8614340e88e2104361022065c00b00c601746f38065019638541ca86c90e2a036405e80bb0046303c606823324da384c70f922b03b20cbc68440cb8e2a018c712800b09d6036402e8de724da387c70b841f052638842408e86801701940658e210046002c0a98221060a018c06c805d1bce042470e83310646385470d823f00e21c548b0821f00c6030c06081408213018c0658e210046002c0a98221060a030c06081091c2a04440a0c5df26de38aa088c06301b2075c70b410980c638440658e2100ba379c71280230016054c110830501b20c941ca8e1b0bb624649ab8e1f1c464dac8fe8715221638ac3d483931955032e21180ca80cb019470c40cb80ba379c011800b102e054a032c05d00c60ab407a40639c2e019406580631c2a0a349a5807d234201746f380cb00c6050470a40659c4a053c71480cb00c63854146934b00ba379c11e811125d238740848e2100ca121423f8e2b1c460214435411182123884011800b0442054c28883068213389470b80631c2a01f4240805d1bce032c146823d26964a2a031c109054e38ac0658e251c2e01f414480c7269601746f3829b1c2605e403181451c41018e02e8de70306176c031896126b1018e73881d900c601746f38023006e00fc01a8e1f07ce10a4128820902224e020c1c675030a07820bcc05d1bce032c9a581090512385c14d8e1303b2389403e80c700c6008c6078c0d048e) (q (ReplayFast.packedGroup 6 0x3e1c6db86ab26aa40cc245805d0f9a19dc8be9263027203a4182922b201133be24792a909e2374c81590030d560eec9aa840520861efc52fd24500b9101e81d904b205a3d8c2788a5f080d339e5648ce699d701f403d8f3c845317ac0ec822897b73d045ed8f1499cf403480983671ef9335e470891e999b058c2f547eba0123a2c81982910916022232bc485052219d432b45eb83b21fac2f54c958c26405a648c07d00f201fc73e4c7f81c203ac7314c6ba0aa139a60ec3bb15e11fae02681d90c1649ec60e81d9009a182c10492490fd531a663f8f7e821f043c86e4c1d813204dc4ab4bcf979e13c459f84ef201a40ec33a9040979f307427c904b1ece413c5e79012983b40e47ad903f20162f3e03d8ac896c713c45e74af1891e4662468c6cb11a1259e48684e491a30b541a9833c8bd748347388e2d258502660ec80991ce238b497980990bd60d5473845eb92ae076404c8229a41a38b460e409980ea10bc213842d009a076402f85db0bee183c30585f304a208241c48ccd19ae08a493d811f025e02642b58ea315de17ac4688f0519223bf477c8483100a0d947808bc108b61f6425280eb1db523465d9856b06a60b5419e888f11a21dcc634896716c60e6c1d1923715e2035c0bd849f18d61102634c52716a117ae2b585eb0b1e3b722f5cce71e09026666b8ccd03b2013430582090bee49ec097822904a217cc2f6860f0c1a10bc213842d24fa017c04c85eb010209cc668857d18d117ae0ec804d0c1609441048cd706a60e242f58275076d201604288048bd7335c0ec804d0c1608241288389085a017c2f5847308f60214370880588821dca2f5c1d9009a49f42168427085e17dc306860f0c1617b42f982510412333466b822901320e2402f85eb010a1dcc22086db1d9e32522f5ccd7199a10b42f581098be60764026860b04120d4c2fb82d5067a08a430780750c1a109c02f83a3100a334492980d681330d4c16a833d111e0e24130807515de41a40e186ab0e6e026413a8109253a41dc9aa85eb196f417c656c6f3166d201647088ca81330e24130809901024c342d44099a0d2162444785db00be1dcc06b83b9088211f43c38b170bd6026476c8f091dd63bdc7698e370086201204cc09901c203ac7174099996e12943ec87db17821d6c2028cad1de638cc04c8efa99cf164c76d4cd7809a0764305820921d648ac128838906b60eba66ad05525a1334620d84c31f7931a67858f071dda31a47864ccd83b2013430582091d66055493d87eba4563332220c3cf249d043e018810f088117ae3f585eb1c6a118477f4cb78e4a1ca45e08777080a129477e85991dad313e6278138995b402c7bd8f41196e39fa4edc5270a56276a616c74722fa1f1c3ac840519aa36ec6168cad196f066c4244cb5a47e04fc65a84ef196d33361ad83b4992f1204242847f206d31fe1b3900e98ef161c5774c75891e48ea637c49d0b0d31a633a8b3e98b7121433a84aa989f13c491c465181fa194261bd0eb183b05841da4c0fa45643ac1da4c0d9c5a2ff690683b497cf0e141db421f9aa6055410f4be389b641f2431c9e708610d661ac86c710c511b62368bee975f051424b9282967f2cfc5d78b7f0a4a2d725efc6390b8a18aa5edc3671e890de61bf8810846708cc1bc4bd5a3562eaa5e7c8e5172f2f9c561436f83760dbc6684b67a19e1b52414c6b110512cee1bd8370820b017c0258104966b214c4d58b0b83de07c45064ae994fe149c53b4ac9890a3e02563c48f123106b691b81ac94bf422c9594a1d80fa0a2c8d04a158dd616a24f9d235049927b6377830c938715240e541038a7e05340b689c3005e1314081841b18a5279624b844e93c705ac4ecc031003e04d24e1c14d02da4b7402581348f4f0f0445d436b82f612cc3d3836a936b3d1433a8f68929f298c4a7811515d926ce25e8c7c929b1a9c1e84293859a0a4a14ccae9129a045452f429585320a547df49a59b0e0bc24c9c6f71669258637a8b7292971b04570490d824204b401a441b8d92106a2b9c03f0ae50c26246830886cf03ac1b3490581d64612478c07d26390c46242831091db18cc96548eb870e3d3a2a2c55d0a891fc62a487f08797157c1e548e5890224c2099c3890265186e8aa861a91bb020458548c981b64bd20d7c2c3035d22ee29c93169173153499c48b589da4aea455c355258d222629a8c4e910f1b3c71c48518c7e214243ec63317a921ee0dc910e90e3017c935486f81d22f3a429c2e722191c16319870490a30e1490d484f8abe0c32420c349231d20b698682049057015c863410984e604220d2c1bd020206940c748258d3639a2411c55f0c82208a40bc2a504611ea62d685270f51203e31f83cc8c1318fc16186092435201e2b28ea48f531ea485147f78a4209ba125c21704951fc609683f309c91fb611381e28a8b151427147dd8b5a47223d6c3d70f5241e23d5c6b118fd1ea647887e48f0f157c2d441e1870a07823c0c5cd086e1d123bccb9b02f62622324cbc7179a19245e5477386a64b5409590ca8ecb07ac0f78a8c8ec3158c270474f80fa47c23a5c5b522a11d1616682f08e6712c43a58c9e87a30cf419f82a507a11bf61c1835d05fa1a7436c466f8b5a4422183d25d02d10b761cd82dd186d042e31a810a84070534872830723e6080a336c2d11061) (ReplayFast.packedGroup 6 0x2c61d183b08133157426340898dce168202ec78304d500b69848062804b1d540e6400f809a49f40ec805f085a026409b85eb199a0584213800f051202dc6a38eaf0bb617dc30585ed0be60c141288209023e049c468802d011200940408273162e200c38084590772110402e80b109e24a8c20240b18162403c14b8fee81630a2c148900080bb02dc05880f700ba402c1458ffe81ef1f0c5e090890fb248fc4da84a6804b01340ec927d0bd60584213800f0512351c75785f70bda17cc3058209023e049c04c813711a20224666802d04a2098418285db016e10b401280f7020a40fc8188e97172e0172082c10501fa48fc627873f204e3a343918ac2820b3d747aa8b631c9d03de05b829701ee041479a810989e231d2082c0fd247e313c39f87231cf62b0c7fd40f79e7648fc3a387c700ba3ffa044d12b14be4caa02ec36525ee40a2016c3050bb602dc93e802d2656297c02e8297011101767b2904d00ba40f2044d0031e723ff402ec0fd189d00b612782971a95009604c8137001e0a246a38eaf03b20134305820911a217ac17d85f3016e10b402f88050dbe1b84127847b052e08546a5400f884e01d466685eb01320764026805f001e15ac07b82a521d6483418285db0c1617cc1288209023e049c17d802504e622b41d1818d00ba00b404288051006035c6db87e7091500b604c800f01ee43ac18281d9241a176c02e85eb009a182c104811f004a22b409383a3031a0944139856b15de109c09b842d0bfe11cc084802d063a03840758e5c80bb13e49518308805b3a2c819845f204900962f581d9009a03dc906860b0412049c08f812f04a217cc2f6860d02c2183c2ed90eb060a0cac199800f0ad62bbc2138099026e3a8c666842d24fa017c380932b020a297c01688030772022458b8459179e04fc39f8747248a1f1c1848025206609c4812805d1ff902260ec860b04120bec09785f30bda183430785db060a15ac57781371d4649f46488089043e00942048af109462cfc63f40898bfe182c12882610bb609c4044840701fa4aaa016c02d098d03de007856b15de03dc307810f8c1a405a07bc5eb02c2076471683b4804b00940768676804b120c12f8f5d17b63c6c79a867500fa41ba007c5eb02c207640078c0c801b36740068024801f043c32380f708b2109c2f58161199a026409b842d009a49f40ec85db0bee182c2f682510412047c09382f7162e003c242813901d6085411486ab06c6297c875929103250d8e07b8459021e191c026927d085a02642f58ccd084e176c2fb85ed03b2182c104812705ee2c5c0078485026e04e410a80eb02c20c741828c0e863b097c18e92630e121f1c00884051eae1174723431d80f201fc724425f80f628ba114cee300da1c3c8b790eb01fa097a10ac5eb03b201343058209024e2c5c17d82f704a217b42fb8427199a026493e805f010a041440186db1dc6454c76792a5091648aa09cc05f02722c940428cd1020a41a42be8ce0820b021435583cf020904e622e845b1cb5003e22c800f19b63e0c7c786ab027213ca007c00f1d164bc47498e91186613c495486ab01fa1cdc725400f80f2037410a902b204a123c007421580f2116422f8c1d207636dc81986ab02731254907410f81ee11642138ccd0bd60264216804d24fa076411485f70c1617b42f98209024e0bdc58b810f1bb6413481e8f91205e3a5435584f10776037422f8025208e11f4907410f821e04e41b3903108c23a5a09cd02708c23a32087cf8508c2399207bc4270bd605846668099085a0764026805f021e04e410a80f717fa09c60ec860b0be608246ed904d207a3e44808902f05f6201427880e90776411c2438024842b30dc2f540f7821e04e421385eb02c2333404c804d03b2017c182821f045a48348f680d104e203b410a90231f2640fc802848100fa1c24437914501ee03f41b18197031a3da210ac305063a040410a82338466437218ec0ed063a127c2408f5d0ca23e2224fc709234203f48be91911eb90c7603e807b1e7d087e182813724fa07642ed85f70c1617b42f98209024e0bdc17d88d10e021aac4028a5f192e09c4076821f209240dc1b38f8c84e331a480a421f80fe498c38487c701fa4bdc7ae413980ea026409b842d009a49f40ec805f1aa648ac14f860f0c1618342f982c704120984138827311a2093c4028473196e0422087c4270bd605846668099085a013493e81d900be08a430785f70c1618342f682510412047c09382f705f604e4087922b043e0e6c1d1818d19ae0e8c139848504c20824323813719a20c74934848b15ba15f43c38cb689170ee418285db093e11046168cb4821f0bec17b813724fa0764204822b21d6031c06880d51d4233442c3810f19d6339a204c485024e176c3238137060a234438086ab100a297c24587cd08124bdc1b284f120511f363e68f571ea20ef43f54a5fa0b613da3f5c48517b63cd47ab8f510cea03b472947cd890a01ec07e8ac90e1219de0758f7a89171f0c5e090890fb248fc1888bda827317ac0ec804d0452182c10482f7024e047c12885ed0bee109c6668099085a49f409c44078fd64092044cf531e86392c0448f5e8273176c323929d02724b5c0c74139880e04e47b08f391eb23d4c65984f1091e1aac20493550f7e297c7af413980f603f46778ffd204a)))) (q (q (ReplayFast.packedGroup 6 0x11ec02980170c52029c061825d2149112622491168f07340c2df87829afb045417945cb901a1f8c2e58d498d0a13520dad0bb1bfe044c0da4a7981020a123b0c539097a1d82537c63f1ca129b62599106945b288c2938a2c8d872d542938b7687fb1bbc37692888477492c11d83fd0d85208e320854d0c160fbc411907725da289c21848e794f229b42948a6e87eb04a41bf918b1a921f3217ec1fd10ca0e2447382fd07ce0fd436b43f998ce18a41fc93209ac74bb42184d5786fe35226a5c1e510e5352617190971a8613da44cc1bd232d127e1eb849e824707f41f881228997132c44c4d4583e2440a6a0c2eb0d061b5262dc6d705f92e5e74d92e50cf9071611e81c48cdb12cc33644ff81d645fa099c6b3172d048e1c4812309fe06143538132921b18f44864be381da316a4a5c6b91295032e24180ca928303ac4a045fb81c617ea364d12f177d060e65f818286831b6c1a0447d86fe11f207bc57b01ed0f161e28be28817102c315431f8d920c7a15dc2bb041134e623f8e529a630d3422b4cd38552334a564c29115911ea604087a88e232a1c3884d2d81d24da2492c63912492506240894092bf0b5495f44ff90ca13fa39ed1890e7925764af852b0a522572692c3c700b301641ff4ccd8d9e40d42938b80836b0f540da43238252159419141838262060c9888201199933160e18cae84e709cc6624d2182e234249c24d11970212dc5cd49a1934214ac4ce4a798a56149c53c4abb8d721aec55d4d0982e603fc0b8426f8dba09ba67bc535189907161468906830f42ec6588b688287061c0a181c495a31aec35b8ad096a32d4429591d699df052c9218ea296d70b149bb4aaf9cae3b545578f1089c72dac2714abd8d6e2af2675c4b31b2531e65ab852b1751234616b88d086df0dbc0dd8c7905fd339e0a5841a99c32b3c2958ab48a33070c0df851899b7030405f80c3074e187a048c4910121335e09586d699ab1a142e84cd1812639aa55ec6b90d762af25b1cb6304fd333e38483b2999b07e428a4cb785a2094c8594cb58c8a20a2659c43b1d1d1de63bc8b1289cf1ac42734c978f9a467a648c253012639f2643c5470f0d31fe367909a98d70e7c7504c69859a25d2627c6f5159d30de37a89f0986705941d84c2d80a6015c0db4c258f2e3caa607c6cf206930362b090a697fb0b54097927297b71bcc4ff4bcf81a2276e05f82c6874b276c1d24b978716446a19cc5150f9a39020e7c53f039d05261aa83a302920ce25a8cb510a522d0a4afd07312bd2d8e86a828282df013c0b74b4b823e17aa3b9c1f90ee52d262d8877a898f1b742634b258066007c1034af98dea2ea23e4c38722f1186e4bf8a4301262cba304c3850c1113a66d3861a89c71f245a443a5939e14a44e8433b86760cfc1d289c087d3158c1fc84e309c20fa43e643f98ac612fc28a87cd07f213a256ec27f122a0a0a54fd24709c5297e080819294a70d446674a2f8e6e0eca110c39b044126d64368aee93671bcc5de49a58746035a4bac4b1022a26942694967882e22ea1a9c38905aa49e41a985ed05f91f2e1bf92848987130c3e54953868a31ca499c5331365246e18e8a9f195e070c44946638a462ae20d9c0a50ace06ca0dac56703691986330866301ad156e129855a922b014c104490d858a19f2479c2cb1211203e358929a8ab710ec25b817b208a156a137c80f0d62159413748d190d6425a137c38104dd1ec640587b123a9139e25e87ca89830e24273823b098212fc0fd81f5006921fe0c4873688bf117c43f845d08b63a0243fd01b08c23a0a22fce85203e117c80e4877837606c2437c5651d9921ae0c784f7072a053a415c0f10159201632391c8802f005c6354803802e259a3f5c01719a11f9e00b882a8f9b005c4864203802e080a3b9c0170ee5181600b8604863f005c18f44ff802e13fa15dc017057516fe00b85be8f97005c49941d7802e075a30fc0170c3d0cc600b83308f53005c5294783802e382239fc01718491cf600b918c8e6f005c9344711802e4b8a387c01725a91c2600b89528daf005c8fb46c3802e47aa355c01723e519de00b87ca85cb005c1724651802e1b5a325c01710d517fe00b90aa8bdb005c40145eb802e419a06bc01701ad00d600b80348a2b005c82a44f390324722263c5610702199c19b8a30894f101c94144a3a23e34c20dac38d014a2be40da843322e901766e1805d1029127e21d887e891700bc8e1447da2960512220c1f3121110263558407802e192a1e7c01701023c3c01a905507230fa43b043698a2a1b2c0c8436787760f721b1c64106650d0631b83338abe3102195c63d10510c761c383b68613044c03142d98902246211dc23b0601060e09881830d524c42138c23517c109be19b86d084270b441098391062901867628df104723ada02fc09304dd005e02f891b0dea23cc00b891480bf0d84030805f0aa205c212fc481080508ee35484e6802f4bbc427854d0c22005a114c12708ed087e11d8df8842b1b0c36c419d87ae1ea20c6c527214504fe4058815239e1e0c3cb819c8273094c1b4880a819b15240664105870621da066cc870d520e0c097835b21961cf427280cd020a0d04216816e820b321c354835b070604143f892d507ca3352082c2d9190d03de29e85a6816f25d4388408d811a2d2c0cf81991c75) (q (ReplayFast.packedGroup 6 0x15e418686eb0a7a17fc0c6867d00ea03d42189327081e2fcc0b5418d86f617fc667408d81ee02340c283d515b2396436786d5107e29c4364408d811a06141ea88c70eae287c0ce8a2d15d2217440988150f821e5c8918ab5031a2b023abcad90daa20fc5388a1e811b023407bc6cf0652173c09382d719a102361ea81850eae39640c2817707aa231c18680f71d3e1b149898185143e2ac4429808d0ba6260c4b289711292202c2d68a6c956324fc50689ab03de0232538c80d1946174c4298a92943f2b4c5c8897f16aa320c548475787aa06143ab8ad90daa20fc40690cd225e328c62e8ab114e246fc50f47578a7e05dc2c488c7061a03dc74f86c526262bbc6549301124239bc7db8ec31ee23ed422e87569cb3396472ec6cf102a1e5c670933b224246fc3644e599cb214ac71d4e59816e174c5d14deb917617e4868494d8d5e12f429c814d07e225346f54e5780a2212a401c4bd0a72200a0c2c185174b231c6f9494d8d4a1a7c4a641859be64bbc0c28ba50c220d8c6758ccd8de6333270ec9b5058d2e9697783630c222f545d24ceb86aa040a61fd0af22b91f262b287c8860f15941c38355025206c40db887b060d2e963678ba497ab1b3c797834d17b52e963798f2f206a225c4c445338aba16942d4853310d91fb616f87ec969b4bbc80b483d897a14e4366814d23651cb60b18e1c8d170e1c8ae440b86aa4b720c2c363030a18444dc4185830a184482941858c222f6c367868b0c2206144379016830b1bcc2058611030a148c3458c3f05961b3c55c860b169a1aec2958bab17122e9425982170b622f545b241858d16102c67586430d5e30fc91286bb0daa20f43cc8185181a37ca0c2c69f00da06141c7842d10821cbc8ef83ab0e59102e3458ceb0c860e342db840b021533ae6758df38c221802675c68b1cae184461f90d9224621143c68523216a37cc379856b166e2d7c5e48ceb1735395e34586110c02394631a86db0d5e303261fc6111cb91a2e61f89bd187e1a2c1b18e56987f1a2c1a58363069226aa44bc115112e3e9436a4a59817e30fa345c6110de62b7c72c8c0f06c61bcc54d8a590de62f2437989890d764b7c3cb82cb0c162f145cd85b109661a2a641c4b3106d29661b18c8313731bcc72889b906962962684c42d085205cc6848e9e99071bcc56f86f302160f5472c8e5d1906303a41bc115106e4b7a641c989022a4b7c3ca87c11906135272ec3631e6539663088e589cb71bd46ff47f78fee1e4a422c6bb108a448a526c34b1499396697786009ca7394c1a58e57869a2972729c9ab069226f2728c9b9134d393e08a89489bff2a2c1a48ace93a3249402a839286c727446ff92c506c638de16b85ce86c71b3c66886111c6e1a7c1b1901699a33344728834b1ca5334672786f519a2392c5954cd19ca2395c37a832906b6392c99390ff147607bc6684e579c961b22729ce4b189d39467258c369c9f469c725c35b07060edc724c1051c8f3314577419d93f2275c4e6819d13c139063798b5f094632b271dcb5716aa38ec4eb4e3f8de62c4a204c6db081138ee5fc8a2295fb2b9421d8afc9c7305ec71d4e378c823d2271ac053014d350e49589cb0126265a593c6f3164d2ede5968b8f08762eda580c11f025600d23d8c7b11b852bae6a1818e90c7218c57744c385ae0df426145c7a106171a1c5cb0115d6149457942db871646bc093835b06520b6c1db83b1035a09ce02982729c671afc10b929917f138c602c8f4706012166600843310b128e65108a2b0a4a28e242ac4b10a4a21525bcc22f1ce24c8a279c5af252e13ca5a9d07f16a52b5e1f7810a93a30d6c17e49c993922afc35e8ad693931afc3608b78874b0e944f789df0a4a27524bcc6f513d6272425189d092c725e44b1852512d12ca61ca8d9c9327264c5944cb7a39e32da5accb59176d0dde16b814f06ee38ba58cca211632024c4b1437786ee068c1c94e2f924a01441c94e11866218aa203c4071c2200d2715c42d09c138a65be852716b5389e2d685e49ac7358c2384e158c6e3852712d097227a13da711c63d1c430fb49664e1f87ae3f0c8844c9ba3ea39625accb0504a629022f1c5ad0bc6326c2e649db96b2276c5754e1da4ba06da70dcb5f1e962d6a706ce0d175133be2078cee9c330f24317484b909609fa460c89104a6230270bc8d5066236722c0c6db0b01385636d88289b3f367c48f4e13973a2ce45df91bd16c1384622689809c1f111c59c4e0d972a15b45bd4e0b97662e742b68b829c1318dc0114dff86b60c0a653c533194d37e622688589baf18dc6eb840684a3094415a4df586b60eda6f8cc37140137be0e183a69bdb4364525486b8af615e42ff44c3a12e31ac435423b9f2a130c01a42359bda08d46f741d783ae08ea6f5c4e10dd61762152c2a5260d379e9628735074d378e8b8806d22aa43bc86a4ddb950e0eb26a9d0e71aa60eba6ddc7a3076d13f654384fc9b6f15748474db397b62802011c0230c553676315862d010a101a1aec38306ba0eda6c9c7431d560eca6a6c28d01ca08f48b247ff9a9a1ffc777830f1fad091e1ad8d92847f091c122823f1f2d365e1a28d9387060eda6c8c0e30399361e37b8ace9a0707bc02e49db84a6288206ac0d5239518a604284728adf0edc1d88caf0542276a00bc56f18ce0fdc2b186412496) (ReplayFast.packedGroup 6 0x6342a087ab8de61b3c5ed8adf265a37f22a0c205031a0e142ae82c30c7e1eac3508de30a810cd60ce81e50d9e081443487df156a275c165932d12122d6c19a8b5689a313440ce81e50d9e16b4650880b0f5e081479782c30c7e19f452e88051355214e2b58aee8f53395c14244d587ae13520cec08310a60d340ce87a9258a43ca429c19d186d20de41b834d069226b23d4c083033a1ea472d85070d9e067480b47a9810606743d492c50f9743cc1a68c3681a318cc0688e10849b1b3c37a90ff213637fc44b419d81061f2c9628bd501060614977824d069a27dc3e5808325de09341a692c519d618340ce424d8f964b140c28a910f964b14041834519d631cc2a68aef10da26ac0568a0d15d22c2c1268e6e90a32c5c5f784308f97020c1a287cb13720e0c39a88459c9237d23f6c9b70fd920de526899a8fdb268c1a58a548f971ea44a980828f53020c1a28e530d9e1cd46684703910a0d3445142dba36a0b6a2e0c5ad1c6511f61a38d4484cf08f413343d18b821fb21c8c4bf072104f6771813c879f01441e74091853a02421c9c3bd1a71099e2408e6c82f317d40bc8c368107020c23e41e183e21b3c42282cd10e648c20bcc6cf0dea405c918932d03c22b3a041c39310de0e4c04182670de605e44ff426784ce0e4c3e587a9010605e465688371c7d099e1c987cb04ce1c0c4e689d713fa444440987c107a11c0e3e582670f52020c0d7885287271f2c13387a901060e4c431887f138e2f6c49683850c7e21443d58b170e0605ec4f4487f8f52020c13387cb0726218c36781f1035e38fc16688731bf9218e2ae86b118422f6c2ae86b11842214e36786f31bfa4cb44568ade87271f2c13387a9010621fc0f8886310a60e4c3ef82cd10e62d6a43fc9cd125a275c4fe811522221434612881490a7218c42981f10d9e21a63ef903490c7256c58d8b33022a16bc698485383e21f7c5ad932d03c22ad23efc2e707ae174c40a879722061f7c72782f28beb111c61b85f51089099e133847d8d9e11f480b48458dea2c0a2fac6cf03e217d41eb909a84cf1f2c3d48083031a099c0d78e3f195a2f6c41bc6cf03e217d41eb903487270b9c4e3894f15da07c41eb8dc684cf020c13383928f9706144d9847d835e020a133c26720f61a54348847c8aeb300c6b482431a0905160a28baf089d07861aa839b03c10e4e91e892513a238bc1c980490ae91ea63d486cf202e020c28387ca8f531f2c041838506b604146fa854d0542379c0e185a688fb18e4475923d07262ebc3d4847c8f971f2c041418d8d6206323e5c6cf035e3cba331c0c114b111f623e83750f96125c43f45758a9a05cc2ba83ab08f9063636d86391b6d05e62b082670c7e30542d288eb0c96302a041c663031a020c42981790dea20dc40a87972416111241bc6f50d9e405c4298ca10ed718345d4466381064b14367912102f3061404192c5031a4bbc0bc44d195261bcc3068a9a82f305e442984d10cc632b434188150f2e482c8ca8ae68d0732843068b308cc713440bc88530cc631fc37a83d70bea4654581466389a205e442988370c9a20fc3b588150f2e0bac34186630da920de51183d70bea465450c44d182f2134458d895b112e149c6758b1e89a3214c26887df0f261edc3b5c5d30ed60f5c4eb47dfa4160bcc456894e8ed721741eb876b1c751346511893707ae04546e34179935629dc5068a6b07ae1bd442e8a8b10261f040bc8a7f19d60f4633183d709a2128a0c6c185031a1b3c46386c8831b061404192c5031a1b3c364861b14864b1454889f703d60f44299c3551cd50f4629980ac831b25fc5488b55112e33ac36140f78d6212f4366814d11761fc41e8840f0d55020e07b818d186e0614041818d225e1bd43678a8b159e405c9968f1717591d5e0f88a08831b03dc3ab818525de275c4cc89f7139a26f44d583d7031a10dc6b74757a5de231c07b8083030a14143ab876b07ae1834656476b8d9e183481a4757830a14143ab8b0b0ba620543cb860d0d9e1bcc79791bf15bd1d5e49b8a1314362834511811507ae34c434288368a0b1bcc3068bbc82d70f5c2e9408382d6020c0c280cd225e12a636786f5189e44845d4885311e5093649f809314d5092e75c93271cd505ae977808381ee020a046c2910951020e0418185011a020c56c818502d625e20c6c99913ee46fc4d5416b81061b3c37a8c4f2242211451d408d9cba44bc04689a118f2214c650408d98f22c2c6504083918e061404186f315be292454d89ff177a2f143b288f281070614046818d061a1bac577852301061b0c5168ae9033a07bc326876b0496161c24e84990cfa05ac218424b861a1bbc57781c10386218c1d9816b80ce0ab4126408395de15e42bd816b105617fc041801900520eb454c813507561414434416b95de15ec2bc830d0dde1bac33e83b3240e0aa41d3816b01061d5a0c6c08d030a06344da80ad061a1bac577854d15b21b54421876d0fbe248424e84990cfa10c415680670495248618686ef15de15342c381bd0382070c1d883b3055a2484431c9e310c524860338161049a32a449047df833a27da125cad90daa210c3b6824d1406092c5858bb48eaf334c3ef418d8a7a02341868aef0dd61bbc2bc857b031a17fc0b583b3243219f20c6c083003200a40408135195221a20b5caef0af6))) (q (ReplayFast.packedGroup 6 0x1bd45c69017213643c4581817b096642ec3f287e10f6e42d465085570c1a38321b3c3670b9202643e58205109e06721b3c8c70f950c1e45691c7060d0d4e0a6841b0fd6089c41243238c663842181c7b506cd09d6322827503390786040828282df003c96e409983c20d1404c814d0a7a05bc96282b5001e05c20b7c1e1013214f41c286cf0b920d141db8ab9058633ac4b386168133078436785c9068a026428388e1024b141c30b86cb020a0e8c2a6884f07120edc9c0811f025e04ac96082d50d660d4c2df85a90e6e10443708aef1a4a1274092800f0c0d02660f086cf0b920d141c283b705860ec430b83a30d96213c463854d033a3a6419787fd25de16a439b8d090dc21b9c04c8871024903de0a68539117603dc6f5841905be1aac40187cd02dd03de07b86e11a9d07864a98600837710b40b9414382860b6a0c5c1fb013a0b6c2e481fb028602720bcc4230c0d050e1c3812706b60c0c05b890115a90276729809c814744b41d8409d83f605e40518a4f014607ec43780a303f61ac40bc8567070e160404e80a302f207ec1c386010c7a0cac832806d02521f2405e8e0481a31454204409d814607ec64c81790ace0e1c09487c9016e06c443b809d0376050c518818b1bae03420ddc1fb070e05e42b380a3025206c405b81431462456c0c5839d1bae38220a1c1fb070e05e42b380a3025221dc36783a7195e249c2b3838702521f240d8846f24ae3812092c617082a10c208ec32f0fcd028e0fd817901461b3c191901705862182051c32303f6028c36886cf186e078489040f58d2e3dd2068c6611a3902de09291da81471b3c191901702f207ec0518637215223541c380b7073e0344061809d058a03d433b81611c0d03461cf88d50c6e1c241988990816f159c1c383370d2a02d41b982c50312187a051c1fb02f218dc85480a30bea02d46b588d519b617241028567070e0cdc34a861f037a06c4297811d080d028e0fd81790b920c8c1028567070e0cdc0518d85199633c405b85931afd028e05181fb02f218dc85488d519b603441d381bb070e159c06a89c106460cdc34690650b92304428d8b510cb9028e0bc81fb0c6e42a430480b51ad6028c46a8cdb0b9208142b38387066e1a5430f8143080f078c203465d840a33746828ddd1ba2164c05b461f8c6e42a446a83311322187a304c1fb02f218dc85488d519b6159c30480d1074e06ec981460982f207ec31b90650ace0e1c19b80b51ad61724102868d064607ec0bc8567070e065c70393030762058443d8c330a362d446828d2f19ba300c01e8de88beb070c1d382a91a390c8e46381fa82f305e436790170646148c55c81fa864705e43678323202d0cbe0198fda86471724106817906461bcc3d58fdf031a3902191cf3302f307ec2e481790d621594041820d1d320b0c61080b5246e0c8a0bcc32f0bea18240bc90f28c130cbc16181fb016a17241c38a6f0c12026c605864b112517d62e481fb070e0cbc53782c3010602d432f866d1816197438485f521e519b631f8bea8cbf3a6436d838714de0b0c2b08667185a1a445eb88ed0066113c302432f8b920836102808283f708340fd884f065e0d2c61b432f865e07ea265c37d10c50cd64279016841b07ec10686bb065f213c627420d83f60cbc322820d07061b3c40286f5202e313c4f88b8d0586302c323860d175216b427987dd2462206470a8335213619b458144a98b9e335c1944335981619741d483351d410cbe10685c9100a0cbc37a90f1189e28ec4f884c31b9e2e345818cb710150cbe40281fb0d9e1bd49189017189e183451d89f1175218dc0f785ad17f2085c197880b04921ebc15690fb0fb9083610684a909961bd4627932d13e1132e87984a983f6321c402820d0d9e132c84d8869095243c2265c80521e512a616586bb0b5e4b7c44b87930f1a1edc265870c849b1bcc4a2420d83f61b3c2548645049a158c32f8987041a456c6fe420d8d622c44847820d02f62e6232fc24d095207ec1c28e14849b12a442b824d240607ec2af8b5b130e430c44b424d906e07ec32f88690d9e1bd484d824d171a12cc30689f1120631e2434c94919c2225c55a485789522a5c79981fb0d9e448432fc3a9070a157c19b8c0b0d2a1a4432f8447182a37bc7e244a9895220de4028600895312a4402c84f03f512a630684a88fbf0e1432282c32525111e9488baf066b33fc38441fb8b920cd40fd8446866b0cd40fd8c370696313a19ac1fb0d9e405c0fd819d066a07943068ad9186e2be42d68ca1189e202c10b87af0bca191c6054335866a033419a819d164a43dc0fd930f1e8e1b3c87f8857213507ee0fd8837195907ee19a886903f60d2c4028bda83f707ec066833483f71bcc43486bb066a0e0c367819d03ca1f7c0fa81fb0a0e23844c490351c820d6c082854d1bea0f5c293870f0f46174c5c08b9b0062103c40984b30a321f0426a818f1c85215e049835b10ad1f7e3ef833490d320dc829486388ee0b5c7124837866a201628387df8986392a268c6f5164d0cd626883351959134619a883709a104fe09f8dc289a31f7c2688335033a079455682cb10e62cca3efc19d0fbe196c60582048fbf0cd441b84d1066a06740f28aad0596242459843359ca6067436784d1066a405c0f286f5189e0b2c2a0c9090ed50cd60ce8335040a) (q (ReplayFast.packedGroup 6 0x46c20a0c5d70dc2190c23d40b7816e175c6b940b782820e3432189010366040405b873f1e91050604281408da749943c690b510b113069208b628263159409884c08d970abc89181eb0fed1b1e2e887c11a911aee1a88c728cc33b3c449463b8c761982341c6bf15c10a9e2f982a71a8d19de88588c887a704541e9466d869a29421a4c347069629f2009c9df0692267a002c48f0bbe1dd44718013000a4d3c20246698cd24c2a32fcee50cbd19a632f8a0f1dca282a32fc9f5141e2902223c5b707f637e417284468cbb07f41b14379855e085c9009122835f18cc1bd82c3035e0de456e8e99065e014c0ee82e30c0a2ebc223844e8cb325744b143c788c21ca43bb87250f722f041dd83650cb20f7c2ed86710b92185a07fc0ff078e1f9a10fc21f11dd187e45f8ac48c3712c4646418387e2060a2ffc1ef1375179e0f98954878b1abc1e245aba39a4cbc155458d8b5a179a2a3c47f08b61fd228ac07d0b5513668b5914f09f212346cc92d881c700fc035934701c63de2245c48b210511d62588e1e883344f489844118a2a13921e2c64120b90e663c39326860f18d42fa42fb885e38aa122c4d9078a10c20b7c49d07310266982898a8033006416a83450b9e16342a6809902de0ad204cc58d013203240628c76824b23044854019824a184400c41258132049423a8bd5123d049680b86130033026400c889d10f20d3412288fa823f031441e4099823e02641a28352823f047c306811f0c1602641a2811f0c1e0064364860f070604942a3411f8132223c08f861101320914208841905f6047c1a28307202e151e08283b70742387220cd2c50131104604c834505aa30f2183c38903fa2a8208fc09900320d14193838300c60914066811f0832213c1db81050a9a0a842d4870707460e6c1b786eb136a2bbc06b864b092a367430b8507060e186c5dc8b91165e1b0c659430792fa2c145c78bb716b205ec79b42038bb2151c78c4099868a080c04c85ff0a9a169c24c8411070a0edc160884f118e21441d888ad071e31cc97784750c3e07945ea8f2f13162c5418390348823026423a8019082118b663990168c3f190c142409984060d146398c95013118264ab81688bff0e141d883b707461cda2ecc6430b7607dc2ec45478d4a251c28a409981320d146398202882317fc5df43eb9176103c3e643398d9a1042163c55d0a8e0ce428a83eb09c1080e2c6813f040616341a288c7109e06741028611118e213c16342038b1a231c304860b0c120d1430f86cd040633aa30fc6090c2216341a2861f058f153407b862d0cba0b1c1d089ed076119762a68c3e8c5b030470e93768c3f16344118608827f14f455c813e8c1316341028019068a11d45478a4113ea07ac463884f0a9a08844be80f7165a2c140498aef19b238e45c740f7944e03da2c6c58d0c2210622ffc9f7069a2a422fac5b70045080e4a68539040516fe5108a2b126a31a450b458d848a405a20cc24500321b221a7c671202d09064bf8a91022a2d5204cc01917461bdc5de401981320064120891e813302642e48419069e4b1418fc31f24a10d3e04c841904820b9c00c85c9068a0c141a787a1024a0e0c6fa81050542162470e86710df1155e33d86168a5f0f8c239441981320d141a984190c1a10641a28c730132223c00c8241258a17241938419068a0e0c0318dbb16d6081c0ee8d530292033408986b31402292c84d8e0b168a2e74297856916720cdc38992308a5f18f470892311b9e470440583d5216a3f842394353864e0d4c334446f880e0a0a04cc2410132006448f40f7a64e05ca04cc099118e090400c80f7127a02644d485c9068a22b44278a6108de4bbc6398aef103608145058cd91a122a040f7817b1e4911be12080f71e5d0f4e85e85d281ef0264456824100320d1407b838518e64bbc1d88b15140240d41c781f1060e231c4c54307822a1d143c691cf242605ec5ce40f78132090400c8345118e03dc09fd2ef19d503de07b88ad061a2bbc37586ef076e0ec443682bf0746192c06b84950c5a04fa07bcee5115a2c545008a4b13164bbc81a81150e8a1e4c3db885d109e0aea04cc2412242106412080190b920d1407b868b07a631cc45682c50bfe08141838ee5055a2ecc52585c9162a01749188633066218b424a844b1c26163404c430798e60c1a07bc419048200641a28c7301ee2eca1b9ca271ac503de77290ff01ee426408a88ad0c1a0dca07bcee50b92081407b85491c1615f404c8fba889b416c92b44198482405a122c5512191090636387a4847f10644ff4237846e1d5c4ca423783de07cc4d3421f846e08fc10f8df6846f090411b82451c01106637b89f0882b05ec5404373962a0dcc5e3441185c24982203c6ed076d04fe5258bcb13162a7409f8b1487a70e1c05843a78c6e386422683d2873b479426a413f83e604fa1b9c5ad0f0102de1c380b686cf2a247908a7485772ce41eb8b60830f158c23840998f3a3ee200cc5c90132061c00c802b040e4b143814187813217241a2836700c64b141c18327019a044c08f81e5164a0aec88981dd115a0ad40a48373020a0edc427854d07420ab42d48e1d0dd626d470b86d3030e0e745114187830e1f943db85d307ae1a0a1cecaed00ba2d6a1b9c367013217249629113056a018c06688ad111e1b4c0f281130d9e) (ReplayFast.packedGroup 6 0x108c7e740fd832e030a078c42902b23b847bb8fd302c6380c2fd84f91fae1204075853f00023f3401f93470776246438a87170e3e442c8b5877705f639cc0788f290346069410c916d081a12d2078c5fb09ea13ec075807b01fa48fc37f82d30b6620c45b2879b19560c52072c0eb0b26136489c40c38002116423084b51ce502fe2a48fd51fa602fc0618fcd01e23f3c218852b01c903c62138e03268e1c7c3bb80d90a8e3f44976851f0be211647ec84850fe903962a480c31f9a3f547e984c901e23f3c2138e03268e039438d40f181863f342a48fd51fa6132447280e50f85030e2a48fd51fa6132400083ed09b60f94216841f1c063f3c0618e73228212d2061c8c90e3e1ddc07884ed1fae3ddc4a0845d259e3f4205fc4bd2282152405f8fcf128613ac7ea8fd30992000425a8e7301863f342168e0301e305f4072c75f0a5a03662cc8f76818723940218461060502fe4a18fd309920004213841f1c063f34403803f268e147c25a87171fa2117c3a683bd07b902ee3fe811c809703845b680968007118432a4001832a39cc0778e0301e23f240008fd71eee3f4c06c8fbf0b26120c6d188f0800321b47e984eb00023f340258e03268e1c548a7916b11ca3f3c28085111faa000c770404b80023f3427580c31fa6036405f80f301de02ec7e48e731eee3f3c28085111faa3b842cc81b31d8e012c07287250e4e45f43d9875b256614b40e48f290992065c56d8f1e81cb3f4c56182651f7d02ee0008fcd01de39cc0218fd308c213ac47287bf0e4610fa000cfd300021204027c41f1f9d00067e980011faa10ac70180e51eed000600080ff0a46030c34e86a90176013c09e851d07820b9435590ec827b3ddc0778e73009e13ac0618fd301760cb42888fcf02aa3b1c0cf8041170e3f441e182e521d903fe2758fd31c063ddc07f8ee10a223f3c0be875b0b3203640e640ff9fa63ddc2cc80d9193a000e7bb84eb1fa6036409d800301c500067bb8fcb0002380c07983b4800300047398fd301b200e407280e31fa900067e980d901de03c47018fc91eee03947ea80e30002033a072c501057a3f3a071c5990fa1030e7e980d901ca3f5409e8e031eee16643e884e909d6038c7e68f77027a380c0618fd30176345c68c803b007a3b1c7cc82971f9e17ec77085130a1603fa067cd2d019d13a643680c2852f0a5c071c0e51faa04f47018f771fa61664071871b07f71d6c6c8424f88fe3f420cacf77027a380c01c80c31fa6233c38b8723032a3f3427483fa832b04f47018039119e1c5c3918fd3017e11844268de5049d04f605f80ef1ce63ddc0ca8197033e066c09e8ec6832b03bc7398fd3032a3f340728fd51eee2134393875b109106560ca84211f9d06560778e7301ca3f540618fd3032a3f342748fd309023ddc0778e7301ca3f544a087d90fae2f043918de51d8e10fc00384030a5713c40aa8ee0887f03bc73983fb1eed06567bb80ef1ce63f4c23089410fb22f043dc92b9256a3b840aa8ec681cb030c2118fcf01ca39cc21f85711f9a3f4c2308f7701e63f240ca8fd90a560c420cacfd3090211840ca8fcb01b23954436858909d6129483888e4832b3ddc0798fc900f234b439081948ae310ac21f452b8fae1c8c0ca443f8186108c7e780e51eee39cc7018fd30902036433b87d905f63f3421f84a509d3116422e8453a6023f4221fc59d1fa50fee06c80bf1bca093c04b42fb8902118455542bd89d6140c2fd8ee081cb108c07284291f9903960778e031f9e036401f806b22163f4c0788fc90902036415e40c39fa63f5c06185931eed030e7eb80e51ce63ddc03c8fd309060364061806523421f5433b84a51c061184142c42d1f99030e1fd8fd30906036406186770fb2129422c845d08c23f444668fcc81cb03947e78fd701e23f247e9848301b20a1488582bd943a3efa142c0f11f923f4c24180d9050a3efc50e82fb17820af217dcf7701de3b9c70142bd9fa603c47e48be31fb2120c06c84ab0ce21f4c2ed935c850b3ddc0778e031fa6036417d82bc81cb0a140728e7305f703c417d40e59fae0a1407283fb9c0603cc17dc3fb1f9103960728fd11fa6120c06c88c9137e1c7a072cfd309060bec3ec910b07f63f2407880f301ca39ca1fdc28b1f7d0bee7e980d9094a116c14bc41f1f990a167e98fd709060a1473980ef01e23f2414b8e031eee3f4c06c82bd8fb21f548858065000201aa14bcfd301b212ac5f186711fb217c49ae42859eee01e47e98fd7090601947e980d90e2a1f5425284611f9a108497a8e02849f050476341b3833e25b490f415d82ba3b820cacde502c63b1a0a0c197033604f627b8f2881cb232470140cf8eaa03940ca40bd8ae2482a04ec019013a1fb205bc06d09d243ac92480190e5d008634f83fb0dc61b6c05b864304c200841428cfd08a602f4216806d1b4e1cac3988719019e0e3c21f81d5057a366c30e82970e9d008637086430bae11ec04f80b70f460504371864307661b6c37085d708e242743d18ee322de04f41278701185200846af8d671992356c68a85df01d63072010c021049d04f636d82a918a9008636d86e10bae11c484e87a31dc645bc34f86970d421164323867d0c0e04f4010842f05f6184c4278e1b159219248d5852b1ba50086564802082831b8405b86e302821e8c1d981c30b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x1047eb80091e523f540038ec7000202a42338c171fa63f342c584cf018614b429884eb0d9e009405986588187001c76380fb0fde2894059883480cb046c7398011009201047eb8fd5000e3b1c0008fcf09da0194054845908ce3f4c7e688e50f6a4ad2032c0411fae3f547e78011000e3b1c0048f2901f6065c0718284802301047eb843300223f4a020c0c300ca046c73984671f9a3f4c22c8fd5000e3b1c2138fcf256a1ee43ec8040816706647bb4065892a019400f844e80cb01947e6811b1ce600040548097832e3ddc0038ec71faa002479480fb0aa63f4a032c11b1ce6000468b8d5108ca4bac5f7838d23b1002608d8e73010a001c00080091fae12540de80d700ca065c7789135005e006c018810d08ee02a40539081252211ac1bf864b05423ba456e40659fa63f5408d8e7300123f5c24a88d31f9a001c76384cf008a01947708f770b3213fa032c0091fae046c73992b72412046c73980091fae4adc7bb81a710f6041c24a88d31f9a00040428fd31faa0124032845908d6025c840873d0c96367204bc0071d8e133c02283b907920f747e780798f721f644a04065823639cc0248fd51fa600247eb8f770b32041c24a88d31f9a001c76384cf037a021492e92cf0a3e4a941dc8fcf094e02cc2758c6e80133f4c08d8e731faa10cc0038ec70b16004409d8f77023a03ac0e487590eba45f43bb92bd1dc206e408380091f9a119c3f98079010a000406b80e908a10026075858b03921d743bb87590e761d540428433000e3b1c00088350fe6002403c809700c904ee08d8e7308663f4c00880491faa162c2418085000e3b1c0008197162e11642338fcd008a133c09d84a50fb22f048be87b90f6622d495e83dd07c214c47e78ee1077207ec2498b0906d21aac19d413b9fa603ac7bb40119c06039c00840e98c320a24024925d006a09840e88bdf1f7e096c0d480e8823b163c0038ec707720f0c1e48fcd1f9e133c27680b28237001c76380031eed04660038ec70007067c00140e189320f2412e8619000e3b1c2c380d9037a070c3aa8f291eee3f2c0cc817f1f7d00467ea8fd1000e3b1c701803b1fa6162c241806b1b721c5438f914f0eee129422c807900223f3445a80cf8a3e3f3a03ccfd1092e19cc7ec40119faa3f4c2c58e030906001c763803b00d61c7c3bb84a508b22332001c011085a000a020c9411eed00467018f771fa6167406740039fa63f3442687250e76263470180071d8e010408e8fd500061334008811901e2213439287b917821c842308079077623941b283df0df61af40f482cf191900460038ec701f20572001c84d0e4a1cec07080410006004408d411d909a1c9439d80e1099e20d400880028097120402540f1884a3f3a025c461009503a61518fc901d2071a072c0f909f2372c96c40e3916a46b441a40dd89da13e40ae8fd481b3001c76381bd1eee3ca40cc81c8804b153401240cba68e4ab42a340c3800e05ca012c007084e05ca003c0dd1e523ddc0128fcd01b2032c003858900023f4c06180eb01c639cc021819b1149038e3c384b481bb037406c85a7000d037606581bd09ed009606c800701ca107c7e780251fa211942d3402581960004072846d1ce6001c06c8fd50b12121c1df80251c06055477084f11eee100c06e9148804b121c065800101ca11b473988c90e3e1ddc7e980070b12039c07180250949039606c85a9000d038e0658fd3000212d4003858901ce036a06cc54d000d032e0038589032e3ddc06c8fcd1fa603ac0e4875922164d1c0658e0281b3001c2b080d91c06058c2d440d981b239cc7bb80070b12065c7e980eb03921d6488581ab0002345c68c8ca51f32202488d40db88b2119c12784a481b3001c0cb85890196380c7bb80cf81b6232438d875b0391032e0038163157102fe4738366812f0a2406b40079fa603c47ea80d9000d009622e8e72800f032c7e680f11faa3f4c7bb80eb000e10840aa8fcf1dc213c42408025229e45ac20180110275001e7e98f7701c63f5c0658fcd01e23f5470180bf000e39cc04b817103820502003c0eb0002020425a845908ce3f4403f847f094a1f643eb910b248a233c65280071f32110c3d1888b1f92192c0678fca817f380c7e98f7701d6038c7eb80cb1f9a03c47ea8197012e39cc424875b0e3632947cc80bf02e1025e075803911921c5c39180971a52116422940bf832e380c0718fd701963f340788fd51fa602fc0008d171a3206ac40488490eba1d6c3bb908521263f3c0be89410bae13ac22c8af70916049c1398adc81c7032c7e680f11faa3f4c071819701ca3b840aa8e031eee0474276804e823b3c743ad817d009d03967e980f11faa032c7e680e5023a380a072c0e3032e3f4c0658fcd08423f3c0728f7681c7038c7bb411d809e039c84684d91ccd038e07880cb1f9a038c07fc42d02e1038e7e980eb090603c47ea858b01963f3400081551c0603f4252845917de39cc01c80e281fb0fec3ed40cb81e23f547e980ff1fae162c2418f7701963b840aa8e03268e15cc38f81970eee030c3fa40cb8906162c27780cb01d61d8c3c287db0eba129407e81c881ff3ddc1ea80f101fe3b840e081550862126484840ff81fe3f4c0788fd50b3203ac0e640ff9fa603fc70180f11faa1d645e092b9084e3f3a07fc13701e2019c0b840f181e2) (q (ReplayFast.packedGroup 6 0x2c5c40b8aae84ef185436c869d022630f48648a5d0d362b7c13b8949022a2ad42a28d8684ef044c0e5c3870db21a746c090c9215a0edc0b682a119c606fc49741c18c960eca094c12925de02a2094c1290d8602a40e581c10a4e148c0c58019115a2ae4714884f033a07946e188150f2e47820e5ce290152072c0c588ad0a462ae4427819d03ca091c15681c10a4e2bb4666805d058628b20e5c1290d85070609486c3015207044278523157206740f2818b00c6044c5be8b43163e0e742598b6883832df409486c30152148c0c58019115a2ae457a8ae9059a213c1444181848e04141508e1c8253184466640a996a204a40c58181225d005e2b18391002e0fdc320812d015106064b085290de618445d841298de61bd40c0852302522ec43cf86a107da0e442b18cc10c7a0cac711825d0c1a358c13b8f6c82531b3c91888ad0d9e1bd4139819f003206040898129033a079417987930f6e370c0e0878d239e1bcc5818ed1039618444b9808f1709072e4bb808f171107060e086111645060645685230396060437a8b03052e0af4139857703390af613986f5033e0b3437986cf16de25dc5d58b89146e270c2ad81c0852f1bd43798bb1052b0d5463942899a9606720c0c52303023062142c1eb145106062b28355070e0602139c0cd16a1099690a8b02846b18341b9406180c208d4121823d1d69097e10b820284af016c41c425583162b32127c5b7250617d49ae84c08447370c54b4131997e04c210cc0190cda2afa107c5ad08fa07c421c420396f200020f4c34706f107561f88202838f235419141c189a2264a0dac6b11b6d00261ad800881fb1adc07e41b386aa0b720d5c8651bb506a655e89c8834f006418b404b8c7a1122021c0430095068e5d38acc833f3f748798615151106663329006811f10ec0bd92150f261e343ca87bd216a473c3a890590ab2301c0d08685097212ec12a8257011e022c3108491227d065615781eb13e645da0c0c44d036105fe1a380011d36205c1da417d8b7e282a0b1c3b307620ab41a2824882bb0bcc3a280191551053e456818a828343ac13f413d8032394a09dc98512de10ec4ac411d82ce168a08dc54d19350466637867c821b1ae45b3410795fa2c3a07ec6bd170503ee0bd86d281e30e7c47c405180a2014c0a740e98d5e1d2a071cb3513ee290c0f58a9081c319a467840dd988e005468240db8dd20eca06cc01915c1033e00c83450e863aac1d740cb8ff62162059cad7030902a623d80a71546061a04bc4b3036901fe9c2816c80f3426c30a901880cb267c0f78a0480ab157c2b0819c809f265c4fd89c50cd248a44d44045951227bc1a38acc805316a480b40118d6e1a0a004c031005200bc36b8b011879001e1c2820e800300047bb4003893a481a000c0091fa6164c07580031fa212240038ec700023f3c0088fcd008a0ef422d80cb094a380c3ec84250f724ac47ea4011809e000608c8e7300123f4c2c980eb00063f4400083bf00223f342148fd509da097c3e18bc10eb61f6403288488023000c7e883bf00123f4c2c980eb0912116c06584a51c061f640088bc104bd004606e800980063f44004847f1fa500260088fcb00aa0a540048fd500063f4403f919b0eaa07342cc8fd280cb065c06d8bee80ab03ac7e9401180123f547eb80031fa2001c76380011fa6046407585991ce602043258fd90022380c01d80cb119e36e47e687150e3e19d402a87710eee3f2406d80ab04e609847df8f99004b07541114011823239cc0048fd51fa603ac7eb80031fa2001c76380111f9e10b47e6845b00f2116c95a4011800202043258fd90386000c7e8849901ae0a847df8fc90cea0e4c01240099fae108c7e780031fa2001c763854d0afa13ac28192a1019e3b82001c0071d8e3ddc00480031ce500260548fd31eee01947eb8593090600447e780eb08b20024252842501fa380a032c0111f9e3ddc7e980eb0012140491080e08023001c7638f7700ca3ca40cc807b0022025c0548fd308b2021400080b30512035c0e182951f9502ce24080eb229a1bdc9164065815211ac2348d171a3247e404b8001010a00440de80d705123f4c2408f7701d64adc77088d9001900460548fd300223f342408f7701d611647eb8593094a1f6407e8bc100ca380a04bc0a91fa612047bb80eb08b2001c76384951fae025c2c981c9094a065c0cc87d51e5213647d58ee081533ddc0038ec700023f4c07580b301a612547eb80970b2607240cb819901523ca4061c01b031d02ce7e980111f9a00240038ec70166030c27585010a063f3c77084811262033e845921e8187033c05980091a2e030c7018b1724ba0e3406c859f23b23b3a06cc0c31c062c5c0cb8fd3090202cc7bb80eb000e3b1c10c8f2901f615fc0e18fcb156e3efa061cfd3090200447e683bb016615ac7bb80eb000e3b1c0228433268e246438a914f087a239435e80c30b120864794807b01f6066439c81810d1e1bec82884b7059a16cc85840c39fa600447e693470e361d6c0598f7701d603642c340b39eee3f4c0758fd70b26073404bc0111f9a00243ac910b268e380c07880111f9a1d6488593471c062f047eb806581ba2392024cb170cce4972020c48125b213e43a387c712610046214800980220194004802588423f32004c09700ca046c73980110092) (ReplayFast.packedGroup 6 0x44408dcc15202d03a60b983b0806b430429a89430176107c28c803504fa14d420f803501d204bc8608943033a0fc405d838509d6047c01580c7019229bc8c5866b0d4e0444755888120ae2f1c45988fb113e244c1a3811a823f048426f853507ca0fc425e87f12182047c4a180bb070a1f3417284e71096051c62287410aae101a0a3cd95102e078a074c4bd0fe243044a1838501d2467a01ac535083e14641f283f1097a1fc4860894301760e142168147037607b48cf8583050a032406a8a85006906ee0a38535083e14641f884bd0fe2430405d81bb01aa4bbc2c141bb825e355c10441478a6a107c28c83e52182250c05d8385097a3a8c28b869d028e055c1fa90ed195e2fbc2374147828e0f941f884bd0fe243044a180bb070a467c0dd90ed195e2fbc066882c8377462c01ac1bb00690a1684a8bef019a0eac416427da1da32bc5f7827c823f14d44a180bb070a12f436f86e11b7e3a9454f83e52182325c42586db22e201b436e8de303b232bc6d384210a3102ee61588bb093214e40a68285018a02ec0a886cd097a1ac420d840f0b8e1b8408f870a850b22ec20f8277928614e48608385097a3134270812d01d31bac42540c581d202ec13b889b0b7612f4366888907e214d478c8157236603141f540e9817609dc44d85bb097a03a213bc6e11875047e2d48e4c817702ec13b893305be222408f83ea8177430413b82e105aa1a8c3668385097a1ac429c876119ee138405d86eb0f5109de16a813f07e60b7c170811f0f4e00d2124c6eb041229e20a8c15105be0b841248277010a00d41e488ba84ef054431c86a70c5d092609688bb083e22ec2118c4c847f18ac4f2862e845b0bac0cf4151845a1b6c44d85b70b8a18e43668385097a1ac467b815107e649ec53c8408845b1b3411686db113604842e185b70b8a18e436d8385097a1ac405d8a790f9908b61c28bfc82a314fc0a842118c7a405a0a8c4c502a2084411f83a1005e08b41aa8338847f0b848d140e981d2314a077c5b9230d026e04d80ef0ad214d4218421b80b60134218421592962e0a0f4c3c71585072e0ec89148377076c57590a0834b3a6c13f411186c204420bfc1f107ae0bbc3c987950f6e1b1a078cbcf01e101960bf806514f505fe0f8828482e7462403b411b842e0b2c35f85ad03e23ab440588150f321ebc3b78315063217942c68249053a193c158800c8223185408d817f02361bf40f28613037605cc6c0811113ee328440987c1019a086a088c11102361bf40f2861307061b6434e82ff042a432427e81a5037605cc34c869b1b0207a45d18b73159e16b4650880b0f5e03342f68079239a12c45d68e1f03962caa0f4c6f7034904460d290c903d2361c08d811106b9086e4f089f1193e275a088d0c902361bf41c186d90d3a0bfc11f81e9043608546c08613164a46040c8906b179e161445b82ad03ca2de40d281bb0d32348459d87ff086238c468e925f23d21bdc0888b02847f46041c180750e2215ba10dc0cd023507a60bf811a83970f8c1d3411b82363f740dd811b0c262a442d68d8114fe05cc977884f14ee11d453541a5823607a40e586d90d3a06941af84ca834b069408d8fdc834b06ec2d681a5023605cc97782d314e611d453341cb823643240e586fd1fba169c85b821b198a35ea0e5c11b039607a60f4823f0c262a3211fc17f0c262e7a0f4c6131dbd072e08d81cb019a2a6a0e5c1bb0b5a1b640d281730d6a43240e581bb0b5a069408d817303d229cc0cf84b105a6387c53341e98376079436c81a50d6a43240bf8acb20322c0c25882d11919072e56f8b1316be0b4439941a59b022e020bfc3830db21a7417f90c90b4e0ec41db90b7038632bc0d29096823706ec10a90c9023618540bf811b039505fe0bf89fe8397432430a8ade8237072c08d867103760a2411f41cb8396360486485a7085a326a08dc1cb1b02432421686f7159e046c2d341cb8db21a6c86481cb0c262b4c4de81f11b0e2ae463e8949156a0f4c1eb884f1559072e37b8671037605cc36c8699042a36048648613039607a411f869b18fa0a5a0f4c2cb042e07a400085ef04ee1bb41c285ab254e18ac51e4297859627844eb89f7096216b470f8441139a0f2c4cc41cb8c2619c417386d90d321a7434d82151b0243241a3829718fa213c2d3856b216e1bbc6bd821b0542331470e918b039627f415e89cd13ee1c4c4f44297868e27c20ddc1bb042a2ea437b86151789072e0d78baf250620bc94841bba5de184c0dd8173042a36045bd8b57176a12c41698b31059e07c44fc41bb842a072c5ab80cd0375017e157805e839708546c08b7b037608540b986150c261bf40f2829703950b3e1eb91b909a9072e2588bb51752072c40987c109aa213c59841cb8ba6370c1eb8bc306822cc20ddc215152505ce0b986d90d3a044c61e8215152606ec0b98113042a072c16742d38abe42da167c983022a2d5a14bc6f7178905ce0b986d90d3a044c6c090c9037601e40b690b719c61bbc10d9097052d0af64eb834714ed06ee36c869b022606ec2724297a19232e40b64277902e3a6c1d7417382e6045413b81130512072c4964289842a43240bf41738c2a1b6434e8113187a3f7436c869d022630f46c08277042a432455c893f02e605b46718289135505fe10b817e8513085c85b855f0436))) (q (ReplayFast.packedGroup 6 0x645818b13011e298c0a386d50d6e1834586414786a223141a981de811f1bd458186f316261844583808f028e077e57a852725de2bb20a3c2e70dea04fc581408f828e07c44e3407b80f6023a046c07b0119069603d8c1c82ff01ec578409180f602420b4c07b2439054e03d8ac8827701ec8a6412780f64672083c49d02a503fe1d083b481eb4b2418040cf847616d410340b987ae07c400f817f0d0e1a242e88fc109a9029e73881a4803f049c12c801f0696092454e40438492185a00fc043014e007c1a282490c2e0bf4056c181202d010e1c1800900860b5c8da841880870d1402180ad003232bc12340ad8a7e06fc28c842702e1029e05680430032029c7238246814f183c05340ad8c1e0b5c021839f0012007c05680a7226616a2056c54d202d029e00f901680870414124804280e714fc39b816f21f9010e00f82591e5d007e30a81fb070600641a2801f16f2033c11281de803f07ec00f83451ae9007e05686eb049a006444a80d521da007c0df89c1195e41b200fc01f017219e412681fb003243b41a286110286225406a8c73015a010c03980a70dd62ca407f85e901e903fe1a2842901fd03d60fd80ad0c22050c11480cd0ad102e61a28d7b015901ce095807302d1010e1c183290256316a00fc34503f618440a18019049a43b463980ad0452033400f8043014e14bc2b44043849a07ec1c183450c22049c1a5814306de006406a80ad0452033433883c90786012c72685691d4611a4705885b008618345e34043842e3f947f18f2d1fd62c540bd8042815b006412688950c2207ec093834b04520e0c3598345066e09dc16182bf058a077c1d88cc501aa270405c863d254a07ec30881270696050c13b82c505860d1411483830d660cdc00c82bf03be09341d88cc501aa22544e080b90c7a02b41c780a3019a2efc07a8e0b0a7e14643068401178e170452540f58096049c1a5834510b62c6407a810706d604ea07acf0306163f9a05cc3830d661bc407a86a10d4602e43e7885f1c162c9412e8dcc83bf3abc11581df0b9d09de6cb81fa849b07ec308859105ae050c1c18e248453050c1c180190a0e2bbc12381050386234466241fb824e09641a58615153906e69779120824f049c3088019049203640d5c18b15a506260c589b2824f049c13b82db031200644a441278492036413b8019031209341c18345024e322411485670c1206c40dc8d0c8313092480b82770706006412480d9032e07ec1a2884f07620edc0ce82a115a6153400481ab0cba17ac0c09181179e103c3058b4f031109de12c801904ee092452d427784b23ccc308809c84b30d34124834701b1017e0f5805e8037152c08840098036002210cc6a90d3a14740a580a282c70e3c0b1404b809609245ce404b84b22a0c37986f504322e6c5c68b91031600641a892c500c60c9c0f288ad15fe09f43db88430572148c02585071465012e55c897104c22c9410381dd04ca0e6402542658c660d0411f404b9732012c12988db1641096614d8265146609644b882191722078c0f986f3173609dc17987930f6e09f6650860d172909de08a92ef168d096612c82651466231c0f1426584b21bcc5cd8295031509665c882198c2209620ebc09d1375062630b85d70861060e00c8aa914c20d1c4e2401383060d240094183803208644d84125873e06241ba41238246060c0eb8a8718ce224443389af11d2232c09288bc83af04bc1f881d703f208042a4841083af0ff40eb425197f23c5c5e3405180a202ba03eca69127a024c505407b853a23f403d827d04ca243a03dc27d0512094403d807d0db618cc14b818b029e00644618f4d11420d440318c4104ee0a1213ec29d04a209f40f292c5052e22840f88882853b18441444285850a094214bc2890c2223f2144c2510de6245a142c6f511e909f60c588fc84ef01ec03e856114be3cc2139c447049d09966e188210c4909562a7811084a32474124c55102210826259839c83c704340ddc01903150436086818b0412294c36781e303764482104c17321e1078e36786f50ed6405a0ddc6cf03e6242437a82cb059a111412a410d831622b40dd8b5103c6062c00c86cf0dea44845818b7303e604320f1c18b02e6223c87841bb84c217240c581bb03c34b1419382508377062c45680190d9e43cc0f986f5202e2c0c166854082e71bd44f881ef11ee065c0fd8019029e2c0c0b98ba90d6e2fe440a87b70f2e210c90586d5033e0d441a9827282e71b3c087414780321b546a0867f0871047e0c5912e82370e844d240ef84ca067a063c085018e03244a8409b882a298201ac535128602ec1c284bd218200d44998ea519ee4b44375811b023e051c0f0809b100617646ab86eb070a03bc416866321a903be1c282870cc612d204dc6eb070a103c077832f050e026c42841478a6a00d449981110586405a08fc51f1d9e10c40aa8ea2823700d44a1811b023e184425e92d1070a3a9437582c315b9046e019811a823f00d41c284bd0fe23a9496881470dd643044a18803023e182c127411f806a12f4968832f023d051e01589af0491047e01a8276823718e42e2823e806b033401a83e507e212f43f890c1128618e41c2884b01d318e410481dd047d00d629a8035022203a42ae811a81d30e1405d803501d2047c457857b0af228ba08fc0350a6a) (q (ReplayFast.packedGroup 6 0x1abc35985f9005608140148bff17ba17cc6048675153627fc11b81eb147d00a62fc802b004a00a42f986ad0d5e1acc10285db085200dc02b86751a163784121803d0cd2016c6e085270635016e35886b3131e267202bc9ff003e090c6828073008f1b9c35686b1061a2cfa01bcdd91b6a34041488243007a015c38a871d229e1e2497b80df1b8a3a7461840298d5e1acc2fc802b040a00942ed85f30052016c6da40298052176c01b8dc11b5e342c1b28afb00ad00de33a89ff048633ec67c83650f8a1d9c32b402b84c200942ed80050dd21b9401585f3181200dc5ff867505222fdc0768bf506ca0adc3e2402b804a011c6da85f31b8219d44ff8243005633ea023c5f304c200942ed86af0d66011c02d80671b5e00fc1b287bf0f8e1c8c38f8ac300ae30e40e58d0a80cf12040028117004a176c33a89ff003e019c48c8d7680cf001437486e500ce05041d9406786421204087867505221204048816902a605fc0d283971b561d9c22c83b91b4212549a1865280b7001408b8dd9158e3692023c0050dd21b9401bc05b04fd009600286e90dca35945f485f901ce357401b827f000a176c5f485f91aba17cc6b88d6500ce308c073803719da4c7c35786ad0d6619a404e808308b2011c2508d591d3a358494787bf1a7646dc0124047800a2fa401e8d651aba039c2ed8047085235641dd83650f7e1f1c3a6871f07be07bc0344047800a2fa46ae86b30d5e10c474e8d61077e011c379876480cf00146b280e7006e33b435786e90dca1acc043828701c500de00286af0d5a1acc02d927d039608146ac8037184609840f4405b80b649f202bc243255d011e01e85db000a01bc38a914f22c21014023848f1a2617cc6b8404783a6237a014c02917ea011c5ee402b800a1abc37486e50d66076456e8204805300fc01e8cf8800b00ac35786e90d5a0014014801906aa22b41d88ccb11ae182402b80670142020c5df40a186aa006422c884f02f235fc211842f085203ac6bc8bed197a35da033c02900320d5400286e9076222b446b860900ae33c408983a3199600ac37386e50d66019c0268083107e213c8668179012a04346bf80ef085e10a42c980a108e2361424a88dc80cf00a400c8355000a1ba41d888ad11ae31ec182802b0d5e037416180430bb617cc2fc8d891af231d408484f91b0636142a6857c80af015c93e4029800a00a435682310c1a22e480b40058312038437386af0d66010c1618679061a08140ca842300ce00641aa800480cf1abc35980e100860b0c01586ad0352019c00f801303ae02740d389a913ea12c45e3866905963232033c0e103121b9c3578043061a065421186b30586081433c8067000b2fb40008d791b1233c411c800480cf03840c486e70d5e010c186819505860eac0af811f0d5e1acc10286ad0cd2019c6728cf5061e31c20cac6af0d66010c161820500561ab43588179039e02540798d0119ca32ec0c5859903450626070802b0dce1abc35686b10d6610bc1868043058608140bc81950312007c04e83a50cd234120cac6af0d66038402182c3040a10bc213815b02c2038c7d341898d5e1ac406e8d830316138a0bcc01906aa360c04a8cf0808b1abc35686b10d66007c04e8045074a3c9a070c6e7061a0382087cbf112323632079c4e316a50386356810e80531b9c35786910d1a1ab415f829f0546010c0bc802881431b9c372845908f610a461a83d91805025635786ad0d621acc05f83a5014207c42718b7480cf1abc35686b3040a19a406e8bdd197605940af8094805700ac35786ad003e1acc04e8a008057019c0a680e100ce00ac3468695067e0eac1a140e180ce00ac2fc8693018d037635786ad0d660814070407381ba33c2033c0f30d5e062403383130d5e1ab43598a9d14022efc0f8819519e248ac01586910d1a1a4c6738072832b1ab43578bbf0d662a7450081f100ce0b0401586910d2a1b9434983ab01ba48ac59d9331162a0a4c5e58ce70c7503762758693083614fc0ab80dc80cf03cc01586ad0d6608341128a9d179a28045708a4b059646fc0ca879300ce1edc20b853f25022172112c6af0d5a2efa106c6af031103ce306802a818f14fc98a402b8d5a1abc30b86af0d660b0c10280c700561b9c356853f061a03cc3348ce51a0234144e981a281e71b9c186818b01e5073e35786b3040a038c68240f38d5e1ab436440c78bfa00ae015853f018d00ae14f868d0d2638b4079802b0462053486b81cf0235031e14f840b046102566388095188d009e063837f004e09ca105c0c706fe09ca0fdc0930d95037e06f826905650216042898083bf43340edc6f5045905ce0cf920b1605051e59e87fd04ea29e2054ca5b042e26a2010c01f1065001e2af8021000d023e3088f32809b1b3c0269017009a0d5447086f300324bbc0478ff7199a1b52047c353027d013614a80a9011e14f404780a90c220d543c392dd15720674007804d056a43440ed820a81531bd436780a91476078c081c6110d9102a604786f501760b0c47b835506a61a2c081408f915a023c37a8019028e2dcc35c86d501522d4436d8633019a203c308819f21e22e8c166817314760e1465a860d171a06745d484b703ca32320a3c2950032051c36a860d110d051e09486330a46184400c8787041a020c19382470cf22ca2047c6f50de6) (ReplayFast.packedGroup 6 0xe00681bd004a1a4430686e50c5e00cc001802b007e001437486e517ba09fc01b402b8dd20094348860d001a1b943178033000606f4002803f04fe00ac01b8cec805700340de86e90d2a0dc401c802b008900e601d8039007a306c4588c4680570a34002802b00ae009408b867122c901160158057004a19c468d8d0f051e339401e8263120d00fe34a86af0d663a641194033804a0014372867c805700540128671000a1abc37486b10dca19f430682a723da09fc00e8033006e2f746808ced19f634f467484810516287409d910b08b20ffc6e44015800a1ba41d984230dce16a400280250dca19f472a800c802722e4083400d801a004c00a84eb00562f4c601803f17da0ba40ac8bd0807f00ac0098bd3001a057c601402b802a0034015853f1ba100ae0028025002a00ac08b800d0ce214fc01f8a5680571a3434987ce802b004c00680250ce200ac00a8c8b1926323c2148c81268e1c7c3bb87f318d900560028015000a00ac08b8025001a19c437385a11ba200fc6c18019008900fe6ee848302ae337c63184ab255a37ea015c013001a2f4c6018005002b057c52b4013826e1a3434987cf001a009400286e50cfa1abc35686b3002a081474c832f054e0984023802b0026016c01f89e100ca019c35686af16ea1acc53e86b1168207940128671000a39144b4811509ae2f446288c4b07b60712033c6ad1126382a032c6ad0d66004c3578b7700ca1ac424686b3168629fc37a80e50171019635886b314fe2c7c0c5804d1686225c4b5883f0fc61fe404b804a80b71ab43598013001a001401286710d5e1ac46ea8c051ada36f4699828d090208f4133878b13ba277c4e785e1094500ae00280250dca19f435986af002a0cbc023820504c20a9c00686710d5a1ac402d8dd5180a35b46de8d33051a120411e82670f1601942ee802b0f5a2752032c6af0d621acc04e86b90daa20fc40689d70cde27da02dc4f9007d011e24d8846807f009433880051b6a35745fb8d23007e120c146823d024d005601280050dca19f435786e90d660054023805724b209fc0718d0709f233ea023c0470d5a2802023c02b15de001437286e903c609fc4cc402b8d5e27da00ac9e1000a009400686e50cfa1ba402b925904fe0054214802b17ba34046838ced19d233ec67c8117090628745e088e480571abc3598064802b00142ba400d804a0014372867d0dce1a3435686b10d26148c2d0802b026e146c30683a5012a007c00a8cf11a0e33b402b84ef172e0c8492c8f9f1a02120c076800d19f50056291868d0d2600ac09b851b0d621b9c2d086ad004a00141d2801f0c1a1acc05f86af01e61b9433e832f271210c499a83d516f600542d68324807f0014023402b800a00fc0158047822e03b45f4403f8dce148c2d08025000a1b9433e86af0d66322c6ea804718be005427584ed1b6a183424d819117420cbc680402b8a4600fc602802b17a6016c0238bd080b7005426784ed17ea107c5fb4047800a055c52b403f804a011c2c5803f0fb21f6c885875b268e01c465288c91bf6007c02d8d911886055c636405b8d5e1ac43598d7719e2309c6848205065e02947a34047992600143068a57000a35b433886e502ae0d546328b9700763534699403f8b16120c0128671095500ae358808900f100a62938014804b009400280290bb600fc0158be91a76344c08b93671b6100ae01f80290bb6009400286af0dd21b94359802b040a2b740e88047022e016c69593670439016e00281170d661b9400286e90d5e081456e81d1003a0a0c1978e990bb601c438a9161043a016a023c6b30dca001437486af0056081456e81d1050600fc4ff80290bb600945ff8be10cea087460487690be21f1c034403f8052176c01280050d5e1ba437286b300ae0814141803f00ce2ffc5f2806b00de2fdc2f88417084630246018675008d01be5ff80ed09020d945e08a1c80d71acc357832f0d622fd49a484291d3a3d1c5fb8c0317f6116497b8bc10fb225045ec40678d661b9400286e90d5e081456e81d1003a0a0c1978e99022e08f4695805b9a1e0a2c13085db0d5e1ab4358805b1a3e4d1c38a871f0ee2453c3bb825b06ca186469185f1082e108c69b8d2f0cea0c445f1812916ba2eec42a8b7e80b71abc35886b3083e3a747a38d231a4e029494781350f8e016c625403f8d661b9400286e90d5e009402b820515ba0074141832f1d3200a42ed86b11aca2fa469d8d13022e00fc6ac8a071d3a3d1c6b080a5251e04d43e38c5100b71c7c6fd403f8bb6001401f805b05b2357202dc0050be235c4242806b0a2a1c52015c02500ae27fc01485db000a1ba4372805b00ce2ffc5f0867526a230243b4802b0be21f1c143806997ee4bdc1b2928c80cf00a4012805713fe016c2ed80050dd21b9408b80671a5619d469b802b0be20a1c6918c1f0e2a453c94783651a4e3a7468f40678052009402b89ff00b600f42ed935122c21c54494405b8bb600945ee8ce51a02099c33a8cfb0be2342a02bc05700b62f7411e8ce480b7090c1384057800a2fa467682391a2500ae01485db0d5e1ab40158025000a1acc4ff805719da1bcc33440578bb619d401b8bdd19ca342c13385f119f500de35786b301c500ae012800517fe34ac6b28d01022e08f420e935080531abc3568616804b1abc3568617004a)))) (q (q (ReplayFast.packedGroup 6 0x2cbc21d80a51522141c4d940a5896600944bf808125be214c40e40a1a5de024204ec31f2581026e46380918d9e00943644089804a02244fb40878c220e0c1ad8181010e15ba041c20106c5020609e801f01221bd40418081030227c2048c6f5027a007c0128611045227aa041c6f50106007c044c61117b5021e16b8611070600243878105048e19442078cef054246045a780868107020409e83830032007c1a2802513d614fc55c8229098615ba040c13d0cba007c4fb802583760094066818b009a20fc4068081010606740f285cd0d0e43340128091011206340ed40898316013441f880d0102020c0ce81e50111020e0c5804d107e2034012809b010202441c68565013a028405285d307aa04c41118d8f0226020c13d81b6814b079404140a18122026c35083cd0049020e0408082813b12fc35281448137062c01280cd01020094041804d107e20340f285d307aa3c642e6868703bd02268668088804b062c04d8025009a20fc40680810d9e02740b581e5033a027e4639016813b00940408cac8137303c012c0810106013441f90cd03ca009404d814f23c1026e04882c3005900960f28091070a013441f87e3101a026c031860d022632c40128ca116f5026e040804d107e499c1eb90cd101a053c3068ca115c6482c5324081813a0284048809b013e02040c58645058619f44558330814302740c5804d10860244367884f0fbe48c204dc09b013b1b3c19a409b812219141c288a8812f257c0a687ea8123062c026883f219a00642e4809b029e286404880e324162832048c091012e026c52386330316013441f880d0b924b1419381e51652196c6508a448137025c048818b009a20fc40685c903c6026c962832703ca2c941038ca103ba09943068bc28137062c04b8019009a20fc3268091101a17240718a9719423c5c54940978316013441f880d0b92370c04ac1e5258a038a048d0d903160064026883f0c9a078c3f1880d0de62a6c962806313fe07940898dcf17920d0459b80cd001e2d7a044c6270445021e29d8430810b31843614041810a007c0208db2810b0d1400c891a80eb105c29f835b0706041428c80a280e70c1400f825f178d01c631e801a80df0e1c01e406b8dba00ac03540178dba00ac03786dd00562ecc5b08071177e005c2928b8303662b849968a0080e31b7401591a6802f1b74015801700df2a74035c35b0c59005e5b0801702260454480898a802f2d8400b88130f8242ec0254017a17e186400b402b8c8a157c01540698272373a033c1f305e5000e001825680cb000c06740498006012202dc0030b01015e00182a4808f000c3c1404580063032021c0031071010600184c6807f000c1ab403d80060cda01dc003264900e60018870806f000c926402b8006423a014c003114d006e00186f0801b006c977821125de00340148df303161b22014c029138604bc8e3811325de012c4a1802b033e24f45308a7d013648cc40087530342021c7119016805700dc1f689c30056061c2198029025e158c2a484e1095e044c025865f007215543fd879105e61d140c14039a5de250c7054037a5de469a019ca9d059a2c52015c3ed0ac6152427086a1070a20a2014cc870422000c8ab40179b862f2a006c00d0c6e38844e1812d0a920e442b183ed09c204848bd89431b3a005c51380470489005e001800d0c6e270c090812d07da158c238844b1c42152427086a5010a1a6c35480d11286027c00b8d6302c2055408d833c802f000c350827907a100362a483ed22f6005c0068029040a270c01583d1072204843e683cf0c5100ae014802b0a920fb48bd801706b2185a015c3ed22f615242b189431c4618f411a40298a920fb48bd80170ac6270c4a186450052358c0b08c73008500a600183ed0a92158c322847907d2138435486a50d421a6c113861f08e1005e1fc8016804b0d441618c1306a5005619780e8802707fc0fb8643036a36fc163400f87ae335426a400d825e270a002c6dd0c2204cc2614003804a005429180130006001437386af0d221a3435686e50d2600340b0867d0b52109c30b851d0c0e02540078fa6804b0014001815b14ad005600980050dca19f400980151bc200146b480030d5e1a4434686e90d5a1b9435984271ba219d454d861713fe181c0078d0503d607c413f8a3e8027000c006815b02ce05840128427085a31640098029191e37446d48ddd01f20102009c00d0006059c0b0815b004a109c62c86930d1a1f3c37385a300261ab49a68c8516e100a600181670055004e0098025804a0d540064025800601d400286e91272070200ac0150019004e0068003002600940b38028805705846314025801a000c0b380330226065c00986b1000a1abc012802b1ad233746ee8dd101da120c66f807903921d743bb84a507ae2e8a019c00d0006059c006803300261ac43598025005200ac6e88cdf00f2067c08a897a80571ac42678078805300cc35880030d1a1a4c631815b0f9e2d42012c6b1004a01e4015802918ad00ce0b08002805710b40014025800610b46d4401582ce000a009c00d00061b9c08e400d800a295a001c025000a1b9433e800d0056070c0018695055224bc3498013002a031a009c025000a1b9433e800d002600ae00280da8007000c00681bd004a00143728118800700340018a351245) (q (ReplayFast.packedGroup 6 0x9408d89aa81db00640b940278c6a009a074c01903ad0236076808c81cf007c22b40d5803e084a05bc01f22ed0236242808c80d71dcc9604035801a3cba019cd510359005e85e925b0ba21fa434390e8802b0294048806d0172020a006c00d00360e1401e83a905861844408828100a6141c00a805308d23a64302400d858600d431f867d024e127460a8be71f8a00341a8806b01a9003601a8127058618fc33e849b093a184409087df0c8e0034306810d0b5e0e1402580171f8e37c407384f3016d005e07e80e90e92005c01941278c1a0b0c31f867d0c32481c60a4035981618341618be706aa0d6c30881210c8e0e1431f810d252e20640088e27015200d4025849f0121039e01a84b30c220484306810d1206021201ac12d006a4bbc0258611024216bc07380ab16e62b3c25b86c10596209c23e40e7825a00d4093845901cd04b614a80b30c220484010820f025318340864127824e00349778e0e824f2c6c427807881cf16247078611024216bc09380190b121864161863f00964814073857d08760d5481041278096162407381270876383a093c1190112021425b82cb154d048e0708198800300049a04073800201ca090c001177d005e000801680670004019411f8002048a054c001015104760008a3880fb000403e411b8002094208cc0010429045e000815c821f00040be40d980020362027c001009d04360008bc6821300046a1410780022a52081c0010bfd03e600082ba81e7000440d40ef80020e2a074c0011689039e0008e0a81cb00044ed40e18002192206fc00123f50376000877e81b7000483a40d18002227a067c001123d032e0008abe818f000457940c580022c7205fc001125502de0008a5a8167000455940ab800227ba052c001140102860008a20813b0004525409b80022f32048c0011671023e0008b14811300045c1408780022eca042c00115c1020e0008b6081030004572407f8002285a036c0011539016e0008a1080ab00044e2404d8002262a021c001139500b60008a2a804b000450540218002275200dc001179500162af805a80031bcc00d800500021b6c0128bbd0c660114897401b974a0012009c22f102e4c6a002c0050c22000400289af008600b431c801301021b3c30081d504161bcc81a8b13131203ec0254005800a010c000802d0c721b6c0408025225e25fc0da8b550d86225a002c04d005a00940408055008600140008385028e006c0d782ed03561e343cc801315a202245da9061004101560128005005a00d4120404d800200b40a8800519d5010e002802515220014047402d804a0014021802d1521010e00286f3005a184454d402d800a00b4102819d109e0244016c005000218d42db80b321ca00b4006823e805b1844016808921b607ac37980050102010c3c880010de61b3c02590350ef2032a021d20b05320bca016c611002622b41bd808921b607ac379808115be2f1487a82cb042e1e4c3c788410eda058a002c0010086004c002802d0c6a16dc1c1835100460e841d84043803600b600286bb005900c63088b24805b0004319802d033a001436d8611164a08fc3528699064e010a016c0010db618dc199802d004a1b3c081402d800218dc36d83330c010016002836303f2020c32e8001135e021c6f98005802602240408025000a0e245698bb5042e0d6c1014005804a44bc01280011c9626cc31980048053157c014401b804a26ca009c0250c161412000c0010d9e405c30880548003213c02a818503ca184402580010cba006c0098f3300aa184436786f31bfa40d456f84b31222182c2d88d3480370154000865d009606140f28611009a20fc40f801b0c1632b40168a9b152e21d4549402d8096013441f87f9219a020490586f31792344458990e320b1006e02a81850002079402a80c5009a20fc866865d0c22020436788c70de63cbc81a8d7d1311000602a86110d9e00040168dec800300042b08055030a0e1c616866100621754014801b00da02dc87680aa80630e1c2b0872d157100b604480550c220614000804d107e43343be81e501021b3c3798dfd232a2c4c8ff826b15360ab4016400180aa06140f286110d9e0004026883f0de632b486c8dfd0efa2624049826d04a622b45894001809601540c290f70c22022404086cf21b21bcc6568dfd13122b7c21d809300fe34d47388217000239d4952845501a600c4872818f07060bd471e90970ef101fe3058055804a026c4bf809d004a290c5dc805500fe026c04086cf009602140ce90f7165e081459280930876115474182f903da1b22042c00d00a901fe0948055013a026c006819d164a009400686f5033a43dc02584551772290c5d18b2f0a86331a02ac085004a026c04e807f12fe290c5dc8091009631842af8055165e43dc592843b08aa130c6488b06810b009404d8081013a02844bf8091040a2a4402a8085112d02860128b5480ff026c03f8129009a20fc3f18081004a25fc5aa8b77112e32c41848a9080ff026c0408129004a2aec36a883f0fc625fc5aa8b77112e32c45488113225e0d6c00481050a9a01fa04ec09b010200944bf809101422d5404e812916ee225c35c8a910daa20fc3f18cb10226153493c835b001201fc082409d812202941c2802511fe027409f40a5813602440128ad301422d545dc884f0096) (ReplayFast.packedGroup 6 0x19c3c987b70235003e04d86111be2026c0068009002e0084082853b1356000402a82cd0242038c00780430f0e37c200bc0091356026c006802113c237c430881050242038c018802d0a461e1c0258017008500c6308800d1332158418e8013008201bc1568055017a006a016c4b1135602fc26989750fd20b2c3cb80e905e5002604d835b005a00c46f8800d258a217c30881210592002408c860d0706043403980b30196016c081861a806300b46f8809b06b600b41c180310c1a00e2018c1e500120e0c006801900c6367c0188053023a223c5a58b011b76196409091131aea07745b581490736071c077801b04a63fd473c87b100ba165c049808c80a700240318113001a01ac03c8a3b01562dcc02984b1024201a4269406ba13200240318113001a0274052808900a6327c09080698fca1edc5fc812880a700346cf8031070601aa01cc07301090026308853f001a00041c181e1075a00242e784a9081e0862004c00d000207841d681210a7e00241c18b2501021aa435182c90d3a1a9c17b86d70072014c7d18b6b0436104c1d880d7071e1c1499b8df1011e01a400d4081870600340a18c3d1b7604ac08981e10a7e0204069814b076205c428c84210802105c08680110096003459281e5024202543198b290c8e178a04ac01b04ba11cc84d82091c1d02061c1800d03c20004051402d86b60e0c04d800d0c22020401681e1108900b604d835b01020e0c016830510890206308800d05ae1cd41ca8c6b22660c32016c0d907062114427809b001a18449628b25064e018c85c81dd04ca006c1ad8095010204841ff80a7005a031c062825307ae3fc2053c01b01361844090810509620e7404840818c220e0c0068021003e02040598221258a018c193803121722bbc0ee826501ca3fd469f803f16360ffc8d48ff108b63fca040c02107061834039407f8966012a01bc0a9014e1b42011c027202d0006000803701521b443758c60802f0f5c00b400f87ae0bc485e87950f82003a000c02303660004032c6110242037409440018002026a028c60b0241000645680230dba0dec000809d00a2007c30140518ce2021404c901705561e4c29080510036180c15587930f6e19c43658f9b01020f1409040518ce2405c00280038122017c30140018046000c08286f70001009608a80828047008c3068023004a0df416b80d10dba03c471b909700fe030c0324023804a0df436e80b11b66405c04c8617003e04141e2853b0102014400580bb0a12008a05dc0e10cca38dc17c8e888163009430884c2804b1b740018025127e29dc1bd8f2f22421844082803f009629ac093925b0fca1edc3dd8463087603f400d407f805e0b8c850913d031d000e0588611000618340584003819a01fc0868003016f048406e81b88163329c80b807f8a6e0442001c359185622ec24c83550006047c09f807f1d4a1bbc058858280ff0fc4001c07f025e000a03fc6230176081403f80b70aca1b3425e81b319b2064c584851b0202137467b407f816e158c05d856500fe1b149938cf680ff02dc2b2855d21fe02dc2ae80c1024201fc0f99120818302ec99b407f816e158c05d804b0dde030486f801900fe14ca060c01902f60d5479140b786b204848cf81130176006475283d512ce0434977912102624cda001c6cd017612f416a919f0a6a33dc370800301e901ee082807b009502a60098635006d00f63058122806f00dc36e8045202d00de3088013819200f409080c10152004c05388ad0da209bc319804b006e04b404282cb016e10cc43e810d041e37c205bcaa50ff637c43c880b681a32a1c06840a9807a46d48904013814e00f436880131e2e405a009d1b5115a048408680c9002602a406ec085041e0292009c121007a043486080a70da218cc01b804b0966037400980e3040a3dac29f859b1f3903760558acf1206067a064d017007b2e2c0648561070200f409288ad0c2e16f406e869d05c6364c449816f0b0d03760648561070200f430b85bd024a431444985871132127431840c9814e28c2060c0a71bda03042b080a7070200f451840c1814e4cda01bc0372135029e463800d202d008e30b86350b6e18bc0118ad701ba042a011c6170b6e18d47288027014e0fbc0119077018238d2053c6170b6e18d4317844f004e439430b86350b6e008c9208246804f185c0648007070a231c0138137014e042c61780dd87ce113a053c6170096001c46381050c860e1409b8091070a006c95280e108761ea476540278c2e07f401a81e5000e190c1c288c7020a2bbc977804b004e0374053811681bb0794321838505960bc4053c24f01b9009e2b5804b0c2e231c1c28007019204dc321810d115a009c053801b254a03840488b49087612cc7f48021042e02ca06ec0e1003604343c987bd02750326577810d0272006c2d880c90c2e0754003856b0af2012c06e80e10ef6024209dccc3012104e630b86430b6e2bbc24a862e826f190c127866480db026c04e8181109e01b405281fb012104d60f9843900cd02066f68093012101fe03f80930101045603681150099041697782550106041409a8255022a01b209ac8c704aa0132082c11300c616442a68247020a0d6c65781bf02d904ce09081f1006a038a098c067086e179a096c0870ada0222093c61102424bbc07940fd8242))) (q (q (ReplayFast.packedGroup 5 0x2406d810505ce19c4013802b002a0142001c003003e180c00440038012002c33880070106405c04c8ded24ca1e4c290884f0005001e0048671206a0e1400582e7001219c480b809924ca36cc3c987b7001e0014003801b024204cc6e1400f801219c480b800b05ce009404c8091002a0484025807b01f6006a005c0090ce2027a004c00f0136002400580652241003e1aa800e8017026c308801100260dec36e803f001a00040078009002e002c4ec805902ca2bbc218860d13cd002e008837b01361b7401f861100260024006820501c60484082801d0042010c08483d700161b1475d401d81360034004861101c60414008801306f61b7401f801d001600b403e401d81361844004800d001e0814082801700220dec36e803f002620ac05783b300c200746c54017813604140048611001e00441bd86dd007e004c00680e300920584005807d005a0422008c09b0c220024006800f040a038c0828011070e158400b80710f0e059462440178022026c2b0806f070e1844004800d001e08140718105068a005c6248b930362011492e8175009e19ec44980b500c236b401d85f700ad005e008800f02ca2ae2008c09b0c220024006800f01c60484427801713b201641aa816502c22bbc2188077142a18342008499021a0644008886b21f6178a00bc09b0012003430880e3040a213c08285891d82005c7618ea9009603ac0e6875d0eee12b42558905086a3af428f8ebe802f026c004800f068a0414006861101c6081442785230a76043c30881210c1a10a40868ebb0b5a04d4093400f8136184404d8009001e0034102400f8012005c8908017001e026c006802903d64cda014c00f003e026c6798029005e0e1c2b38070805f026c0148017001e007c004800d213643fc2878eb9005e39ac0188f6f03363c8c49d8fb30b2a021a018c001009604b42be8fb2805f289c8b6915f1e1e243410f802f107500a600b800f003e002404d800d00524cdc84d8e0f21fe143c049824a8053026c308809b002e383c84d8037070e003c00f800d024202e41eb8113076e0ec47d682c502ee00ca00bc00f0012026c3088133002e2e2c0168017001e002404d86110266007c006853d0f0e03dc03e8e6a802f003c00f8009013618440998cf3020a3ae40908031002e006c319804513b2213c07980591f59005e00b8009001e026c3088133003e04140188a7f096200340908619073a29ac31e8029020e3e82018c00901361844099802d8c22048400f810505e61e4c3db90870251005e00780090136184400f8105001a048453b80a100ce1e4c3db80171b9e006a00bc611024200340508105003e) (ReplayFast.packedGroup 4 0x79408980070c8e003c0908207115a07740478d0300363474005400f8c8e0024338860b111a0382003c00306a2029400f8005001219c40039181001e182c456906b1ff2223406f400f800a0024338800300c6044c96281e50106029404e82af024222b40478d030036405c1a0800b80fe0b3c04840078006018c08992c503ca0b541938351014a007c0418009000a027415780cf0ce235540058121072a185c4568fed008e037c25782cf000e0242005c00306a2029400f8009000a027415786710c1600f407f83068007000c6ef8008800b00243388db3000a000c01a800b258a018c19381e503fa07d408981210106033c04882cf0962025c044400b810600140488009000600d400581fd024207943389017020a01fc167400b810a002400580050ce2405c0418091000600d4305812101f2098408288c70b96003c026879b00fe0b3c26a8e1f0a1a079c3f087e90d0e006c85a91cf0ea60ddc047804b01aa05ec60081a106da10d4045874e801f19fc3408e1e801700243388022800f0d0480b4005801219c419a400380060d3c00440038006036c082808f06f6001c04883c5000a048400d85af01ce0292003c0090ce2001c001808f0002002c04c800f003201b4042400f801219c40038ded0016026408280a503d6474402f40078006)) (q (ReplayFast.packedGroup 2 0xe30b80050006000405b810c800b00640018001001a0814071810d06aa4bbc2a48fb1024216b4001800d01c6173440a8797003208144568faf0b2e03b2001c0cd0003000c0038085014a00141c1835b00e6002400080748013000c00280090ce202b2003c003014a020c0048005013a0abc9628063064e) (ReplayFast.packedGroup 0 0x492000497790170c1a000c3088b4d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42826 : (runProg 6 (evenMask 217) (s42826,get4 s42826 0) p42826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h3 h15 h63 h64 h76 h80 h84 h85 h96 h100 h104 h109 h116 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s42826 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R Z7672 u85 85),(R u1 Z4 1)⟩,⟨Z910,(R (R (R Z5192 u63 63) u84 84) u127 127),Z910,Z910⟩,⟨Z1765,(R Z6012 u104 104),Z1765,Z1765⟩,⟨Z2657,Z6807,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u85 85),(R Z5395 u109 109),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u7 Z1984 7),Z6202,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z6993,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4700,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,Z5570,Z1339,Z1339⟩,⟨Z2220,(R Z6382 u104 104),Z2220,Z2220⟩,⟨Z3320,Z7279,Z3320,Z3320⟩⟩,⟨⟨(R Z621 u15 15),Z5047,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u126 Z1536 126),(R (R Z5815 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6552 u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3531,(R Z7462 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3805,Z7756,(R u65 Z24 65)⟩,⟨(R Z942 u3 3),Z5275,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u100 Z1848 100),(R Z6056 u85 85),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6894,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R (R Z4311 u63 63) u127 127),Z290,Z290⟩,⟨(R u71 Z1163 71),(R Z5423 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,(R Z6248 u85 85),Z2038,Z2038⟩,⟨(R u121 Z2959 121),(R Z7056 u85 85),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4904 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1372,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1372,Z1372⟩,⟨Z2241,Z6420,Z2241,Z2241⟩,⟨Z3372,Z7309,Z3372,Z3372⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5081 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1584 96),Z5841,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6606,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3587,(R Z7502 u85 85),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z7831,(R u1 Z40 1)⟩,⟨Z981,Z5301,Z981,Z981⟩,⟨Z1893,Z6108,Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z6921,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4416,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1222 96),(R (R Z5480 u63 63) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2119 121),(R Z6300 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),(R Z7090 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4955,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1392,Z5759,Z1392,Z1392⟩,⟨(R u76 Z2278 76),(R Z6460 u85 85),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3425,Z7346,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5107 u84 84) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5863,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6650,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z7569 u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z5338,Z1076,Z1076⟩,⟨Z1937,(R Z6152 u104 104),Z1937,Z1937⟩,⟨Z2863,(R (R Z6941 u80 80) u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z338 7),(R Z4624 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R Z5508 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2183,(R Z6340 u80 80),Z2183,Z2183⟩,⟨(R u126 Z3198 126),Z7217,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z586 76),Z5015,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5788 u63 63) u127 127),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u126 Z2390 126),Z6510,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,(R Z7388 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1738 u36 36),Z5978,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2633,Z6698,Z2633,Z2633⟩,⟨Z3707,Z7604,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7713 u104 104),(R u1 Z12 1)⟩,⟨(R Z914 u84 84),Z5205,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1790 u3 3) u36 36),Z6026,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u116 Z2693 116),Z6829,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z259,Z4200,Z259,Z259⟩,⟨Z1129,Z5401,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z6212,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z7000,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4712,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,Z5577,Z1347,Z1347⟩,⟨Z2226,Z6392,Z2226,Z2226⟩,⟨Z3324,(R Z7286 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z628,(R (R Z5055 u63 63) u127 127),Z628,Z628⟩,⟨(R u126 Z1544 126),(R Z5820 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,Z6566,Z2454,Z2454⟩,⟨Z3550,(R Z7473 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,Z7804,(R u65 Z28 65)⟩,⟨Z961,Z5279,Z961,Z961⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6064,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2766,Z6898,Z2766,Z2766⟩⟩,⟨⟨Z295,Z4332,Z295,Z295⟩,⟨(R u71 Z1175 71),Z5429,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2054,Z6262,Z2054,Z2054⟩,⟨(R u121 Z2963 121),(R Z7068 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4915 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1377,Z5736,Z1377,Z1377⟩,⟨Z2248,Z6428,Z2248,Z2248⟩,⟨Z3380,Z7322,Z3380,Z3380⟩⟩,⟨⟨Z687,(R Z5086 u84 84),Z687,Z687⟩,⟨(R u96 Z1633 96),(R (R Z5846 u63 63) u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6614,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3606,Z7513,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7839,(R u65 Z62 65)⟩,⟨(R Z992 u52 52),(R (R Z5311 u63 63) u127 127),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1898,Z6116,Z1898,Z1898⟩,⟨Z2826,Z6926,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z326 71),Z4540,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z5489,Z1235,Z1235⟩,⟨Z2136,(R Z6308 u80 80),Z2136,Z2136⟩,⟨(R u121 Z3058 121),(R Z7158 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4965 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1398,Z5768,Z1398,Z1398⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6472 u85 85),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3441,Z7356,Z3441,Z3441⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5141 u84 84),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u65 Z1698 65),(R (R Z5870 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6658,Z2560,Z2560⟩,⟨Z3661,Z7578,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4120 u63 63) u127 127),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1088,Z5371,Z1088,Z1088⟩,⟨Z1959,Z6168,Z1959,Z1959⟩,⟨Z2874,Z6948,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z342 7),(R Z4644 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1302,Z5548,Z1302,Z1302⟩,⟨Z2188,(R Z6354 u85 85),Z2188,Z2188⟩,⟨(R u126 Z3206 126),(R Z7235 u85 85),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5027,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5795 u63 63) u109 109) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2396 u109 109),Z6518,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3506,Z7394,Z3506,Z3506⟩⟩,⟨⟨Z873,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z873,Z873⟩,⟨Z1743,Z5986,Z1743,Z1743⟩,⟨(R u116 Z2640 116),(R Z6719 u85 85),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3715,Z7622,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R Z7726 u104 104),(R u1 Z16 1)⟩,⟨Z919,Z5220,Z919,Z919⟩,⟨(R u100 Z1794 100),Z6036,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6886 u80 80),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z266,Z4248,Z266,Z266⟩,⟨(R u7 Z1139 7),(R (R Z5407 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z6220,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z7027 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R (R Z4720 u63 63) u127 127),Z436,Z436⟩,⟨Z1359,(R (R Z5583 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2233,(R Z6404 u85 85),Z2233,Z2233⟩,⟨Z3339,(R Z7294 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z649 u109 109),(R Z5066 u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1564,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1564,Z1564⟩,⟨(R u64 Z2462 64),Z6576,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3566,(R (R Z7482 u80 80) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,Z7814,(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R Z5290 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6082 u104 104),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2771 u85 85),Z6909,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u7 Z305 7),Z4360,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1201,Z5468,Z1201,Z1201⟩,⟨(R u57 Z2086 57),(R Z6274 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7073 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z485,(R Z4929 u109 109),Z485,Z485⟩,⟨Z1384,(R (R Z5746 u63 63) u127 127),Z1384,Z1384⟩,⟨(R (R Z2268 u12 12) u36 36),Z6436,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3386,(R Z7333 u85 85),Z3386,Z3386⟩⟩,⟨⟨(R Z701 u80 80),(R Z5093 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R Z5851 u63 63) u127 127),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u57 Z2518 57),Z6628,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7527,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4052 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,Z5318,Z1027,Z1027⟩,⟨Z1920,Z6126,Z1920,Z1920⟩,⟨Z2837,(R Z6932 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z330 71),Z4556,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5494,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6318 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 Z3077 64),(R Z7176 u85 85),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z535,(R Z5004 u109 109),Z535,Z535⟩,⟨(R u96 Z1421 96),(R (R Z5773 u63 63) u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6484 u85 85),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3456,Z7370,Z3456,Z3456⟩⟩,⟨⟨Z811,(R Z5150 u84 84),Z811,Z811⟩,⟨(R u65 Z1704 65),Z5958,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6674 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3670,Z7591,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),(R Z4136 u84 84),(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨Z1113,Z5377,Z1113,Z1113⟩,⟨(R Z1971 u104 104),Z6178,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2878,(R Z6959 u85 85),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),Z4664,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5552,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2198,Z6362,Z2198,Z2198⟩,⟨(R (R u126 Z3210 126) u128 128),Z7262,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1495 u85 85),Z5800,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2423 u15 15),Z6530,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3517,(R Z7407 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z879,(R (R (R Z5177 u63 63) u84 84) u127 127),Z879,Z879⟩,⟨(R u100 Z1752 100),Z5994,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 Z2645 116),Z6737,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3727,(R Z7644 u85 85),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,Z7738,(R u65 Z20 65)⟩,⟨Z935,(R (R Z5234 u63 63) u127 127),Z935,Z935⟩,⟨Z1805,(R Z6044 u80 80),Z1805,Z1805⟩,⟨Z2719,Z6890,Z2719,Z2719⟩⟩,⟨⟨Z270,(R Z4284 u109 109),Z270,Z270⟩,⟨(R u7 Z1146 7),Z5415,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z6234 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z7037,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4728 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1365,Z5715,Z1365,Z1365⟩,⟨Z2237,Z6412,Z2237,Z2237⟩,⟨Z3353,(R Z7298 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z653,(R (R (R Z5072 u63 63) u84 84) u127 127),Z653,Z653⟩,⟨(R (R Z1579 u15 15) u63 63),(R (R (R Z5834 u63 63) u109 109) u127 127),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2472,Z6592,Z2472,Z2472⟩,⟨Z3572,Z7491,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R Z7823 u104 104),(R u1 Z36 1)⟩,⟨Z973,Z5296,Z973,Z973⟩,⟨Z1877,Z6098,Z1877,Z1877⟩,⟨(R u126 Z2807 126),Z6914,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),(R Z4392 u109 109),(R (R u7 (R Z317 u3 3) 7) u15 15),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨(R Z1207 u32 32),Z5474,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2100 57),Z6292,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3021 57),Z7085,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z4945,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1388,(R (R Z5752 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u76 Z2272 76),Z6448,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3413,(R (R Z7338 u85 85) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),(R Z5099 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R (R Z5859 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6638,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R Z7558 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,Z5324,Z1044,Z1044⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨(R Z2851 u63 63),(R Z6937 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z334,Z4595,Z334,Z334⟩,⟨(R u121 Z1270 121),(R (R Z5502 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2166,(R (R Z6330 u80 80) u104 104),Z2166,Z2166⟩,⟨(R Z3120 u128 128),(R (R Z7197 u80 80) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z5010,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1430 76),Z5784,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6502,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3471,(R Z7378 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5157 u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1730,(R Z5970 u80 80),Z1730,Z1730⟩,⟨Z2611,(R Z6686 u104 104),Z2611,Z2611⟩,⟨Z3691,Z7596,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,Z5383,Z1119,Z1119⟩,⟨Z1975,Z6192,Z1975,Z1975⟩,⟨(R u116 Z2911 116),(R Z6972 u85 85),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4680,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5562 u109 109),Z1328,Z1328⟩,⟨Z2207,Z6370,Z2207,Z2207⟩,⟨(R u64 (R (R Z3289 u32 32) u63 63) 64),Z7268,(R u64 (R (R Z3289 u32 32) u63 63) 64),(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩⟩,⟨⟨Z606,Z5040,Z606,Z606⟩,⟨(R Z1499 u85 85),Z5809,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,Z6542,Z2432,Z2432⟩,⟨Z3524,(R (R Z7418 u80 80) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z899,(R (R (R Z5186 u63 63) u84 84) u127 127),Z899,Z899⟩,⟨Z1756,Z6004,Z1756,Z1756⟩,⟨(R u116 Z2649 116),Z6795,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3735,(R Z7651 u85 85),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R (R Z7678 u85 85) u104 104),(R u1 Z5 1)⟩,⟨(R Z911 u84 84),Z5193,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1787 u3 3) u36 36),Z6014,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2658,Z6808,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u85 85),(R (R (R Z5396 u63 63) u109 109) u127 127),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u7 Z1986 7),Z6204,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6995,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R (R Z5571 u63 63) u127 127),Z1340,Z1340⟩,⟨Z2222,(R Z6384 u104 104),Z2222,Z2222⟩,⟨Z3321,Z7280,Z3321,Z3321⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5050 u63 63) u127 127),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5816 u63 63) u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6554,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3534,(R (R Z7463 u80 80) u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,Z7793,(R u65 Z25 65)⟩,⟨(R Z943 u3 3),(R (R Z5276 u63 63) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6058,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6895,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R (R Z4312 u63 63) u127 127),Z291,Z291⟩,⟨(R u71 Z1165 71),Z5425,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2046,Z6252,Z2046,Z2046⟩,⟨(R u121 Z2960 121),Z7058,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z476,(R Z4905 u84 84),Z476,Z476⟩,⟨Z1373,Z5732,Z1373,Z1373⟩,⟨Z2242,Z6422,Z2242,Z2242⟩,⟨Z3373,Z7310,Z3373,Z3373⟩⟩,⟨⟨Z683,(R Z5082 u84 84),Z683,Z683⟩,⟨(R u96 Z1585 96),(R (R Z5842 u63 63) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6608,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3589,(R Z7503 u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R Z7833 u104 104),(R u1 Z42 1)⟩,⟨Z982,(R (R Z5302 u63 63) u127 127),Z982,Z982⟩,⟨Z1894,(R Z6110 u80 80),Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z6922,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4419 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 Z1223 96),(R Z5484 u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2123 121),(R (R Z6302 u80 80) u85 85),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z7091,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4962,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1393,(R (R Z5760 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u100 Z2279 100),(R Z6462 u85 85),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3427,(R Z7348 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R Z5108 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R (R Z5865 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6652,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3647,(R Z7572 u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4108,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z5339 u63 63) u127 127),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),Z6154,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2864,(R Z6942 u80 80),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z339 7),(R Z4628 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z5537,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,(R Z6348 u80 80),Z2185,Z2185⟩,⟨(R u126 Z3199 126),Z7218,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z587 76),Z5019,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1447,(R Z5789 u109 109),Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z6512,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R Z7389 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z5165 u84 84) u109 109),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u100 Z1739 100),Z5980,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2634 u52 52),Z6700,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3708,Z7609,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7714,(R u1 Z13 1)⟩,⟨Z915,Z5206,Z915,Z915⟩,⟨(R Z1791 u3 3),Z6028,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6842,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z262,Z4216,Z262,Z262⟩,⟨(R u7 Z1132 7),(R (R Z5402 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z6214 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7017 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4716,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,Z5578,Z1349,Z1349⟩,⟨Z2228,Z6398,Z2228,Z2228⟩,⟨Z3326,Z7287,Z3326,Z3326⟩⟩,⟨⟨Z631,(R (R Z5056 u63 63) u127 127),Z631,Z631⟩,⟨(R u126 Z1545 126),(R Z5821 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2459,Z6568,Z2459,Z2459⟩,⟨Z3551,(R (R Z7474 u80 80) u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R Z7808 u104 104),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),Z5283,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1859 100),Z6068,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2767 u85 85),Z6900,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨Z296,(R Z4340 u109 109),Z296,Z296⟩,⟨(R Z1177 u85 85),(R (R Z5430 u63 63) u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R Z2055 u36 36),Z6264,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2964 121),(R Z7069 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4919 u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1378,(R (R Z5737 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2254,(R Z6430 u104 104),Z2254,Z2254⟩,⟨Z3382,Z7325,Z3382,Z3382⟩⟩,⟨⟨Z695,(R (R (R Z5087 u63 63) u84 84) u127 127),Z695,Z695⟩,⟨(R u96 Z1637 96),Z5847,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2507,Z6618,Z2507,Z2507⟩,⟨Z3609,(R Z7517 u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z7843 u104 104),(R u65 Z63 65)⟩,⟨(R Z995 u52 52),(R (R Z5312 u63 63) u127 127),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1900,Z6118,Z1900,Z1900⟩,⟨Z2828,(R Z6927 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z327 71),Z4548,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),Z5491,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,(R Z6310 u80 80),Z2138,Z2138⟩,⟨(R u121 Z3059 121),Z7162,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4971 u109 109),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1403,Z5769,Z1403,Z1403⟩,⟨(R u76 Z2284 76),(R (R Z6476 u85 85) u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3443,Z7358,Z3443,Z3443⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5146 u84 84),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u65 Z1700 65),(R (R Z5871 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6660,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3663,Z7588,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R Z4123 u84 84),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5372 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1960,Z6172,Z1960,Z1960⟩,⟨(R Z2875 u127 127),Z6949,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5549,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2189,(R Z6356 u85 85),Z2189,Z2189⟩,⟨(R u126 Z3207 126),(R Z7243 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5028 u63 63) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5796,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z6520,Z2401,Z2401⟩,⟨Z3509,(R Z7398 u80 80),Z3509,Z3509⟩⟩,⟨⟨Z875,(R Z5172 u84 84),Z875,Z875⟩,⟨Z1746,Z5988,Z1746,Z1746⟩,⟨(R u116 Z2642 116),Z6732,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3718,(R Z7624 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,Z7727,(R u1 Z17 1)⟩,⟨Z922,(R (R Z5221 u63 63) u127 127),Z922,Z922⟩,⟨(R u100 Z1796 100),Z6038,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6887,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z267,(R (R Z4252 u63 63) u127 127),Z267,Z267⟩,⟨(R u7 Z1141 7),(R (R Z5411 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6222,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),(R Z7028 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,Z4724,Z440,Z440⟩,⟨Z1362,(R (R Z5585 u63 63) u127 127),Z1362,Z1362⟩,⟨Z2234,Z6406,Z2234,Z2234⟩,⟨Z3341,(R (R Z7295 u80 80) u85 85),Z3341,Z3341⟩⟩,⟨⟨(R Z650 u109 109),(R Z5069 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5828 u109 109),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2463,Z6580,Z2463,Z2463⟩,⟨Z3568,(R Z7485 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R Z7818 u104 104),(R u65 Z33 65)⟩,⟨Z969,(R (R (R Z5291 u63 63) u109 109) u127 127),Z969,Z969⟩,⟨Z1871,(R Z6084 u104 104),Z1871,Z1871⟩,⟨(R u126 Z2800 126),Z6910,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4364,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u32 32),Z5471,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2089 57),(R Z6276 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7078 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z486,Z4931,Z486,Z486⟩,⟨Z1385,(R (R Z5749 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2269,Z6438,Z2269,Z2269⟩,⟨Z3388,(R Z7334 u85 85),Z3388,Z3388⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5094 u84 84) u109 109),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R Z5852 u63 63) u127 127),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u57 Z2522 57),Z6632,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,Z7528,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,Z5320,Z1032,Z1032⟩,⟨(R Z1921 u109 109),Z6128,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2848,(R Z6933 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z331 71),(R Z4560 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),(R (R Z5498 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6322 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 Z3090 64),(R Z7183 u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z545,Z5005,Z545,Z545⟩,⟨(R u76 Z1423 76),Z5777,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2310,(R Z6492 u85 85),Z2310,Z2310⟩,⟨Z3458,(R Z7372 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z814 1),(R Z5151 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z5962,Z1706,Z1706⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6676 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3675,(R Z7592 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4148 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1114,Z5379,Z1114,Z1114⟩,⟨(R Z1972 u104 104),Z6180,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u64 Z2886 64),Z6961,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4670 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5557,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2200,Z6364,Z2200,Z2200⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7265,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5036,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1496,(R (R Z5801 u63 63) u127 127),Z1496,Z1496⟩,⟨(R (R Z2425 u15 15) u63 63),Z6532,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3519,(R Z7408 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z882,(R Z5179 u84 84),Z882,Z882⟩,⟨(R u100 Z1753 100),Z5996,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 Z2646 116),(R Z6752 u85 85),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3729,(R Z7646 u85 85),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,Z7742,(R u65 Z21 65)⟩,⟨(R Z938 u3 3),(R (R Z5267 u63 63) u127 127),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1817,Z6046,Z1817,Z1817⟩,⟨Z2732,Z6891,Z2732,Z2732⟩⟩,⟨⟨Z287,Z4288,Z287,Z287⟩,⟨(R u7 Z1148 7),(R (R Z5416 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z6236 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R Z7053 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4730 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1366,(R (R Z5716 u63 63) u127 127),Z1366,Z1366⟩,⟨Z2238,Z6414,Z2238,Z2238⟩,⟨Z3355,(R Z7300 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z654,(R Z5077 u84 84),Z654,Z654⟩,⟨(R u96 Z1580 96),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u64 Z2473 64),Z6600,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3574,Z7492,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R Z7824 u104 104),(R u1 Z37 1)⟩,⟨Z975,(R (R Z5297 u63 63) u127 127),Z975,Z975⟩,⟨Z1879,Z6100,Z1879,Z1879⟩,⟨(R u126 Z2809 126),Z6918,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4396,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1210 96),Z5475,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2102 57),(R Z6294 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3022 57),Z7087,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4946,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1389,Z5754,Z1389,Z1389⟩,⟨(R u100 Z2273 100),(R Z6450 u85 85),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3415,(R Z7339 u85 85),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),(R Z5100 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),Z5860,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6640,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z7561,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,Z5325,Z1046,Z1046⟩,⟨Z1925,Z6144,Z1925,Z1925⟩,⟨Z2852,(R Z6938 u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z335 7),Z4596,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),Z5504,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,(R (R Z6332 u80 80) u104 104),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7198 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5011 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R (R Z5785 u63 63) u127 127),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6504,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,Z7379,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R Z5158 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,(R Z5972 u80 80),Z1732,Z1732⟩,⟨Z2613,(R Z6688 u104 104),Z2613,Z2613⟩,⟨Z3692,Z7598,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,Z5384,Z1121,Z1121⟩,⟨(R Z1976 u104 104),Z6194,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z2917 116),(R Z6975 u85 85),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4688,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1331,(R Z5563 u109 109),Z1331,Z1331⟩,⟨Z2209,Z6374,Z2209,Z2209⟩,⟨Z3317,Z7272,Z3317,Z3317⟩⟩,⟨⟨Z609,(R (R Z5041 u63 63) u127 127),Z609,Z609⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5810 u63 63) u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2434,Z6544,Z2434,Z2434⟩,⟨Z3527,(R Z7437 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z907,(R Z5188 u84 84),Z907,Z907⟩,⟨Z1757,Z6006,Z1757,Z1757⟩,⟨Z2651,Z6796,Z2651,Z2651⟩,⟨Z3737,(R Z7660 u85 85),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R Z7684 u85 85),(R u1 Z6 1)⟩,⟨(R Z912 u84 84),Z5199,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1788 u3 3) u36 36),Z6018,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2659,(R Z6818 u85 85),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u85 85),Z5397,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u7 Z1987 7),Z6206,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R Z6996 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4707 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5575,Z1341,Z1341⟩,⟨Z2223,Z6386,Z2223,Z2223⟩,⟨Z3322,(R Z7283 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R Z625 u15 15),Z5052,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5817 u109 109),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R Z2452 u127 127),Z6558,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3545,(R Z7467 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3820,(R Z7798 u104 104),(R u65 Z26 65)⟩,⟨Z956,(R Z5277 u109 109),Z956,Z956⟩,⟨(R u100 Z1853 100),Z6060,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6896 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z293,Z4316,Z293,Z293⟩,⟨(R u71 Z1172 71),Z5426,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u36 36),Z6256,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2961 121),Z7059,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4906 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1375,Z5734,Z1375,Z1375⟩,⟨Z2243,Z6424,Z2243,Z2243⟩,⟨Z3375,Z7312,Z3375,Z3375⟩⟩,⟨⟨Z685,(R Z5084 u84 84),Z685,Z685⟩,⟨Z1590,Z5844,Z1590,Z1590⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6610 u104 104),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3593,(R Z7506 u85 85),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7834 u104 104),(R u1 Z44 1)⟩,⟨Z984,(R (R Z5306 u63 63) u127 127),Z984,Z984⟩,⟨Z1895,(R Z6112 u80 80),Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6923,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4420 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1228 96),(R Z5485 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2125 121),(R (R Z6304 u80 80) u85 85),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z7096,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4963,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1394,(R Z5766 u109 109),Z1394,Z1394⟩,⟨Z2280,(R Z6464 u85 85),Z2280,Z2280⟩,⟨Z3428,Z7349,Z3428,Z3428⟩⟩,⟨⟨(R Z754 u80 80),(R Z5113 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1694 65),(R (R Z5867 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),(R Z6654 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3649,(R (R Z7573 u85 85) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4112,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5368,Z1079,Z1079⟩,⟨Z1955,Z6158,Z1955,Z1955⟩,⟨(R Z2872 u127 127),(R Z6945 u80 80),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4636 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z5540,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,Z6350,Z2186,Z2186⟩,⟨(R u126 Z3204 126),Z7223,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5020 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1458,(R Z5792 u109 109),Z1458,Z1458⟩,⟨(R u126 Z2393 126),(R Z6514 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,(R Z7391 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z864,(R (R Z5168 u84 84) u109 109),Z864,Z864⟩,⟨(R u100 Z1740 100),(R Z5982 u85 85),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2635 u52 52),Z6708,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3712,Z7615,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z7715,(R u1 Z14 1)⟩,⟨(R Z916 u84 84),(R (R Z5207 u63 63) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1792 100),Z6030,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6884,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z263,(R Z4224 u109 109),Z263,Z263⟩,⟨(R u7 Z1135 7),Z5405,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z6216 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z7021,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4718 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,(R (R Z5580 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2230,Z6400,Z2230,Z2230⟩,⟨Z3327,Z7291,Z3327,Z3327⟩⟩,⟨⟨Z646,(R Z5057 u84 84),Z646,Z646⟩,⟨(R u126 Z1546 126),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u64 Z2460 64),Z6570,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3563,(R Z7478 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7809 u104 104),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z5284 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6076,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2769 u85 85),Z6901,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨Z297,Z4344,Z297,Z297⟩,⟨Z1182,(R (R Z5463 u63 63) u127 127),Z1182,Z1182⟩,⟨(R Z2056 u36 36),Z6268,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7070 u80 80) u85 85),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1379,Z5741,Z1379,Z1379⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6432 u104 104),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3384,Z7329,Z3384,Z3384⟩⟩,⟨⟨(R Z699 u80 80),(R Z5091 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u96 Z1643 96),(R (R Z5849 u63 63) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 Z2509 57),Z6620,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7523,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R Z7845 u104 104),(R u65 Z64 65)⟩,⟨(R Z996 u52 52),Z5316,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1903,Z6120,Z1903,Z1903⟩,⟨Z2829,Z6928,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4552 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),Z5492,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R Z6312 u80 80),Z2145,Z2145⟩,⟨(R u121 Z3060 121),(R Z7173 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4976,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1409,Z5771,Z1409,Z1409⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6478 u85 85),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3445,Z7359,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨(R u65 Z1701 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6664,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3665,Z7589,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R Z4128 u84 84),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5373,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1968,(R Z6174 u80 80),Z1968,Z1968⟩,⟨(R Z2876 u127 127),Z6950,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5550 u63 63) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2194,Z6358,Z2194,Z2194⟩,⟨(R u126 Z3208 126),Z7245,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5031 u109 109),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5798,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,Z6522,Z2402,Z2402⟩,⟨Z3512,(R (R Z7399 u80 80) u85 85),Z3512,Z3512⟩⟩,⟨⟨Z876,(R Z5173 u84 84),Z876,Z876⟩,⟨(R u100 Z1749 100),Z5990,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u116 Z2643 116),Z6734,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3725,(R Z7633 u85 85),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3783,Z7729,(R (R u1 Z18 1) u3 3)⟩,⟨Z924,(R Z5227 u109 109),Z924,Z924⟩,⟨(R u100 Z1797 100),Z6040,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6888,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z268,Z4256,Z268,Z268⟩,⟨(R u7 Z1143 7),Z5413,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6224,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R Z7030 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,(R (R Z4726 u63 63) u127 127),Z459,Z459⟩,⟨Z1363,(R (R Z5586 u63 63) u127 127),Z1363,Z1363⟩,⟨Z2235,Z6408,Z2235,Z2235⟩,⟨Z3351,(R Z7296 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z651 u109 109),(R Z5070 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R (R Z1577 u15 15) u32 32) u63 63)⟩,⟨(R u64 Z2464 64),(R Z6584 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3569,(R Z7489 u85 85),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,Z7820,(R u65 Z34 65)⟩,⟨Z971,Z5292,Z971,Z971⟩,⟨Z1873,Z6086,Z1873,Z1873⟩,⟨(R u126 Z2803 126),Z6911,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4368 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1205,(R (R Z5472 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u57 Z2093 57),Z6280,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨Z491,Z4935,Z491,Z491⟩,⟨Z1386,Z5750,Z1386,Z1386⟩,⟨(R u100 Z2270 100),Z6440,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3390,(R Z7336 u85 85),Z3390,Z3390⟩⟩,⟨⟨Z703,(R Z5095 u84 84),Z703,Z703⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5856 u63 63) u127 127),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u121 Z2535 121),(R Z6634 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z7553,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4060,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z5321,Z1038,Z1038⟩,⟨(R Z1922 u109 109),Z6136,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R Z2849 u63 63),(R (R Z6934 u80 80) u85 85),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4564,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),Z5499,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6324 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7185,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u76 Z574 76),Z5007,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5778 u63 63) u127 127),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6496,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3469,Z7376,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z817 1),(R Z5155 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨(R u116 Z2599 116),(R Z6678 u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3689,Z7593,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4160 u84 84) u109 109),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1115,Z5380,Z1115,Z1115⟩,⟨(R Z1973 u104 104),Z6184,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2888,Z6965,Z2888,Z2888⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4671 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1316,(R (R Z5558 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2204,Z6366,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7266,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z599,Z5037,Z599,Z599⟩,⟨(R Z1497 u85 85),Z5805,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R (R Z2426 u15 15) u63 63),Z6536,(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,⟨Z3521,(R (R Z7411 u80 80) u85 85),Z3521,Z3521⟩⟩,⟨⟨Z895,(R Z5181 u84 84),Z895,Z895⟩,⟨(R u100 Z1754 100),Z5998,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u116 Z2647 116),(R (R Z6781 u80 80) u85 85),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3732,(R (R Z7647 u85 85) u104 104),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R Z7743 u104 104),(R u65 Z22 65)⟩,⟨(R Z940 u3 3),Z5271,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u100 Z1846 100),Z6048,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2735,Z6892,Z2735,Z2735⟩⟩,⟨⟨Z288,Z4292,Z288,Z288⟩,⟨(R u7 Z1149 7),(R (R Z5417 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z6240,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z7054,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4731 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1369,Z5723,Z1369,Z1369⟩,⟨Z2239,Z6416,Z2239,Z2239⟩,⟨Z3357,(R Z7303 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z657,(R Z5078 u84 84),Z657,Z657⟩,⟨(R u96 Z1581 96),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u64 Z2474 64),Z6602,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3575,Z7497,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R Z7826 u104 104),(R u1 Z38 1)⟩,⟨Z976,Z5299,Z976,Z976⟩,⟨Z1885,Z6104,Z1885,Z1885⟩,⟨(R u126 Z2812 126),Z6919,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4408,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,Z5476,Z1212,Z1212⟩,⟨(R u121 Z2112 121),(R Z6296 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),Z7088,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4950,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1390,Z5755,Z1390,Z1390⟩,⟨(R u76 Z2275 76),(R Z6452 u85 85),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3422,(R Z7340 u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R (R Z5861 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),Z6642,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,(R Z7567 u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z87,Z4084,Z87,Z87⟩,⟨Z1047,(R (R Z5326 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1928,Z6148,Z1928,Z1928⟩,⟨Z2854,(R Z6939 u80 80),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z336 7),Z4608,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R (R Z5505 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2173,(R Z6334 u80 80),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7199 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z581 76),Z5012,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u96 Z1433 96),Z5786,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2386 126),Z6506,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3475,Z7382,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z847 65),(R Z5159 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1734 u36 36),Z5974,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2629,Z6690,Z2629,Z2629⟩,⟨Z3694,Z7601,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u85 85),Z5388,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1977,Z6196,Z1977,Z1977⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6976 u85 85),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4691 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,(R Z5564 u109 109),Z1336,Z1336⟩,⟨Z2212,Z6376,Z2212,Z2212⟩,⟨Z3318,Z7274,Z3318,Z3318⟩⟩,⟨⟨Z618,Z5045,Z618,Z618⟩,⟨(R u126 Z1533 126),(R (R Z5813 u63 63) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6548,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3528,(R Z7441 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z908,(R (R (R Z5189 u63 63) u84 84) u127 127),Z908,Z908⟩,⟨Z1758,Z6008,Z1758,Z1758⟩,⟨Z2655,Z6797,Z2655,Z2655⟩,⟨Z3738,(R (R Z7668 u85 85) u104 104),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3757,Z7696,(R u1 Z7 1)⟩,⟨(R Z913 u84 84),Z5201,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1789 u3 3) u36 36),Z6020,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2665,(R Z6820 u85 85),Z2665,Z2665⟩⟩,⟨⟨Z247,Z4196,Z247,Z247⟩,⟨Z1128,Z5398,Z1128,Z1128⟩,⟨(R u7 Z1990 7),Z6208,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6998,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4708 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,(R (R Z5576 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2224,Z6390,Z2224,Z2224⟩,⟨Z3323,(R Z7284 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z626,(R (R Z5053 u63 63) u127 127),Z626,Z626⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5819 u109 109),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6560,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3547,(R (R Z7469 u80 80) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,Z7802,(R u65 Z27 65)⟩,⟨Z958,Z5278,Z958,Z958⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6062,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2757,Z6897,Z2757,Z2757⟩⟩,⟨⟨Z294,Z4328,Z294,Z294⟩,⟨(R u71 Z1174 71),Z5427,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u36 36),Z6260,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2962 121),Z7064,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4914 u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1376,Z5735,Z1376,Z1376⟩,⟨Z2245,Z6426,Z2245,Z2245⟩,⟨Z3376,(R Z7320 u85 85),Z3376,Z3376⟩⟩,⟨⟨Z686,(R Z5085 u84 84),Z686,Z686⟩,⟨(R Z1605 u127 127),Z5845,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6612 u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3595,Z7512,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7836 u104 104),(R u1 Z45 1)⟩,⟨Z987,(R (R Z5309 u63 63) u127 127),Z987,Z987⟩,⟨Z1897,Z6114,Z1897,Z1897⟩,⟨Z2825,Z6925,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R Z4524 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2131 u109 109),(R Z6306 u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3048 121),Z7097,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4964,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1396,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1396,Z1396⟩,⟨(R u76 Z2281 76),(R Z6468 u85 85),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3430,Z7353,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨(R u65 Z1695 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,(R Z6656 u104 104),Z2556,Z2556⟩,⟨Z3651,(R Z7577 u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,⟨Z1082,Z5370,Z1082,Z1082⟩,⟨Z1957,Z6160,Z1957,Z1957⟩,⟨(R Z2873 u127 127),(R Z6947 u85 85),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4640 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,(R (R Z5541 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2187,Z6352,Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z7224,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z592 76),Z5022,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1461,(R Z5794 u109 109),Z1461,Z1461⟩,⟨(R u126 Z2394 126),(R Z6516 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,Z7392,Z3505,Z3505⟩⟩,⟨⟨Z868,(R (R Z5169 u84 84) u109 109),Z868,Z868⟩,⟨(R u100 Z1741 100),(R Z5984 u85 85),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2637 u52 52),Z6713,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3713,Z7620,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z7717,(R u1 Z15 1)⟩,⟨Z917,Z5216,Z917,Z917⟩,⟨(R u100 Z1793 100),Z6032,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6885,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z265,Z4228,Z265,Z265⟩,⟨(R u7 Z1137 7),Z5406,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z6218,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),Z7023,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4719 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5582,Z1358,Z1358⟩,⟨Z2232,(R Z6402 u85 85),Z2232,Z2232⟩,⟨Z3328,(R Z7293 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z647 u109 109),(R Z5063 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1553,(R Z5826 u109 109),Z1553,Z1553⟩,⟨Z2461,Z6572,Z2461,Z2461⟩,⟨Z3564,(R (R Z7480 u80 80) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z7811 u104 104),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z5288 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6080,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R Z2770 u85 85),(R Z6902 u80 80),(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨Z298,Z4356,Z298,Z298⟩,⟨Z1195,Z5466,Z1195,Z1195⟩,⟨Z2083,Z6272,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7072 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z482 76),Z4921,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1381,(R (R Z5742 u63 63) u127 127),Z1381,Z1381⟩,⟨(R (R Z2267 u12 12) u36 36),Z6434,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3385,(R Z7332 u85 85),Z3385,Z3385⟩⟩,⟨⟨(R Z700 u80 80),(R Z5092 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5850,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u57 Z2512 57),Z6626,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,(R Z7526 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3892,Z7850,(R u65 Z65 65)⟩,⟨Z1025,Z5317,Z1025,Z1025⟩,⟨(R Z1919 u109 109),(R Z6124 u85 85),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2831,Z6931,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z329 71),Z4555,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),(R (R Z5493 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,(R Z6316 u80 80),Z2151,Z2151⟩,⟨Z3071,Z7175,Z3071,Z3071⟩⟩,⟨⟨Z531,(R (R Z4978 u63 63) u127 127),Z531,Z531⟩,⟨(R (R Z1417 u12 12) u32 32),Z5772,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R u76 Z2287 76),(R Z6480 u85 85),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3446,Z7361,Z3446,Z3446⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5148 u84 84),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u65 Z1703 65),Z5956,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6672,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3666,Z7590,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R Z4132 u84 84),(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5375,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1969,(R Z6176 u80 80),Z1969,Z1969⟩,⟨(R Z2877 u127 127),Z6955,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4660,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1312 u58 58),(R Z5551 u109 109),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2196,Z6360,Z2196,Z2196⟩,⟨(R u126 Z3209 126),Z7254,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z596 76),(R Z5034 u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1485,Z5799,Z1485,Z1485⟩,⟨Z2412,Z6524,Z2412,Z2412⟩,⟨Z3515,(R Z7401 u80 80),Z3515,Z3515⟩⟩,⟨⟨Z877,(R Z5176 u84 84),Z877,Z877⟩,⟨(R u100 Z1750 100),Z5992,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u116 Z2644 116),Z6735,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3726,(R Z7636 u85 85),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,Z7737,(R u65 Z19 65)⟩,⟨Z926,Z5233,Z926,Z926⟩,⟨(R u100 Z1799 100),(R Z6042 u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6889 u85 85),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z269,Z4272,Z269,Z269⟩,⟨(R u7 Z1145 7),(R (R Z5414 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6232,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2954 121),Z7033,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z460,(R (R Z4727 u63 63) u127 127),Z460,Z460⟩,⟨Z1364,Z5710,Z1364,Z1364⟩,⟨Z2236,Z6410,Z2236,Z2236⟩,⟨Z3352,(R Z7297 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z652,(R Z5071 u84 84),Z652,Z652⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),(R Z5832 u109 109),(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,⟨(R u64 Z2471 64),Z6588,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3570,Z7490,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3840,Z7822,Z35⟩,⟨Z972,Z5295,Z972,Z972⟩,⟨Z1874,Z6092,Z1874,Z1874⟩,⟨(R u126 Z2806 126),(R Z6912 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4380,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1206 u32 32),(R Z5473 u109 109),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2095 57),Z6284,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z7084,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R (R Z4936 u63 63) u127 127),Z493,Z493⟩,⟨Z1387,(R (R Z5751 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2271,Z6446,Z2271,Z2271⟩,⟨Z3412,(R Z7337 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R Z704 u80 80),(R Z5096 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5858,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u121 Z2538 121),(R Z6636 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3633,(R Z7557 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,Z5323,Z1041,Z1041⟩,⟨(R Z1923 u109 109),Z6138,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2850 u63 63),(R Z6936 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4584,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1268 121),Z5501,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6328 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u116 Z3105 116),(R Z7195 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z575 76),Z5008,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 Z1427 96),(R (R Z5782 u63 63) u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6500,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3470,Z7377,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z5968,Z1729,Z1729⟩,⟨(R u116 Z2602 116),(R Z6680 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3690,Z7594,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z194,(R Z4164 u84 84),Z194,Z194⟩,⟨Z1116,(R (R Z5381 u63 63) u127 127),Z1116,Z1116⟩,⟨(R Z1974 u104 104),(R Z6188 u85 85),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u64 Z2898 64),Z6968,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z387,(R (R Z4672 u63 63) u127 127),Z387,Z387⟩,⟨Z1322,(R Z5559 u109 109),Z1322,Z1322⟩,⟨Z2206,Z6368,Z2206,Z2206⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7267 u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z605,Z5039,Z605,Z605⟩,⟨(R Z1498 u85 85),(R (R Z5806 u63 63) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2427 u15 15) u63 63),Z6538,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3522,(R Z7413 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z897,(R (R (R Z5182 u63 63) u84 84) u127 127),Z897,Z897⟩,⟨Z1755,Z6002,Z1755,Z1755⟩,⟨(R u116 Z2648 116),Z6793,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3733,(R Z7648 u85 85),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R Z7754 u104 104),(R u65 Z23 65)⟩,⟨(R Z941 u3 3),Z5272,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6052,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2738,Z6893,Z2738,Z2738⟩⟩,⟨⟨Z289,Z4308,Z289,Z289⟩,⟨(R u71 Z1161 71),Z5420,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2024 u104 104),Z6244,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2958 121),Z7055,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4732 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1370,(R (R Z5724 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2240,Z6418,Z2240,Z2240⟩,⟨Z3359,(R Z7308 u85 85),Z3359,Z3359⟩⟩,⟨⟨Z663,(R Z5079 u84 84),Z663,Z663⟩,⟨(R u96 Z1582 96),Z5840,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2481,Z6604,Z2481,Z2481⟩,⟨Z3579,(R Z7501 u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,Z7829,(R u1 Z39 1)⟩,⟨Z978,Z5300,Z978,Z978⟩,⟨Z1888,Z6106,Z1888,Z1888⟩,⟨(R u126 Z2813 126),(R Z6920 u85 85),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4412,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u96 Z1217 96),Z5479,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2117 121),(R Z6298 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z7089,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z4951 u63 63) u127 127),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1391,Z5758,Z1391,Z1391⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6456 u85 85),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3424,(R Z7342 u85 85),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R Z5106 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R (R Z5862 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6644,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7568 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4092 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,Z5337,Z1049,Z1049⟩,⟨Z1931,(R Z6150 u104 104),Z1931,Z1931⟩,⟨Z2855,(R Z6940 u80 80),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4620 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R (R Z5507 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,(R Z6338 u80 80),Z2180,Z2180⟩,⟨(R u126 Z3197 126),(R Z7203 u85 85),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z582 76),Z5014,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1436 76),(R (R Z5787 u63 63) u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2388 126),Z6508,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R Z7383 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z851 65),(R Z5163 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1735 u36 36),Z5976,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2632,Z6692,Z2632,Z2632⟩,⟨Z3696,Z7602,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4180 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u85 85),(R (R Z5389 u63 63) u127 127),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u7 Z1981 7),Z6200,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6985,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4692 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1337,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1337,Z1337⟩,⟨Z2217,Z6380,Z2217,Z2217⟩,⟨Z3319,(R Z7278 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5046 u63 63) u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u126 Z1535 126),Z5814,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2449 u109 109),(R Z6550 u104 104),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3530,(R Z7443 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z909,(R (R (R Z5191 u63 63) u84 84) u127 127),Z909,Z909⟩,⟨Z1763,(R Z6010 u104 104),Z1763,Z1763⟩,⟨Z2656,(R Z6806 u85 85),Z2656,Z2656⟩,⟨Z3739,(R Z7669 u85 85),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42826 ok42826)
